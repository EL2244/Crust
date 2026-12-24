import Quantum.Lift.Proof.Skip
import Quantum.Proof.LoggedTop
import Quantum.Proof.UnrollSkel
import Quantum.Proof.Side
import Quantum.Proof.IndependentTop
/-! # Reductions around a quantum adversary -/
noncomputable section
namespace Quantum.Lifting
open Classical Common MeasureTheory
open scoped ENNReal
variable {I J Q G Z α β σ : Type} {R : Q → Type} {RG : G → Type} {W : Z → Type} {S : Regs}

/-! ## Classical steps before and after -/
theorem serve_pass (p : Prog Q R α) (s : σ) : p.serve (fun x s => (·, s) <$> call x) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem caps_pass {o : Q → Bool} {ok : Prog Q R S.V → Prop} {post : α → σ → Prog Q R β} {n : ℕ}
    (hp : ∀ a s, Law.Calls o (post a s) n) {t : Tree S Q R α} {q d h : ℕ} (c : t.Caps o ok q d h) (s : σ) :
    (t.serve (fun x s => (·, s) <$> call x) post s).Caps o ok q d (h + n) := by
  induction t generalizing q d h with
  | ret a => exact caps_after.2 (Law.spends_of_calls (hp a s) (Nat.le_add_left ..) fun _ _ _ => trivial)
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    refine ⟨c.1.trans (Nat.le_add_right ..), fun r => ?_⟩
    have := ih r (c.2 r)
    rwa [show h - (o x).toNat + n = h + n - (o x).toNat by have := c.1; omega] at this
  | act m op k ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih =>
    refine ⟨fun x => ?_, c.2.1, c.2.2.1, ih c.2.2.2⟩
    have e : Prod.fst <$> (·, s) <$> f x = f x := (Law.bind_assoc ..).trans (bind_ret _)
    beta_reduce
    rw [serve_pass, e]
    exact c.1 x
theorem around_meets (A : Attacker I Q R α) (pre : J → Prog Q R (I × σ)) (post : α → σ → Prog Q R β) {o ok q d h n₁ n₂}
    (c : A.Meets o ok q d h) (h₁ : ∀ j, Law.Calls o (pre j) n₁) (h₂ : ∀ a s, Law.Calls o (post a s) n₂) :
    (A.around pre post).Meets o ok q d (n₁ + h + n₂) ∧
      ∀ j, Same (pre j >>= fun y => A.shadow y.1 >>= (post · y.2)) ((A.around pre post).shadow j) := by
  refine ⟨⟨c.1, fun j => caps_after.2 (Law.spends_of_calls (h₁ j) (by omega) fun y m hm => ?_)⟩, fun j => ?_⟩
  · exact (caps_pass h₂ (c.2 y.1) y.2).mono (fun _ u => u) le_rfl le_rfl (by omega)
  · refine fun τ g s => congrArg (lawWith g · s) ?_
    refine .trans ?_ (shadow_after (pre j) _ A.start).symm
    refine congrArg (pre j).bind (funext fun y => ?_)
    rw [← shadow_serve_eq post (every_true _ fun f => stays_of_eq fun s => ⟨f, serve_pass f s⟩), serve_pass, Law.map_bind]
    rfl
theorem around : Around := fun _ _ _ _ _ _ _ A pre post _ _ _ _ _ _ _ c h₁ h₂ => around_meets A pre post c h₁ h₂
/-! ## Private oracles -/
/-- The host that also answers the private calls, from the tables g. -/
def beside (h : (x : Q) → σ → PMF (R x × σ)) (g : (z : Z) → W z) : (y : Q ⊕ Z) → σ → PMF (Two R W y × σ)
  | .inl x, s => h x s
  | .inr z, s => .pure (g z, s)
theorem law_fixSide (h : (x : Q) → σ → PMF (R x × σ)) (g : (z : Z) → W z) (p : Prog (Q ⊕ Z) (Two R W) α) (s : σ) :
    lawWith h (fixSide g p) s = lawWith (beside h g) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | z
    · exact congrArg (h x s).bind (funext fun r => ih r.1 r.2)
    · exact (ih (g z) s).trans (PMF.pure_bind (g z, s) fun r => lawWith (beside h g) (k r.1) r.2).symm
theorem still_beside {o : Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)} (hs : Still o h) (g : (z : Z) → W z) :
    Still (Sum.elim o fun _ => true) (beside h g)
  | .inl x, s, hx => hs x s hx
  | .inr z, _, _ => ⟨g z, rfl⟩
theorem same_aside {o : Q → Bool} (ν : (z : Z) → PMF (W z)) {p p' : Prog (Q ⊕ Z) (Two R W) α}
    (u : SameOnTables (Sum.elim o fun _ => true) p p') : SameOnTables o (aside ν p) (aside ν p') := by
  intro σ h s hs
  obtain ⟨Ω, _, μ, _, val, -, law⟩ := sideMean Z W ν
  refine eq_of_means fun φ => ((law Q α σ R p h s φ).2.trans ?_).trans (law Q α σ R p' h s φ).2.symm
  refine lintegral_congr fun g => ?_
  simp only [mean, law_fixSide, u _ _ s (still_beside hs (val g))]

/-! ## Layers -/
variable (L : Layer I R α J RG β) {o : Q → Bool} {a : G → Bool} {k : ℕ}
def routine (hp : Law.Pointwise o (Sum.elim a fun _ : L.Z => true) k L.host) (s : L.σ) (x : Q) :
    Prog (G ⊕ L.Z) (Two RG L.V) (R x) := if h : o x then (hp x s h).choose else Prod.fst <$> L.host x s
abbrev code (hp : Law.Pointwise o (Sum.elim a fun _ : L.Z => true) k L.host) (j : J) :
    Quantum.Wrap (⟨L.Z, L.V, L.ν, L.σ, fun _ => True, routine L hp⟩ : Keeps R RG) I α β := ⟨L.σ, L.first j, L.host, L.last, id⟩
theorem code_ok (hp : Law.Pointwise o (Sum.elim a fun _ : L.Z => true) k L.host) (j : J) : (code L hp j).Ok o a k := by
  intro s x hx
  have e : routine L hp s x = (hp x s hx).choose := dif_pos hx
  exact ⟨(hp x s hx).choose_spec.2.trans (congrArg _ e.symm), (congrArg (Law.Plain _ · k) e).mpr (hp x s hx).choose_spec.1⟩
theorem code_own (hp : Law.Pointwise o (Sum.elim a fun _ : L.Z => true) k L.host) (j : J) {c p s n}
    (u : L.Mine o c p s n) : (code L hp j).Own o c p s n := by
  induction p generalizing s n with
  | ret r => exact ⟨trivial, u⟩
  | draw p f ih => exact fun b hb => ih b (u b hb)
  | ask x f ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr ⟨trivial, fun r => ih r ((if_pos hx).mp u r)⟩
    · exact (if_neg hx).mpr (Law.Spends.imp ((if_neg hx).mp u) fun r m => ih r.1)
theorem through_within (A : Attacker I Q R α) {ok ok' q d h n}
    (hp : Law.Pointwise o (Sum.elim a fun _ : L.Z => true) k L.host) (c : A.Meets o ok q d h)
    (plain : ∀ f, ok f → Law.Plain o f 1) (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve L.host s))
    (own : L.Own o (Sum.elim a fun _ => true) A.shadow n) :
    (A.through L).Within (Sum.elim a fun _ => true) ok' q d (n + k * h) ∧
      ∀ j, Same (L.run A.shadow j) (aside L.ν ((A.through L).shadow j)) :=
  have c' : A.Caps o 1 q d h := ⟨c.1, fun i => (c.2 i).mono plain le_rfl le_rfl le_rfl⟩
  ⟨⟨⟨c.1, fun j => (wrap_meets (code L hp j) c hok).2 ()⟩, fun j => wrap_live (code_ok L hp j) c' (fun _ => .refl _)
    (Law.Spends.imp (own j) fun _ _ => code_own L hp j)⟩, fun j => same_of_alike
      (wrap_alike (code L hp j) A c (fun f u => stays_plain hp (plain f u)) fun _ => .refl _)⟩
/-- The same tree, cut where a dead branch would pass the count of classical calls. -/
theorem served [Nonempty β] (A : Attacker I Q R α) {ok ok' q d h n}
    (hp : Law.Pointwise o (Sum.elim a fun _ : L.Z => true) k L.host) (c : A.Meets o ok q d h)
    (plain : ∀ f, ok f → Law.Plain o f 1) (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve L.host s))
    (own : L.Own o (Sum.elim a fun _ => true) A.shadow n) :
    ∃ T : J → Tree A.S (G ⊕ L.Z) (Two RG L.V) β, (∀ j, (T j).Caps (Sum.elim a fun _ => true) ok' q d (n + k * h)) ∧
      ∀ j, Alike (L.run A.shadow j) (aside L.ν ((T j).shadow A.start)) := by
  obtain ⟨w, -⟩ := through_within L A hp c plain hok own
  have cut (j : J) := Log.cutOff _ _ _ _ _ _ (Classical.arbitrary β) A.start _ _ ok' q d 0 (w.2 j) (w.1.2 j)
  exact ⟨_, fun j => (cut j).2.2, fun j => (wrap_alike (code L hp j) A c (fun f u => stays_plain hp (plain f u))
    fun _ => .refl _).trans (Alike.aside L.ν (cut j).1.symm)⟩
section
variable {V : Type} {host : (x : Q) → σ → Prog G RG (R x × σ)} {enc : (x : Q) → R x → V} {code : (y : G) → RG y → V}
  (one : Forwards o a enc code host)
include one
theorem pointwise_one : Law.Pointwise o a 1 host := fun x s hx => by
  rcases one x s hx with ⟨r, e⟩ | ⟨y, m, hy, e, -⟩
  · exact ⟨.ret r, trivial, e⟩
  · exact ⟨.ask y fun v => .ret (m v), ⟨hy, one_pos, fun _ => trivial⟩, e⟩
theorem known_one (f : Prog Q R V) (s : σ) (u : Known o enc f) : Known a code (Prod.fst <$> f.serve host s) := by
  rcases u with ⟨x, hx, rfl⟩ | ⟨v, rfl⟩
  · rcases one x s hx with ⟨r, e⟩ | ⟨y, m, hy, e, u⟩
    · exact .inr ⟨enc x r, by rw [Prog.serve, e]; rfl⟩
    · refine .inl ⟨y, hy, ?_⟩
      rw [Prog.serve, e]
      exact congrArg (Prog.ask y) (funext fun v => congrArg Prog.ret (u v))
  · exact .inr ⟨v, rfl⟩
end
theorem lift : Lift := by
  intro I J Q G α β R RG A L o a q d h n mark own same
  refine ⟨fun k c hp => through_within L A hp c (fun _ u => u) (fun f s u => (plain_served hp u s).mono (one_mul k).le) own,
    fun enc code c one => ?_⟩
  have := through_within L A (pointwise_one one) c (fun _ u => u.plain) (known_one one) own
  rwa [one_mul] at this
theorem trims : Trims := fun _ _ _ _ B a ok q d n b u =>
  have cut i := Log.cutOff _ _ _ _ (B.tree i) a b B.start n _ ok q d 0 (u.2 i) (u.1.2 i)
  ⟨⟨u.1.1, fun i => (cut i).2.2⟩, fun i => same_of_alike (cut i).1.symm⟩
theorem unrolls : Unrolls := fun _ _ _ _ _ _ _ B _ _ _ _ _ _ _ hi c =>
  ⟨⟨(Unrolled.mass_beside Unrolled.split 0 B.start).trans c.1, fun i => Unrolled.caps_unroll (c.2 i)⟩,
    fun i _ _ t hs => (Unrolled.law_unroll hi hs (c.2 i) B.start t).symm⟩
theorem pads : Pads := fun _ _ _ _ _ _ _ _ _ _ _ c =>
  ⟨⟨(Skip.mass_spread _).trans c.1, fun i => Skip.caps_skip (c.2 i)⟩, fun i _ _ s hs => (Skip.law_skip hs (c.2 i) _ s).symm⟩

/-! ## Keyed tables in place of private oracles -/
theorem live_of_caps {c : Q → Bool} {t : Tree S Q R α} {ok q d n} (u : t.Caps c ok q d n) (ψ) : t.Live c ψ n := by
  induction t generalizing q d n ψ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) ψ
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r) ψ⟩
  | act m op k ih => exact fun i _ => ih i (u.2 i) _
  | layer l f k ih => exact Live.all _ fun v => ih u.2.2.2 _
theorem caps_fixSide {c : Q → Bool} {c' : Q ⊕ Z → Bool} (hc : ∀ x, c' (.inl x) = c x) {ok ok'} (g : (z : Z) → W z)
    (hok : ∀ f, ok f → ok' (fixSide g f)) {t : Tree S (Q ⊕ Z) (Two R W) α} {q d n} (u : t.Caps c' ok q d n) :
    (t.fixSide g).Caps c ok' q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨hc x ▸ u.1, fun r => hc x ▸ ih r (u.2 r)⟩
    · exact (ih _ (u.2 (g z))).mono (fun _ u => u) le_rfl le_rfl (Nat.sub_le ..)
  | act m op k ih => exact ⟨u.1, fun i => ih i (u.2 i)⟩
  | layer l f k ih => exact ⟨fun x => hok _ (u.1 x), u.2.1, u.2.2.1, ih u.2.2.2⟩
theorem plain_fixSide {o : Q → Bool} (g : (z : Z) → W z) {f : Prog (Q ⊕ Z) (Two R W) β} {j}
    (u : Law.Plain (Sum.elim o fun _ => true) f j) : Law.Plain o (fixSide g f) j := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact u.elim
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
    · exact (ih _ (u.2.2 (g z))).mono (Nat.sub_le ..)
theorem unaided : Unaided := by
  intro I Q Z κ α R W _ _ B o j q d n ω tab mark c wise
  refine ⟨⟨c.1.1, fun i k _ => caps_fixSide (fun _ => rfl) (tab k) (fun _ => plain_fixSide _) (c.1.2 i)⟩, fun i σ g s hs => ?_,
    fun enc u => ⟨u.1, fun i k _ => caps_fixSide (c' := mark) (fun _ => rfl) (tab k) ?_ (u.2 i)⟩⟩
  · refine (Wise.serves Q Z κ α σ R W B.S (B.tree i) B.start o mark j q d n ω tab g s c.1.1 (c.1.2 i) (fun _ => rfl) (c.2 i)
      wise hs).trans (congrArg ω.bind (funext fun k => ?_))
    rw [← shadow_fixSide]
    rfl
  · rintro f (⟨y | z, hy, rfl⟩ | ⟨v, rfl⟩)
    · exact .inl ⟨y, hy, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨v, rfl⟩
end Quantum.Lifting
