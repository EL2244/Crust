import Quantum.Extract.Statement.Front
import Quantum.Extract.Proof.Exact
import Quantum.Proof.BaseTop
import Common.Hops.Main
/-! # Fronts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract
open Classical Common Function
variable {I P Q G C T Y α β γ σ τ : Type} {RP : P → Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem caps_mark {t : Tree S Q R α} {c c' : Q → Bool} {ok q d n n'} (h : t.Caps c ok q d n) (e : ∀ x, c x = c' x) (en : n = n') :
    t.Caps c' ok q d n' := by rwa [← funext e, ← en]
theorem slot_map {o : Q → Bool} {k : ℕ} {f : Code C T Y R α} (hf : Slot o k f) (g : α → β) : Slot o k (g <$> f) := by
  rcases hf with ⟨c, e, rfl⟩ | ⟨p, hp, rfl⟩
  · exact .inl ⟨c, g ∘ e, rfl⟩
  · exact .inr ⟨g <$> p, (plain_map g).2 hp, (lift_bind p fun a => .ret (g a)).symm⟩
theorem calls_lift {c : Call C T Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls (fun x => c (.other x)) p n) :
    Law.Calls c (lift p : Code C T Y R α) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable {F : Front RP α C T Y R β} {a : P → Bool} {o : Q → Bool} {k : ℕ}
/-- A routine of one call, served by the front. -/
theorem served_one (hF : F.Answers a o k) {f : Prog P RP γ} (hf : Law.Plain a f 1) (s : F.σ) :
    ∃ g, Slot o k g ∧ f.serve F.host s = (·, s) <$> g := by
  cases f with
  | ret v => exact ⟨.ret v, .inr ⟨.ret v, trivial, rfl⟩, rfl⟩
  | draw p k => exact hf.elim
  | ask x n =>
    obtain ⟨g, hg, e⟩ := hF x s hf.1
    have : ∀ r, ∃ v, n r = .ret v := fun r => by
      have := hf.2.2 r
      cases e : n r with
      | ret v => exact ⟨v, rfl⟩
      | draw p k => rw [e] at this; exact this.elim
      | ask y m => rw [e] at this; exact absurd this.2.1 (by simp)
    choose v hv using this
    refine ⟨v <$> g, slot_map hg v, ?_⟩
    show (F.host x s).bind _ = _
    rw [e, Law.map_bind, Functor.map_map]
    exact congrArg g.bind (funext fun r => by rw [hv]; rfl)
theorem slot_front (hF : F.Answers a o k) {f : Prog P RP γ} (hf : Law.Plain a f 1) (s : F.σ) :
    Slot o k (Prod.fst <$> f.serve F.host s) := by
  obtain ⟨g, hg, e⟩ := served_one hF hf s
  rw [e, Functor.map_map]; exact slot_map hg _
/-- Each oracle call costs v, and each message and the last step cost w. -/
theorem calls_front {c : Call C T Q → Bool} {v w : ℕ} (hv : ∀ x s, a x → Law.Calls c (F.host x s) v) (hw : F.Spends a c w)
    {p : Prog P RP α} {h N : ℕ} (hh : Law.Calls a p h) (hN : Law.Calls (!a ·) p N) (s : F.σ) :
    Law.Calls c ((p.serve F.host s).bind fun r => F.last r.1 r.2) (v * h + w * (N + 1)) := by
  induction p generalizing h N s with
  | ret r => exact Law.calls_mono (hw.2 r s) (by nlinarith)
  | draw p n ih => exact fun b hb => ih b (hh b hb) (hN b hb) s
  | ask x n ih =>
    show Law.Calls c (((F.host x s).bind _).bind _) _
    rw [Law.bind_assoc]
    by_cases e : a x
    · obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by have := hh.1; simp [e] at this; omega⟩
      refine Law.calls_mono (calls_bind_add (hv x s e) fun r => ih r.1 (h := h) (N := N) ?_ ?_ r.2) (by ring_nf; omega)
      · simpa [e] using hh.2 r.1
      · simpa [e] using hN.2 r.1
    · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := hN.1; simp [e] at this; omega⟩
      refine Law.calls_mono (calls_bind_add (hw.1 x s e) fun r => ih r.1 (h := h) (N := N) ?_ ?_ r.2) (by ring_nf; omega)
      · simpa [e] using hh.2 r.1
      · simpa [e] using hN.2 r.1
theorem calls_slot {c : Call C T Q → Bool} {v : ℕ} {f : Code C T Y R γ} (hf : Slot o k f) (h1 : ∀ x, (c (.hash x)).toNat ≤ v)
    (h2 : ∀ g : Prog Q R γ, Law.Plain o g k → Law.Calls (fun x => c (.other x)) g v) : Law.Calls c f v := by
  rcases hf with ⟨x, e, rfl⟩ | ⟨g, hg, rfl⟩
  · exact ⟨h1 x, fun _ => trivial⟩
  · exact calls_lift (h2 g hg)
theorem caps_player (hF : F.Answers a o k) {A : Attacker I P RP α} {q d h N : ℕ} (hA : A.Caps a 1 q d h)
    (hN : ∀ i, Law.Calls (!a ·) (A.tree i).skel N) {c : Call C T Q → Bool} {v w : ℕ} (h1 : ∀ x, (c (.hash x)).toNat ≤ v)
    (h2 : ∀ (γ : Type) (g : Prog Q R γ), Law.Plain o g k → Law.Calls (fun x => c (.other x)) g v) (hw : F.Spends a c w) (i : I) :
    (F.player A i).Caps c (Slot o k) q d (v * h + w * (N + 1)) := by
  refine caps_of_skel (caps_serve _ (hA.2 i) (fun f s hf => slot_front hF hf s) _) ?_
  rw [Front.player, skel_served]
  refine calls_front (fun x s e => ?_) hw (hA.2 i).skel (hN i) _
  obtain ⟨g, hg, e⟩ := hF x s e
  rw [e]; exact Law.calls_map.2 (calls_slot hg h1 (h2 _))
theorem blind_after {p : Code C T Y R γ} {n : γ → Player S C T Y R β} (hp : Deaf p) (hn : ∀ b, Blind (n b)) : Blind (after p n) := by
  induction p with
  | ret b => exact hn b
  | draw p f ih => exact fun b => ih b (hp b)
  | ask x f ih =>
    cases x with
    | hash c => exact fun y => ih y (hp y)
    | extract t => exact ⟨fun b => congrArg (after · n) (hp.1 b), ih none hp.2⟩
    | other x => exact fun r => ih r (hp r)
theorem blind_serve (h1 : ∀ x s, Deaf (F.host x s)) (h2 : ∀ r s, Deaf (F.last r s)) (t : Tree S P RP α) (s : F.σ) :
    Blind (t.serve F.host F.last s) := by
  induction t generalizing s with
  | ret r => exact blind_after (h2 r s) fun _ => trivial
  | draw p n ih => exact fun b => ih b s
  | ask x n ih => exact blind_after (h1 x s) fun r => ih r.1 r.2
  | act m op n ih => exact fun i => ih i s
  | layer l f n ih => exact ih s
theorem serve_after {Q' : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α → σ → Prog Q' R' β)
    (p : Prog Q R γ) (n : γ → Tree S Q R α) (s : σ) :
    (after p n).serve h fin s = after (p.serve h s) fun r => (n r.1).serve h fin r.2 := by
  induction p generalizing s with
  | ret b => rfl
  | draw p f ih => exact congrArg (Tree.draw p) (funext fun b => ih b s)
  | ask x f ih =>
    show after (h x s) _ = after ((h x s).bind _) _
    rw [after_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem serve_above (w : (x : Q) → τ → Prog G RG (R x × τ)) (u₀ : τ) (fin : β → τ → Prog G RG γ) (t : Tree S P RP α) (s : F.σ) (u : τ) :
    (t.serve F.host F.last s).serve (beside w) (fun b u => lift (fin b u)) u =
      t.serve (F.above w u₀ fin).host (F.above w u₀ fin).last (s, u) := by
  induction t generalizing s u with
  | ret r =>
    show (after (F.last r s) .ret).serve _ _ u = after (((F.last r s).serve (beside w) u).bind _) .ret
    rw [serve_after, after_bind]; rfl
  | draw p n ih => exact congrArg (Tree.draw p) (funext fun b => ih b s u)
  | ask x n ih =>
    show (after (F.host x s) _).serve _ _ u = _
    rw [serve_after]
    refine Eq.trans ?_ (after_bind ((F.host x s).serve (beside w) u) (fun r => .ret (r.1.1, r.1.2, r.2)) _).symm
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
  | act m op n ih => exact congrArg (Tree.act m op) (funext fun i => ih i s u)
  | layer l f n ih =>
    refine congrArg₂ (Tree.layer l) (funext fun x => ?_) (ih s u)
    have e := Law.serve_serve (h := F.host) (h' := beside w) (f x) s u
    show Prod.fst <$> (Prod.fst <$> (f x).serve F.host s).serve (beside w) u = Prod.fst <$> (f x).serve (Law.nest F.host (beside w)) (s, u)
    rw [e, Quantum.serve_map, Functor.map_map, Functor.map_map]
theorem beside_slot {o' : G → Bool} {j : ℕ} {w : (x : Q) → τ → Prog G RG (R x × τ)} (hw : Law.Pointwise o o' j w)
    {f : Code C T Y R γ} (hf : Slot o k f) (u : τ) : f.serve (beside w) u = (·, u) <$> (Prod.fst <$> f.serve (beside w) u) := by
  rcases hf with ⟨c, e, rfl⟩ | ⟨g, hg, rfl⟩
  · rfl
  · obtain ⟨g', -, e⟩ := Law.Plain.serve hw hg u
    rw [served_lift, lift_serve, e, Functor.map_map]
    exact (lift_bind g' fun b => .ret (b, u)).trans (congrArg (fun p : Prog G RG γ => (·, u) <$> (lift p : Code C T Y RG γ)) (id_map g').symm)
theorem fronts : Fronts := by
  intro I P Q C T Y α β RP R _ _ _ _ mark F A a o k q d h N hA hN hF
  refine ⟨fun n l i h1 h2 => ⟨?_, ?_⟩, fun h1 h2 i => blind_serve h1 h2 _ _, fun i => ?_, fun m hm => ?_,
    fun G τ γ RG w u fin o' j hw => ⟨fun x s e => ?_, fun i => ?_⟩⟩
  · exact caps_mark (caps_player hF hA hN (v := 1) (fun _ => le_rfl) (fun _ g _ => Law.calls_mono (calls_none g) zero_le_one) h1 i)
      (fun x => by cases x <;> rfl) (by rw [one_mul])
  · exact caps_mark (caps_player hF hA hN (v := 0) (fun _ => le_rfl) (fun _ g _ => calls_none g) h2 i)
      (fun x => by cases x <;> rfl) (by rw [zero_mul, zero_add])
  · refine (shadow_serve F.last (hA.2 i) (fun f hf => stays_of_eq fun s => ?_) _ _).symm
    obtain ⟨g, -, e⟩ := served_one hF hf s
    exact ⟨g, e⟩
  · have c : (F.simulate mark A).Caps o k q d (k * h + m * (N + 1)) := ⟨(mass_empty _).trans hA.1, fun i =>
      caps_compress (mark i) ∅ (caps_mark (caps_player hF hA hN (v := k) (fun _ => Nat.zero_le _) (fun _ _ hg => hg.calls) hm i)
        (fun x => by cases x <;> rfl) rfl)⟩
    refine ⟨c, fun e => ?_⟩
    subst e
    exact (Hop.meets _ _ _ _ o).2 _ q d _ (by simpa using c)
  · obtain ⟨f, hf, e'⟩ := hF x s.1 e
    refine ⟨_, slot_served hw hf s.2, ?_⟩
    show (fun r => (r.1.1, r.1.2, r.2)) <$> (F.host x s.1).serve (beside w) s.2 = _
    rw [e', Quantum.serve_map, beside_slot hw hf]
    simp only [Functor.map_map]; rfl
  · have c : (F.player A i).Caps (fun _ => false) (Slot o k) q d 0 := caps_serve _ (hA.2 i) (fun f s hf => slot_front hF hf s) _
    have c' := caps_compress (mark i) (c := fun _ => false) ∅ (n := 0) (by convert c using 2 with x; cases x <;> rfl)
    refine .trans (shadow_serve fin c' (fun f hf => stays_plain hw hf) _ u) ?_
    refine .trans ((commutes _ _ _ _ _ _ _ _ _ _ _ (mark i) _ o o' k j q d ∅ w fin u c hw).2 _) (alike_eq ?_)
    rw [Front.player, serve_above w u]; rfl
end Quantum.Extract
