import Quantum.Lift.Statement.Prf
import Quantum.Lift.Proof.Serve
import Quantum.Proof.BuiltSame
import Common.Hops.Proof.LawComp
import Common.Tools.Same
import Common.Tools.Prog
import Common.Tools.Calls
/-! # A keyed function in place of private random oracles: the proof -/
noncomputable section
namespace Quantum.Lifting.Prf
open Classical Common
variable {Q G H Z Z' I J K α β γ σ κ : Type} {R : Q → Type} {RG : G → Type} {RH : H → Type} {W : Z → Type} {W' : Z' → Type}

theorem fix_bind (g : (z : Z) → W z) (p : Prog (G ⊕ Z) (Two RG W) α) (f : α → Prog (G ⊕ Z) (Two RG W) β) :
    fixSide g (p >>= f) = fixSide g p >>= fun a => fixSide g (f a) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask x) (funext ih), ih _]
theorem fix_map (g : (z : Z) → W z) (p : Prog (G ⊕ Z) (Two RG W) α) (f : α → β) : fixSide g (f <$> p) = f <$> fixSide g p :=
  fix_bind g p fun a => .ret (f a)
theorem fix_serve (g : (z : Z) → W z) (p : Prog Q R α) (h : (x : Q) → σ → Prog (G ⊕ Z) (Two RG W) (R x × σ)) (s : σ) :
    fixSide g (p.serve h s) = p.serve (fun x s => fixSide g (h x s)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x k ih => exact (fix_bind g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem serve_key (h : κ → (x : Q) → σ → Prog G RG (R x × σ)) (c : Prog Q R α) (k : κ) (s : σ) :
    c.serve (fun x (s : κ × σ) => (fun r => (r.1, s.1, r.2)) <$> h s.1 x s.2) (k, s) = (fun r => (r.1, k, r.2)) <$> c.serve (h k) s := by
  induction c using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, ih]
theorem up_keeps (ν : (z : Z) → PMF (W z)) (c : Prog G RG α) (T) :
    (c.via fun a => call (R := Two RG W) (.inl a)).serve (keeps ν) T = (·, T) <$> c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem run_layer (c : Code I R α J RG β) (P : I → Prog Q R α) (j : J) : c.layer.run P j = c.run P j := by
  unfold Code.layer Layer.run Code.run
  simp only [← via_serve, ← via_bind]
  rw [aside, up_keeps, Functor.map_map]
  exact id_map _
/-- The run of a layer, with the calls of its private oracles left open. -/
def bare (L : Layer I R α J RG β) (P : I → Prog Q R α) (j : J) : Prog (G ⊕ L.Z) (Two RG L.V) β :=
  L.first j >>= fun y => (P y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2
theorem run_keyed (L : Layer I R α J RG β) (F : Family L.V) (P : I → Prog Q R α) (j : J) :
    (keyed L F).run P j = sample F.key >>= fun k => fixSide (F.value k) (bare L P j) := by
  rw [keyed, run_layer, Code.run]
  simp only [bare, fix_bind, fix_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun k => congrArg _ (funext fun y => ?_))
  rw [serve_key (fun k x s => fixSide (F.value k) (L.host x s)), bind_map_left]
theorem bare_comp (L : Layer I R α J RG β) (L' : Layer J RG β K RH γ) (A : I → Prog Q R α) (i : K) :
    bare (L.comp L') A i = right (L'.first i) >>= fun y => (bare L A y.1).serve (L'.inner L.V) y.2 >>=
      fun r => right (L'.last r.1 r.2) := by
  have body (j : J) (t : L'.σ) : ((fun r => (r.1.1, r.1.2, r.2)) <$> (L.first j).serve (L'.inner L.V) t >>= fun y =>
      (A y.1).serve (L.comp L').host y.2 >>= fun r => (L.comp L').last r.1 r.2) =
      (bare L A j).serve (L'.inner L.V) t >>= fun r => right (L'.last r.1 r.2) := by
    refine (Law.map_bind ..).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (Law.serve_bind ..)).symm)
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (Law.bind_assoc ..).symm
    refine (congrArg (Prog.bind · _) (Law.serve_serve ..)).trans ((Law.map_bind ..).trans ?_)
    exact Eq.trans (Law.bind_assoc ..).symm (congrArg (Prog.bind · fun r => right (L'.last r.1 r.2))
      (Law.serve_bind ((A y.1.1).serve L.host y.1.2) (fun r => L.last r.1 r.2) y.2)).symm
  exact (Law.bind_assoc ..).trans (congrArg _ (funext fun y => body y.1 y.2))
theorem fix_up (g : (z : Z ⊕ Empty) → Two W (fun _ => Unit) z) (u : Prog H RH α) :
    fixSide g (right (V₀ := W) (u.via fun a => call (R := Two RH fun _ : Empty => Unit) (.inl a))) = u := by
  induction u with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem fix_inner (F : Family W) (k : F.κ) (c : Code J RG β K RH γ) (p : Prog (G ⊕ Z) (Two RG W) α) (s : c.σ) :
    fixSide (F.inCode.value k) (p.serve (c.layer.inner W) s) = (fixSide (F.value k) p).serve c.host s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x f ih =>
    rcases x with x | z
    · exact (fix_bind _ (c.layer.inner W (.inl x) s) _).trans
        (congrArg₂ Prog.bind (fix_up (F.inCode.value k) (c.host x s)) (funext fun r => ih r.1 r.2))
    · exact ih _ s
theorem fix_comp (L : Layer I R α J RG β) (F : Family L.V) (k : F.κ) (c : Code J RG β K RH γ) (P : I → Prog Q R α) (i : K) :
    fixSide (F.inCode.value k) (bare (L.comp c.layer) P i) = c.run (fun j => fixSide (F.value k) (bare L P j)) i := by
  refine (congrArg (fixSide (F.inCode.value k)) (bare_comp L c.layer P i)).trans ((fix_bind _ _ _).trans ?_)
  refine congrArg₂ Prog.bind (fix_up (F.inCode.value k) (c.first i)) (funext fun y => (fix_bind _ _ _).trans ?_)
  exact congrArg₂ Prog.bind (fix_inner F k c _ _) (funext fun r => fix_up (F.inCode.value k) (c.last r.1 r.2))
theorem same_fix (g : (z : Z) → W z) {p p' : Prog (G ⊕ Z) (Two RG W) α} (u : Same p p') : Same (fixSide g p) (fixSide g p') :=
  fun _ h s => by rw [law_fixSide, law_fixSide, u]
theorem run_draw (ω : PMF κ) (c : Code J RG β K RH γ) (B : κ → J → Prog G RG β) (i : K) :
    Prog.Same (c.run (fun j => sample ω >>= fun k => B k j) i) (sample ω >>= fun k => c.run (B k) i) := by
  refine .trans (.right _ fun y => .of_eq ?_) (Prog.Same.sample_comm ω (c.first i) _).symm
  simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
theorem calls_fix {c : G → Bool} (ν : (z : Z) → PMF (W z)) (g : (z : Z) → W z) (p : Prog (G ⊕ Z) (Two RG W) α) (T) (n : ℕ)
    (hT : ∀ z v, T z = some v → v = g z) (u : (Prod.fst <$> p.serve (keeps ν) T).Calls c n) : (fixSide g p).Calls c n := by
  induction p generalizing T n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b T n hT (u b)
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨u.1, fun r => ih r T _ hT (u.2 r)⟩
    · rcases e : T z with _ | v
      · refine ih (g z) (Function.update T z (some (g z))) n (fun y v h => ?_) ?_
        · by_cases ey : y = z
          · subst ey; rw [Function.update_self] at h; exact (Option.some.inj h).symm
          · exact hT y v (by rwa [Function.update_of_ne ey] at h)
        · simp only [Prog.serve, keeps, e] at u; exact u (g z)
      · obtain rfl := hT z v e
        simp only [Prog.serve, keeps, e] at u
        exact ih _ T n hT u
theorem pointwise_comp (L : Layer I R α J RG β) (L' : Layer J RG β K RH γ) {o k}
    (h : Law.Pointwise o (ownCalls _ _) k L.host) : Law.Pointwise o (ownCalls _ _) k (L.comp L').host := fun x s hx => by
  have inner : Law.Pointwise (ownCalls G L.Z) (ownCalls _ _) 1 (L'.inner L.V) := by
    rintro (y | z) t hy
    · cases hy
    · exact ⟨.ask (.inr (.inl z)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  obtain ⟨f, u, e⟩ := h x s.1 hx
  obtain ⟨g, v, e'⟩ := Law.Plain.serve inner u s.2
  refine ⟨g, by rw [Nat.mul_one] at v; exact v, ?_⟩
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (L'.inner L.V) s.2 = (·, s) <$> g
  rw [e, Common.serve_map, e', Functor.map_map, Functor.map_map]; rfl
theorem fix_plain (g : (z : Z) → W z) {f : Prog (G ⊕ Z) (Two RG W) α} {k} (u : Law.Plain (ownCalls _ _) f k) : ∃ v, fixSide g f = .ret v := by
  induction f generalizing k with
  | ret a => exact ⟨a, rfl⟩
  | draw l f ih => exact u.elim
  | ask x f ih => rcases x with x | z; exacts [absurd u.1 Bool.false_ne_true, ih (g z) (u.2.2 (g z))]
theorem pointwise_keyed (L : Layer I R α J RG β) (F : Family L.V) {o k} (h : Law.Pointwise o (ownCalls _ _) k L.host) :
    Law.Pointwise o (ownCalls _ _) 0 (keyed L F).host := fun x s hx => by
  obtain ⟨f, u, e⟩ := h x s.2 hx
  obtain ⟨v, ev⟩ := fix_plain (F.value s.1) u
  refine ⟨.ret v, trivial, ?_⟩
  show Prog.via _ ((fun r => (r.1, s.1, r.2)) <$> fixSide (F.value s.1) (L.host x s.2)) = _
  rw [e, fix_map, ev]; rfl
theorem spends_none [IsEmpty Z] (p : Prog (G ⊕ Z) (Two RG W) α) (n : ℕ) {P : α → ℕ → Prop} (h : ∀ a, P a n) :
    Law.Spends (ownCalls G Z) p n P := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => rcases x with x | z; exacts [⟨Nat.zero_le _, ih⟩, (IsEmpty.false z).elim]
theorem own_none (L : Layer I R α J RG β) [IsEmpty L.Z] (o : Q → Bool) (P : I → Prog Q R α) (n : ℕ) : L.Own o (ownCalls _ _) P n := by
  have mine (p : Prog Q R α) (s) : L.Mine o (ownCalls _ _) p s n := by
    induction p generalizing s with
    | ret a => exact Law.calls_iff.2 (spends_none _ _ fun _ => trivial)
    | draw l k ih => exact fun b _ => ih b s
    | ask x k ih =>
      by_cases hx : o x
      · exact (if_pos hx).mpr fun r => ih r s
      · exact (if_neg hx).mpr (spends_none _ _ fun r => ih r.1 r.2)
  exact fun j => spends_none _ _ fun y => mine _ _
theorem same_through (A : Attacker I Q R α) (L : Layer I R α J RG β) {o a q d h k} (u : A.Caps o 1 q d h)
    (pw : Law.Pointwise o a k L.host) (j : J) : Same (bare L A.shadow j) ((A.through L).shadow j) := by
  refine same_of_alike ((congrArg (Alike _) (shadow_after (L.first j) _ A.start)).mpr ?_)
  exact Alike.bind_right _ fun y => shadow_serve L.last (u.2 y.1) (fun f v => stays_plain pw v) _ _

theorem keyed_holds : Keyed := by
  intro I J Q G α β R RG L F
  refine ⟨fun A o q d h k caps pw => ⟨fun H RH E c n own => ?_, fun K H γ RH L' b n hz => ?_⟩, fun P j c n u => ?_⟩
  · have pw' := pointwise_comp L c.layer pw
    obtain ⟨w, s'⟩ := (lift _ _ _ _ _ _ _ _ A (L.comp c.layer) o (fun _ => false) q d h n own).1 k caps pw'
    obtain ⟨b, s''⟩ := trims _ _ _ _ _ _ _ _ _ _ False w
    refine ⟨b, ?_⟩
    have e₁ : E.Pr (c.run (L.run A.shadow) ()) = E.Pr (aside (L.comp c.layer).ν ((teller A L c (n + k * h)).shadow ())) := by
      rw [← run_layer, ← Hop.run_comp]; exact Prog.Same.pr (Prog.Same.trans (s' ()) (Same.aside _ (s'' ()))) E
    have e₂ : E.Pr (c.run ((keyed L F).run A.shadow) ()) =
        E.Pr (sample F.key >>= fun x => fixSide (F.inCode.value x) ((teller A L c (n + k * h)).shadow ())) := by
      rw [show (keyed L F).run A.shadow = _ from funext (run_keyed L F A.shadow)]
      refine Prog.Same.pr (Prog.Same.trans (run_draw F.key c (fun x j => fixSide (F.value x) (bare L A.shadow j)) ())
        (Prog.Same.right _ fun x => ?_)) E
      rw [← fix_comp]
      exact same_fix _ (Prog.Same.trans (same_through A _ caps pw' ()) (s'' ()))
    rw [e₁, e₂]
    exact (add_sub_cancel _ _).symm
  · intro C
    have hz' : IsEmpty ((keyed L F).comp L').Z := ⟨fun | .inl e => e.elim | .inr z => hz.false z⟩
    obtain ⟨w, s'⟩ := (lift _ _ _ _ _ _ _ _ A ((keyed L F).comp L') o (fun _ => false) q d h n (own_none _ o _ n)).1 0 caps
      (pointwise_comp _ L' (pointwise_keyed L F pw))
    rw [Nat.zero_mul, Nat.add_zero] at w
    obtain ⟨u, s''⟩ := trims _ _ _ _ _ _ _ _ _ _ b w
    refine ⟨hz', u, fun i => ?_⟩
    rw [← Hop.run_comp]; exact Prog.Same.trans (s' i) (Same.aside _ (s'' i))
  · rw [run_keyed]
    exact fun k => calls_fix L.ν _ _ _ n (fun _ _ h => by cases h) u
/-- A step of the layer under a key, as code of the keyed layer. -/
abbrev stepOf (g : (z : Z) → W z) (f : α → β) (u : Prog (G ⊕ Z) (Two RG W) α) : Prog (G ⊕ Empty) (Two RG fun _ => Unit) β :=
  (f <$> fixSide g u).via fun a => call (R := Two RG fun _ : Empty => Unit) (.inl a)
theorem spends_fix {a : G → Bool} {m : Z → Bool} (g : (z : Z) → W z) (f : α → β) {u : Prog (G ⊕ Z) (Two RG W) α} {n n' P P'}
    (h : Law.Spends (Sum.elim a m) u n P) (l : n ≤ n') (up : ∀ x j j', j ≤ j' → P x j → P' (f x) j') :
    Law.Spends (Sum.elim a fun _ => true) (stepOf g f u) n' P' := by
  induction u generalizing n n' with
  | ret x => exact up x n n' l h
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
    · exact ih _ (h.2 (g z)) ((Nat.sub_le ..).trans l)
theorem plain_fix {a : G → Bool} (g : (z : Z) → W z) {u : Prog (G ⊕ Z) (Two RG W) α} {k}
    (h : Law.Plain (Sum.elim a fun _ => true) u k) : Law.Plain (Sum.elim a fun _ => true) (stepOf g id u) k := by
  induction u generalizing k with
  | ret x => trivial
  | draw p f ih => exact h.elim
  | ask x f ih =>
    rcases x with x | z
    · exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
    · exact (ih _ (h.2.2 (g z))).mono (Nat.sub_le ..)
theorem step_map (g : (z : Z) → W z) (u : Prog (G ⊕ Z) (Two RG W) α) (f : α → β) (f' : β → γ) :
    stepOf g f' (f <$> u) = (fun x => f' (f x)) <$> stepOf g id u := by
  induction u with
  | ret x => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask _) (funext ih), ih _]
theorem beside_holds : Beside := by
  intro I J Q G α β R RG L F o
  refine ⟨fun A q d h k H RH E c a n => ?_, fun a => ⟨fun k pw x s hx => ?_, fun m P n own j => ?_⟩⟩
  · intro mark caps pw' own D
    obtain ⟨w, s'⟩ := (lift _ _ _ _ _ _ _ _ A (L.comp c.layer) o a q d h n own).1 k caps pw'
    obtain ⟨b, s''⟩ := trims _ _ _ _ _ _ _ _ _ _ False w
    refine ⟨b, ?_⟩
    have e₁ : E.Pr (c.run (L.run A.shadow) ()) = E.Pr (aside (L.comp c.layer).ν (D.shadow ())) := by
      rw [← run_layer, ← Hop.run_comp]; exact Prog.Same.pr (Prog.Same.trans (s' ()) (Same.aside _ (s'' ()))) E
    have e₂ : E.Pr (c.run ((keyed L F).run A.shadow) ()) = E.Pr (sample F.key >>= fun x => fixSide (F.inCode.value x) (D.shadow ())) := by
      rw [show (keyed L F).run A.shadow = _ from funext (run_keyed L F A.shadow)]
      refine Prog.Same.pr (Prog.Same.trans (run_draw F.key c (fun x j => fixSide (F.value x) (bare L A.shadow j)) ())
        (Prog.Same.right _ fun x => ?_)) E
      rw [← fix_comp]
      exact same_fix _ (Prog.Same.trans (same_through A _ caps pw' ()) (s'' ()))
    rw [e₁, e₂]
    exact (add_sub_cancel _ _).symm
  · obtain ⟨f, u, e⟩ := pw x s.2 hx
    refine ⟨_, plain_fix (F.value s.1) u, ?_⟩
    show stepOf (F.value s.1) (fun r => (r.1, s.1, r.2)) (L.host x s.2) = _
    rw [e, step_map]; rfl
  · have mine (k : F.κ) (p : Prog Q R α) (s : L.σ) (n n' : ℕ) (l : n ≤ n') (u : L.Mine o (Sum.elim a m) p s n) :
        (keyed L F).Mine o (Sum.elim a fun _ => true) p (k, s) n' := by
      induction p generalizing s n n' with
      | ret x =>
        have := spends_fix (P' := fun _ _ => True) (F.value k) id (Law.calls_iff.1 u) l fun _ _ _ _ _ => trivial
        simp only [stepOf, id_map] at this
        exact Law.calls_iff.2 this
      | draw p f ih => exact fun b hb => ih b s n n' l (u b hb)
      | ask x f ih =>
        by_cases hx : o x
        · exact (if_pos hx).mpr fun r => ih r s n n' l ((if_pos hx).mp u r)
        · have := spends_fix (P' := fun (r : R x × F.κ × L.σ) m => (keyed L F).Mine o (Sum.elim a fun _ => true) (f r.1) r.2 m) (F.value k)
            (fun r => (r.1, k, r.2)) ((if_neg hx).mp u) l fun r j j' l' v => ih r.1 r.2 j j' l' v
          exact (if_neg hx).mpr this
    intro k _
    have := spends_fix (P' := fun (y : I × F.κ × L.σ) m => (keyed L F).Mine o (Sum.elim a fun _ => true) (P y.1) y.2 m) (F.value k)
      (fun y => (y.1, k, y.2)) (own j) le_rfl fun y i i' l v => mine k _ _ i i' l v
    exact this
end Quantum.Lifting.Prf
