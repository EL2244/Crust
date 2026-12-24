import Quantum.Extract.Proof.Plan
import Quantum.Proof.BaseServe
import Common.Tools.Prog
/-! # Routines of slots, and hosts on the other calls -/
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function
variable {C T Q G Y α β σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem alike_eq {p p' : Prog Q R α} (e : p = p') : Alike p p' := e ▸ .refl p
theorem lift_bind (g : Prog Q R α) (k : α → Prog Q R β) :
    (lift (g.bind k) : Code C T Y R β) = (lift g).bind fun a => lift (k a) := Common.via_bind _ g k
theorem lift_serve (w : (x : Q) → σ → Prog G RG (R x × σ)) (g : Prog Q R α) (s : σ) :
    (lift g : Code C T Y R α).serve (beside w) s = lift (g.serve w s) := by
  induction g generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih =>
    show (lift (w x s)).bind _ = lift ((w x s).bind _)
    rw [lift_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem served_lift (w : (x : Q) → σ → Prog G RG (R x × σ)) (g : Prog Q R α) (s : σ) :
    Prod.fst <$> (lift g : Code C T Y R α).serve (beside w) s = lift (Prod.fst <$> g.serve w s) := by
  rw [lift_serve]; exact (lift_bind (g.serve w s) fun r => .ret r.1).symm
theorem slot_served {o : Q → Bool} {o' : G → Bool} {j k : ℕ} {w : (x : Q) → σ → Prog G RG (R x × σ)}
    (hw : Law.Pointwise o o' k w) {f : Code C T Y R β} (hf : Slot o j f) (s : σ) :
    Slot o' (j * k) (Prod.fst <$> f.serve (beside w) s) := by
  rcases hf with ⟨c, e, rfl⟩ | ⟨g, hg, rfl⟩
  · exact .inl ⟨c, e, rfl⟩
  · exact .inr ⟨_, plain_served hw hg s, served_lift w g s⟩
theorem Slot.mono {o : Q → Bool} {j j' : ℕ} (h : j ≤ j') {f : Code C T Y R β} (hf : Slot o j f) : Slot o j' f := by
  rcases hf with a | ⟨g, hg, e⟩
  · exact .inl a
  · exact .inr ⟨g, hg.mono h, e⟩

variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
omit [Fintype C] [LinearOrder C] [Fintype Y] in
theorem hashed_lift (g : Prog Q R S.V) (D : DB C Y) : hashed (lift g : Code C T Y R S.V) D = 0 := by
  cases g <;> rfl
omit [Fintype C] [LinearOrder C] [Fintype Y] in
theorem rest_lift (g : Prog Q R S.V) : rest (lift g : Code C T Y R S.V) = g := by
  have e : rest (lift g : Code C T Y R S.V) =
      (lift g : Code C T Y R S.V).via fun | .hash _ => pure default | .extract _ => pure none | .other x => call x := by
    cases g <;> rfl
  rw [e, lift, Common.via_via]
  exact Common.via_self g
omit [Fintype C] [LinearOrder C] [Fintype Y] in
theorem plain_rest {o : Q → Bool} {j : ℕ} {f : Code C T Y R S.V} (hf : Slot o j f) : Law.Plain o (rest f) j := by
  rcases hf with ⟨c, e, rfl⟩ | ⟨g, hg, rfl⟩
  · exact trivial
  · rwa [rest_lift]
omit [Fintype C] [LinearOrder C] [Fintype Y] in
theorem hashed_served {o : Q → Bool} {j : ℕ} (w : (x : Q) → σ → Prog G RG (R x × σ)) {f : Code C T Y R S.V}
    (hf : Slot o j f) (s : σ) (D : DB C Y) : hashed (Prod.fst <$> f.serve (beside w) s) D = hashed f D := by
  rcases hf with ⟨c, e, rfl⟩ | ⟨g, -, rfl⟩
  · rfl
  · rw [served_lift, hashed_lift, hashed_lift]
omit [Fintype C] [LinearOrder C] [Fintype Y] in
theorem rest_served {o : Q → Bool} {j : ℕ} (w : (x : Q) → σ → Prog G RG (R x × σ)) {f : Code C T Y R S.V}
    (hf : Slot o j f) (s : σ) : rest (Prod.fst <$> f.serve (beside w) s) = Prod.fst <$> (rest f).serve w s := by
  rcases hf with ⟨c, e, rfl⟩ | ⟨g, -, rfl⟩
  · rfl
  · rw [served_lift, rest_lift, rest_lift]
variable (mark : C → Y → T)
theorem compress_after (g : Prog Q R β) (k : β → Player S C T Y R α) (L : Finset C) :
    compress mark (after (lift g) k) L = after g fun b => compress mark (k b) L := by
  induction g with
  | ret a => rfl
  | draw p f ih => exact congrArg (Tree.draw p) (funext ih)
  | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
theorem commutes : Commutes := by
  intro C T Q G Y α β σ R RG S _ _ _ _ mark t o o' j k q d L w fin s ht hw
  refine ⟨caps_serve _ ht (fun f s hf => slot_served hw hf s) s, ?_⟩
  induction t generalizing q d L s with
  | ret a =>
    intro φ
    show Alike ((after (fin a s) .ret).shadow φ) ((compress mark (after (lift (fin a s)) .ret) L).shadow φ)
    rw [compress_after]; exact .refl _
  | draw p f ih => exact fun φ => .draw p fun b hb => ih b q d L s (ht b hb) φ
  | ask x f ih =>
    intro φ
    cases x with
    | hash c => exact .draw _ fun i _ => ih _ q d _ s (ht.2 _) _
    | extract τ => exact .draw _ fun i _ => ih _ q d _ s (ht.2 _) _
    | other x =>
      show Alike ((after (w x s) _).shadow φ) ((compress mark (after (lift (w x s)) _) L).shadow φ)
      rw [compress_after, shadow_after, shadow_after]
      exact Alike.bind_right _ fun r => ih r.1 q d L r.2 (ht.2 _) φ
  | act m op f ih => exact fun φ => .draw _ fun i _ => ih i q d L s (ht.2 i) _
  | layer l f t ih =>
    intro φ
    have a : adds (C := C) l (fun x => Prod.fst <$> (f x).serve (beside w) s) = adds l f := by
      funext z z'; simp only [adds, hashed_served w (ht.1 _)]
    have a' : query L l (fun x => Prod.fst <$> (f x).serve (beside w) s) = query L l f := by unfold query; rw [a]
    simp only [Tree.serve, compress, a', shadow_act, shadow_layer]
    refine .draw _ fun _ _ => Alike.bind (alike_eq ?_) fun v => ih _ _ L s ht.2.2.2 _
    exact congrArg (every (S := regs S C Y)) (funext fun x => (rest_served (S := regs S C Y) w (ht.1 x) s).symm)
end Quantum.Extract
