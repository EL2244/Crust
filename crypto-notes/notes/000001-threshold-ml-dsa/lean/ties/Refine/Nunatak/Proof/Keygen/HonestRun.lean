import Refine.Nunatak.Proof.Keygen.Run
/-! # Three parties with relay between them -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

/-- A plan of a run: the states I r p of party p at stage r, its input and its reply. -/
structure Course (H : Hashes) (own : Party → Bytes) (ρ : Roles) (I : ℕ → Party → State H → Prop) (input reply : ℕ → Party → Bytes) :
    Prop where
  stage : ∀ r p st, I r p st → st.stage = r
  step : ∀ r ≤ 9, ∀ p st e, I r p st → ∃ o, next H (own p) st e (input r p) = .ok o ∧ I (r + 1) p o.2 ∧
    (r < 9 → sealed H o.2 r o.1 = reply r p)
  relay : ∀ r < 9, relayed ρ r (.ofFn (reply r)) = .ok (.ofFn (input (r + 1)))
theorem Gives.ok {α β : Type} {r : core.result.Result α Abort} {b : β} {rel : α → β → Prop} (h : Gives r (.ok b) rel) :
    ∃ a, r = .Ok a ∧ rel a b := by
  cases r with
  | Ok a => exact ⟨a, rfl, h⟩
  | Err e => exact h.elim
theorem deref_val' {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem ofFn3 {α : Type} (f : Fin 3 → α) : List.ofFn f = [f 0, f 1, f 2] := rfl
variable [nunatak.Ext] {H : Hashes} {own : Party → Bytes} {ρ : Roles} {I : ℕ → Party → State H → Prop}
  {input reply : ℕ → Party → Bytes}
theorem together_run (C : Calls H) (K : Course H own ρ I input reply) {roles} (hr : IsRoles roles ρ) (n : ℕ) (hn : n ≤ 9)
    (x : Party → nunatak.keygen.Keygen) (ins : Party → alloc.vec.Vec U8)
    (h : ∀ p, (∃ st, Holds H (own p) (x p) st ∧ I (9 - n) p st) ∧ bytes (ins p).val = input (9 - n) p) :
    ∃ y : Party → nunatak.keygen.Share, together (.Generate roles) n (.ofFn x) (.ofFn ins) = ok (some (.ofFn y)) ∧
      ∀ p, ∃ st, I 10 p st ∧ ∃ sh ∈ st.kept, IsShare H (y p) st sh := by
  induction n generalizing x ins with
  | zero =>
    have one (p : Party) : ∃ y, nunatak.keygen.Keygen.finish (x p) (alloc.vec.Vec.deref (ins p)) = ok (.Ok y) ∧
        ∃ st, I 10 p st ∧ ∃ sh ∈ st.kept, IsShare H y st sh := by
      obtain ⟨⟨st, a, b⟩, e⟩ := h p
      obtain ⟨o, eo, io, -⟩ := K.step 9 le_rfl p st (early H (x p) st) b
      obtain ⟨r, er, g⟩ := WP.spec_imp_exists (C.finish _ _ _ (alloc.vec.Vec.deref (ins p)) a)
      rw [if_pos (K.stage _ _ _ b), deref_val', e, eo] at g
      obtain ⟨y, rfl, g'⟩ := Gives.ok g
      exact ⟨y, er, o.2, io, g'⟩
    choose y ey hy using one
    refine ⟨y, ?_, hy⟩
    simp [together, togetherTo, togetherBy, ofFn3, ey, allOk]
  | succ n ih =>
    have one (p : Party) : ∃ y, nunatak.keygen.Keygen.advance (x p) (alloc.vec.Vec.deref (ins p)) = ok (.Ok y) ∧
        (∃ st, Holds H (own p) y.1 st ∧ I (9 - n) p st) ∧ bytes y.2.val = reply (8 - n) p := by
      obtain ⟨⟨st, a, b⟩, e⟩ := h p
      rw [show 9 - (n + 1) = 8 - n by omega] at b e
      obtain ⟨o, eo, io, so⟩ := K.step (8 - n) (by omega) p st (early H (x p) st) b
      obtain ⟨r, er, g⟩ := WP.spec_imp_exists (C.advance _ _ _ (alloc.vec.Vec.deref (ins p)) a)
      rw [if_neg (by rw [K.stage _ _ _ b]; omega), deref_val', e, eo] at g
      obtain ⟨y, rfl, g₁, g₂⟩ := Gives.ok g
      refine ⟨y, er, ⟨o.2, g₁, by rwa [show 9 - n = 8 - n + 1 by omega]⟩, ?_⟩
      rw [g₂, K.stage _ _ _ b, so (by omega)]
    choose y ey hy using one
    have len : ([(y 0).2, (y 1).2, (y 2).2] : List (alloc.vec.Vec U8)).length ≤ Usize.max := by simp; scalar_tac
    have val : (⟨BitVec.ofNat _ (8 - n)⟩ : Usize).val = 8 - n := by
      show (8 - n) % 2 ^ _ = _
      refine Nat.mod_eq_of_lt ?_
      have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by
        rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e])
      omega
    obtain ⟨r, er, g⟩ := WP.spec_imp_exists (C.relay roles ρ ⟨BitVec.ofNat _ (8 - n)⟩
      (alloc.vec.Vec.deref (.from _ len)) hr)
    have m : ((alloc.vec.Vec.deref (alloc.vec.Vec.from _ len)).val.map fun v => bytes v.val) = .ofFn (reply (8 - n)) := by
      rw [deref_val']
      show [bytes (y 0).2.val, bytes (y 1).2.val, bytes (y 2).2.val] = _
      rw [(hy 0).2, (hy 1).2, (hy 2).2]; rfl
    rw [val, m, K.relay _ (by omega)] at g
    obtain ⟨nx, rfl, g'⟩ := Gives.ok g
    replace g : nx.val.map (fun v => bytes v.val) = .ofFn (input (8 - n + 1)) := g'
    have l3 : nx.val.length = 3 := by simpa using congrArg List.length g
    obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 l3
    rw [e, ofFn3] at g
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at g
    obtain ⟨z, ez, hz⟩ := ih (by omega) (fun p => (y p).1) ![a, b, c] fun p => ⟨(hy p).1, by
      rw [show 9 - n = 8 - n + 1 by omega]; fin_cases p; exacts [g.1, g.2.1, g.2.2]⟩
    refine ⟨z, ?_, hz⟩
    rw [← ez]
    rw [together, togetherTo, togetherBy, ofFn3, ofFn3, ofFn3, ofFn3]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, ey, bind_tc_ok, pure, allOk,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil, vecOf, dif_pos len, er, e]
    rfl

end Refine.Nunatak.Keygen.Honest
