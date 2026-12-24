import Refine.Nunatak.Proof.Keygen.HonestLink
import Refine.Nunatak.Proof.Keygen.HonestRun
import Refine.Nunatak.Statement.Import
/-! # Honest messages of an import through relay and the link, and three parties with relay between them -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest
open Classical Finset Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

section Link
variable {wire : ℕ → Party → Party → Bytes} {length : ℕ → Party → Party → ℕ} {r : ℕ}
  (len : ∀ i j, (wire r i j).length = length r i j)
include len
theorem relayWith_wire {last : ℕ} (hr : r < last) (self : ∀ i, length r i i = 0)
    (one : r < 2 → ∀ i j, i ≠ j → wire r i j = wire r i (i + 1)) :
    relayWith length last r (.ofFn (replyOf wire r)) = .ok (.ofFn (inputOf wire (r + 1))) := by
  have get (i : Party) : (List.ofFn (replyOf wire r))[i.val]! = replyOf wire r i := by fin_cases i <;> rfl
  unfold relayWith
  simp only [get]
  rw [if_neg (by omega), if_neg, List.ofFn_eq_map]
  · congr 2
    funext j
    simp only [inputOf]
    congr 2
    funext i
    unfold replyOf
    split
    · rename_i h
      by_cases e : i = j
      · have := len i j
        rw [show length r i j = 0 by rw [e, self]] at this ⊢
        simp [List.length_eq_zero_iff.1 this]
      · rw [← one h i j e, ← len]; simp
    · exact part_flat _ _ (len i) j
  · simp only [List.length_ofFn, ne_eq, not_true_eq_false, false_or, not_exists, not_not]
    intro i
    unfold replyOf
    split
    exacts [len _ _, length_flat _ _ (len i)]
/-- An input of honest messages opens to the bodies. -/
theorem openWith_wire {H : Hashes} {st : State H} {pre : ℕ → Party → Bytes → Bytes} (hr : r < 9) (stage : st.stage = r + 1)
    (body : Party → Bytes) (h : ∀ i, wire r i st.me = if r < 2 ∨ length r i st.me = 0 then body i else
      padded H st r i st.me (tagOn H st r i st.me (pre r i (body i) ++ body i)) (body i) ++
        tagOn H st r i st.me (pre r i (body i) ++ body i)) :
    openWith H pre length st (inputOf wire (r + 1) st.me) = .ok body := by
  have msg (i : Party) : ((inputOf wire (r + 1) st.me).drop (1 + ∑ k with k < i, length r k st.me)).take
      (length r i st.me) = wire r i st.me := by
    rw [add_comm]; exact part_flat _ _ (len · st.me) i
  unfold openWith
  rw [if_neg (by omega)]
  simp only [stage, Nat.add_sub_cancel, msg]
  rw [if_neg (by simp [inputOf]; omega), if_neg (by
    simp only [inputOf, List.length_cons, length_flat _ _ (len · st.me), add_comm 1, ne_eq, not_true_eq_false,
      not_false_eq_true])]
  split
  · rename_i e; congr 1; funext i; rw [h, if_pos (.inl e)]
  · rename_i e
    have both (i : Party) : let n := length r i st.me
        padded H st r i st.me ((wire r i st.me).drop (n - 32)) ((wire r i st.me).take (n - 32)) = body i ∧
        (0 < n → (wire r i st.me).drop (n - 32) = tagOn H st r i st.me (pre r i (body i) ++ body i)) := by
      intro n
      have l := len i st.me
      by_cases z : n = 0
      · have := h i
        rw [if_pos (.inr z)] at this
        rw [← this, List.length_eq_zero_iff.1 (l.trans z)]
        exact ⟨by simp [padded], by omega⟩
      · have := h i
        rw [if_neg (by tauto)] at this
        have t : (tagOn H st r i st.me (pre r i (body i) ++ body i)).length = 32 := by simp [tagOn]
        have k : n - 32 = (padded H st r i st.me (tagOn H st r i st.me (pre r i (body i) ++ body i)) (body i)).length := by
          rw [this, List.length_append, t] at l; omega
        rw [k, this, List.drop_left, List.take_left]
        exact ⟨padded_padded .., fun _ => rfl⟩
    rw [if_pos fun i x => by rw [(both i).1]; exact (both i).2 x]
    exact congrArg _ (funext fun i => (both i).1)
end Link

/-- A plan of an import: the state S r p of party p at stage r, its input and its reply. -/
structure ImportCourse (H : Hashes) (own : Party → Bytes) (K : Dealing) (S : ℕ → Party → State H)
    (input reply : ℕ → Party → Bytes) : Prop where
  stage : ∀ r ≤ 4, ∀ p, (S r p).stage = r
  step : ∀ r ≤ 4, ∀ p, ∃ out, importNext H (own p) K (S r p) (input r p) = .ok (out, S (r + 1) p) ∧
    (r < 4 → sealed H (S (r + 1) p) r out = reply r p)
  relay : ∀ r < 4, relayWith importLength 4 r (.ofFn (reply r)) = .ok (.ofFn (input (r + 1)))
variable [nunatak.Ext] {H : Hashes} {own : Party → Bytes} {K : Dealing} {S : ℕ → Party → State H}
  {input reply : ℕ → Party → Bytes}
theorem import_run (C : Imports H) (W : ImportCourse H own K S input reply) (n : ℕ) (hn : n ≤ 4)
    (x : Party → nunatak.keygen.Keygen) (ins : Party → alloc.vec.Vec U8)
    (h : ∀ p, HoldsImport H (own p) K (x p) (S (4 - n) p) ∧ bytes (ins p).val = input (4 - n) p) :
    ∃ y : Party → nunatak.keygen.Share, togetherTo .Import 3 n (.ofFn x) (.ofFn ins) = ok (some (.ofFn y)) ∧
      ∀ p, ∃ sh ∈ (S 5 p).kept, IsShare H (y p) (S 5 p) sh := by
  induction n generalizing x ins with
  | zero =>
    have one (p : Party) : ∃ y, nunatak.keygen.Keygen.finish (x p) (alloc.vec.Vec.deref (ins p)) = ok (.Ok y) ∧
        ∃ sh ∈ (S 5 p).kept, IsShare H y (S 5 p) sh := by
      obtain ⟨a, e⟩ := h p
      obtain ⟨o, eo, -⟩ := W.step 4 le_rfl p
      obtain ⟨r, er, g⟩ := WP.spec_imp_exists (C.finish _ _ _ _ (alloc.vec.Vec.deref (ins p)) a)
      rw [if_pos (W.stage _ le_rfl _), deref_val', e, eo] at g
      obtain ⟨y, rfl, g'⟩ := Gives.ok g
      exact ⟨y, er, g'⟩
    choose y ey hy using one
    refine ⟨y, ?_, hy⟩
    simp [togetherTo, togetherBy, ofFn3, ey, allOk]
  | succ n ih =>
    have one (p : Party) : ∃ y, nunatak.keygen.Keygen.advance (x p) (alloc.vec.Vec.deref (ins p)) = ok (.Ok y) ∧
        HoldsImport H (own p) K y.1 (S (4 - n) p) ∧ bytes y.2.val = reply (3 - n) p := by
      obtain ⟨a, e⟩ := h p
      rw [show 4 - (n + 1) = 3 - n by omega] at a e
      obtain ⟨o, eo, so⟩ := W.step (3 - n) (by omega) p
      obtain ⟨r, er, g⟩ := WP.spec_imp_exists (C.advance _ _ _ _ (alloc.vec.Vec.deref (ins p)) a)
      rw [if_neg (by rw [W.stage _ (by omega)]; omega), deref_val', e, eo] at g
      obtain ⟨y, rfl, g₁, g₂⟩ := Gives.ok g
      refine ⟨y, er, by rwa [show 4 - n = 3 - n + 1 by omega], ?_⟩
      rw [g₂, W.stage _ (by omega), so (by omega)]
    choose y ey hy using one
    have len : ([(y 0).2, (y 1).2, (y 2).2] : List (alloc.vec.Vec U8)).length ≤ Usize.max := by simp; scalar_tac
    have val : (⟨BitVec.ofNat _ (3 - n)⟩ : Usize).val = 3 - n := by
      show (3 - n) % 2 ^ _ = _
      refine Nat.mod_eq_of_lt ?_
      have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by
        rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e])
      omega
    obtain ⟨r, er, g⟩ := WP.spec_imp_exists (C.relay ⟨BitVec.ofNat _ (3 - n)⟩ (alloc.vec.Vec.deref (.from _ len)))
    have m : ((alloc.vec.Vec.deref (alloc.vec.Vec.from _ len)).val.map fun v => bytes v.val) = .ofFn (reply (3 - n)) := by
      rw [deref_val']
      show [bytes (y 0).2.val, bytes (y 1).2.val, bytes (y 2).2.val] = _
      rw [(hy 0).2, (hy 1).2, (hy 2).2]; rfl
    rw [val, m, W.relay _ (by omega)] at g
    obtain ⟨nx, rfl, g'⟩ := Gives.ok g
    replace g : nx.val.map (fun v => bytes v.val) = .ofFn (input (3 - n + 1)) := g'
    have l3 : nx.val.length = 3 := by simpa using congrArg List.length g
    obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 l3
    rw [e, ofFn3] at g
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at g
    obtain ⟨z, ez, hz⟩ := ih (by omega) (fun p => (y p).1) ![a, b, c] fun p => ⟨(hy p).1, by
      rw [show 4 - n = 3 - n + 1 by omega]; fin_cases p; exacts [g.1, g.2.1, g.2.2]⟩
    refine ⟨z, ?_, hz⟩
    rw [← ez]
    rw [togetherTo, togetherBy, ofFn3, ofFn3, ofFn3, ofFn3]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, ey, bind_tc_ok, pure, allOk,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil, vecOf, dif_pos len, er, e]
    rfl

end Refine.Nunatak.Keygen.Honest
