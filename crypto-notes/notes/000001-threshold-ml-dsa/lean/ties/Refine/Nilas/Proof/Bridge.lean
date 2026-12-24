import Refine.Nilas.Statement.Party
import Refine.Nilas.Statement.Calls
import Rust.Std.Spec
/-! # Small facts that join the crate's bytes to the model's values -/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas

/-! ## Labels -/
theorem rho_label : bytes suite.RHO.val = label "nilas/rho" := by unfold suite.RHO; decide
theorem list_label : bytes suite.LIST.val = label "nilas/list" := by unfold suite.LIST; decide
theorem share_label : bytes suite.SHARE.val = label "nilas/share" := by unfold suite.SHARE; decide
theorem turn_label : bytes suite.TURN.val = label "nilas/turn" := by unfold suite.TURN; decide
theorem key_label : bytes suite.KEY.val = label "nilas/key" := by unfold suite.KEY; decide
theorem nonce_label : bytes suite.NONCE.val = label "nilas/nonce" := by unfold suite.NONCE; decide
theorem spin_label : bytes suite.SPIN.val = label "nilas/spin" := by unfold suite.SPIN; decide
theorem draw_share_label : bytes suite.DRAW_SHARE.val = label "nilas/draw-share" := by unfold suite.DRAW_SHARE; decide
theorem draw_nonce_label : bytes suite.DRAW_NONCE.val = label "nilas/draw-nonce" := by unfold suite.DRAW_NONCE; decide
theorem vouch_label : bytes suite.VOUCH.val = Nilas.vouchContext := by unfold suite.VOUCH; decide

/-! ## Steps that draw nothing -/
section Eval
variable {Q α β : Type} {R : Q → Type} (f : (x : Q) → R x)
@[simp] theorem eval_pure (a : α) : eval f (pure a : Prog Q R α) = some a := rfl
@[simp] theorem eval_bind (p : Prog Q R α) (k : α → Prog Q R β) : eval f (p >>= k) = (eval f p).bind fun a => eval f (k a) := by
  induction p with
  | ret a => rfl
  | draw p k ih => rfl
  | ask x k ih => exact ih _
@[simp] theorem eval_call (x : Q) : eval f (call x : Prog Q R (R x)) = some (f x) := rfl
theorem eval_mapM {γ : Type} (l : List γ) (p : γ → Prog Q R α) (v : γ → α) (h : ∀ x ∈ l, eval f (p x) = some (v x)) :
    eval f (l.mapM p) = some (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    simp only [eval_bind, h a (by simp), Option.bind_some, ih fun x hx => h x (by simp [hx]), eval_pure, List.map_cons]
/-- A step with a value under `eval` has that value for sure under `fixed`. -/
theorem fixed_of_eval (p : Prog Q R α) (a : α) (h : eval f p = some a) : Common.fixed f p = PMF.pure a := by
  induction p with
  | ret b => cases h; rfl
  | draw p k ih => cases h
  | ask x k ih => exact ih _ h
end Eval
@[simp] theorem eval_G {IK : Type} {b : ℕ} (f : (x : Nilas.Point IK b) → x.Ans) (x : Nilas.Point IK b) :
    eval f (Nilas.G x) = some (f x) := rfl
@[simp] theorem eval_hashH {IK : Type} {b : ℕ} (f : (x : Nilas.Point IK b) → x.Ans) (x : Bytes) :
    eval f (Nilas.hashH x) = some (f (.h x)) := rfl

/-! ## Sums of turned vectors -/
theorem turned_eq {S : Type} [CommRing S] (g : Fin 128 → ZMod 512) (l : List (Vec 6 S)) :
    Nilas.turned g l = ∑ j ∈ Finset.range l.length, rot (Nilas.turn g j) (l.getD j 0) := by
  unfold Nilas.turned
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.map_append, List.sum_append, ih, List.length_append, List.length_singleton,
      Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hj)]
    · simp

/-! ## Packing -/
theorem packed_body {v : List Words} (h : Within q 6 v) : packed 23 6 v = bodyBytes (modQ 6 v) := by
  unfold packed bodyBytes modQ
  congr 1; funext i
  exact (ZMod.val_cast_of_lt (h i (by have := i.isLt; omega))).symm
theorem packed_pad {b : ℕ} {v : List Words} (h : Within (2 ^ b) 6 v) : packed b 6 v = padBytes (modB b 6 v) := by
  unfold packed padBytes modB
  congr 1; funext i
  exact (ZMod.val_cast_of_lt (h i (by have := i.isLt; omega))).symm
theorem packedZ_response (b : ℕ) (z : List Ints) : packedZ b z = responseBytes b (intVec 5 z) := rfl

/-! ## Bytes -/
theorem byteList_of_nats (S : List U8) : byteList (nats S) = bytes S := by
  simp only [byteList, nats, bytes, List.map_map]
  refine List.map_congr_left fun x _ => Fin.ext ?_
  have : x.val < 256 := by scalar_tac
  simp [Fin.ofNat, Nat.mod_eq_of_lt this]
theorem map_val_bytes (S : List U8) : (bytes S).map Fin.val = nats S := by simp [bytes, nats]
theorem digestsOf_length (T : ℕ) (x : Bytes) : (digestsOf T x).length = T := by simp [digestsOf]
theorem joined_digestsOf (T : ℕ) (x : Bytes) (h : 64 * T ≤ x.length) : joined (digestsOf T x) = x.take (64 * T) := by
  induction T with
  | zero => simp [joined, digestsOf]
  | succ T ih =>
    have := ih (by omega)
    simp only [joined, digestsOf, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil] at this ⊢
    rw [this, ofFn_fix _ _ (by simp; omega), show 64 * (T + 1) = 64 * T + 64 by ring, List.take_add]
theorem fix_of_take (n : ℕ) (x : Bytes) : fix n (x.take n) = fix n x := by
  funext i; simp [fix, List.getD_eq_getElem?_getD, i.isLt]

end Refine.Nilas
