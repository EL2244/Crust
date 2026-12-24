import MoulinHelped.Proof.Packed.FlowHands
import MoulinHelped.Witness.PackedControls.WalkPlan
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)
  (bump : ℕ → Party G → Bool → MoulinMajority.Vals) (S : Says G) (Gv : Gives G)

theorem buildS_fst_succ (n m : ℕ) (h : m ≠ n + 1) : (buildS t r T K δ bump S Gv (n + 1)).1 m = (buildS t r T K δ bump S Gv n).1 m := by
  simp only [buildS, Function.update, dif_neg h]
theorem buildS_fst_new (n : ℕ) :
    (buildS t r T K δ bump S Gv (n + 1)).1 (n + 1) = replyS t r S (buildS t r T K δ bump S Gv n).1 (buildS t r T K δ bump S Gv n).2 (n + 1) := by
  simp only [buildS, Function.update_self]
theorem buildS_fst_le {m n n' : ℕ} (hm : m ≤ n) (hn : n ≤ n') : (buildS t r T K δ bump S Gv n').1 m = (buildS t r T K δ bump S Gv n).1 m := by
  induction n', hn using Nat.le_induction with
  | base => rfl
  | succ n' hn ih => rw [buildS_fst_succ t r T K δ bump S Gv n' m (by omega), ih]
theorem buildS_keys (n : ℕ) (j : Party G) : ((buildS t r T K δ bump S Gv n).2 j).streams = (own₀C T K δ j).streams := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [buildS, fillS] using ih
theorem buildS_dith (n : ℕ) (j : Party G) : ((buildS t r T K δ bump S Gv n).2 j).dither = δ j := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [buildS, fillS] using ih
variable {t}
theorem buildS_handed (hk : t.slots ≠ 0) {n n' : ℕ} (hn : n ≤ n') (b : Bool) (j : Party G) {x : ℕ} (hx : x < place t b (n + 1)) :
    ((buildS t r T K δ bump S Gv n').2 j).received b j x = ((buildS t r T K δ bump S Gv n).2 j).received b j x := by
  induction n', hn using Nat.le_induction with
  | base => rfl
  | succ n' hn ih =>
    rw [← ih]
    show t.receives (n' + 1 - 1) _ _ b j x = _
    rw [Nat.add_sub_cancel]
    exact hands_keep hk (.inl (lt_of_lt_of_le hx (place_le_of (by omega)))) _ _ j

variable (C : Copy) {r T K δ bump Gv}
theorem said_stage (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) {m n : ℕ} (hm : 1 ≤ m) (hm18 : m ≤ 18) (hmn : m ≤ n + 1)
    (hn : n ≤ 18)
    (γ : ℕ → Broadcast G) (hγ : ∀ e < m, γ e = γC t r T K δ bump Gv C e) {j : Party G} (hj : j ∈ t.parties) :
    (C.sent t γ j m).body ((buildS t r T K δ bump (saidC t C) Gv n).2 j) = histC C t r T K δ bump Gv m j := by
  have hk : t.slots ≠ 0 := ok.packed
  show (C.sent t γ j m).body _ = if j ∈ t.parties then (C.sent t (γC t r T K δ bump Gv C) j m).body (oC t r T K δ bump Gv C j) else {}
  rw [if_pos hj]
  rw [C.congr t γ (γC t r T K δ bump Gv C) j m hγ]
  refine C.causal G t ok _ j m _ _ (fun e he => hgo e (by omega)) ?_ (fun _ => ?_) fun b x hx => ?_
  · exact (buildS_keys t r T K δ bump _ Gv n j).trans (buildS_keys t r T K δ bump _ Gv 18 j).symm
  · exact (buildS_dith t r T K δ bump _ Gv n j).trans (buildS_dith t r T K δ bump _ Gv 18 j).symm
  · have hx' : x < place t b (m - 1 + 1) := by rwa [Nat.sub_add_cancel hm]
    rw [buildS_handed r T K δ bump _ Gv hk (show m - 1 ≤ n by omega) b j hx',
      show oC t r T K δ bump Gv C = (buildS t r T K δ bump (saidC t C) Gv 18).2 from rfl,
      buildS_handed r T K δ bump _ Gv hk (show m - 1 ≤ 18 by omega) b j hx']
end MoulinHelped.Packed.Ablation.Walk
