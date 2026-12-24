import MoulinMajority.Witness.PackedOnBytes.PassValCongr
import MoulinMajority.Witness.PackedOnBytes.PassValFits
import MoulinMajority.Witness.PackedOnBytes.PassValLane
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit at' sumOf listOf listed)
open MoulinMajority.Packed.Call (replyOf)
open MoulinMajority.ByteBlame.Road.Empty (Fits sumAt)

variable {key : KeyInfo} {T : Table Tri} {ν : Sit → Bytes} {f : Sit → ℕ} {rid : Dig}
structure Lane (key : KeyInfo) (T : Table Tri) : Prop where
  ok : Ok (tP key)
  true : TrueUpTo (tP key) (γL key T) (oF key T) 17
  goes : ∀ N ≤ 17, Goes (tP key) (γL key T) N
abbrev γS (key : KeyInfo) (T : Table Tri) (ν : Sit → Bytes) (f : Sit → ℕ) (rid : Dig) : ℕ → Broadcast Tri :=
  replyOf (stage key T ν f rid 18)

theorem fits_at (ht : Ok (tP key)) {n : ℕ} (h1 : 1 ≤ n) (h : n < 18)
    (hg : Goes (tP key) (replyOf (stage key T ν f rid n)) n) (j : Sit) :
    Fits (tP key) j (at' (tP key) n) (bodiesAt key T n (stage key T ν f rid n) j) ∧
      ((∀ g ∈ at' (tP key) n, ¬ Linking.Pure.Lists g) → (bodiesAt key T n (stage key T ν f rid n) j).entry j = 0) := by
  have hlen := stage_length (key := key) (T := T) (ν := ν) (f := f) (rid := rid) n
  obtain ⟨k, hk⟩ := flyAt ht j (l := stage key T ν f rid n) (by omega) (by rw [hlen]; exact hg)
  have := (fitsP ht ⟨ht.task, rfl⟩ (mem_univ j) hk (by rw [hlen]; exact h1) (oF key T j)).1
  rw [hlen] at this
  exact this

theorem agree (L : Lane key T) : ∀ e ≤ 10, proj (γS key T ν f rid e) = proj (γL key T e) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro he
  by_cases low : e ≤ 1
  · have hS : γS key T ν f rid e = gotAt key T ν f rid 0 (stage key T ν f rid 0) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 low with rfl | rfl
      · exact stage_getD (by omega)
      · exact replyOf_stage le_rfl (by omega)
    rw [hS, proj_got_zero, proj_γL_low key T low]
  have hS : γS key T ν f rid e = gotAt key T ν f rid (e - 1) (stage key T ν f rid (e - 1)) := replyOf_stage (by omega) (by omega)
  have lowAgree : ∀ e' ≤ e - 1, proj (replyOf (stage key T ν f rid (e - 1)) e') = proj (γL key T e') := fun e' h' => by
    rw [replyOf_agree (n := e - 1) (N := 18) (by omega) (by omega) h']; exact ih e' (by omega) (by omega)
  have hg : Goes (tP key) (replyOf (stage key T ν f rid (e - 1))) (e - 1) :=
    (goesP_congr (e - 1) lowAgree).2 (L.goes (e - 1) (by omega))
  have F (j : Sit) := fits_at (T := T) (ν := ν) (f := f) (rid := rid) L.ok (n := e - 1) (by omega) (by omega) hg j
  have hsaid (j : Sit) : bodiesAt key T (e - 1) (stage key T ν f rid (e - 1)) j = said (tP key) (γL key T) (oF key T) e j := by
    show said (tP key) (replyOf (stage key T ν f rid (e - 1))) (oF key T) (e - 1 + 1) j = _
    rw [Nat.sub_add_cancel (by omega : 1 ≤ e), saidP_congr e (oF key T) fun e' h' => lowAgree e' (by omega)]
  have sums := L.true.sums e (by omega) (by omega)
  have hsum : (γS key T ν f rid e).sum = (γL key T e).sum := by
    rw [hS, sums.1]
    show sumOf (tP key) (at' (tP key) (e - 1)) (bodiesAt key T (e - 1) (stage key T ν f rid (e - 1))) = _
    rw [sumOf_fit L.ok.packed fun j _ => (F j).1.1]
    exact Finset.sum_congr rfl fun j _ => by rw [hsaid]
  have hlist : (γS key T ν f rid e).list = (γL key T e).list := by
    funext j
    rw [hS, sums.2 j (mem_univ j)]
    show listOf (tP key) (at' (tP key) (e - 1)) (bodiesAt key T (e - 1) (stage key T ν f rid (e - 1))) j = _
    rw [listOf_fit (nonces_late key (by omega)) (F j), hsaid]
  have hword : (γS key T ν f rid e).word = (γL key T e).word := by
    rw [hS, (γL_fields key T e).2.2 (by omega)]
    show clearOf (at' (tP key) (e - 1)) (clearAt key T (e - 1) (stage key T ν f rid (e - 1))) = 0
    rw [clearAt, if_neg (by omega), clearOf_zero]
  have haud : (γS key T ν f rid e).audited = (γL key T e).audited := by rw [hS, (γL_fields key T e).1]; rfl
  have hrows : (γS key T ν f rid e).rows = (γL key T e).rows := by rw [hS, (γL_fields key T e).2.1]; rfl
  simp only [proj, hsum, hlist, hword, haud, hrows]
end MoulinMajority.ByteMove.PkWit.Pass.Val
