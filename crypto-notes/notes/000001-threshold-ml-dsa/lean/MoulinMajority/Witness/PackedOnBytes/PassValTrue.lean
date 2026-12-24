import MoulinMajority.Proof.Packed.FindRunAll
import MoulinMajority.Witness.PackedOnBytes.PassValAgree
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit at' sumOf listOf listed)
open MoulinMajority.Packed.Call (replyOf)

variable {key : KeyInfo} {T : Table Tri} {ν : Sit → Bytes} {f : Sit → ℕ} {rid : Dig}
attribute [local irreducible] stage

theorem gives_late {t : Task Tri} {b : Bool} {n : ℕ} (h : 11 ≤ n) : gives t b n = 0 := by
  unfold gives; split_ifs <;> simp_all; omega
theorem stage_agree {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ 18) {e : ℕ} (he : e ≤ n) :
    replyOf (stage key T ν f rid n) e = γS key T ν f rid e := replyOf_agree h1 h he
theorem dueS (L : Lane key T) {n : ℕ} (hn : n ≤ 10) :
    due (tP key) (γS key T ν f rid) (oF key T) n = due (tP key) (γL key T) (oF key T) n := by
  have h : ∀ e < max n 4, proj (γS key T ν f rid e) = proj (γL key T e) := fun e he => agree L e (by omega)
  exact dueP_congr (t := tP key) (γ := γS key T ν f rid) (γ' := γL key T) n (oF key T) h

theorem trueUpTo (L : Lane key T) {N : ℕ} (hN : N ≤ 17) (hg : Goes (tP key) (γS key T ν f rid) (N - 1)) :
    TrueUpTo (tP key) (γS key T ν f rid) (oF key T) N where
  keys := L.true.keys
  handed := fun n h2 hn b j hj x hx => by
    have h10 : n ≤ 10 := by
      by_contra c; rw [gives_late (by omega)] at hx; exact Nat.not_lt_zero _ hx
    rw [L.true.handed n h2 (by omega) b j hj x hx, dueS L h10]
  handedQ := fun j hj x hx => by rw [L.true.handedQ j hj x hx, dueS L (by omega)]
  sums := fun n h2 hn => by
    have hS : γS key T ν f rid n = gotAt key T ν f rid (n - 1) (stage key T ν f rid (n - 1)) := replyOf_stage (by omega) (by omega)
    have hg' : Goes (tP key) (replyOf (stage key T ν f rid (n - 1))) (n - 1) :=
      (goes_congr fun e he => stage_agree (by omega) (by omega) he).2 (hg.mono (by omega))
    have F (j : Sit) := fits_at (T := T) (ν := ν) (f := f) (rid := rid) L.ok (n := n - 1) (by omega) (by omega) hg' j
    have hsaid (j : Sit) : bodiesAt key T (n - 1) (stage key T ν f rid (n - 1)) j =
        said (tP key) (γS key T ν f rid) (oF key T) n j := by
      show said (tP key) (replyOf (stage key T ν f rid (n - 1))) (oF key T) (n - 1 + 1) j = _
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      unfold said
      rw [sentAt_congr j fun e he => stage_agree (by omega) (by omega) (by omega)]
    refine ⟨?_, fun j _ => ?_⟩
    · rw [hS]
      show sumOf (tP key) (at' (tP key) (n - 1)) (bodiesAt key T (n - 1) (stage key T ν f rid (n - 1))) = _
      rw [sumOf_fit L.ok.packed fun j _ => (F j).1.1]
      exact Finset.sum_congr rfl fun j _ => by rw [hsaid]
    · rw [hS]
      show listOf (tP key) (at' (tP key) (n - 1)) (bodiesAt key T (n - 1) (stage key T ν f rid (n - 1))) j = _
      rw [listOf_fit (nonces_late key (by omega)) (F j), hsaid]
  audited := fun _ => by
    have hS : γS key T ν f rid 3 = gotAt key T ν f rid 2 (stage key T ν f rid 2) := replyOf_stage (by omega) (by omega)
    show #(γS key T ν f rid 3).audited = (tP key).audits ∧ (γS key T ν f rid 3).audited ⊆ range (tP key).candidates
    rw [hS]
    refine ⟨card_range _, fun x hx => ?_⟩
    simp only [gotAt, heardP, mem_range] at hx ⊢
    unfold Task.candidates; omega
  clear := fun h11 x hx => by
    have hS : γS key T ν f rid 11 = gotAt key T ν f rid 10 (stage key T ν f rid 10) := replyOf_stage (by omega) (by omega)
    have hsaid (m : ℕ) (hm : m ≤ 11) : said (tP key) (replyOf (stage key T ν f rid 10)) (oF key T) m =
        said (tP key) (γS key T ν f rid) (oF key T) m := by
      funext j; unfold said
      rw [sentAt_congr (γ := replyOf (stage key T ν f rid 10)) (γ' := γS key T ν f rid) j
        fun e he => stage_agree (n := 10) (by omega) (by omega) (by omega)]
    have hpast : past (tP key) (replyOf (stage key T ν f rid 10)) (oF key T) = past (tP key) (γS key T ν f rid) (oF key T) := by
      unfold past
      simp only [List.map_cons, List.map_nil]
      rw [hsaid 1 (by omega), hsaid 2 (by omega), hsaid 3 (by omega), stage_agree (n := 10) (by omega) (by omega) (e := 1) (by omega),
        stage_agree (n := 10) (by omega) (by omega) (e := 2) (by omega), stage_agree (n := 10) (by omega) (by omega) (e := 3) (by omega)]
    have hc : clearAt key T 10 (stage key T ν f rid 10) = (past (tP key) (γS key T ν f rid) (oF key T)).clear (tP key)
        (said (tP key) (γS key T ν f rid) (oF key T) 11) := by
      rw [clearAt, if_pos rfl, hpast, hsaid 11 le_rfl]
    have hF (v : Vals) : clearOf (at' (tP key) 10) v = cut (Form.span [(false, (tP key).slots * openedIn (tP key) 11)]) v := rfl
    rw [hS]
    show (clearOf (at' (tP key) 10) (clearAt key T 10 (stage key T ν f rid 10)) x).1 = _
    rw [hF, hc]
    simp only [cut]
    rw [if_pos (by simpa [Form.span, span] using hx)]

theorem goesS (L : Lane key T) (hun : ¬ Unlucky (tP key) (values (tP key) (pointsOf (tP key) (oF key T)))) :
    ∀ N ≤ 17, Goes (tP key) (γS key T ν f rid) N := by
  intro N
  induction N with
  | zero => intro _; exact Call.goes_short (by omega)
  | succ N ih =>
    intro hN
    by_cases small : N + 1 ≤ 2
    · exact Call.goes_short small
    have := (trueRun Tri (tP key) L.ok _ _ (N + 1) (by omega) (trueUpTo L hN (by simpa using ih (by omega))) hun).2.1
    rwa [Nat.min_eq_left (by omega)] at this
end MoulinMajority.ByteMove.PkWit.Pass.Val
