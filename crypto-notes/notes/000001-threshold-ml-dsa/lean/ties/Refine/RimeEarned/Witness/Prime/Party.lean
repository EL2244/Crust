import Refine.RimeEarned.Witness.Prime.Public
import Refine.RimeEarned.Proof.Sums
/-! # The messages, and the first steps of a party, at row 13

The signer set is 8191, which holds the parties 0 to 12. -/
noncomputable section
namespace Refine.RimeEarned.Prime
open Finset Fips204 Rust RimeCapped Plain
open RimeCapped.Witness (every_of)
set_option maxRecDepth 100000

/-- The answering share of each signer. -/
def share : ℕ → ℤ := fun _ => 25
/-- The signer a of the set has a zero rest and this share. -/
structure Party (a : Signer) : Prop extends Bare a.g where
  (quorum : a.g.ρ.Quorum 8191) (member : a.i ∈ a.g.ρ.members 8191) (form : a.form 8191 = some ⟨0, share⟩)

/-! ## The requests and the replies -/
@[irreducible] def answer : Bytes := packed 20 7 fun p => (Y + times chal share p) % prime
theorem answer_length : answer.length = 4480 := by rw [answer, Plain.packed_length]
theorem answer_below : ∀ p < 1792, unpacked 20 answer p < prime := fun p hp => by
  have e : (0 : ℤ) < (prime : ℕ) ∧ ((prime : ℕ) : ℤ) ≤ 2 ^ 20 := by decide
  rw [answer, Sums.unpacked_packed (n := 7) hp fun p => ⟨Int.emod_nonneg _ e.1.ne', (Int.emod_lt_of_pos _ e.1).trans_le e.2⟩]
  exact Int.emod_lt_of_pos _ e.1
def body (g : Group) : ℕ → Bytes
  | 0 => [] | 1 => Z 64 ++ le 8 8191 ++ Z (128 * g.ρ.T) ++ sixteen (coarse g.ρ) | 2 => Z (48 * g.ρ.T) ++ [255, 255] ++ sixteen [0, 0]
  | 3 => [255, 255] ++ sixteen (fine g.ρ) ++ [0] | 4 => Z (48 * g.ρ.T) ++ Z (32 * (g.ρ.T - 1)) | _ => [0, 0]
def ask (g : Group) (k : ℕ) : Bytes := le 1 (k + 1) ++ Z 64 ++ Z 8 ++ body g k
/-- Reply 3 holds the tags, reply 5 is wait, and reply 6 holds the masked response. -/
def rest (g : Group) : ℕ → Bytes
  | 0 => Z 128 ++ sixteen (coarse g.ρ) | 1 => Z 48 | 2 => [255, 255] ++ sixteen (fine g.ρ) | 3 => Z (48 + 32 * (g.ρ.T - 1)) | 4 => [255, 255]
  | 5 => [] | _ => answer
def reply (g : Group) (k : ℕ) : Bytes := Z 16 ++ rest g k
variable {g : Group} {a : Signer} {n : ℕ} {p : Process}
theorem ask_length (k : ℕ) : (ask g k).length = 73 + (body g k).length := by simp [ask]; omega
theorem ask_take (k : ℕ) : (ask g k).take 65 = le 1 (k + 1) ++ Z 64 := by
  rw [ask, List.append_assoc]; exact List.take_left' (by simp)
theorem ask_drop (k n : ℕ) : (ask g k).drop (73 + n) = (body g k).drop n := by
  rw [← List.drop_drop, ask, List.drop_left' (by simp)]
theorem ask_part (k n m : ℕ) : part (ask g k) (73 + n) m = part (body g k) n m := congrArg (List.take m) (ask_drop k n)
theorem fits (h : Live a n p) (k : ℕ) : (owner a).fits p (k + 1) (ask g k) = .ok a :=
  Reaches.eq (.must h.key (.need ⟨h.seat, by rw [h.accounts]; exact .head _⟩ (.need (by rw [ask_length]; omega) (.need (ask_take k) (.pure rfl)))))

/-! ## Commit and Open -/
def committed (a : Signer) (x : ℕ → Nonce) : Committed := ⟨owner a, Z 64, Z 64, Z 96, zeros 3808, x⟩
theorem Party.commit (h : Party a) (hp : Live a n p) {fresh : Bytes} (hf : fresh ≠ List.replicate 48 0) : ∃ x p',
    commit toy p (Z 32) fresh (ask a.g 0) = (.ok (committed a x, reply a.g 0), p') ∧ Live a n p' ∧ ∀ j < 16, Flat (x j) := by
  have e0 : part (ask a.g 0) 1 64 = a.g.gid := by rw [h.gid, ask, List.append_assoc]; exact part_after rfl (Z_length _)
  unfold RimeEarned.commit
  generalize ec : (need _ _ >>= _ : Except Why Held) = s
  obtain rfl : s = .ok ⟨a, 1⟩ := ec ▸ Reaches.eq (.need (ask_length 0) (.need ⟨rfl, hf⟩ (.must (e0 ▸ hp.key)
    (.need (by rw [hp.accounts]; exact .head _) (.pure rfl)))))
  dsimp -zeta only
  extract_lets a' ρ st tk seeds
  have e1 : tk = Z 64 := by simp only [tk, block_zero]; exact Z_take (by omega)
  have e2 : seeds = Z 96 := H_zero (by simp) _ _
  have e3 : every ρ.K (nonce toy ρ a.g.A tk) = some fun j => (nonce toy ρ a.g.A (Z 64) j).getD default := by
    rw [e1]; exact every_of fun j hj => let ⟨_, e, _⟩ := h.nonce (h.K ▸ hj); Option.isSome_of_eq_some e
  generalize hN : (fun j => (nonce toy ρ a.g.A (Z 64) j).getD default) = N at e3
  have e4 (j : ℕ) (hj : j < 16) : Flat (N j) := by
    obtain ⟨x, e, hx⟩ := h.nonce hj
    rw [← hN]; simp only [ρ, a', e, Option.getD_some, hx]
  clear_value tk seeds
  refine ⟨N, _, Prod.ext (Reaches.eq ?_) rfl, ⟨hp.names, hp.keys, hp.accounts, hp.credit⟩, e4⟩
  refine .must e3 (.must (h.low_eq ..) (.must (h.high_eq ..) (.pure ?_)))
  rw [show ρ.K = 16 from h.K, echo_zero, sixteen_of (b := coarse ρ) fun j hj => by
    rw [show ρ.nP = 2048 from h.nP, map_zeros fun p hp => by rw [((e4 j hj).2 p hp).1, nth_zeros]; simp]; rfl, e1, e2,
    List.append_assoc (Z 16), Z_add 64, List.append_assoc, ← hp.seat]
  rfl
def opened (a : Signer) (x : ℕ → Nonce) (vw : Bytes) : Opened :=
  ⟨committed a x, 8191, ⟨0, share⟩, Z 64, Z (128 * a.g.ρ.T), zeros 32768, vw⟩
theorem Party.open (h : Party a) (hp : Live a n p) (hn : n ≤ 16) (x) : ∃ o p',
    (committed a x).open toy p (Z 32) file 8191 (ask a.g 1) = (.next o (reply a.g 1), p') ∧ (∃ vw, o = opened a x vw) ∧ Live a (n + 16) p' := by
  refine Reaches.runs (.bind (fits hp 1) ?_)
  extract_lets ρ listAt stop list
  have s : listAt = 73 + 72 := congrArg (137 + ·) h.setLen
  have l : list = Z (128 * ρ.T) := by
    simp only [list, s]; rw [ask_part]; exact part_after (by simp) (Z_length _)
  have d : (ask a.g 1).drop stop = sixteen (coarse ρ) := by
    simp only [stop, s]
    rw [Nat.add_assoc, ask_drop]
    exact List.drop_left' (by simp only [List.length_append, Z_length]; rfl)
  have i := (List.idxOf_lt_length_of_mem h.member).trans_eq h.quorum.2
  refine .need ?_ (.must (d ▸ h.sums) (.need ⟨?_, h.quorum, h.member⟩ (.need ?_
    (.need ⟨h.gid.symm, ?_⟩ (.must h.form (.pure ⟨?_, ⟨_, by rw [l]; rfl⟩, ?_⟩))))))
  · simp only [ask_length, body, List.length_append, Z_length, sixteen_length, h.lenA, stop, s, ρ, h.K, show (le 8 8191).length = 8 from rfl]; omega
  · rw [show ρ.setLen = 8 from h.setLen, show 137 = 73 + 64 from rfl, ask_part, body, List.append_assoc]
    exact part_after (Z_length _) rfl
  · rw [l, part_Z (by simp only [ρ]; omega)]; exact (Z_add 64 64).symm
  · rw [show 73 = 73 + 0 from rfl, ask_part, body, List.append_assoc, List.append_assoc]; exact List.take_left' (Z_length _)
  · show echo toy _ _ ++ (Z 96).take 48 = _
    rw [echo_zero, Z_take (by omega)]; rfl
  · show Live a _ (p.set a.g.gid (Z 32) (min ρ.C (p.credit a.g.gid (Z 32) + ρ.K)))
    rw [hp.credit, show ρ.C = 480 from h.C, show ρ.K = 16 from h.K, min_eq_right (by omega)]; exact hp.moved _
end Refine.RimeEarned.Prime
