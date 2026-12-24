import Refine.RimeEarned.Witness.Plain.Packed
/-! # The messages, and the first steps of a party -/
noncomputable section
namespace Refine.RimeEarned.Plain
open Finset Fips204 Rust RimeCapped
open RimeCapped.Witness (every_of)
set_option maxRecDepth 100000

/-- The signer a of the set has a zero piece. -/
structure Party (a : Signer) (set : ℕ) : Prop extends Bare a.g where
  (quorum : a.g.ρ.Quorum set) (member : a.i ∈ a.g.ρ.members set) (form : a.form set = some ⟨0, 0⟩)

/-! ## The requests and the replies -/
def answer : Bytes := [1] ++ packed 19 7 fun _ => Y + 2 ^ 18
theorem answer_length : answer.length = 4257 := by rw [answer, List.length_append, packed_length]; rfl
def body (g : Group) : ℕ → Bytes
  | 0 => [] | 1 => Z 64 ++ Z (128 * g.ρ.T) ++ five (coarse g.ρ) | 2 => Z (48 * g.ρ.T) ++ [31] ++ five [0, 0]
  | 3 => [31] ++ five (fine g.ρ) ++ [0] | 4 => Z (48 * g.ρ.T) | _ => [0, 0]
def ask (g : Group) (k : ℕ) : Bytes := le 1 (k + 1) ++ Z 64 ++ Z 8 ++ body g k
/-- Reply 5 is wait, and reply 6 holds the response. -/
def rest (g : Group) : ℕ → Bytes
  | 0 => Z 128 ++ five (coarse g.ρ) | 1 => Z 48 | 2 => [31] ++ five (fine g.ρ) | 3 => Z 48 | 4 => [31] | 5 => [] | _ => answer
def reply (g : Group) (k : ℕ) : Bytes := Z 16 ++ rest g k
variable {g : Group} {a : Signer} {set n : ℕ} {p : Process}
theorem ask_length (k : ℕ) : (ask g k).length = 73 + (body g k).length := by simp [ask]; omega
theorem ask_take (k : ℕ) : (ask g k).take 65 = le 1 (k + 1) ++ Z 64 := by
  rw [ask, List.append_assoc]; exact List.take_left' (by simp)
theorem ask_drop (k n : ℕ) : (ask g k).drop (73 + n) = (body g k).drop n := by
  rw [← List.drop_drop, ask, List.drop_left' (by simp)]
theorem ask_part (k n m : ℕ) : part (ask g k) (73 + n) m = part (body g k) n m := congrArg (List.take m) (ask_drop k n)

/-! ## The process -/
def owner (a : Signer) : Name := ⟨a.g.ρ, Z 32 ++ Z 32 ++ le 8 1 ++ le 2 a.i, a.g.gid, Z 32, Z 64⟩
/-- The process holds the key and the account, with the credit n. -/
structure Live (a : Signer) (n : ℕ) (p : Process) : Prop where
  (names : p.names = Z 32 ++ Z 32) (keys : p.keys = [⟨a, 1⟩]) (accounts : p.accounts = [Z 32]) (credit : p.credit a.g.gid (Z 32) = n)
theorem started (a : Signer) : ∃ p, ((Process.new (Z 32) (Z 32)).admit (Z 32)).takeUp a 1 = (true, p) ∧ Live a 0 p := by
  rw [Process.admit, if_neg (by simp [Process.new]), Process.takeUp, if_neg (by simp [Process.new, Process.key])]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
theorem Live.key (h : Live a n p) : p.key a.g.gid = some ⟨a, 1⟩ := by rw [Process.key, h.keys, List.find?_cons_of_pos (by simp)]
theorem Live.seat (h : Live a n p) : (owner a).seat = p.seat ⟨a, 1⟩ := by rw [Process.seat, h.names]; rfl
theorem Live.moved (h : Live a n p) (m : ℕ) : Live a m (p.set a.g.gid (Z 32) m) := ⟨h.names, h.keys, h.accounts, if_pos ⟨rfl, rfl⟩⟩
theorem Live.fits (h : Live a n p) (k : ℕ) : (owner a).fits p (k + 1) (ask g k) = .ok a :=
  Reaches.eq (.must h.key (.need ⟨h.seat, by rw [h.accounts]; exact .head _⟩ (.need (by rw [ask_length]; omega) (.need (ask_take k) (.pure rfl)))))
theorem Reaches.runs {α : Type} {r : Except Why (α × Bytes × Process)} {P : α → Process → Prop} {b : Bytes}
    (h : Reaches r fun z => z.2.1 = b ∧ P z.1 z.2.2) : ∃ x p', (owner a).runs p (Z 32) r = (.next x b, p') ∧ P x p' := by
  obtain ⟨⟨x, _, p'⟩, rfl, rfl, h⟩ := h
  exact ⟨x, p', if_neg (not_not.2 rfl), h⟩

/-! ## Commit and Open -/
def committed (a : Signer) (x : ℕ → Nonce) : Committed := ⟨owner a, Z 64, Z 64, Z 96, zeros 1435, x⟩
theorem Party.commit (h : Party a set) (hp : Live a n p) {fresh : Bytes} (hf : fresh ≠ List.replicate 48 0) : ∃ x p',
    commit toy p (Z 32) fresh (ask a.g 0) = (.ok (committed a x, reply a.g 0), p') ∧ Live a n p' ∧ ∀ j < 5, Flat (x j) := by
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
  have e4 (j : ℕ) (hj : j < 5) : Flat (N j) := by
    obtain ⟨x, e, hx⟩ := h.nonce hj
    rw [← hN]; simp only [ρ, a', e, Option.getD_some, hx]
  clear_value tk seeds
  refine ⟨N, _, Prod.ext (Reaches.eq ?_) rfl, ⟨hp.names, hp.keys, hp.accounts, hp.credit⟩, e4⟩
  refine .must e3 (.must (h.low_eq ..) (.must (h.high_eq ..) (.pure ?_)))
  rw [show ρ.K = 5 from h.K, echo_zero, five_of (b := coarse ρ) fun j hj => by
    rw [show ρ.nP = 2048 from h.nP, map_zeros fun p hp => by rw [((e4 j hj).2 p hp).1, nth_zeros]; simp]; rfl, e1, e2,
    List.append_assoc (Z 16), Z_add 64, List.append_assoc, ← hp.seat]
  rfl
def opened (a : Signer) (set : ℕ) (x : ℕ → Nonce) (vw : Bytes) : Opened :=
  ⟨committed a x, set, ⟨0, 0⟩, Z 64, Z (128 * a.g.ρ.T), zeros 10240, vw⟩
theorem Party.open (h : Party a set) (hp : Live a n p) (hn : n ≤ 5) (x) : ∃ o p',
    (committed a x).open toy p (Z 32) file set (ask a.g 1) = (.next o (reply a.g 1), p') ∧ (∃ vw, o = opened a set x vw) ∧ Live a (n + 5) p' := by
  refine Reaches.runs (.bind (hp.fits 1) ?_)
  extract_lets ρ listAt stop list
  have s : listAt = 73 + 64 := congrArg (137 + ·) h.setLen
  have l : list = Z (128 * ρ.T) := by
    simp only [list, s]; rw [ask_part]; exact part_after (Z_length _) (Z_length _)
  have d : (ask a.g 1).drop stop = five (coarse ρ) := by
    simp only [stop, s]
    rw [Nat.add_assoc, ask_drop]
    exact List.drop_left' (by simp only [List.length_append, Z_length]; rfl)
  have i := (List.idxOf_lt_length_of_mem h.member).trans_eq h.quorum.2
  refine .need ?_ (.must (d ▸ h.sums) (.need ⟨by rw [show ρ.setLen = 0 from h.setLen]; rfl, h.quorum, h.member⟩ (.need ?_
    (.need ⟨h.gid.symm, ?_⟩ (.must h.form (.pure ⟨?_, ⟨_, by rw [l]; rfl⟩, ?_⟩))))))
  · simp only [ask_length, body, List.length_append, Z_length, five_length, h.lenA, stop, s, ρ, h.K]; omega
  · rw [l, part_Z (by simp only [ρ]; omega)]; exact (Z_add 64 64).symm
  · rw [show 73 = 73 + 0 from rfl, ask_part, body, List.append_assoc]; exact List.take_left' (Z_length _)
  · show echo toy _ _ ++ (Z 96).take 48 = _
    rw [echo_zero, Z_take (by omega)]; rfl
  · show Live a _ (p.set a.g.gid (Z 32) (min ρ.C (p.credit a.g.gid (Z 32) + ρ.K)))
    rw [hp.credit, show ρ.C = 144 from h.C, show ρ.K = 5 from h.K, min_eq_right (by omega)]; exact hp.moved _
end Refine.RimeEarned.Plain
