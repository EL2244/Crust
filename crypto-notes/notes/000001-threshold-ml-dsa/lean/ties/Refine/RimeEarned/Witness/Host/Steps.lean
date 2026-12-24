import Refine.RimeEarned.Witness.Host.Filed
import Refine.RimeEarned.Statement.Host
/-! # The steps of the host of the specification at row 10 -/
noncomputable section
namespace Refine.RimeEarned.Hosted
open Classical Finset Fips204 Rust RimeCapped Plain Witness
set_option maxRecDepth 100000
abbrev psi : Fns := alter toy
local instance : rime_earned.Ext := Witness.outside psi
def a1 : Signer := Witness.party 1
theorem ok1 : Party a1 131071 := party_ok (l := 0) (by norm_num)
def key (k : ℕ) : Bytes := List.replicate 64 (Fin.ofNat 256 (k + 1))
/-- The ration r under the one key. -/
def ration (r : ℕ) (t : Bytes) : Option ℕ := if t = a1.g.key then some r else none
def HH (p : Process) (r : ℕ) (s : List Host.Slot) : Host :=
  ⟨p, ⟨1,1,1,2147483648⟩, [⟨Z 32, ration r, [file]⟩], s, [(Z 64, [], [])], [(Z 64, 131071)], false⟩
theorem all_short (k : ℕ) (hk : k < 6) : (ask grp k).length < 2 ^ 31 := by
  by_cases c : 3 ≤ k
  · exact ask_short k c
  have l : (coarse grp.ρ).length = grp.ρ.lenA := bare.lenA
  have m : grp.ρ.lenA ≤ 100000 := by decide +kernel
  have t : grp.ρ.T = 17 := rfl
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp only [ask_length, body, List.length_append, Z_length, five_length, l, t, List.length_nil, List.length_cons] <;> omega
theorem fits (p r s) (k) (hk : k < 6) : ¬ (HH p r s).limits.bytes < (ask grp k).length := by
  have := all_short k hk
  show ¬ 2147483648 < _
  omega
theorem caller_eq (p r s) : (HH p r s).caller (Z 32) = some 0 := by simp [Host.caller, HH, List.findIdx?_cons]
theorem num_ask (g : Group) (k) (hk : k < 6) : num (ask g k) 0 1 = k + 1 := by interval_cases k <;> rfl
theorem head_eq (g : Group) (k) (hk : k < 6) : head (ask g k) = some (k+1, Z 64) := by
  have pp : part (ask g k) 1 64 = Z 64 := by rw [ask, List.append_assoc]; exact part_after (by simp) (Z_length _)
  rw [head, if_pos ⟨by rw [ask_length]; omega, by rw [num_ask g k hk]; simp; omega⟩, num_ask g k hk, pp]
theorem go {p p' : Process} {r : ℕ} {s : Host.Slot} {k : ℕ} {x reply fresh} (hk : 0 < k ∧ k < 6)
   (ha : s.account = Z 32) (hc : s.cm = Z 64) (hw : s.state.waits = k+1) (hr : ∀ y ∈ s.replies, y.1 ≠ key k)
   (hs : (HH p r [s]).step psi (Z 32) s.gid 0 (ask grp k) s.state = (.next x reply, p')) :
   ∃ s', (HH p r [s]).request psi (Z 32) fresh 2 (ask grp k) = (.ok reply, HH p' r [s']) ∧ s'.account = s.account ∧ s'.cm = s.cm ∧ s'.gid = s.gid ∧
     s'.state = x ∧ s'.replies = s.replies ++ [(key k, reply)] := by
  have hl : List.lookup (key k) s.replies = none := by
    rw [List.lookup_eq_none_iff]; intro y hy; simpa using (hr y hy).symm
  have e1 : (((HH p r [s]).slots.filter (·.account = Z 32)).flatMap (·.replies)).lookup (psi.H "filed" [ask grp k]) = none := by
    rw [filed grp k hk.2]; simpa [HH, ha, key] using hl
  have e2 : ((HH p r [s]).slots.findIdx? fun s => s.cm = Z 64 ∧ s.account = Z 32 ∧ s.state.waits = k + 1) = some 0 := by
    simp [HH, List.findIdx?_cons, ha, hc, hw]
  have n (h : Host) : (h.note psi (k+1) (ask grp k) s).account = s.account ∧ (h.note psi (k+1) (ask grp k) s).cm = s.cm ∧
      (h.note psi (k+1) (ask grp k) s).gid = s.gid := by
    unfold Host.note; cases h.row s.gid
    · simp
    · simp only [Option.elim]; split_ifs <;> simp
  unfold Host.request
  rw [caller_eq, head_eq _ _ hk.2]
  simp only [fits p r [s] k hk.2, e1, e2, show ¬ (k + 1 = 1) by omega, if_false, Option.elim]
  unfold Host.advance
  have e3 : (HH p r [s]).slots[0]! = s := rfl
  simp only [e3, hs]
  exact ⟨_, rfl, (n _).1, (n _).2.1, (n _).2.2, rfl, by rw [filed grp k hk.2]; rfl⟩
theorem begin {p : Process} {n r : ℕ} (hp : Live a1 n p) (hr : 5 ≤ r) : ∃ p' x s,
    (HH p r []).request psi (Z 32) (List.replicate 48 1) 2 (ask grp 0) = (.ok (reply grp 0), HH p' (r - 5) [s]) ∧
    Live a1 n p' ∧ (∀ j < 5, Flat (x j)) ∧ s.account = Z 32 ∧ s.cm = Z 64 ∧ s.gid = Z 64 ∧ s.state = .committed (committed a1 x) ∧
    s.replies = [(key 0, reply grp 0)] := by
  obtain ⟨x, p', e, l, f⟩ := ok1.commit hp (fresh := List.replicate 48 1) (by decide)
  have hk : (HH p r []).proc.key (Z 64) = some ⟨a1, 1⟩ := hp.key
  have K : a1.g.ρ.K = 5 := ok1.K
  refine ⟨p', x, ⟨Z 32, Z 64, Z 64, 2, 0, none, .committed (committed a1 x), [(key 0, reply grp 0)]⟩, ?_, l, f, rfl, rfl, rfl, rfl, rfl⟩
  unfold Host.request
  rw [caller_eq, head_eq _ _ (by norm_num)]
  have e1 : (((HH p r []).slots.filter (·.account = Z 32)).flatMap (·.replies)).lookup (psi.H "filed" [ask grp 0]) = none := rfl
  simp only [fits p r [] 0 (by norm_num), if_false, e1, if_true]
  unfold Host.commit
  simp only [hk]
  rw [if_neg (by simp [HH, Host.sessions, K, ration]; omega)]
  have e' : commit psi (HH p r []).proc (Z 32) (List.replicate 48 1) (ask grp 0) = (.ok (committed a1 x, reply grp 0), p') := by
    rw [show commit psi = commit toy from e_commit]; exact e
  simp only [e', K, filed grp 0 (by norm_num)]
  have e2 : ∀ f n, Host.Caller.put ⟨Z 32, ration r, f⟩ a1.g.key n = ⟨Z 32, ration n, f⟩ := fun f n => by
    unfold Host.Caller.put ration; congr; funext t; dsimp only; split <;> rfl
  simp only [HH, List.modify_zero_cons, e2, ration, if_true, Option.getD_some]
  rfl
def rowOf (_ : Bytes) : Row := ten
def fr : Bytes := List.replicate 48 1
theorem admits : ((Host.new (Z 32) (Z 32) ⟨1,1,1,2147483648⟩).admit (Z 32)).2 =
    ⟨(Process.new (Z 32) (Z 32)).admit (Z 32), ⟨1,1,1,2147483648⟩, [⟨Z 32, fun _ => none, []⟩], [], [], [], false⟩ := by
  simp [Host.admit, Host.caller, Host.new, Host.tries, need, bind, Except.bind, pure, Except.pure]
theorem takes {p} (ep : ((Process.new (Z 32) (Z 32)).admit (Z 32)).takeUp a1 1 = (true, p)) :
    (Host.takeUp ⟨(Process.new (Z 32) (Z 32)).admit (Z 32), ⟨1,1,1,2147483648⟩, [⟨Z 32, fun _ => none, []⟩], [], [], [], false⟩ a1 1).2 =
      ⟨p, ⟨1,1,1,2147483648⟩, [⟨Z 32, fun _ => none, []⟩], [], [], [], false⟩ := by simp [Host.takeUp, ep]
theorem grants {p} (hp : Live a1 0 p) : Host.grant ⟨p, ⟨1,1,1,2147483648⟩, [⟨Z 32, fun _ => none, []⟩], [], [], [], false⟩ (Z 32) (Z 64) 10 =
    (.ok (), ⟨p, ⟨1,1,1,2147483648⟩, [⟨Z 32, ration 10, []⟩], [], [], [], false⟩) := by
  have hk : p.key (Z 64) = some ⟨a1, 1⟩ := hp.key
  simp [Host.grant, Host.caller, Host.tries, must, bind, Except.bind, pure, Except.pure, List.findIdx?_cons, hk]
  rfl
theorem installs {p} (hp : Live a1 0 p) :
    (Host.install psi ⟨p, ⟨1,1,1,2147483648⟩, [⟨Z 32, ration 10, []⟩], [], [], [], false⟩ (Z 32) (Z 64) (Z 619072)).2 =
      ⟨p, ⟨1,1,1,2147483648⟩, [⟨Z 32, ration 10, [file]⟩], [], [], [], false⟩ := by
  have hk : p.key (Z 64) = some ⟨a1, 1⟩ := hp.key
  have hi : install psi a1.g (Z 619072) = .ok file := by rw [show install psi = install toy from e_install]; exact ok1.install
  simp [Host.install, Host.caller, Host.tries, Host.file, must, need, bind, Except.bind, pure, Except.pure, List.findIdx?_cons, hk, hi, ration]

section
variable {φ : Fns} {h : Host} {account gid b : Bytes} {a : ℕ}
theorem st_open {d : Committed} {ρ set F fd o r p'} (h0 : h.row gid = some ρ) (h1 : setNamed ρ b = some set) (h2 : (gid, set) ∈ h.sets) (h3 : fileNamed b = some fd)
    (h4 : h.file a gid fd = some F) (e : d.open φ h.proc account F set b = (.next o r, p')) :
    h.step φ account gid a b (.committed d) = (.next (.opened o) r, p') := by
  simp only [Host.step, h0, h1, h3, h4, Option.bind_some]
  rw [Option.filter_some_pos (by simpa using h2)]
  simp only [e]; rfl
theorem st_refine {d : Opened} {F o r p'} (h4 : h.file a gid d.fd = some F) (e : d.refine φ h.proc account F b = (.next o r, p')) :
    h.step φ account gid a b (.opened d) = (.next (.refined o) r, h.proc) := by
  simp only [Host.step, h4, Option.elim, e]; rfl
theorem st_reveal {d : Refined} {ρ c m o r p'} (h0 : h.row gid = some ρ) (h1 : messageNamed ρ b = some (c, m)) (h2 : (gid, c, m) ∈ h.messages)
    (e : d.reveal φ h.proc account gid c m b = (.next o r, p')) :
    h.step φ account gid a b (.refined d) = (.next (.revealed o) r, h.proc) := by
  simp only [Host.step, h0, h1, Option.bind_some]
  rw [Option.filter_some_pos (by simpa using h2)]
  simp only [Option.elim, e]; rfl
theorem st_sign {d : Revealed} {o r p'} (e : d.sign φ h.proc account b = (.next o r, p')) :
    h.step φ account gid a b (.revealed d) = (.next (.flagged o) r, h.proc) := by
  simp only [Host.step, e]; rfl
theorem st_respond {d : Flagged} {o r p'} (e : d.respond φ h.proc account b = (.next o r, p')) :
    h.step φ account gid a b (.flagged d) = (.next (.flagged o) r, p') := by
  simp only [Host.step, e]; rfl
end

theorem row_eq {p n r s} (hp : Live a1 n p) : (HH p r s).row (Z 64) = some ten := by
  have hk : (HH p r s).proc.key (Z 64) = some ⟨a1, 1⟩ := hp.key
  rw [Host.row, hk]; rfl
theorem file_eq {p r s} : (HH p r s).file 0 (Z 64) (Z 64) = some file := by simp [Host.file, HH, file]
theorem len1 : 137 ≤ (ask grp 1).length := by simp only [ask_length, body, List.length_append, Z_length]; omega
theorem set_eq : setNamed ten (ask grp 1) = some 131071 := by
  have s : ten.setLen = 0 := fair.setLen
  rw [setNamed, if_pos ⟨by rw [s]; exact len1, num_ask _ 1 (by norm_num)⟩, if_pos fair.kind]; rfl
theorem named_eq : fileNamed (ask grp 1) = some (Z 64) := by
  rw [fileNamed, if_pos ⟨len1, num_ask _ 1 (by norm_num)⟩, show 73 = 73 + 0 from rfl, ask_part, body, List.append_assoc]
  exact congrArg some (List.take_left' (Z_length _))
theorem msg_eq : messageNamed ten (ask grp 3) = some ([], []) := by
  have h := ok1
  have l : (ask grp 3).length = 74 + ten.lenB * 5 + 1 := by
    have : (fine grp.ρ).length = ten.lenB := h.lenB
    simp [ask_length, body, five_length, this]; omega
  have b1 : bitsLen ten.K = 1 := fair.bits
  have eb : part (ask grp 3) 73 1 = [31] := ask_part 3 0 1
  have n0 : num (ask grp 3) (73 + (1 + ten.lenB * 5)) 1 = 0 := by
    have : (fine grp.ρ).length = ten.lenB := h.lenB
    rw [num, ask_part, body, ← List.append_nil (_ ++ [0]), part_after (n := 1) (by simp [five_length, this]; omega) rfl]; rfl
  rw [messageNamed, if_neg (by rw [b1, l, num_ask _ 3 (by norm_num)]; omega), b1, eb, fair.bit]
  have c : live.count true = 5 := rfl
  simp only [Option.bind_eq_bind, Option.bind_some, c, show 73 + 1 + ten.lenB * 5 = 73 + (1 + ten.lenB * 5) by omega, n0]
  rw [if_pos (by omega), List.drop_eq_nil_of_le (by omega)]; simp [part]
theorem keys_ne : ∀ i < 6, ∀ j < 6, i ≠ j → key i ≠ key j := by decide +kernel
end Refine.RimeEarned.Hosted
