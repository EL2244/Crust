import Gyre.Erasure.Statement
import Gyre.Party.Proof.Formats
/-! # A toy world for histories of erasure

Signatures always pass, ciphertexts and pads are zero, and a digest repeats one or two bytes of its input. Records have three
parties with `f = 1` and go by the byte of their label. The parties 1, 2, 3 are honest, and 101, 102, 103 are strangers. -/
noncomputable section
namespace Gyre.Erasure.Witness
open Common Classical Polynomial Gyre.Party

def rep (n : ℕ) (a : Fin 256) : Bytes := List.replicate n a
abbrev D (a : Fin 256) : Bytes := rep 64 a
@[simp] theorem rep_length (n a) : (rep n a).length = n := by simp [rep]
@[simp] theorem zeros_eq (n) : zeros n = rep n 0 := rfl
theorem rep_getD {n i} (h : i < n) (a) : (rep n a).getD i 0 = a := by simp [rep, List.getD_eq_getElem?_getD, h]
theorem rep_inj {n} (h : 0 < n) {a b} : rep n a = rep n b ↔ a = b :=
  ⟨fun e => by rw [← rep_getD h a, e, rep_getD h], fun e => e ▸ rfl⟩
@[simp] theorem D_inj {a b} : rep 64 a = rep 64 b ↔ a = b := rep_inj (by norm_num)
@[simp] theorem K_inj {a b} : rep 2592 a = rep 2592 b ↔ a = b := rep_inj (by norm_num)
@[simp] theorem L_inj {a b} : rep 1568 a = rep 1568 b ↔ a = b := rep_inj (by norm_num)
theorem rep_add (n m a) : rep n a ++ rep m a = rep (n + m) a := by simp [rep]
theorem getD_left {a b : Bytes} {i} (h : i < a.length) : (a ++ b).getD i 0 = a.getD i 0 := List.getD_append _ _ _ _ h
theorem getD_right {a b : Bytes} {i j} (h : a.length + j = i) : (a ++ b).getD i 0 = b.getD j 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega
theorem head_rep {n} (h : 0 < n) (a) (b : Bytes) : (rep n a ++ b).getD 0 0 = a := by rw [getD_left (by simpa), rep_getD h]
theorem cut_skip {a b : Bytes} {i j n} (h : a.length + j = i) : cut (a ++ b) i n = cut b j n := by
  subst h; simp [cut, List.drop_append, List.drop_eq_nil_of_le]
theorem cut_here {a b : Bytes} {n} (h : a.length = n) : cut (a ++ b) 0 n = a := by subst h; simp [cut]
theorem cut_all {a : Bytes} {n} (h : a.length = n) : cut a 0 n = a := by subst h; simp [cut]
attribute [irreducible] rep

/-- With `weak`, a receipt's digest reads the name alone. -/
def dig (weak : Bool) (k : ℕ) (a : Bytes) : Bytes :=
  if k = 7 then D (a.getD 196 0) else if k = 23 then D (a.getD 1568 0) else if k = 4 then D 0
  else if k = 25 ∧ weak = false then rep 32 (a.getD 0 0) ++ rep 32 (a.getD 64 0) else D (a.getD 0 0)
def toy (weak : Bool) : Oracles where
  digest := dig weak
  linkKemSeed := id
  kemKey s := rep 1568 (s.getD 0 0)
  view _ _ _ := []
  challenge _ := 0
  linkCoins _ _ := []
  batchSeed _ _ _ := []
  nonce _ _ _ := []
  spareSeed _ _ _ := []
  hedgeSeed _ _ _ := []
  hedge _ _ := []
  signCoins _ _ _ _ := []
  sessionSeed _ _ _ := []
  dealtKey _ _ _ _ := []
  keyName _ _ _ _ := []
  spareCoins _ _ _ _ := []
  padHalf _ _ _ _ := []
  tagKey _ _ _ _ := []
  keyMask _ _ _ _ _ _ _ := []
  tag _ _ _ _ _ := []
  points _ _ _ _ _ := 0
  pads _ _ _ _ _ _ _ := 0
  givePad _ _ _ _ _ _ _ := 0
  validKey _ := True
  encapsulate _ _ := some (rep 1568 0, [])
  decapsulate _ _ := some []
  sign _ _ _ _ := []
  verify _ _ _ _ := True
def honest (vk : Bytes) : Prop := vk.getD 0 0 < 100
variable {w : Bool}
theorem long (k a) : ((toy w).digest k a).length = 64 := by
  show (dig w k a).length = 64; unfold dig; split_ifs <;> simp
theorem dig_head {k} (h : k ≠ 7 ∧ k ≠ 23 ∧ k ≠ 4 ∧ k ≠ 25) (a) : (toy w).digest k a = D (a.getD 0 0) := by
  show dig w k a = _; simp [dig, h]

/-- A record with its label, origin, parent and first key less one. -/
def record (lab origin parent base : Fin 256) : Committee :=
  ⟨1, 3, rep 32 lab, D origin, D parent, [rep 2592 (base + 1), rep 2592 (base + 2), rep 2592 (base + 3)],
    [rep 1568 1 ++ rep 4627 0, rep 1568 2 ++ rep 4627 0, rep 1568 3 ++ rep 4627 0]⟩
variable {lab o p b : Fin 256}
@[simp] theorem record_all : (record lab o p b).all = [1, 2, 3] := rfl
@[simp] theorem record_f : (record lab o p b).f = 1 := rfl
@[simp] theorem record_len : (record lab o p b).keys.length = 3 := rfl
@[simp] theorem record_parent : (record lab o p b).parent = D p := rfl
@[simp] theorem record_origin : (record lab o p b).origin = D o := rfl
@[simp] theorem record_label : (record lab o p b).label = rep 32 lab := rfl
theorem take_link (a) : (rep 1568 a ++ rep 4627 0).take kemBytes = rep 1568 a := List.take_left' (by simp)
@[simp] theorem link1 : (record lab o p b).linkKey 1 = rep 1568 1 := take_link _
@[simp] theorem link2 : (record lab o p b).linkKey 2 = rep 1568 2 := take_link _
@[simp] theorem link3 : (record lab o p b).linkKey 3 = rep 1568 3 := take_link _
@[simp] theorem key1 : key (record lab o p b) 1 = rep 2592 (b + 1) := by simp [key, record]
@[simp] theorem key2 : key (record lab o p b) 2 = rep 2592 (b + 2) := by simp [key, record]
@[simp] theorem key3 : key (record lab o p b) 3 = rep 2592 (b + 3) := by simp [key, record]
@[simp] theorem honest_key {a} : honest (rep 2592 a) ↔ a < 100 := by rw [honest, rep_getD (by norm_num)]
@[simp] theorem record_purpose : (record lab o p b).purpose (toy w) = D lab := by
  rw [Committee.purpose, dig_head (by decide)]; simp only [record_label, List.append_assoc]; rw [head_rep (by norm_num)]
@[simp] theorem record_name : (record lab o p b).name (toy w) = D lab := by
  rw [Committee.name, dig_head (by decide), record_purpose, head_rep (by norm_num)]
theorem record_sized : Sized (record lab o p b) := by simp [Sized]
theorem record_valid : (record lab o p b).Valid (toy w) := by
  refine ⟨le_rfl, le_rfl, le_rfl, by simp, rfl, ?_, by simp, ?_⟩
  · simp [record]
  · intro i hi
    simp only [record_all, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact ⟨by simp [record], by simp [record, kemBytes, sigBytes], trivial, trivial⟩
theorem record_fit : Fit honest (record lab o p 0) := by simp [Fit, record]

/-- The records of all histories. 1 is the root's, with the name 9. 2 and 3 take the key from it. 4 is a false old record of
strangers, 5 lists the honest parties under it, 6 lists strangers under it, and 7 lists strangers under the root. -/
def table (lab : Fin 256) : Fin 256 × Fin 256 × Fin 256 :=
  if lab = 2 ∨ lab = 3 then (9, 1, 0) else if lab = 4 then (0, 0, 100) else if lab = 5 then (9, 4, 0)
  else if lab = 6 then (0, 4, 100) else if lab = 7 then (9, 1, 100) else (0, 0, 0)
def recd (lab : Fin 256) : Committee := record lab (table lab).1 (table lab).2.1 (table lab).2.2
/-- The resharing to the record `lab`, from its parent and origin. -/
def task (lab : Fin 256) : Task :=
  ⟨.reshare, recd (table lab).2.1, some ⟨0, 0, D (table lab).1⟩, 0, 0, false, some (recd lab)⟩
/-- The batch of that resharing, which is also the new name, and the value of its gifts. -/
def sid (lab : Fin 256) : Fin 256 := if lab = 5 then 12 else lab + 10
def val (lab : Fin 256) : Fin 256 := if lab = 5 ∨ lab = 6 then 0 else 1
def share (name lab : Fin 256) (j : ℕ) (v : Fin 256) : Share := ⟨⟨0, 0, D name⟩, D lab, j, false, fun _ => (v.val : Fq), D (byte j)⟩
def root : Root := ⟨recd 1, ⟨0, 0, D 9⟩, false, fun _ => C 1⟩
@[simp] theorem share_inj {n l j v n' l' j' v'} : share n l j v = share n' l' j' v' ↔ n = n' ∧ l = l' ∧ j = j' ∧ (v.val : Fq) = v'.val := by
  refine ⟨fun e => ?_, fun ⟨a, b, c, d⟩ => by subst a b c; simp [share, d]⟩
  simp only [share, Share.mk.injEq, Sharing.mk.injEq, D_inj, true_and] at e
  exact ⟨e.1, e.2.1, e.2.2.1, congrFun e.2.2.2.1 0⟩
theorem keyName_eq (r t) : keyName (toy w) r t = D 0 := rfl
theorem task_valid : (task lab).Valid (toy w) := by
  simp [Task.Valid, task, recd, record_valid]
theorem task_sized : TaskSized (task lab) := by simp [TaskSized, task, recd, record_sized]
@[simp] theorem task_name : (task lab).name (toy w) = D lab := by
  show dig w 7 _ = _
  simp only [dig, if_true, task, recd, record_name, Option.elim, keyName_eq]
  rw [getD_right (j := 0) (by simp), rep_getD (by norm_num)]
@[simp] theorem task_count : count (task lab) = 3 := rfl
theorem giftSize_eq : giftSize (task lab) = 10067 := by
  rw [giftSize, task_count]; norm_num [packedLen, kemBytes, sigBytes]
theorem proofSize_eq : proofSize (task lab) = 4819 := by rw [proofSize, task_count]; norm_num [sigBytes]
theorem made_eq (a V) : made (toy w) (D a) V 0 0 = ⟨0, 0, D a⟩ := by
  rw [made, dig_head (by decide), List.append_assoc, head_rep (by norm_num)]
end Gyre.Erasure.Witness
