import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Bytes.Wire
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open MoulinMajority Shared.Games
variable {G : Setup}

def formsSize (l : List (Form × ℕ)) : ℕ := (l.map fun x => x.1.size + x.2).sum

theorem pieces_append (a b : List ℕ) (d : Bytes) : pieces (a ++ b) d = pieces a d ++ pieces b (d.drop a.sum) := by
  induction a generalizing d with
  | nil => simp [pieces]
  | cons n a ih => simp [pieces, ih, List.drop_drop]

theorem flatten_pieces (a : List ℕ) (d : Bytes) : (pieces a d).flatten = d.take a.sum := by
  induction a generalizing d with
  | nil => simp [pieces]
  | cons n a ih => simp [pieces, ih, List.take_add]

theorem pieces_length (a : List ℕ) (d : Bytes) : (pieces a d).length = a.length := by
  induction a generalizing d with
  | nil => simp [pieces]
  | cons n a ih => simp [pieces, ih]

theorem pieces_getElem (a : List ℕ) (d : Bytes) (k : ℕ) (hk : k < a.length) :
    (pieces a d)[k]'(by rw [pieces_length]; exact hk) = (d.drop (a.take k).sum).take a[k] := by
  induction a generalizing d k with
  | nil => simp at hk
  | cons n a ih =>
    cases k with
    | zero => simp [pieces]
    | succ k => simp [pieces, ih _ _ (by simpa using hk), List.drop_drop]

def sizes (l : List (Form × ℕ)) : List ℕ := l.map fun x => x.1.size + x.2
theorem formsSize_eq (l : List (Form × ℕ)) : formsSize l = (sizes l).sum := rfl

def formsOf (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) : List (Form × ℕ) := fs.flatMap φ
def fieldForms (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (i : ℕ) : List (Form × ℕ) := (fs[i]?.map φ).getD []
def bytesOf (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (i : ℕ) (d : Bytes) : Bytes :=
  (d.drop (formsSize (formsOf φ (fs.take i)))).take (formsSize (fieldForms φ fs i))
def privateForms (t : MoulinMajority.Task G) (j : Party G) (f : MoulinMajority.Field G) : List (Form × ℕ) := (f.sources t j).map fun _ => f.pieceAt t j
@[simp] theorem pieceAt_nonces {t : MoulinMajority.Task G} {j} : (Field.nonces : MoulinMajority.Field G).pieceAt t j = (Field.nonces : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_caps {t : MoulinMajority.Task G} {j a b} : (Field.ciphertexts a b : MoulinMajority.Field G).pieceAt t j = (Field.ciphertexts a b : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_deal {t : MoulinMajority.Task G} {j b} : (Field.deal b : MoulinMajority.Field G).pieceAt t j = (Field.deal b : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_sum {t : MoulinMajority.Task G} {j a b} : (Field.sum a b : MoulinMajority.Field G).pieceAt t j = (Field.sum a b : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_list {t : MoulinMajority.Task G} {j a} : (Field.list a : MoulinMajority.Field G).pieceAt t j = (Field.list a : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_echo {t : MoulinMajority.Task G} {j a b c d e} : (Field.echo a b c d e : MoulinMajority.Field G).pieceAt t j = (Field.echo a b c d e : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_spread {t : MoulinMajority.Task G} {j a b} : (Field.batched a b : MoulinMajority.Field G).pieceAt t j = (Field.batched a b : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_told {t : MoulinMajority.Task G} {j a b} : (Field.toCoordinator a b : MoulinMajority.Field G).pieceAt t j = (Field.toCoordinator a b : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_octets {t : MoulinMajority.Task G} {j a} : (Field.octets a : MoulinMajority.Field G).pieceAt t j = (Field.octets a : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_word {t : MoulinMajority.Task G} {j a} : (Field.word a : MoulinMajority.Field G).pieceAt t j = (Field.word a : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_image {t : MoulinMajority.Task G} {j a} : (Field.image a : MoulinMajority.Field G).pieceAt t j = (Field.image a : MoulinMajority.Field G).piece t := rfl
@[simp] theorem pieceAt_clear {t : MoulinMajority.Task G} {j a} : (Field.clear a : MoulinMajority.Field G).pieceAt t j = (Field.clear a : MoulinMajority.Field G).piece t := rfl
theorem pieceAt_plain {t : MoulinMajority.Task G} {j} {f : MoulinMajority.Field G} (h : ∀ m, f ≠ .packed m) : f.pieceAt t j = f.piece t := by
  cases f <;> first | rfl | exact absurd rfl (h _)
theorem sources_pieceAt (t : MoulinMajority.Task G) (j : Party G) (f : MoulinMajority.Field G) : (f.sources t j).map (f.pieceAt t ·) = privateForms t j f := by
  cases f <;> rfl

theorem formsOf_split (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (i : ℕ) (hi : i < fs.length) :
    formsOf φ fs = formsOf φ (fs.take i) ++ fieldForms φ fs i ++ formsOf φ (fs.drop (i + 1)) := by
  have e := List.take_append_drop i fs
  rw [List.drop_eq_getElem_cons hi] at e
  unfold formsOf fieldForms
  rw [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  conv_lhs => rw [← e]
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem bytesOf_pieces (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (i : ℕ) (hi : i < fs.length) (d : Bytes) :
    bytesOf φ fs i d = (((pieces (sizes (formsOf φ fs)) d).drop (formsOf φ (fs.take i)).length).take
      (fieldForms φ fs i).length).flatten := by
  rw [formsOf_split φ fs i hi, sizes, List.map_append, List.map_append, pieces_append, pieces_append,
    List.append_assoc]
  rw [List.drop_left' (by rw [pieces_length, List.length_map]), List.take_left' (by rw [pieces_length, List.length_map]),
    flatten_pieces]
  rfl

theorem common_length_le (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : (f.common t).length ≤ (f.senders t).length + 1 := by
  cases f <;> simp [Field.common, Field.senders]

theorem cut_common_forms (t : MoulinMajority.Task G) (fs : List (MoulinMajority.Field G)) :
    (fs.flatMap fun f => (((f.senders t).map some ++ [none]).zip (f.common t)).map (f, ·)).map (·.2.2) =
      formsOf (·.common t) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.map_map]
    simp only [formsOf, List.flatMap_cons]
    congr 1
    exact List.map_snd_zip (by simpa using common_length_le t f)

theorem cut_private_forms (t : MoulinMajority.Task G) (j : Party G) (fs : List (MoulinMajority.Field G)) :
    (fs.flatMap fun f => (f.sources t j).map (f, ·)).map (fun x => x.1.pieceAt t x.2) = formsOf (privateForms t j) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.map_map]
    simp only [formsOf, List.flatMap_cons, ← sources_pieceAt]
    rfl

theorem cut_pieces (l : Link G) {common private' : Bytes} {x : Cut G} (h : l.cut common private' = some x) :
    x.cs.map (·.2) = pieces (sizes (formsOf (·.common l.task) l.fields)) common ∧
      x.ps.map (·.2) = pieces (sizes (formsOf (privateForms l.task l.party) l.fields)) private' := by
  unfold Link.cut cutBy at h
  simp only [Option.pure_def, Option.bind_eq_bind, cut_common_forms, cut_private_forms] at h
  split_ifs at h with h1 h2 <;> simp only [Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  subst h
  refine ⟨List.map_snd_zip ?_, List.map_snd_zip ?_⟩
  · have := congrArg List.length (cut_common_forms l.task l.fields)
    simp only [List.length_map] at this
    simp only [pieces_length, List.length_map, this]
    omega
  · have := congrArg List.length (cut_private_forms l.task l.party l.fields)
    simp only [List.length_map] at this
    simp only [pieces_length, List.length_map, this]
    omega

def pieceAt (l : List (Form × ℕ)) (k : ℕ) (d : Bytes) : Bytes :=
  (d.drop (formsSize (l.take k))).take (formsSize ((l.drop k).take 1))

theorem formsSize_append (a b : List (Form × ℕ)) : formsSize (a ++ b) = formsSize a + formsSize b := by
  simp [formsSize]

theorem pieceAt_pieces (l : List (Form × ℕ)) (k : ℕ) (hk : k < l.length) (d : Bytes) :
    pieceAt l k d = (pieces (sizes l) d)[k]'(by rw [pieces_length, sizes, List.length_map]; exact hk) := by
  rw [pieces_getElem _ _ _ (by rw [sizes, List.length_map]; exact hk), pieceAt]
  have h1 : formsSize (l.take k) = ((sizes l).take k).sum := by simp [formsSize, sizes, List.map_take]
  have e1 : (l.drop k).take 1 = [l[k]] := by rw [List.drop_eq_getElem_cons hk]; rfl
  have h2 : formsSize ((l.drop k).take 1) = (sizes l)[k]'(by rw [sizes, List.length_map]; exact hk) := by
    rw [e1]; simp [formsSize, sizes]
  rw [h1, h2]

theorem pieceAt_take (l : List (Form × ℕ)) (k : ℕ) (d : Bytes) :
    pieceAt l k (d.take (formsSize l)) = pieceAt l k d := by
  have e : formsSize l = formsSize (l.take k) + formsSize ((l.drop k).take 1) + formsSize ((l.drop k).drop 1) := by
    conv_lhs => rw [← List.take_append_drop k l, ← List.take_append_drop 1 (l.drop k)]
    simp only [formsSize_append]; omega
  rw [pieceAt, pieceAt, e, List.drop_take, List.take_take]
  congr 1
  omega

theorem pieceAt_replicate (x : Form × ℕ) (m k : ℕ) (hk : k < m) (d : Bytes) :
    pieceAt (List.replicate m x) k d = (d.drop (k * (x.1.size + x.2))).take (x.1.size + x.2) := by
  rw [pieceAt, List.take_replicate, List.drop_replicate, List.take_replicate]
  simp [formsSize, min_eq_left hk.le, show min 1 (m - k) = 1 by omega]

theorem pieceAt_bytesOf (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (i : ℕ) (hi : i < fs.length) (k : ℕ)
    (hk : k < (fieldForms φ fs i).length) (d : Bytes) :
    pieceAt (fieldForms φ fs i) k (bytesOf φ fs i d) = pieceAt (formsOf φ fs) ((formsOf φ (fs.take i)).length + k) d := by
  have hA := formsOf_split φ fs i hi
  set A := formsOf φ (fs.take i)
  set B := fieldForms φ fs i
  set C := formsOf φ (fs.drop (i + 1))
  rw [bytesOf, pieceAt_take, hA, List.append_assoc]
  have t1 : (A ++ (B ++ C)).take (A.length + k) = A ++ B.take k := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_append_of_le_length hk.le]
  have t2 : ((A ++ (B ++ C)).drop (A.length + k)).take 1 = (B.drop k).take 1 := by
    rw [List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left, List.nil_append,
      List.drop_append_of_le_length hk.le, List.take_append_of_le_length (by simp; omega)]
  rw [pieceAt, pieceAt, t1, t2, formsSize_append, List.drop_drop]
end Refine.MoulinMajorityFull
