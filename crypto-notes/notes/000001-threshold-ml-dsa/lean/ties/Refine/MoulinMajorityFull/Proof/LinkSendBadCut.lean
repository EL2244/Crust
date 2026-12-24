import Refine.MoulinMajorityFull.Proof.CheckCut
import Refine.MoulinMajorityFull.Proof.LinkSendBadSpoiled
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def keysOf (t : MoulinMajority.Task G) (s : Party G) (fs : List (MoulinMajority.Field G)) : List (MoulinMajority.Field G × Party G) :=
  fs.flatMap fun f => (f.sources t s).map (f, ·)

omit X in
theorem cut_ps {l : Link G} {common private' : Bytes} {x : Cut G} (h : l.cut common private' = some x) :
    x.ps = (keysOf l.task l.party l.fields).zip (pieces (sizes (formsOf (privateForms l.task l.party) l.fields)) private') := by
  unfold Link.cut at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨z1, -, z2, h2, rfl⟩ := h
  rw [(Check.cutBy_pieces h2).1, cut_private_forms]
  rfl

omit X in
theorem keysOf_length (t : MoulinMajority.Task G) (s : Party G) (fs : List (MoulinMajority.Field G)) :
    (keysOf t s fs).length = (formsOf (privateForms t s) fs).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [keysOf, formsOf, privateForms, List.flatMap_cons] at ih ⊢

omit X in
theorem keysOf_split (t : MoulinMajority.Task G) (s : Party G) (fs : List (MoulinMajority.Field G)) (i : ℕ) (hi : i < fs.length) :
    keysOf t s fs = keysOf t s (fs.take i) ++ (fs[i].sources t s).map (fs[i], ·) ++ keysOf t s (fs.drop (i + 1)) := by
  have e := List.take_append_drop i fs
  rw [List.drop_eq_getElem_cons hi] at e
  unfold keysOf
  conv_lhs => rw [← e]
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]

omit X in
theorem mem_keysOf {t : MoulinMajority.Task G} {s : Party G} {fs : List (MoulinMajority.Field G)} {p : MoulinMajority.Field G × Party G} (h : p ∈ keysOf t s fs) :
    p.1 ∈ fs := by
  unfold keysOf at h
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 h
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  exact hf

omit X in
theorem pieces_at_field (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (i : ℕ) (hi : i < fs.length) (k : ℕ)
    (hk : k < (fieldForms φ fs i).length) (d : Bytes) (h : (formsOf φ (fs.take i)).length + k < (pieces (sizes (formsOf φ fs)) d).length) :
    (pieces (sizes (formsOf φ fs)) d)[(formsOf φ (fs.take i)).length + k] = pieceAt (fieldForms φ fs i) k (bytesOf φ fs i d) := by
  rw [pieceAt_bytesOf φ fs i hi k hk d, pieceAt_pieces]
  rw [formsOf_split φ fs i hi]
  simp only [List.length_append]
  omega

theorem spotTest_untagged (H : Here G) (x : Cut G) (p : (MoulinMajority.Field G × Party G) × Bytes) (h : Tagged p.1.1 = false) :
    spotTest H x p = false := by
  obtain ⟨⟨f, j⟩, y⟩ := p
  cases f <;> simp_all [spotTest, Tagged]

theorem spoiled_mem (H : Here G) {private' : Bytes} {x : Cut G} {fs : List (MoulinMajority.Field G)}
    (hps : x.ps = (keysOf H.l.task H.l.party fs).zip (pieces (sizes (formsOf (privateForms H.l.task H.l.party) fs)) private'))
    (i : ℕ) {f : MoulinMajority.Field G} (hfi : fs[i]? = some f)
    (hone : ∀ i' f', fs[i']? = some f' → Tagged f' = true → i' = i) (j : Party G) :
    j ∈ ((x.ps.filter (spotTest H x)).map (·.1.2)).toFinset ↔
      ∃ k, ∃ hk : k < (f.sources H.l.task H.l.party).length, (f.sources H.l.task H.l.party)[k] = j ∧
        spotTest H x ((f, (f.sources H.l.task H.l.party)[k]), pieceAt (fieldForms (privateForms H.l.task H.l.party) fs i) k
          (bytesOf (privateForms H.l.task H.l.party) fs i private')) = true := by
  set t := H.l.task; set s := H.l.party
  obtain ⟨hi, rfl⟩ : ∃ hi : i < fs.length, fs[i] = f := by
    rcases List.getElem?_eq_some_iff.1 hfi with ⟨hi, e⟩; exact ⟨hi, e⟩
  set Q := pieces (sizes (formsOf (privateForms t s) fs)) private'
  set A := (keysOf t s (fs.take i)).length
  have hA : A = (formsOf (privateForms t s) (fs.take i)).length := keysOf_length t s _
  have hsplit := keysOf_split t s fs i hi
  have hQlen : Q.length = (keysOf t s fs).length := by
    simp only [Q, pieces_length, sizes, List.length_map, keysOf_length]
  change x.ps = (keysOf t s fs).zip Q at hps
  have untagged (idx : ℕ) (hidx : idx < (keysOf t s fs).length)
      (hout : idx < A ∨ A + (fs[i].sources t s).length ≤ idx) : Tagged ((keysOf t s fs)[idx]).1 = false := by
    by_contra hT
    simp only [Bool.not_eq_false] at hT
    rcases hout with hlt | hge
    · have hm : (keysOf t s fs)[idx] ∈ keysOf t s (fs.take i) := by
        simp only [hsplit, List.append_assoc]
        rw [List.getElem_append_left hlt]; exact List.getElem_mem _
      obtain ⟨i', hi', e⟩ := List.getElem_of_mem (mem_keysOf hm)
      have hi'' : i' < i := by simp at hi'; omega
      have := hone i' _ (by rw [← e, List.getElem_take]; exact List.getElem?_eq_getElem _) hT
      omega
    · have hm : (keysOf t s fs)[idx] ∈ keysOf t s (fs.drop (i + 1)) := by
        simp only [hsplit]
        rw [List.getElem_append_right (by simp; omega)]; exact List.getElem_mem _
      obtain ⟨i', hi', e⟩ := List.getElem_of_mem (mem_keysOf hm)
      have := hone (i + 1 + i') _ (by rw [← e, List.getElem_drop]; exact List.getElem?_eq_getElem _) hT
      omega
  have inblock (k : ℕ) (hk : k < (fs[i].sources t s).length) :
      ∃ h1 : A + k < (keysOf t s fs).length, (keysOf t s fs)[A + k] = (fs[i], (fs[i].sources t s)[k]) ∧
        Q[A + k]'(hQlen ▸ h1) = pieceAt (fieldForms (privateForms t s) fs i) k (bytesOf (privateForms t s) fs i private') := by
    have h1 : A + k < (keysOf t s fs).length := by rw [hsplit]; simp [A]; omega
    refine ⟨h1, ?_, ?_⟩
    · simp only [hsplit]
      rw [List.getElem_append_left (by simp [A]; omega), List.getElem_append_right (by simp [A])]
      simp [A]
    · have hk' : k < (fieldForms (privateForms t s) fs i).length := by
        simp [fieldForms, privateForms, List.getElem?_eq_getElem hi, hk]
      have := pieces_at_field (privateForms t s) fs i hi k hk' private' (by rw [← hA]; simpa [Q] using hQlen ▸ h1)
      simp only [Q, hA]; exact this
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, hps]
  constructor
  · rintro ⟨p, ⟨hp, hsp⟩, rfl⟩
    obtain ⟨idx, hidx, e⟩ := List.getElem_of_mem hp
    have hidx1 : idx < (keysOf t s fs).length := by simp only [List.length_zip] at hidx; omega
    rw [List.getElem_zip] at e
    have hT : Tagged p.1.1 = true := by
      by_contra h; simp only [Bool.not_eq_true] at h; rw [spotTest_untagged H x p h] at hsp; exact absurd hsp (by simp)
    have hin : A ≤ idx ∧ idx < A + (fs[i].sources t s).length := by
      by_contra hc
      have := untagged idx hidx1 (by omega)
      rw [← e] at hT; simp at hT; rw [this] at hT; exact absurd hT (by simp)
    obtain ⟨k, rfl⟩ : ∃ k, idx = A + k := ⟨idx - A, by omega⟩
    have hk : k < (fs[i].sources t s).length := by omega
    obtain ⟨h1', ek, eq⟩ := inblock k hk
    refine ⟨k, hk, ?_, ?_⟩
    · rw [← e]; simp [ek]
    · rw [← e] at hsp; simpa [ek, eq] using hsp
  · rintro ⟨k, hk, rfl, hsp⟩
    obtain ⟨h1, ek, eq⟩ := inblock k hk
    refine ⟨((keysOf t s fs)[A + k], Q[A + k]'(hQlen ▸ h1)), ⟨?_, ?_⟩, by simp [ek]⟩
    · exact List.mem_iff_getElem.2 ⟨A + k, by simp; omega, by simp [List.getElem_zip]⟩
    · simpa [ek, eq] using hsp
end Refine.MoulinMajorityFull
