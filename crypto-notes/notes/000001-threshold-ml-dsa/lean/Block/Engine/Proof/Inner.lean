import Block.Engine.Proof.Network
noncomputable section
namespace MoulinBlock.Engine
open Classical Finset
variable {G : Setup} {t : Task G} {d d' : Digest G} {r r' : Common G} {l l' : List (Common G)} {i j : Party G} {n : ℕ}
  {e : Echo}

@[simp] theorem Common.near_near (t : Task G) (r : Common G) (n : ℕ) : (r.near t n).near t n = r.near t n := by
  match n with
  | 0 => simp only [Common.near, Common.mk.injEq, true_and, and_true]; funext j; split <;> rfl
  | 1 | 2 => rfl
  | 3 => simp only [Common.near, List.take_take, min_self]
  | n + 4 => simp [Common.near]
@[simp] theorem Common.near_zero_nonces (t : Task G) (r : Common G) : (r.near t 0).nonces = r.nonces := rfl
@[simp] theorem Common.near_zero_vals (t : Task G) (r : Common G) : (r.near t 0).body.vals = r.body.vals := rfl
theorem Common.near_zero_aux (r : Common G) (h : j ∈ t.new) : (r.near t 0).aux j = r.aux j := if_pos h
@[simp] theorem Common.near_three_y (t : Task G) (r : Common G) : (r.near t 3).body.y = r.body.y := rfl
@[simp] theorem Common.near_three_vals (t : Task G) (r : Common G) : (r.near t 3).body.vals = r.body.vals.take 6 := rfl

@[simp] theorem nearAll_nil (t : Task G) : nearAll t [] = [] := rfl
@[simp] theorem nearAll_cons (t : Task G) (r : Common G) (l) : nearAll t (r :: l) = r.near t l.length :: nearAll t l := rfl
@[simp] theorem nearAll_length (t : Task G) (l : List (Common G)) : (nearAll t l).length = l.length := by
  induction l <;> simp [*]
@[simp] theorem nearAll_nearAll (t : Task G) (l : List (Common G)) : nearAll t (nearAll t l) = nearAll t l := by
  induction l <;> simp [*]
theorem nearAll_drop (t : Task G) (l : List (Common G)) (n : ℕ) : nearAll t (l.drop n) = (nearAll t l).drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l with | nil => rfl | cons r l => exact ih l
theorem nearAll_getLast? (t : Task G) (l : List (Common G)) : (nearAll t l).getLast? = l.getLast?.map (·.near t 0) := by
  induction l with
  | nil => rfl
  | cons r l ih => cases l with
    | nil => rfl
    | cons r' l => rw [nearAll_cons, nearAll_cons, List.getLast?_cons_cons, List.getLast?_cons_cons, ← ih]; rfl
theorem nearAll_reverse (t : Task G) (l : List (Common G)) (n : ℕ) :
    (nearAll t l).reverse[n]? = l.reverse[n]?.map (·.near t n) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [nearAll_cons, List.reverse_cons]
    rcases lt_trichotomy n l.length with h | rfl | h
    · rw [List.getElem?_append_left (by simpa), List.getElem?_append_left (by simpa), ih]
    · rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]; simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl

def Task.Hands (t : Task G) : Prop := ∃ P home no ρ, t.kind = .hand P home no ρ
theorem Digest.near_of_hands (h : d.1.Hands) : d.near = (d.1, nearAll d.1 d.2) := by
  obtain ⟨P, home, no, ρ, h⟩ := h; simp only [Digest.near, h]
theorem Digest.near_mk (h : t.Hands) (l : List (Common G)) : Digest.near (t, l) = (t, nearAll t l) := near_of_hands (d := (t, l)) h
theorem Digest.near_of_not (h : ¬ d.1.Hands) : d.near = d := by
  unfold Digest.near; split
  · next P home no ρ e => exact absurd ⟨P, home, no, ρ, e⟩ h
  · rfl
theorem Digest.near_mk_not (h : ¬ t.Hands) (l : List (Common G)) : Digest.near (t, l) = (t, l) := near_of_not (d := (t, l)) h
theorem Task.Ok.disjoint (h : t.Ok) (h' : t.Hands) : Disjoint t.old t.new := by
  obtain ⟨P, home, no, ρ, e⟩ := h'
  have h2 := h.2; rw [e] at h2
  simp only [Task.old, Task.new, Task.to, e, Option.elim]
  exact disjoint_left.2 fun j a b => h2.2.2 ((mem_filter.1 b).2.symm.trans (mem_filter.1 (h2.1 a)).2)
@[simp] theorem Digest.near_fst (d : Digest G) : d.near.1 = d.1 := by unfold Digest.near; split <;> rfl
@[simp] theorem Digest.near_length (d : Digest G) : d.near.2.length = d.2.length := by
  unfold Digest.near; split <;> simp
@[simp] theorem Digest.near_near (d : Digest G) : d.near.near = d.near := by
  by_cases h : d.1.Hands
  · rw [near_of_hands h, near_mk h, nearAll_nearAll]
  · rw [near_of_not h, near_of_not h]
theorem Digest.near_drop (d : Digest G) (n : ℕ) : Digest.near (d.1, d.2.drop n) = (d.1, d.near.2.drop n) := by
  by_cases h : d.1.Hands
  · rw [near_of_hands h, near_mk h, nearAll_drop]
  · rw [near_of_not h, near_mk_not h]
theorem Digest.near_rid (d : Digest G) : d.near.rid = d.rid.near := by
  by_cases h : d.1.Hands
  · rw [near_of_hands h, near_of_hands (d := d.rid) h]
    simp only [Digest.rid, nearAll_getLast?]; cases d.2.getLast? <;> rfl
  · rw [near_of_not h, near_of_not (d := d.rid) h]
@[simp] theorem Digest.near_rid_near (d : Digest G) : d.near.rid.near = d.rid.near := by rw [near_rid, near_near]
theorem Digest.near_getLast? (d : Digest G) : ∃ f : Common G → Common G, d.near.2.getLast? = d.2.getLast?.map f ∧
    ∀ r, (f r).nonces = r.nonces ∧ (f r).body.vals = r.body.vals ∧ (f r).handle = r.handle ∧
      ∀ j ∈ d.1.new, (f r).aux j = r.aux j := by
  by_cases h : d.1.Hands
  · exact ⟨(·.near d.1 0), by rw [near_of_hands h]; exact nearAll_getLast? .., fun r => ⟨rfl, rfl, rfl, fun _ => r.near_zero_aux⟩⟩
  · exact ⟨id, by rw [near_of_not h, Option.map_id, id], fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
theorem Digest.near_nonces (d : Digest G) : d.near.2.getLast?.map (·.nonces) = d.2.getLast?.map (·.nonces) := by
  obtain ⟨f, h, hf⟩ := d.near_getLast?; rw [h, Option.map_map]; congr 1; funext r; exact (hf r).1
section
variable (h : d.near = d'.near)
include h
theorem Digest.fst_of_near : d.1 = d'.1 := by simpa using congrArg Prod.fst h
theorem Digest.length_of_near : d.2.length = d'.2.length := by simpa using congrArg (·.2.length) h
theorem Digest.rid_of_near : d.rid.near = d'.rid.near := by rw [← near_rid, h, near_rid]
theorem Digest.drop_of_near (n : ℕ) : Digest.near (d.1, d.2.drop n) = Digest.near (d'.1, d'.2.drop n) := by
  rw [near_drop, near_drop, h, fst_of_near h]
theorem Digest.eq_of_near (h' : ¬ d.1.Hands) : d = d' := by
  have h'' : ¬ d'.1.Hands := fst_of_near h ▸ h'
  rwa [near_of_not h', near_of_not h''] at h
theorem Digest.nonces_of_near : d.2.getLast?.map (·.nonces) = d'.2.getLast?.map (·.nonces) := by
  rw [← near_nonces, h, near_nonces]
theorem Digest.first_of_near (hr : d.2.getLast? = some r) : ∃ r', d'.2.getLast? = some r' ∧ r'.nonces = r.nonces ∧
    r'.body.vals = r.body.vals ∧ r'.handle = r.handle ∧ ∀ j ∈ d.1.new, r'.aux j = r.aux j := by
  obtain ⟨f, e, hf⟩ := d.near_getLast?; obtain ⟨f', e', hf'⟩ := d'.near_getLast?
  rw [h, e', hr] at e
  obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.1 e
  exact ⟨r', hr', by rw [← (hf' r').1, e, (hf r).1], by rw [← (hf' r').2.1, e, (hf r).2.1],
    by rw [← (hf' r').2.2.1, e, (hf r).2.2.1], fun j hj => by
      rw [← (hf' r').2.2.2 j (fst_of_near h ▸ hj), e, (hf r).2.2.2 j hj]⟩
theorem Digest.fourth_of_near (hr : d.2.reverse[3]? = some r) : ∃ r', d'.2.reverse[3]? = some r' ∧
    r'.body.y = r.body.y ∧ r'.body.vals.take 6 = r.body.vals.take 6 := by
  by_cases hm : d.1.Hands
  · have e := congrArg (·.2.reverse[3]?) h
    simp only [near_of_hands hm, near_of_hands (fst_of_near h ▸ hm : d'.1.Hands), nearAll_reverse, hr] at e
    obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.1 e.symm
    exact ⟨r', hr', congrArg (·.body.y) e, congrArg (·.body.vals) e⟩
  · exact ⟨r, eq_of_near h hm ▸ hr, rfl, rfl⟩
end
theorem Digest.rid_getLast? (d : Digest G) : d.rid.2.getLast? = d.2.getLast? := by
  simp only [Digest.rid]; cases d.2.getLast? <;> rfl

theorem Digest.held_old (h : j ∈ d.1.old) : d.held j = d := if_pos h
theorem Digest.held_new (h : j ∉ d.1.old) : d.held j = d.near := if_neg h
@[simp] theorem Digest.held_near (d : Digest G) (j : Party G) : (d.held j).near = d.near := by
  unfold Digest.held; split <;> simp
theorem Digest.held_of_not (h : ¬ d.1.Hands) (j : Party G) : d.held j = d := by
  unfold Digest.held; split <;> simp [near_of_not h]
theorem Digest.near_of_held (h : d'.held j = d.held j) : d'.near = d.near := by rw [← held_near, h, held_near]
theorem Digest.held_eq_old (h : j ∈ d.1.old) : d'.held j = d.held j ↔ d' = d := ⟨fun e => by
  have h' : j ∈ d'.1.old := fst_of_near (near_of_held e) ▸ h
  rwa [held_old h, held_old h'] at e, fun e => e ▸ rfl⟩
theorem Digest.held_eq_new (h : j ∉ d.1.old) : d'.held j = d.held j ↔ d'.near = d.near :=
  ⟨near_of_held, fun e => by rw [held_new h, held_new (fst_of_near e ▸ h), e]⟩
theorem Digest.held_eq_of_not (h : ¬ d.1.Hands) : d'.held j = d.held j ↔ d' = d :=
  ⟨fun e => (eq_of_near (near_of_held e).symm h).symm, fun e => e ▸ rfl⟩
end MoulinBlock.Engine
