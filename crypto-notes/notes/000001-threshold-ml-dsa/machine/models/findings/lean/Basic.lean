namespace Moulin.Ident

variable {N : Nat}

/-- a set of parties -/
abbrev PSet (N : Nat) := Fin N → Bool
/-- a dispute pair, read as unordered -/
abbrev Pair (N : Nat) := Fin N × Fin N

def card (s : PSet N) : Nat := (List.finRange N).countP s
def emp : PSet N := fun _ => false
def union (a b : PSet N) : PSet N := fun x => a x || b x
def inter (a b : PSet N) : PSet N := fun x => a x && b x
def diff (a b : PSet N) : PSet N := fun x => a x && !b x
def compl (a : PSet N) : PSet N := fun x => !a x
def single (y : Fin N) : PSet N := fun x => decide (x = y)
def ofList (l : List (Fin N)) : PSet N := fun x => decide (x ∈ l)
def Sub (a b : PSet N) : Prop := ∀ x, a x = true → b x = true
def IsEmpty (a : PSet N) : Prop := ∀ x, a x = false

/-- the pair has an end in `s` -/
def meets (s : PSet N) (p : Pair N) : Bool := s p.1 || s p.2
/-- the ends of a list of pairs -/
def ends (l : List (Pair N)) : PSet N := fun x => l.any (fun p => decide (p.1 = x) || decide (p.2 = x))
/-- `Disp[O]`: "the list of pairs with no end in O" (specs/moulin-majority.md, section 10) -/
def restrict (D : List (Pair N)) (O : PSet N) : List (Pair N) := D.filter (fun p => !meets O p)
/-- A cover of a list is a set of parties that meets each of its pairs (specs/moulin-majority.md, section 10) -/
def Covers (c : PSet N) (D : List (Pair N)) : Prop := ∀ p ∈ D, meets c p = true
/-- a least cover -/
def LeastCover (c : PSet N) (D : List (Pair N)) : Prop :=
  Covers c D ∧ ∀ c', Covers c' D → card c ≤ card c'
/-- two pairs share no end -/
def disjB (p q : Pair N) : Bool :=
  decide (p.1 ≠ q.1) && decide (p.1 ≠ q.2) && decide (p.2 ≠ q.1) && decide (p.2 ≠ q.2)
def Matching (M : List (Pair N)) : Prop := M.Pairwise (fun p q => disjB p q = true)
/-- "Apart takes from a list, in order, each pair that is disjoint from those already taken" (specs/moulin-majority.md, section 10) -/
def apart (D : List (Pair N)) : List (Pair N) :=
  D.foldl (fun acc p => if acc.all (fun q => disjB q p) then acc ++ [p] else acc) []
def apartB (blk : PSet N) : List (Pair N) → List (Pair N)
  | [] => []
  | p :: D => if meets blk p then apartB blk D else p :: apartB (union blk (ends [p])) D

theorem countP_lin3 {α} (l : List α) (a b c d e g : α → Bool)
    (h : ∀ x, (a x).toNat + (b x).toNat + (c x).toNat ≤ (d x).toNat + (e x).toNat + (g x).toNat) :
    l.countP a + l.countP b + l.countP c ≤ l.countP d + l.countP e + l.countP g := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x
    simp only [List.countP_cons]
    revert hx
    cases a x <;> cases b x <;> cases c x <;> cases d x <;> cases e x <;> cases g x <;> simp <;> omega

theorem card_lin3 (a b c d e g : PSet N)
    (h : ∀ x, (a x).toNat + (b x).toNat + (c x).toNat ≤ (d x).toNat + (e x).toNat + (g x).toNat) :
    card a + card b + card c ≤ card d + card e + card g := countP_lin3 _ a b c d e g h

@[simp] theorem card_emp : card (emp : PSet N) = 0 := by
  simp [card, emp]

theorem card_lin2 (a b d e : PSet N)
    (h : ∀ x, (a x).toNat + (b x).toNat ≤ (d x).toNat + (e x).toNat) :
    card a + card b ≤ card d + card e := by
  have := card_lin3 a b emp d e emp (fun x => by have := h x; simp [emp]; omega)
  simp at this; omega

theorem card_mono {a b : PSet N} (h : Sub a b) : card a ≤ card b :=
  List.countP_mono_left (fun x _ hx => h x hx)

theorem card_congr {a b : PSet N} (h : ∀ x, a x = b x) : card a = card b := by
  have : a = b := funext h
  rw [this]

theorem card_le_N (a : PSet N) : card a ≤ N := by
  have := @List.countP_le_length _ a (List.finRange N)
  simpa [card] using this

theorem card_full : card (fun _ : Fin N => true) = N := by
  simp [card]

theorem card_compl (a : PSet N) : card a + card (compl a) = N := by
  have h1 := card_lin2 a (compl a) (fun _ => true) emp (fun x => by cases h : a x <;> simp [compl, emp, h])
  have h2 := card_lin2 (fun _ => true) emp a (compl a) (fun x => by cases h : a x <;> simp [compl, emp, h])
  rw [card_full, card_emp] at *
  omega

theorem card_union_le (a b : PSet N) : card (union a b) ≤ card a + card b := by
  have := card_lin2 (union a b) emp a b (fun x => by cases ha : a x <;> cases hb : b x <;> simp [union, emp, ha, hb])
  simpa using this

theorem card_union_disj {a b : PSet N} (h : ∀ x, a x = true → b x = false) :
    card (union a b) = card a + card b := by
  have h1 := card_union_le a b
  have := card_lin2 a b (union a b) emp (fun x => by
    have := h x
    cases ha : a x <;> cases hb : b x <;> simp_all [union, emp])
  simp at this; omega

theorem countP_eq_of_nodup {α} [DecidableEq α] (l : List α) (hl : l.Nodup) (y : α) (hy : y ∈ l) :
    l.countP (fun x => decide (x = y)) = 1 := by
  induction l with
  | nil => simp at hy
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons]
    by_cases hxy : x = y
    · subst hxy
      have : l.countP (fun z => decide (z = x)) = 0 := by
        rw [List.countP_eq_zero]; intro a ha; simp; intro h; exact hl.1 (h ▸ ha)
      simp [this]
    · have : y ∈ l := by
        rcases List.mem_cons.1 hy with h | h
        · exact absurd h.symm hxy
        · exact h
      simp [ih hl.2 this, hxy]

@[simp] theorem card_single (y : Fin N) : card (single y) = 1 :=
  countP_eq_of_nodup _ (List.nodup_finRange N) y (List.mem_finRange y)

theorem card_pos_iff {a : PSet N} : 0 < card a ↔ ∃ x, a x = true := by
  simp [card, List.countP_pos_iff]

theorem card_eq_zero_iff {a : PSet N} : card a = 0 ↔ IsEmpty a := by
  simp [card, IsEmpty, List.countP_eq_zero]

theorem card_lt_of_sub {a b : PSet N} (h : Sub a b) (x : Fin N) (hb : b x = true) (ha : a x = false) :
    card a + 1 ≤ card b := by
  have := card_lin2 a (single x) b emp (fun y => by
    have := h y
    by_cases hy : y = x
    · subst hy; simp [single, emp, ha, hb]
    · cases hay : a y <;> cases hby : b y <;> simp_all [single, emp])
  simpa using this

theorem card_ofList_le (l : List (Fin N)) : card (ofList l) ≤ l.length := by
  induction l with
  | nil => have : (ofList [] : PSet N) = emp := by funext x; simp [ofList, emp]
           simp [this]
  | cons y l ih =>
    have : card (ofList (y :: l)) ≤ card (union (single y) (ofList l)) :=
      card_mono (fun x hx => by simpa [ofList, union, single] using hx)
    have h2 := card_union_le (single y) (ofList l)
    simp at h2 ⊢; omega

theorem card_ofList_nodup (l : List (Fin N)) (h : l.Nodup) : card (ofList l) = l.length := by
  induction l with
  | nil => have : (ofList [] : PSet N) = emp := by funext x; simp [ofList, emp]
           simp [this]
  | cons y l ih =>
    rw [List.nodup_cons] at h
    have e : ofList (y :: l) = union (single y) (ofList l) := by
      funext x; simp [ofList, union, single]
    rw [e, card_union_disj, ih h.2]
    · simp; omega
    · intro x hx; simp [single] at hx; subst hx; simp [ofList, h.1]

@[simp] theorem ends_nil : ends ([] : List (Pair N)) = emp := by funext x; simp [ends, emp]

theorem ends_cons (p : Pair N) (l) : ends (p :: l) = union (ends [p]) (ends l) := by
  funext x; simp [ends, union]

theorem ends_append (l₁ l₂ : List (Pair N)) : ends (l₁ ++ l₂) = union (ends l₁) (ends l₂) := by
  funext x; simp [ends, union]

theorem mem_ends {l : List (Pair N)} {x} : ends l x = true ↔ ∃ p ∈ l, p.1 = x ∨ p.2 = x := by
  simp [ends]

theorem ends_single (p : Pair N) (x) : ends [p] x = (decide (p.1 = x) || decide (p.2 = x)) := by
  simp [ends]

theorem union_assoc (a b c : PSet N) : union (union a b) c = union a (union b c) := by
  funext x; simp [union, Bool.or_assoc]
theorem union_comm (a b : PSet N) : union a b = union b a := by
  funext x; simp [union, Bool.or_comm]
@[simp] theorem union_emp (a : PSet N) : union a emp = a := by funext x; simp [union, emp]
@[simp] theorem emp_union (a : PSet N) : union emp a = a := by funext x; simp [union, emp]

theorem meets_union (a b : PSet N) (p) : meets (union a b) p = (meets a p || meets b p) := by
  simp only [meets, union]; cases a p.1 <;> cases a p.2 <;> cases b p.1 <;> cases b p.2 <;> rfl

theorem meets_ends_single (q p : Pair N) : meets (ends [q]) p = !disjB q p := by
  simp only [meets, ends_single, disjB]
  by_cases h1 : q.1 = p.1 <;> by_cases h2 : q.1 = p.2 <;> by_cases h3 : q.2 = p.1 <;>
    by_cases h4 : q.2 = p.2 <;> simp [h1, h2, h3, h4]

theorem meets_ends (l : List (Pair N)) (p) : meets (ends l) p = !l.all (fun q => disjB q p) := by
  induction l with
  | nil => simp [meets, emp]
  | cons q l ih => rw [ends_cons, meets_union, ih, meets_ends_single]; simp [Bool.not_and]

theorem card_ends_single_le (p : Pair N) : card (ends [p]) ≤ 2 := by
  have : ends [p] = union (single p.1) (single p.2) := by
    funext x; simp [ends_single, union, single, eq_comm]
  rw [this]; have := card_union_le (single p.1) (single p.2); simp at this; omega

theorem card_ends_le (l : List (Pair N)) : card (ends l) ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [ends_cons]; have := card_union_le (ends [p]) (ends l); have := card_ends_single_le p
    simp; omega

theorem apart_aux (D : List (Pair N)) (O : PSet N) (acc : List (Pair N)) :
    (restrict D O).foldl (fun acc p => if acc.all (fun q => disjB q p) then acc ++ [p] else acc) acc
      = acc ++ apartB (union O (ends acc)) D := by
  induction D generalizing acc with
  | nil => simp [restrict, apartB]
  | cons p D ih =>
    simp only [restrict, List.filter_cons, apartB, meets_union, meets_ends] at ih ⊢
    cases hO : meets O p
    · simp only [Bool.not_false, if_true, List.foldl_cons, Bool.false_or]
      cases hA : acc.all (fun q => disjB q p)
      · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]; exact ih acc
      · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
        rw [ih (acc ++ [p]), ends_append, union_assoc]; simp
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.true_or, if_true]; exact ih acc

theorem apart_restrict (D : List (Pair N)) (O : PSet N) : apart (restrict D O) = apartB O D := by
  have := apart_aux D O []
  simpa [apart] using this

theorem mem_restrict {D : List (Pair N)} {O p} : p ∈ restrict D O ↔ p ∈ D ∧ meets O p = false := by
  simp [restrict]

theorem mem_apartB {blk : PSet N} {D p} (h : p ∈ apartB blk D) : p ∈ D ∧ meets blk p = false := by
  induction D generalizing blk with
  | nil => simp [apartB] at h
  | cons q D ih =>
    simp only [apartB] at h
    split at h
    · have := ih h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · rcases List.mem_cons.1 h with h | h
      · subst h; simp_all
      · have := ih h
        rw [meets_union] at this
        exact ⟨List.mem_cons_of_mem _ this.1, by simp_all⟩

theorem matching_apartB (blk : PSet N) (D) : Matching (apartB blk D) := by
  induction D generalizing blk with
  | nil => simp [apartB, Matching]
  | cons q D ih =>
    simp only [apartB]
    split
    · exact ih _
    · refine List.pairwise_cons.2 ⟨fun p hp => ?_, ih _⟩
      have := (mem_apartB hp).2
      rw [meets_union, meets_ends_single] at this
      simp_all

theorem covers_apartB (blk : PSet N) (D) : Covers (union blk (ends (apartB blk D))) D := by
  induction D generalizing blk with
  | nil => intro p hp; simp at hp
  | cons q D ih =>
    intro p hp
    simp only [apartB]
    split
    · rcases List.mem_cons.1 hp with h | h
      · subst h; rw [meets_union]; simp_all
      · exact ih blk p h
    · rw [ends_cons, ← union_assoc]
      rcases List.mem_cons.1 hp with h | h
      · subst h; simp [meets_union, meets_ends_single, disjB]
      · exact ih _ p h

theorem apartB_append (blk : PSet N) (D ex) :
    apartB blk (D ++ ex) = apartB blk D ++ apartB (union blk (ends (apartB blk D))) ex := by
  induction D generalizing blk with
  | nil => simp [apartB]
  | cons q D ih =>
    simp only [List.cons_append, apartB]
    split
    · exact ih blk
    · rw [ih, ends_cons (l := apartB _ D), ← union_assoc]; simp

theorem prefix_apartB (D ex : List (Pair N)) (blk Z : PSet N) (P : List (Pair N))
    (hP : P <+: apartB blk D) (hZ : ∀ p ∈ P, meets Z p = false) :
    P <+: apartB (union blk Z) (D ++ ex) := by
  induction D generalizing blk P with
  | nil => simp [apartB] at hP; subst hP; simp
  | cons q D ih =>
    simp only [List.cons_append, apartB] at hP ⊢
    split at hP
    · rename_i h
      rw [meets_union, h]; simp only [Bool.true_or, if_true]; exact ih _ _ hP hZ
    · rename_i h
      rcases List.prefix_cons_iff.1 hP with h0 | ⟨t, ht, ht'⟩
      · subst h0; simp
      · subst ht
        have hq := hZ q (by simp)
        have h' : meets blk q = false := by simpa using h
        rw [meets_union, h', hq]
        simp only [Bool.or_false, Bool.false_eq_true, if_false, List.cons_prefix_cons, true_and]
        have e : union (union blk Z) (ends [q]) = union (union blk (ends [q])) Z := by
          rw [union_assoc, union_comm Z, ← union_assoc]
        rw [e]
        exact ih _ _ ht' (fun p hp => hZ p (List.mem_cons_of_mem _ hp))

theorem apartB_length_le (D : List (Pair N)) (U U' : PSet N) :
    (apartB U D).length ≤ (apartB U' D).length + card (diff U' U) := by
  induction D generalizing U U' with
  | nil => simp [apartB]
  | cons q D ih =>
    simp only [apartB]
    cases hU : meets U q <;> cases hU' : meets U' q <;> simp only [Bool.false_eq_true, if_false, if_true, List.length_cons]
    · have h1 := ih (union U (ends [q])) (union U' (ends [q]))
      have h2 : card (diff (union U' (ends [q])) (union U (ends [q]))) ≤ card (diff U' U) :=
        card_mono (fun x => by
          simp only [diff, union]; cases U x <;> cases U' x <;> cases ends [q] x <;> simp)
      omega
    · have h1 := ih (union U (ends [q])) U'
      have : ∃ y, ends [q] y = true ∧ U' y = true ∧ U y = false := by
        simp only [meets, Bool.or_eq_false_iff, Bool.or_eq_true] at hU hU'
        rcases hU' with h | h
        · exact ⟨q.1, by simp [ends_single], h, hU.1⟩
        · exact ⟨q.2, by simp [ends_single], h, hU.2⟩
      obtain ⟨y, hy1, hy2, hy3⟩ := this
      have h2 : card (diff U' (union U (ends [q]))) + 1 ≤ card (diff U' U) :=
        card_lt_of_sub (fun x => by
          simp only [diff, union]; cases U x <;> cases U' x <;> cases ends [q] x <;> simp) y
          (by simp [diff, hy2, hy3]) (by simp [diff, union, hy1])
      omega
    · have h1 := ih U (union U' (ends [q]))
      have : ∃ y, ∀ x, ends [q] x = true → U x = false → x = y := by
        simp only [meets, Bool.or_eq_true] at hU
        rcases hU with h | h
        · exact ⟨q.2, fun x hx hx' => by
            simp [ends_single] at hx; rcases hx with e | e
            · subst e; simp_all
            · exact e.symm⟩
        · exact ⟨q.1, fun x hx hx' => by
            simp [ends_single] at hx; rcases hx with e | e
            · exact e.symm
            · subst e; simp_all⟩
      obtain ⟨y, hy⟩ := this
      have h2 := card_lin2 (diff (union U' (ends [q])) U) emp (diff U' U) (single y) (fun x => by
        have := hy x
        simp only [diff, union, single, emp]
        cases h1 : U x <;> cases h2 : U' x <;> cases h3 : ends [q] x <;> simp_all)
      simp at h2; omega
    · exact ih U U'

theorem matching_count {M : List (Pair N)} (hM : Matching M) (C I : PSet N)
    (hC : ∀ p ∈ M, meets C p = true) (hI : ∀ p ∈ M, meets I p = false) :
    card (diff (diff C I) (ends M)) + M.length ≤ card (diff C I) := by
  induction M with
  | nil =>
    have : diff (diff C I) (ends []) = diff C I := by funext x; simp [diff, emp]
    rw [this]; simp
  | cons q M ih =>
    have hM' := List.pairwise_cons.1 hM
    have h1 := ih hM'.2 (fun p hp => hC p (List.mem_cons_of_mem _ hp)) (fun p hp => hI p (List.mem_cons_of_mem _ hp))
    have hq := hC q (by simp); have hq' := hI q (by simp)
    have hnm : meets (ends M) q = false := by
      rw [meets_ends]; simp only [Bool.not_eq_false', List.all_eq_true]
      intro p hp; have := hM'.1 p hp
      simp only [disjB, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
      exact ⟨⟨⟨fun h => this.1.1.1 h.symm, fun h => this.1.2 h.symm⟩, fun h => this.1.1.2 h.symm⟩, fun h => this.2 h.symm⟩
    have : ∃ y, ends [q] y = true ∧ C y = true ∧ I y = false ∧ ends M y = false := by
      simp only [meets, Bool.or_eq_false_iff, Bool.or_eq_true] at hq hq' hnm
      rcases hq with h | h
      · exact ⟨q.1, by simp [ends_single], h, hq'.1, hnm.1⟩
      · exact ⟨q.2, by simp [ends_single], h, hq'.2, hnm.2⟩
    obtain ⟨y, hy1, hy2, hy3, hy4⟩ := this
    have h2 : card (diff (diff C I) (ends (q :: M))) + 1 ≤ card (diff (diff C I) (ends M)) := by
      rw [ends_cons]
      exact card_lt_of_sub (fun x => by
          simp only [diff, union]; cases C x <;> cases I x <;> cases ends [q] x <;> cases ends M x <;> simp) y
          (by simp [diff, hy2, hy3, hy4]) (by simp [diff, union, hy1])
    simp; omega

theorem card_ends_diff_le (M : List (Pair N)) (X : PSet N) (hX : ∀ p ∈ M, meets X p = true) :
    card (diff (ends M) X) ≤ M.length := by
  induction M with
  | nil =>
    have : diff (ends ([] : List (Pair N))) X = emp := by funext x; simp [diff, emp]
    rw [this]; simp
  | cons q M ih =>
    have h1 := ih (fun p hp => hX p (List.mem_cons_of_mem _ hp))
    have hq := hX q (by simp)
    have : ∃ y, ∀ x, ends [q] x = true → X x = false → x = y := by
      simp only [meets, Bool.or_eq_true] at hq
      rcases hq with h | h
      · exact ⟨q.2, fun x hx hx' => by
          simp [ends_single] at hx; rcases hx with e | e
          · subst e; simp_all
          · exact e.symm⟩
      · exact ⟨q.1, fun x hx hx' => by
          simp [ends_single] at hx; rcases hx with e | e
          · exact e.symm
          · subst e; simp_all⟩
    obtain ⟨y, hy⟩ := this
    have h2 := card_lin2 (diff (ends (q :: M)) X) emp (diff (ends M) X) (single y) (fun x => by
      have := hy x
      rw [ends_cons]
      simp only [diff, union, single, emp]
      cases h1 : X x <;> cases h2 : ends M x <;> cases h3 : ends [q] x <;> simp_all)
    simp at h2 ⊢; omega

end Moulin.Ident
