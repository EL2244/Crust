import LedgerRules.TermOrder
/-! Static equivalence of indexed frames, and the one lemma that proves it: every shown word is rebuilt by the
    same recipe in both worlds, or is an opaque handle in both, and handles have the same equalities. -/
namespace LedgerRules.Priv

/-- What a holder of words indexed by ι can compute. -/
inductive Rc (ι : Type) where
  | v (x : ι) | num (k : Int) | adv (i : Nat) | nil | cons (a b : Rc ι) | h (g : Nat) (a : Rc ι)

variable {ι : Type}
def Rc.ev (f : ι → Term) : Rc ι → Term
  | .v x => f x | .num k => .num k | .adv i => .adv i | .nil => .nil
  | .cons a b => .cons (a.ev f) (b.ev f) | .h g a => .h g (a.ev f)
theorem ofList_inj : ∀ {xs ys : List Term}, Term.ofList xs = Term.ofList ys ↔ xs = ys
  | [], [] => by simp | [], _ :: _ => by simp [Term.ofList] | _ :: _, [] => by simp [Term.ofList]
  | _ :: _, _ :: _ => by simp [Term.ofList, ofList_inj]
def Rc.nv : Rc ι → Prop | .v _ => False | _ => True

/-- No test on recipes tells the frames apart. -/
def SE (f g : ι → Term) : Prop := ∀ r s : Rc ι, r.ev f = s.ev f ↔ r.ev g = s.ev g
/-- not derivable; not rebuilt; derived by one recipe in both frames -/
def Sec (f : ι → Term) (t : Term) : Prop := ∀ r : Rc ι, r.ev f ≠ t
def Opq (f : ι → Term) (t : Term) : Prop := ∀ r : Rc ι, r.nv → r.ev f ≠ t
def Rel (f g : ι → Term) (t u : Term) : Prop := ∃ r : Rc ι, r.ev f = t ∧ r.ev g = u
def Blt (f g : ι → Term) (t u : Term) : Prop := ∃ r : Rc ι, r.nv ∧ r.ev f = t ∧ r.ev g = u

theorem half {f g : ι → Term} (st : ∀ x, Blt f g (f x) (g x) ∨ Opq f (f x))
    (eq : ∀ x y, Opq f (f x) → f x = f y → g x = g y) :
    ∀ (t : Term) (r s : Rc ι), r.ev f = t → s.ev f = t → r.ev g = s.ev g := by
  have hd : ∀ r : Rc ι, (∃ q : Rc ι, q.nv ∧ q.ev f = r.ev f ∧ q.ev g = r.ev g) ∨ ∃ x, r = .v x ∧ Opq f (f x) := by
    intro r
    cases r with
    | v x => exact (st x).imp id fun h => ⟨x, rfl, h⟩
    | _ => refine .inl ⟨_, ?_, rfl, rfl⟩; trivial
  have key : ∀ t : Term, (∀ r s : Rc ι, r.nv → s.nv → r.ev f = t → s.ev f = t → r.ev g = s.ev g) →
      ∀ r s : Rc ι, r.ev f = t → s.ev f = t → r.ev g = s.ev g := by
    intro t H r s hr hs
    rcases hd r with ⟨q, qn, q1, q2⟩ | ⟨x, rfl, ox⟩ <;> rcases hd s with ⟨p, pn, p1, p2⟩ | ⟨y, rfl, oy⟩
    · rw [← q2, ← p2]; exact H q p qn pn (q1.trans hr) (p1.trans hs)
    · exact absurd ((q1.trans hr).trans hs.symm) (oy q qn)
    · exact absurd ((p1.trans hs).trans hr.symm) (ox p pn)
    · exact eq x y ox (hr.trans hs.symm)
  intro t
  induction t with
  | cons a b iha ihb =>
    refine key _ fun r s rn sn hr hs => ?_
    cases r <;> cases s <;> simp [Rc.nv, Rc.ev] at rn sn hr hs ⊢
    exact ⟨iha _ _ hr.1 hs.1, ihb _ _ hr.2 hs.2⟩
  | h t a iha =>
    refine key _ fun r s rn sn hr hs => ?_
    cases r <;> cases s <;> simp [Rc.nv, Rc.ev] at rn sn hr hs ⊢
    exact ⟨hr.1.trans hs.1.symm, iha _ _ hr.2 hs.2⟩
  | _ =>
    refine key _ fun r s rn sn hr hs => ?_
    cases r <;> cases s <;> simp [Rc.nv, Rc.ev] at rn sn hr hs ⊢ <;> omega

theorem Blt.symm {f g : ι → Term} {t u : Term} : Blt f g t u → Blt g f u t := fun ⟨r, n, a, b⟩ => ⟨r, n, b, a⟩
theorem Blt.rel {f g : ι → Term} {t u : Term} : Blt f g t u → Rel f g t u := fun ⟨r, _, a, b⟩ => ⟨r, a, b⟩

/-- The presentation lemma. -/
theorem se_of_pres {f g : ι → Term} (st : ∀ x, Blt f g (f x) (g x) ∨ (Opq f (f x) ∧ Opq g (g x)))
    (e1 : ∀ x y, Opq f (f x) → f x = f y → g x = g y) (e2 : ∀ x y, Opq g (g x) → g x = g y → f x = f y) : SE f g :=
  fun r s => ⟨fun h => half (fun x => (st x).imp id (·.1)) e1 _ r s h rfl,
    fun h => half (fun x => (st x).imp Blt.symm (·.2)) e2 _ r s h rfl⟩

/-- A smaller view, or any words computed from the view by the same recipes, stays equivalent. -/
theorem SE.mono {κ : Type} {f g : ι → Term} (E : SE f g) {f' g' : κ → Term} (h : ∀ y, Rel f g (f' y) (g' y)) : SE f' g' := by
  have : ∀ r : Rc κ, Rel f g (r.ev f') (r.ev g') := by
    intro r
    induction r with
    | v y => exact h y
    | num k => exact ⟨.num k, rfl, rfl⟩
    | adv k => exact ⟨.adv k, rfl, rfl⟩
    | nil => exact ⟨.nil, rfl, rfl⟩
    | cons a b iha ihb =>
      obtain ⟨p, p1, p2⟩ := iha; obtain ⟨q, q1, q2⟩ := ihb
      exact ⟨.cons p q, by simp [Rc.ev, *], by simp [Rc.ev, *]⟩
    | h t a ih => obtain ⟨p, p1, p2⟩ := ih; exact ⟨.h t p, by simp [Rc.ev, *], by simp [Rc.ev, *]⟩
  intro r s
  obtain ⟨p, p1, p2⟩ := this r; obtain ⟨q, q1, q2⟩ := this s
  rw [← p1, ← p2, ← q1, ← q2]; exact E p q

def H (g : Nat) (xs : List Term) : Term := .h g (.ofList xs)
@[simp] theorem H_inj {g g' : Nat} {xs ys : List Term} : H g xs = H g' ys ↔ g = g' ∧ xs = ys := by simp [H, ofList_inj]

/-- frames hold words, not lists -/
def Words (f : ι → Term) : Prop := ∀ x a b, f x ≠ .cons a b
theorem sec_list {f : ι → Term} (w : Words f) {t : Term} (s : Sec f t) : ∀ {xs : List Term}, t ∈ xs → Sec f (.ofList xs)
  | x :: xs, m, r, e => by
    cases r <;> simp [Rc.ev, Term.ofList] at e
    · exact w _ _ _ e
    · rcases List.mem_cons.1 m with rfl | m
      · exact s _ e.1
      · exact sec_list w s m _ e.2
/-- One secret argument makes a hash opaque. -/
theorem opq_H {f : ι → Term} (w : Words f) {t : Term} (s : Sec f t) {g : Nat} {xs : List Term} (m : t ∈ xs) : Opq f (H g xs) := by
  intro r n e
  cases r <;> simp [Rc.ev, H, Rc.nv] at e n
  exact sec_list w s m _ e.2
theorem opq_seed {f : ι → Term} {p : Nat} : Opq f (.seed p) := by intro r n e; cases r <;> simp [Rc.ev, Rc.nv] at e n
theorem opq_coin {f : ι → Term} {a b : Nat} : Opq f (.coin a b) := by intro r n e; cases r <;> simp [Rc.ev, Rc.nv] at e n
/-- An opaque word that is not shown is secret. -/
theorem Opq.sec {f : ι → Term} {t : Term} (o : Opq f t) (n : ∀ x, f x ≠ t) : Sec f t := by
  intro r; cases r with
  | v x => exact n x
  | _ => exact o _ trivial

theorem rel_v {f g : ι → Term} (x : ι) : Rel f g (f x) (g x) := ⟨.v x, rfl, rfl⟩
theorem rel_num {f g : ι → Term} (k : Int) : Rel f g (.num k) (.num k) := ⟨.num k, rfl, rfl⟩
inductive All2 (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] [] | cons {a b l m} : R a b → All2 R l m → All2 R (a :: l) (b :: m)
theorem rel_list {f g : ι → Term} {xs ys : List Term} (h : All2 (Rel f g) xs ys) : Rel f g (.ofList xs) (.ofList ys) := by
  induction h with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons h _ ih => obtain ⟨p, p1, p2⟩ := h; obtain ⟨q, q1, q2⟩ := ih; exact ⟨.cons p q, by simp [Rc.ev, Term.ofList, *], by simp [Rc.ev, Term.ofList, *]⟩
theorem blt_H {f g : ι → Term} (t : Nat) {xs ys : List Term} (h : All2 (Rel f g) xs ys) : Blt f g (H t xs) (H t ys) := by
  obtain ⟨p, p1, p2⟩ := rel_list h; exact ⟨.h t p, trivial, by simp [Rc.ev, H, *], by simp [Rc.ev, H, *]⟩

/-- Whatever the games' knowledge test accepts is derivable by a recipe, if the words it accepts outright are. -/
theorem built_rc {f : ι → Term} {ok : Term → Bool} (hK : ∀ t, ok t = true → ∃ r : Rc ι, r.ev f = t) :
    ∀ t b, Term.built ok b t = true → ∃ r : Rc ι, r.ev f = t := by
  have one : ∀ {t}, ok t = true → ∃ r : Rc ι, r.ev f = t := fun h => hK _ h
  intro t
  induction t with
  | cons a c iha ihb =>
    intro b h; cases b <;> simp [Term.built] at h
    obtain ⟨p, rfl⟩ := iha _ h.1; obtain ⟨q, rfl⟩ := ihb _ h.2; exact ⟨.cons p q, rfl⟩
  | h t a ih =>
    intro b h; cases b <;> simp [Term.built] at h
    rcases h with h | h
    · exact one h
    · obtain ⟨p, rfl⟩ := ih _ h; exact ⟨.h t p, rfl⟩
  | nil => exact fun _ _ => ⟨.nil, rfl⟩
  | num k => intro b h; cases b; exact ⟨.num k, rfl⟩; cases h
  | adv k => intro b h; cases b; exact ⟨.adv k, rfl⟩; cases h
  | seed p => intro b h; cases b <;> simp [Term.built] at h; exact one h
  | coin a c => intro b h; cases b <;> simp [Term.built] at h; exact one h
theorem known_rc {f : ι → Term} {K : List Term} (hK : ∀ t ∈ K, ∃ r : Rc ι, r.ev f = t) (t : Term)
    (h : Term.known K t = true) : ∃ r : Rc ι, r.ev f = t := built_rc (fun t m => hK t (by simpa using m)) t _ h
end LedgerRules.Priv
