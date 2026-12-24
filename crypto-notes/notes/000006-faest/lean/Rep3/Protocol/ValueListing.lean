import Rep3.Protocol.Defs
/-! A state that satisfies the equations of a listing shows what the listing opens. -/
namespace Faest.Rep3.Three.Val

theorem snoc_ind {α : Type} {Q : List α → Prop} (nil : Q []) (snoc : ∀ l a, Q l → Q (l ++ [a])) (l) : Q l := by
  rw [← l.reverse_reverse]
  induction l.reverse with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih

@[simp] theorem products_nil : products [] = [] := rfl
@[simp] theorem products_cons (i l) : products (i :: l) = i.products ++ products l := by simp [products]
@[simp] theorem products_append (a b) : products (a ++ b) = products a ++ products b := by simp [products]

theorem unchecked_sub {l : List Instr} {p} : p ∈ unchecked l → p ∈ products l := by
  induction l using snoc_ind with
  | nil => exact id
  | snoc l a ih =>
    unfold unchecked at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · nofun
    · simp only [List.mem_append, products_append, products_cons]; grind

variable {inputs : Party → Nat} {nc : Nat} {before after : List Instr}

theorem defined_mono {w} (h : Defined inputs before w) : Defined inputs (before ++ after) w := by
  cases w <;> simp only [Defined, List.mem_append, products_append] at * <;> grind

/-- The states agree on all that exists after `before`. -/
structure Same (inputs : Party → Nat) (before : List Instr) (s t : State) : Prop where
  val : ∀ w, Defined inputs before w → s.val w = t.val w
  pub : ∀ n, Publishes (products before) n → s.pub n = t.pub n

theorem available_mono {l : Lin} (h : l.Available inputs before) : l.Available inputs (before ++ after) :=
  ⟨h.1, fun s t a b => h.2 s t (fun w d => a w (defined_mono d)) fun n ⟨p, m, e⟩ => b n ⟨p, by simp [m], e⟩⟩

def Fine (inputs : Party → Nat) (before : List Instr) (p : Product) : Prop :=
  (∀ l ∈ p.operands, l.Available inputs before) ∧ (p.masked = true → .mask p.name p.field ∈ before)

theorem fine (wf : WellFormed inputs nc (before ++ after)) {p} (h : p ∈ products before) : Fine inputs before p := by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 h
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hi
  have := wf.allowed a i (b ++ after) (by simp)
  cases i with
  | layer ps => exact ⟨fun l m => available_mono ((this p hp).1 l m), fun m => List.mem_append_left _ ((this p hp).2 m)⟩
  | _ => cases hp

theorem Same.value {s t p} (h : Same inputs before s t) (f : Fine inputs before p) : p.value s = p.value t := by
  have k (l) (m : l ∈ p.operands) := (f.1 l m).2 s t h.1 h.2
  simp only [Product.operands, List.forall_mem_cons] at k
  simp only [Product.value, k.1, k.2.1, k.2.2.1]

theorem Same.bits {s t} {x : List Lin} (h : Same inputs before s t) (f : ∀ l ∈ x, l.Available inputs before) :
    readBits x s = readBits x t := List.map_congr_left fun l m => by rw [(f l m).2 s t h.1 h.2]

/-- `s` satisfies the equations of `before`, with the errors `e`. `coin j v` says that coin `j` may have the value `v`. -/
structure Sol (input : Party → Nat → Bool) (coin : Nat → K → Prop) (before : List Instr) (s : State) (e : Name → K) : Prop where
  input : ∀ i j, s.val (.input i j) = .ofBool (input i j)
  coin : ∀ j, .coin j ∈ before → coin j (s.val (.coin j))
  mask : ∀ n G, .mask n G ∈ before → G.proj (s.val (.mask n)) = s.val (.mask n)
  result : ∀ p ∈ products before, s.val (.result p.name) = p.value s + e p.name
  pub : ∀ p ∈ products before, p.masked = true → s.pub p.name = s.val (.result p.name) + s.val (.mask p.name)

variable {input : Party → Nat → Bool} {coin : Nat → K → Prop} {s t : State} {e e' : Name → K}

theorem Sol.left (h : Sol input coin (before ++ after) s e) : Sol input coin before s e :=
  ⟨h.1, fun j m => h.2 j (by simp [m]), fun n G m => h.3 n G (by simp [m]), fun p m => h.4 p (by simp [m]), fun p m => h.5 p (by simp [m])⟩

theorem Sol.append (h : Sol input coin before s e) (k : Sol input coin after s e) : Sol input coin (before ++ after) s e := by
  refine ⟨h.1, fun j m => ?_, fun n G m => ?_, fun p m => ?_, fun p m => ?_⟩ <;> simp only [List.mem_append, products_append] at m
  · exact m.elim (h.2 j) (k.2 j)
  · exact m.elim (h.3 n G) (k.3 n G)
  · exact m.elim (h.4 p) (k.4 p)
  · exact m.elim (h.5 p) (k.5 p)

theorem Sol.keep (h : Sol input coin before s e) (wf : WellFormed inputs nc (before ++ after)) (same : Same inputs before t s)
    (hi : ∀ i j, t.val (.input i j) = s.val (.input i j))
    (hr : ∀ p ∈ products before, t.val (.result p.name) = s.val (.result p.name) ∧ e' p.name = e p.name) : Sol input coin before t e' where
  input i j := (hi i j).trans (h.1 i j)
  coin j m := same.1 (.coin j) m ▸ h.2 j m
  mask n G m := same.1 (.mask n) ⟨G, m⟩ ▸ h.3 n G m
  result p m := by rw [(hr p m).1, (hr p m).2, same.value (fine wf m), h.4 p m]
  pub p m k := by rw [(hr p m).1, same.2 _ ⟨p, m, rfl, k⟩, same.1 (.mask p.name) ⟨_, (fine wf m).2 k⟩, h.5 p m k]

def stateAfter (coins : Nat → Bool) (masks : Name → K) (l : List Instr) (t : State) : State := l.foldl (fun t i => i.run coins masks t) t

theorem Sol.same {coins : Nat → Bool} (h : Sol input (fun j v => v = .ofBool (coins j)) before s fun _ => 0)
    (wf : WellFormed inputs nc (before ++ after)) :
    Same inputs before (stateAfter coins (fun n => s.val (.mask n)) before (.start input)) s := by
  induction before using snoc_ind generalizing after with
  | nil =>
    refine ⟨fun w d => ?_, by simp [Publishes]⟩
    cases w <;> first | exact (h.1 _ _).symm | simp [Defined] at d
  | snoc l i ih =>
    have ih := ih (after := i :: after) h.left (by simpa using wf)
    have ok := wf.allowed l i after (by simp)
    unfold stateAfter at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ (State.start input) l = t at ih ⊢
    cases i with
    | coin j =>
      refine ⟨fun w d => ?_, by simpa [Instr.products, Instr.run, State.set] using ih.2⟩
      have := h.2 j (by simp)
      have := ih.1 w
      cases w <;> simp [Defined, Instr.products, Instr.run, State.set] at * <;> grind
    | mask n G =>
      refine ⟨fun w d => ?_, by simpa [Instr.products, Instr.run, State.set] using ih.2⟩
      have := h.3 n G (by simp)
      have := ih.1 w
      cases w <;> simp [Defined, Instr.products, Instr.run, State.set] at * <;> grind
    | layer ps =>
      have eq (p) (m : p ∈ ps) : p.value t = s.val (.result p.name) ∧ (p.masked = true → p.value t + t.val (.mask p.name) = s.pub p.name) := by
        have m' : p ∈ products (l ++ [.layer ps]) := by simp [Instr.products, m]
        have a : p.value t = s.val (.result p.name) := by rw [h.4 p m', ih.value (ok p m), K.add_zero]
        exact ⟨a, fun k => by rw [h.5 p m' k, a, ih.1 (.mask p.name) ⟨_, (ok p m).2 k⟩]⟩
      clear ok h wf
      induction ps using snoc_ind with
      | nil => exact ⟨fun w d => ih.1 w (by cases w <;> simpa [Defined, Instr.products] using d), by simpa [Instr.products, Instr.run] using ih.2⟩
      | snoc ps p k =>
        have k := k fun q m => eq q (by simp [m])
        have eq := eq p (by simp)
        simp only [Instr.run, List.foldl_append, List.foldl_cons, List.foldl_nil] at k ⊢
        generalize List.foldl _ t ps = u at k ⊢
        split
        · rename_i m
          rw [eq.2 m]
          refine ⟨fun w d => k.1 w ?_, fun n d => ?_⟩
          · cases w <;> simp [Defined, Instr.products] at d ⊢ <;> grind
          · have := k.2 n
            simp [Publishes, Instr.products, State.publish] at d this ⊢; grind
        · rename_i m
          rw [eq.1]
          refine ⟨fun w d => ?_, fun n d => k.2 n ?_⟩
          · have := k.1 w
            cases w <;> simp [Defined, Instr.products, State.set] at d this ⊢ <;> grind
          · simp [Publishes, Instr.products] at d ⊢; grind
    | _ => exact ⟨fun w d => ih.1 w (by cases w <;> simpa [Defined, Instr.products] using d), by simpa [Instr.products, Instr.run] using ih.2⟩

theorem fit_prefix {n} {a b : Bits} (h : a.length = n) : fit n (a ++ b) = a := by
  subst h
  apply List.ext_getElem (by simp [fit])
  intro i h1 h2
  simp [fit, List.getElem?_append_left h2, h2]

/-- Where the bits of an instruction lie in the output. -/
theorem run_split (coins masks) (L : Listing) (t : State) {i} (h : follow L (L.run coins masks t).opened = before ++ i :: after) :
    fit i.opens.length ((L.run coins masks t).opened.drop (before.map (·.opens.length)).sum) =
      readBits i.opens (stateAfter coins masks before t) ∧
    ∀ j, fit (i.gives j).length (((L.run coins masks t).given j).drop (before.map fun i => (i.gives j).length).sum) =
      readBits (i.gives j) (stateAfter coins masks before t) := by
  have len (x t) : (readBits x t).length = x.length := by simp [readBits]
  induction L generalizing before t with
  | done => simp [follow] at h
  | step a next ih =>
    simp only [follow, Listing.run, fit_prefix (len _ _), List.drop_left' (len _ _)] at h
    cases before with
    | nil =>
      cases (List.cons.inj h).1
      simp [Listing.run, fit_prefix (len _ _), stateAfter]
    | cons b before =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      simp only [Listing.run, List.map_cons, List.sum_cons, ← List.drop_drop, List.drop_left' (len _ _)]
      exact ih _ _ h'

end Faest.Rep3.Three.Val
