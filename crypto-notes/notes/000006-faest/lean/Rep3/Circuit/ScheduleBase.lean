import Rep3.Circuit.ScheduleDefs
/-! Lists of instructions: what they define, and the state that they leave. -/
namespace Faest.Rep3.Sched
attribute [local irreducible] K.bit K.coord Subfield.proj

section
variable {α β : Type} {P P' : List α → α → Prop} {l m : List α}
@[simp] theorem each_nil : Each P [] := by simp [Each]
theorem each_cons {x} : Each P (x :: l) ↔ P [] x ∧ Each (fun b => P (x :: b)) l :=
  ⟨fun h => ⟨h [] x l rfl, fun b i a e => h (x :: b) i a (by rw [e]; rfl)⟩, fun h b i a e => by
    cases b with
    | nil => cases e; exact h.1
    | cons y b => cases e; exact h.2 _ _ _ rfl⟩
theorem each_append : Each P (l ++ m) ↔ Each P l ∧ Each (fun b => P (l ++ b)) m := by
  induction l generalizing P with
  | nil => simp
  | cons x l ih => simp only [List.cons_append, each_cons, ih, and_assoc]
theorem each_snoc {x} : Each P (l ++ [x]) ↔ Each P l ∧ P l x := by simp [each_append, each_cons]
theorem each_map {f : β → α} {l : List β} : Each P (l.map f) ↔ Each (fun b x => P (b.map f) (f x)) l := by
  induction l generalizing P with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, each_cons, ih, List.map_nil]
theorem each_range {P : List Nat → Nat → Prop} (h : ∀ t, P (List.range t) t) : ∀ n, Each P (List.range n)
  | 0 => each_nil
  | n + 1 => by rw [List.range_succ]; exact each_snoc.2 ⟨each_range h n, h n⟩
theorem Each.imp (h : Each P l) (k : ∀ b i, P b i → P' b i) : Each P' l := fun b i a e => k b i (h b i a e)
theorem unique {f : α → β} (h : (l.map f).Nodup) {a b} (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih => simp only [List.map_cons, List.nodup_cons, List.mem_map] at h; grind
end

variable {l m : List Instr} {ps qs : List Product} {inputs : Party → Nat} {w : Wire} {n : Name}

/-- The wires that the instructions write. -/
abbrev Made := Defined fun _ => 0

@[simp] theorem products_nil : products [] = [] := rfl
@[simp] theorem products_cons {i} : products (i :: l) = i.products ++ products l := rfl
@[simp] theorem products_append : products (l ++ m) = products l ++ products m := List.flatMap_append
theorem mem_products {p} : p ∈ products l ↔ ∃ ps, .layer ps ∈ l ∧ p ∈ ps := by
  simp only [products, List.mem_flatMap]
  exact ⟨fun ⟨i, h, k⟩ => by cases i <;> (first | exact ⟨_, h, k⟩ | cases k), fun ⟨_, h, k⟩ => ⟨_, h, k⟩⟩
theorem publishes_append : Publishes (ps ++ qs) n ↔ Publishes ps n ∨ Publishes qs n := by
  simp only [Publishes, List.mem_append]; grind
theorem defined_append : Defined inputs (l ++ m) w ↔ Defined inputs l w ∨ Made m w := by
  cases w <;> simp only [Defined, products_append, List.mem_append] <;> grind
theorem made_cons {i} : Made (i :: l) w ↔ Made [i] w ∨ Made l w := defined_append (l := [i])

section
variable {W W' : Wire → Prop} {N N' : Name → Prop} {x : Lin} {s t : State}

theorem Rel.mono (hw : ∀ w, W w → W' w) (hn : ∀ n, N n → N' n) {a b c d} (h : Rel W' N' a b c d) : Rel W N a b c d :=
  ⟨fun w k => h.1 w (hw w k), fun n k => h.2 n (hn n k)⟩

theorem agree {V : Type} [Space V] {x : Sec V} (h : Aff (Rel W N) x) (hw : ∀ w, W w → t.val w = s.val w)
    (hn : ∀ n, N n → t.pub n = s.pub n) : x t = x s :=
  (Space.same _ _).1 (h.bal ⟨fun w k => by simp [hw w k], fun n k => ⟨rfl, rfl, hn n k⟩⟩)

theorem extend (hw : ∀ w, W w → W' w ∧ t.val w = s.val w) (hn : ∀ n, N n → N' n ∧ t.pub n = s.pub n) : Extends (Rel W N) s (Rel W' N') t :=
  ⟨Rel.mono (fun w k => (hw w k).1) fun n k => (hn n k).1, fun h => agree h (fun w k => (hw w k).2) fun n k => (hn n k).2⟩

theorem readsOnly (h : Aff (Rel W N) x) : x.ReadsOnly W N := fun _ _ => agree h
theorem affine (h : Aff (Rel W N) x) : x.Affine := fun _ _ _ => h.gf ⟨fun _ _ => by simp, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
theorem aff_wire (h : W w) : Aff (Rel W N) (·.val w) := ⟨fun q => q.1 w h⟩

theorem reads_mono (h : x.ReadsOnly W N) (hw : ∀ w, W w → W' w) (hn : ∀ n, N n → N' n) : x.ReadsOnly W' N' :=
  fun s t a b => h s t (fun w k => a w (hw w k)) fun n k => b n (hn n k)

theorem reads_both (h : x.ReadsOnly W N) (h' : x.ReadsOnly W' N') : x.ReadsOnly (fun w => W w ∧ W' w) fun n => N n ∧ N' n := by
  classical
  intro s t a b
  refine (h s ⟨fun w => if W w then s.val w else t.val w, fun n => if N n then s.pub n else t.pub n⟩ ?_ ?_).trans (h' _ t ?_ ?_) <;> grind

theorem of_uses (h : x.ReadsOnly W N) (u : x.Uses w) : W w := Classical.byContradiction fun k => by
  obtain ⟨s, v, ne⟩ := u
  exact ne (h _ _ (fun w' hw => ite_eq_right fun (e : w' = w) => k (e ▸ hw)) fun _ _ => rfl)

theorem Clean.mono (h : Clean ps N w) (hp : ∀ p ∈ ps, p ∈ qs) (hn : ∀ n, N n → N' n) : Clean qs N' w := by
  induction h with
  | input => exact .input
  | coin => exact .coin
  | mask k => exact .mask (hn _ k)
  | result k _ ih => exact .result (hp _ k) ih

theorem Clean.path (nd : (ps.map (·.name)).Nodup) (k : Path ps n w) (h : Clean ps N w) : N n := by
  induction k with
  | start => cases h; assumption
  | @through p w _ hp _ u ih =>
    generalize e : p.name = m at h
    cases h with | result hq c => cases unique nd hp hq e; exact ih (c _ u)
end

variable {coins : Nat → Bool} {masks : Name → K} {s : State}

theorem runAll_cons {i} : runAll coins masks (i :: l) s = runAll coins masks l (i.run coins masks s) := rfl
theorem runAll_append : runAll coins masks (l ++ m) s = runAll coins masks m (runAll coins masks l s) := List.foldl_append

private def put (s t : State) (p : Product) : State :=
  if p.masked then t.publish p.name (p.value s + s.val (.mask p.name)) else t.set (.result p.name) (p.value s)

private theorem fold_eq {α β : Type} (f : State → α → State) (get : State → β) (hit : α → Prop) (v : β) (l : List α)
    (h : ∀ t, ∀ a ∈ l, (hit a → get (f t a) = v) ∧ (¬ hit a → get (f t a) = get t)) (t) (k : get t = v ∨ ∃ a ∈ l, hit a) :
    get (l.foldl f t) = v := by
  induction l generalizing t with
  | nil => simpa using k
  | cons a l ih =>
    refine ih (fun t b hb => h t b (.tail _ hb)) _ ?_
    have := h t a (.head _)
    clear h ih; grind

private theorem layer_val (v) (h : ∀ p ∈ ps, p.masked = false → w = .result p.name → p.value s = v)
    (k : s.val w = v ∨ ∃ p ∈ ps, p.masked = false ∧ w = .result p.name) : ((Instr.layer ps).run coins masks s).val w = v :=
  fold_eq (put s) (·.val w) _ v ps (fun t p hp => by
    have := h p hp
    clear h k; unfold put State.publish State.set; grind) s k

private theorem layer_pub (v) (h : ∀ p ∈ ps, p.name = n → p.masked = true → p.value s + s.val (.mask p.name) = v)
    (k : s.pub n = v ∨ Publishes ps n) : ((Instr.layer ps).run coins masks s).pub n = v :=
  fold_eq (put s) (·.pub n) _ v ps (fun t p hp => by
    have := h p hp
    clear h k; unfold put State.publish State.set; grind) s k

theorem run_val (h : ¬ Made l w) : (runAll coins masks l s).val w = s.val w := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [made_cons, not_or] at h
    rw [runAll_cons, ih h.2]
    cases i with
    | coin j => exact ite_eq_right fun e => h.1 (by simp [e, Defined])
    | mask n F => exact ite_eq_right fun e => h.1 (by simp [e, Defined])
    | layer ps => exact layer_val _ (fun p hp o e => (h.1 (e ▸ ⟨p, by simpa [Instr.products], rfl, o⟩)).elim) (.inl rfl)
    | _ => rfl

theorem run_pub (h : ¬ Publishes (products l) n) : (runAll coins masks l s).pub n = s.pub n := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [products_cons, publishes_append, not_or] at h
    rw [runAll_cons, ih h.2]
    cases i with
    | layer ps => exact layer_pub _ (fun p hp e o => (h.1 ⟨p, hp, e, o⟩).elim) (.inl rfl)
    | _ => rfl

def Solved (p : Product) (s : State) : Prop :=
  (if p.masked then s.pub p.name + s.val (.mask p.name) else s.val (.result p.name)) = p.value s

/-- A product stays right if nothing that it reads or writes is written again. -/
theorem solved {p : Product} (hp : p ∈ ps) (one : ∀ q ∈ ps, q.name = p.name → q = p) (none : ∀ q ∈ products l, q.name ≠ p.name)
    (reads : ∀ x ∈ p.operands, x.ReadsOnly (¬ Made (.layer ps :: l) ·) (¬ Publishes (products (.layer ps :: l)) ·))
    (mask : p.masked = true → ¬ Made (.layer ps :: l) (.mask p.name)) : Solved p (runAll coins masks (.layer ps :: l) s) := by
  have same (x) (hx : x ∈ p.operands) : x (runAll coins masks (.layer ps :: l) s) = x s :=
    reads x hx _ _ (fun _ => run_val) fun _ => run_pub
  have : p.value (runAll coins masks (.layer ps :: l) s) = p.value s := by
    unfold Product.value; rw [same p.x, same p.y, same p.a] <;> simp [Product.operands]
  unfold Solved; rw [this]; split
  next h =>
    rw [run_val (mask h), runAll_cons, run_pub fun ⟨q, a, b, _⟩ => none q a b,
      layer_pub (p.value s + s.val (.mask p.name)) (fun q a b _ => by rw [one q a b]) (.inr ⟨p, hp, rfl, h⟩)]
    exact (by grind only : ∀ a b : K, a + b + b = a) _ _
  next h =>
    rw [runAll_cons, run_val (w := .result p.name) fun ⟨q, a, b, _⟩ => none q a b]
    exact layer_val _ (fun q a _ b => by rw [one q a (Wire.result.inj b).symm]) (.inr ⟨p, hp, by simpa using h, rfl⟩)

/-- Nothing is written twice. -/
theorem fresh {c} (ok : Each (Instr.Allowed inputs c) (l ++ m)) (nd : ((products (l ++ m)).map (·.name)).Nodup) :
    (∀ w, Defined inputs l w → ¬ Made m w) ∧ ∀ n, Publishes (products l) n → ¬ Publishes (products m) n := by
  rw [products_append, List.map_append, List.nodup_append] at nd
  have ne {p q} (hp : p ∈ products l) (hq : q ∈ products m) : p.name ≠ q.name :=
    nd.2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq)
  have at' {i} (h : i ∈ m) : ∃ b, i.Allowed inputs c (l ++ b) := by
    obtain ⟨b, a, e⟩ := List.append_of_mem h
    exact ⟨b, (each_append.1 ok).2 b i a e⟩
  refine ⟨fun w h k => ?_, fun n ⟨p, hp, e, _⟩ ⟨q, hq, e', _⟩ => ne hp hq (e.trans e'.symm)⟩
  cases w with
  | input => cases k
  | coin j => obtain ⟨b, o⟩ := at' k; exact o.2 (defined_append.2 (.inl h))
  | mask n => obtain ⟨F, k⟩ := k; obtain ⟨b, o⟩ := at' k; exact o (defined_append.2 (.inl h))
  | result n => obtain ⟨p, hp, e, _⟩ := h; obtain ⟨q, hq, e', _⟩ := k; exact ne hp hq (e.trans e'.symm)

theorem all_solved {c} (ok : Each (Instr.Allowed inputs c) (l ++ m)) (nd : ((products (l ++ m)).map (·.name)).Nodup) {p}
    (mem : p ∈ products m) : Solved p (runAll coins masks m s) := by
  obtain ⟨ps, h, hp⟩ := mem_products.1 mem
  obtain ⟨b, a, rfl⟩ := List.append_of_mem h
  rw [← List.append_assoc] at ok nd
  have f := fresh ok nd
  have o := ok _ _ _ rfl p hp
  rw [products_append, products_cons, List.map_append, List.map_append] at nd
  have nd := List.nodup_append.1 (List.nodup_append.1 nd).2.1
  rw [runAll_append]
  exact solved hp (fun q hq => unique nd.1 hq hp) (fun q hq e => nd.2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) e.symm)
    (fun x hx => reads_mono (o.1 x hx).2 f.1 f.2) fun h => f.1 (.mask _) ⟨_, o.2 h⟩

end Faest.Rep3.Sched
