import Shamir.Protocol.Stable
/-! The fresh wires, and the fields of the shares. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan)
open List (finRange range)
open Paths
variable {n : Nat}

def InField {ν : Nat} (A : Subfield) (x : Share ν) : Prop := ∀ p, A.proj (x p) = x p

/-- The wire exists after a, with values in A. -/
def HasField (inputs : Party → Nat) (a : List Instr) (A : Subfield) : Wire → Prop
  | .input i j => j < inputs i ∧ A = .F2
  | .coin j => .coin j ∈ a ∧ A = .F2
  | .mask m => .mask m A ∈ a
  | .result m => ∃ p ∈ products a, p.name = m ∧ p.masked = false ∧ p.field = A

theorem HasField.defined {inputs a A w} (h : HasField inputs a A w) : Defined inputs a w := by
  cases w with
  | input i j => exact h.1
  | coin j => exact h.1
  | mask m => exact ⟨A, h⟩
  | result m => obtain ⟨p, x, y, z, -⟩ := h; exact ⟨p, x, y, z⟩
theorem mem_inputBits {inputs a b} : (a, b) ∈ inputBits inputs ↔ b < inputs a := by simp [inputBits]

theorem fresh_snoc (inputs a) (i : Instr) : freshWires inputs (a ++ [i]) = match i with
    | .coin j => freshWires inputs a ++ [(.wire (.coin j), .F2)]
    | .mask m F => freshWires inputs a ++ [(.wire (.mask m), F)]
    | .layer ps => freshWires inputs a ++ results ps
    | _ => [] := by
  simp only [freshWires, List.foldl_append, List.foldl_cons, List.foldl_nil]; cases i <;> rfl

theorem products_snoc (a : List Instr) (i) : products (a ++ [i]) = products a ++ i.products := by simp [products]

theorem mem_results {ps e} : e ∈ results ps ↔ ∃ p ∈ ps, p.masked = false ∧ e = (.wire (.result p.name), p.field) := by
  simp only [results, ordinary, List.mem_map, List.mem_filter]; grind

theorem HasField.mono {inputs a A w} (h : HasField inputs a A w) (b) : HasField inputs (a ++ b) A w := by
  cases w with
  | input i j => exact h
  | coin j => exact ⟨List.mem_append_left _ h.1, h.2⟩
  | mask m => exact List.mem_append_left _ h
  | result m => obtain ⟨p, x, y⟩ := h; exact ⟨p, by simp only [products, List.flatMap_append] at x ⊢; simp [x], y⟩

theorem fresh_field {inputs a e} (h : e ∈ freshWires inputs a) : ∃ w, e.1 = .wire w ∧ HasField inputs a e.2 w := by
  induction a using Three.Paths.snoc_induction with
  | nil =>
    obtain ⟨⟨a, b⟩, m, rfl⟩ := List.mem_map.1 h
    exact ⟨_, rfl, mem_inputBits.1 m, rfl⟩
  | snoc a i ih =>
    have old (h : e ∈ freshWires inputs a) : ∃ w, e.1 = .wire w ∧ HasField inputs (a ++ [i]) e.2 w :=
      (ih h).imp fun _ x => ⟨x.1, x.2.mono _⟩
    rw [fresh_snoc] at h
    cases i <;> simp only [List.mem_append, List.mem_singleton, List.not_mem_nil] at h
    · rcases h with h | rfl
      · exact old h
      · exact ⟨_, rfl, by simp, rfl⟩
    · rcases h with h | rfl
      · exact old h
      · exact ⟨_, rfl, by simp [HasField]⟩
    · rcases h with h | h
      · exact old h
      · obtain ⟨p, m, x, rfl⟩ := mem_results.1 h
        exact ⟨_, rfl, p, by rw [products_snoc]; exact List.mem_append_right _ m, rfl, x, rfl⟩

/-- A wire is fresh, or an earlier instruction has certified it. -/
theorem certified (S : Settings n) {inputs a w} (h : Defined inputs a w) : (∃ A, (Item.wire w, A) ∈ freshWires inputs a) ∨
    ∃ a₁ i a₂ A extra, a = a₁ ++ i :: a₂ ∧ Certifies S inputs a₁ i 0 extra ∧ (Item.wire w, A) ∈ freshWires inputs a₁ := by
  induction a using Three.Paths.snoc_induction with
  | nil =>
    cases w with
    | input i j => exact .inl ⟨.F2, List.mem_map.2 ⟨(i, j), mem_inputBits.2 h, rfl⟩⟩
    | coin j => cases h
    | mask m => obtain ⟨_, h⟩ := h; cases h
    | result m => obtain ⟨_, h, _⟩ := h; cases h
  | snoc a i ih =>
    by_cases d : Defined inputs a w
    · rcases ih d with ⟨A, m⟩ | ⟨a₁, j, a₂, A, extra, rfl, c⟩
      · cases i with
        | coin j => exact .inl ⟨A, by rw [fresh_snoc]; exact List.mem_append_left _ m⟩
        | mask j F => exact .inl ⟨A, by rw [fresh_snoc]; exact List.mem_append_left _ m⟩
        | layer ps => exact .inl ⟨A, by rw [fresh_snoc]; exact List.mem_append_left _ m⟩
        | check => exact .inr ⟨a, _, [], A, _, rfl, .inl ⟨rfl, Nat.succ_pos _, .inl rfl, rfl⟩, m⟩
        | opening x => exact .inr ⟨a, _, [], A, _, rfl, .inr ⟨rfl, List.ne_nil_of_mem m, rfl, rfl⟩, m⟩
        | give x => exact .inr ⟨a, _, [], A, _, rfl, .inr ⟨rfl, List.ne_nil_of_mem m, rfl, rfl⟩, m⟩
      · exact .inr ⟨a₁, j, a₂ ++ [i], A, extra, by simp, c⟩
    · left
      cases w with
      | input i j => exact absurd h d
      | coin j =>
        obtain rfl : .coin j = i := by simpa using (List.mem_append.1 h).resolve_left d
        exact ⟨.F2, by simp [fresh_snoc]⟩
      | mask m =>
        obtain ⟨A, h⟩ := h
        obtain rfl : .mask m A = i := by simpa using (List.mem_append.1 h).resolve_left fun x => d ⟨A, x⟩
        exact ⟨A, by simp [fresh_snoc]⟩
      | result m =>
        obtain ⟨p, x, rfl, y⟩ := h
        rw [products_snoc] at x
        have x := (List.mem_append.1 x).resolve_left fun x => d ⟨p, x, rfl, y⟩
        cases i with
        | layer ps => exact ⟨p.field, by rw [fresh_snoc]; exact List.mem_append_right _ (mem_results.2 ⟨p, x, y, rfl⟩)⟩
        | _ => cases x

theorem freshAt_field {inputs a m e} (h : e ∈ freshAt inputs a m) : ∃ w, e.1 = .wire w ∧ HasField inputs a e.2 w := by
  unfold freshAt at h; split at h
  · exact fresh_field h
  · cases h

theorem proj_decode (A : Subfield) (l) : A.proj (A.decode l) = A.decode l := by
  cases A
  · rw [Subfield.decode_F2]; cases l.getD 0 false <;> decide +kernel
  · rw [Subfield.decode_F4]; cases l.getD 0 false <;> cases l.getD 1 false <;> decide +kernel
  · rw [Subfield.decode_F16]; cases l.getD 0 false <;> cases l.getD 1 false <;> cases l.getD 2 false <;> cases l.getD 3 false <;> decide +kernel
  · exact Subfield.proj_big _

namespace Fresh
variable {A : Subfield}
theorem total_mem {ι : Type} {l : List ι} {f : ι → K} (h : ∀ i, A.proj (f i) = f i) : A.proj (total l f) = total l f :=
  (A.proj_total l f).trans (total_congr fun i _ => h i)
theorem sum_mem {m} {f : Fin m → K} (h : ∀ i, A.proj (f i) = f i) : A.proj (sum f) = sum f := total_mem h
theorem times_mem {v : K} (b) (h : A.proj v = v) : A.proj (times b v) = times b v := by cases b <;> simp [times, h]
theorem field_eq {l : Items} (nd : (l.map (·.1)).Nodup) {it A B} (x : (it, A) ∈ l) (y : (it, B) ∈ l) : A = B := by
  induction l with
  | nil => cases x
  | cons t l ih => simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons] at nd x y; grind
end Fresh
open Fresh

namespace Source
variable {G : Committee n} (s : Source G)
theorem read_field (id A t k p) : A.proj (s.read id A t k p) = s.read id A t k p := proj_decode ..
theorem seeded_field (A t) : InField A (s.seededShare A t) := fun _ => total_mem fun _ => times_mem _ (s.read_field ..)
theorem zeroShare_field (A t lane) : A.proj (s.zeroShare A t lane) = s.zeroShare A t lane := sum_mem fun j => by
  split
  · simp
  · exact s.read_field ..
theorem double_field (pool A t) : InField A (s.double pool A t) := by
  unfold double; split
  · exact s.seeded_field A t
  · exact fun p => proj_decode ..
theorem additive_field (plus A t) : A.proj (s.additive plus A t) = s.additive plus A t := by
  unfold additive; split
  · exact Subfield.mem_add (sum_mem (s.seeded_field A t)) (s.zeroShare_field ..)
  · exact proj_decode ..
theorem zero_field (A t) : A.proj (s.zero A t) = s.zero A t := s.zeroShare_field ..
theorem inputShare_field (inbox a b) : InField .F2 (s.inputShare inbox a b) := fun _ => by
  simp only [inputShare, dealt]; split
  · simp
  · exact s.read_field ..
end Source

namespace Me
variable {G : Committee n} (me : Me G) (op : Op n) (inbox : Inbox n G.ν) {it : Item} {A : Subfield}

theorem drawn_field (d : ∀ B, (it, B) ∈ op.draws → B = A) :
    (InField A (me.share it) → InField A ((me.drawn op inbox).share it)) ∧
    (A.proj (me.plus it) = me.plus it → A.proj ((me.drawn op inbox).plus it) = (me.drawn op inbox).plus it) := by
  simp only [drawn]
  cases e : op.draws.zipIdx.find? (·.1.1 = it) with
  | none => exact ⟨id, id⟩
  | some x =>
    have m := List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some e)
    have u : x.1.1 = it := by simpa using List.find?_some e
    obtain rfl := d x.1.2 (u ▸ m)
    exact ⟨fun _ => me.double_field _ _ _, fun _ => me.additive_field ..⟩

theorem update_plus_eq (h : ∀ id, ¬ op.Takes it id) : (me.update op inbox).plus it = (me.drawn op inbox).plus it := by
  cases op with
  | take l => simp only [update]; rw [lookup_none fun id m => h id ⟨l, rfl, m⟩]; rfl
  | _ => rfl

theorem named_mem {ps : List Product} {m p} (e : named ps m = some p) : p ∈ ps ∧ p.name = m :=
  ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩

theorem update_field (old : InField A (me.share it)) (d : ∀ B, (it, B) ∈ op.draws → B = A)
    (inp : ∀ a b, it = .wire (.input a b) → A = .F2) (re : ∀ q s slot, it = .reshared q s slot → A = .big)
    (tk : ∀ id, ¬ op.Takes it id)
    (lay : ∀ ps k v u p, op = .layer ps k v u → p ∈ ps → p.masked = true → it = .wire (.result p.name) →
      p.field = A ∧ InField A (me.share (.wire (.mask p.name))))
    (set : ∀ ps k v p, op = .settle ps k v → p ∈ ps → it = .wire (.result p.name) → p.field = A ∧ A.proj (me.heard p.name) = me.heard p.name) :
    InField A ((me.update op inbox).share it) := by
  have new := (me.drawn_field op inbox d).1 old
  cases op with
  | take l => simp only [update]; rw [lookup_none fun id m => tk id ⟨l, rfl, m⟩]; exact new
  | input bits u =>
    simp only [update]; split
    · obtain rfl := inp _ _ rfl
      split
      · exact me.inputShare_field _ _ _
      · exact fun _ => by simp
    · exact new
  | layer ps k v u =>
    simp only [update]; split
    · rename_i m
      cases e : named (Three.maskedOf ps) m with
      | none => exact new
      | some p =>
        obtain ⟨x, rfl⟩ := named_mem e
        obtain ⟨rfl, z⟩ := lay ps k v u p rfl (List.mem_filter.1 x).1 (List.mem_filter.1 x).2 rfl
        exact fun q => Subfield.mem_add (z q) (times_mem _ (sum_mem fun _ => by simp))
    · exact new
  | settle ps k v =>
    simp only [update]; split
    · rename_i m
      cases e : named (ordinary ps) m with
      | none => exact new
      | some p =>
        obtain ⟨x, rfl⟩ := named_mem e
        obtain ⟨rfl, z⟩ := set ps k v p rfl (List.mem_filter.1 x).1 rfl
        refine fun q => Subfield.mem_add (new q) (sum_mem fun j => times_mem _ ?_)
        split
        · simp
        · exact times_mem _ z
    · exact new
  | reshare q p ps s =>
    simp only [update]; split
    · obtain rfl := re _ _ _ rfl
      exact fun _ => by simp
    · exact new
  | _ => exact new

end Me

namespace Full
variable {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat}
local notation "at'" => pos C.settings P.inputs

theorem Good.draw_eq (h : F.Good C P D) {s r it A B} (x : (it, A) ∈ (F.op s).draws) (y : (it, B) ∈ (F.op r).draws) : B = A := by
  obtain rfl := h.drawn_unique ⟨A, x⟩ ⟨B, y⟩
  exact field_eq (h.draws_nodup _) y x

theorem Good.plain_field (h : F.Good C P D) {s it A} (x : (it, A) ∈ (F.op s).draws) (a : ∀ a b, it ≠ .wire (.input a b))
    (b : ∀ m, it ≠ .wire (.result m)) (r i) : InField A ((F.state r i).share it) := by
  induction r with
  | zero => exact fun _ => A.proj_zero
  | succ r ih =>
    exact (F.me r i).update_field _ _ ih (fun B y => h.draw_eq x y) (fun _ _ e => absurd e (a _ _)) (fun _ _ _ e => by subst e; cases h.draws_role ⟨A, x⟩)
      (fun _ t => by have := h.draws_role ⟨A, x⟩; rw [h.takes_role t] at this; cases this) (fun _ _ _ _ _ _ _ _ e => absurd e (b _)) fun _ _ _ _ _ _ e => absurd e (b _)

/-- A wire that a draw step draws is a coin or a mask. -/
theorem Good.draw_wire (h : F.Good C P D) {r l u w B} (e : F.op r = .draw l u) (y : (Item.wire w, B) ∈ l) :
    (∃ j, w = .coin j) ∨ ∃ m, w = .mask m := by
  obtain ⟨a', j, b', _, -, -, -, ⟨_, -, -, rfl⟩ | ⟨_, _, -, -, rfl⟩ | ⟨extra, c, rfl⟩⟩ := h.place e
  · cases List.mem_singleton.1 y; exact .inl ⟨_, rfl⟩
  · cases List.mem_singleton.1 y; exact .inr ⟨_, rfl⟩
  · rcases mem_certDraw.1 y with y | y | ⟨_, -, y⟩
    · obtain ⟨_, -, y⟩ := c.stock y; cases y
    · cases y
    · cases y

theorem Good.input_field (h : F.Good C P D) (a b r i) : InField .F2 ((F.state r i).share (.wire (.input a b))) := by
  induction r with
  | zero => exact fun _ => Subfield.proj_zero _
  | succ r ih =>
    refine (F.me r i).update_field _ _ ih (fun B y => ?_) (fun _ _ _ => rfl) nofun (fun _ t => by cases h.takes_role t) nofun nofun
    generalize e : F.op r = op at y
    cases op with
    | draw l _ => rcases h.draw_wire e y with ⟨_, u⟩ | ⟨_, u⟩ <;> cases u
    | layer ps k v _ => obtain ⟨p, -, -, u⟩ := mem_results.1 y; cases u
    | _ => cases y

theorem Good.draw_at (h : F.Good C P D) {i l} (m : i ∈ F.branch C) (o : ∀ a, C.settings.ops P.inputs a i = [.draw l (C.settings.supply a 0)]) :
    ∃ s u, F.op s = .draw l u := by
  obtain ⟨a, b, e⟩ := List.append_of_mem m
  exact ⟨_, _, (h.op_pos e (k := 0) (ops_pos ..)).trans (by rw [o]; rfl)⟩

theorem Good.mask_field' (h : F.Good C P D) {m A} (x : .mask m A ∈ F.branch C) (r i) : InField A ((F.state r i).share (.wire (.mask m))) := by
  obtain ⟨s, _, e⟩ := h.draw_at x fun _ => rfl
  exact h.plain_field (s := s) (by rw [e]; exact List.mem_singleton_self _) (fun _ _ u => by cases u) (fun _ u => by cases u) r i

theorem Good.mask_field (h : F.Good C P D) {p} (x : p ∈ products (F.branch C)) (m : p.masked = true) (r i) :
    InField p.field ((F.state r i).share (.wire (.mask p.name))) := by
  obtain ⟨j, hj, y⟩ := List.mem_flatMap.1 x
  obtain ⟨a, b, e⟩ := List.append_of_mem hj
  have al := h.wellFormed.allowed a j b e
  cases j with
  | layer ps => exact h.mask_field' (by rw [e]; exact List.mem_append_left _ ((al p y).2 m)) r i
  | _ => cases y
/-- Also for masked products. -/
theorem Good.result_field (h : F.Good C P D) {p} (x : p ∈ products (F.branch C)) (r i) :
    InField p.field ((F.state r i).share (.wire (.result p.name))) := by
  obtain ⟨s, ps, k, v, _, e, -, mp, -⟩ := h.layer_of (b := []) (List.append_nil _).symm x
  have same {t qs k v o q} (e' : F.op t = .layer qs k v o) (mq : q ∈ qs) (u : Item.wire (.result p.name) = .wire (.result q.name)) : q = p :=
    (h.product_unique (r := t) (s := s) (by rw [e']; exact mq) (by rw [e]; exact mp) (by injection u with u; injection u with u; exact u.symm)).2
  induction r with
  | zero => exact fun _ => Subfield.proj_zero _
  | succ r ih =>
    refine (F.me r i).update_field _ _ ih (fun B y => ?_) nofun nofun (fun _ t => by cases h.takes_role t) (fun qs k v _ q e' mq z u => ?_) fun qs k v q e' mq u => ?_
    · generalize e' : F.op r = op at y
      cases op with
      | draw l _ => rcases h.draw_wire e' y with ⟨_, u⟩ | ⟨_, u⟩ <;> cases u
      | layer qs k v _ =>
        obtain ⟨q, mq, -, u⟩ := mem_results.1 y
        obtain rfl := same e' mq (Prod.mk.inj u).1
        exact (Prod.mk.inj u).2
      | _ => cases y
    · obtain rfl := same e' mq u
      exact ⟨rfl, h.mask_field x z r i⟩
    · obtain ⟨a, b, y, rfl, -⟩ := h.place e'
      have l : F.op (at' a) = .layer qs _ _ _ := h.op_pos y (k := 0) (ops_pos ..)
      obtain rfl := same l mq u
      refine ⟨rfl, ?_⟩
      show q.field.proj ((F.state (at' a + 1) i).heard q.name) = (F.state (at' a + 1) i).heard q.name
      rw [state_raw, l]
      simp only [Me.update]
      cases z : named qs q.name with
      | none => exact Subfield.proj_zero _
      | some q' =>
        obtain ⟨m', u'⟩ := Me.named_mem z
        obtain rfl := same l m' (by rw [u'])
        exact sum_mem fun _ => by simp
theorem Good.wire_field (h : F.Good C P D) {a b A w} (e : F.branch C = a ++ b) (x : HasField P.inputs a A w) (r i) :
    InField A ((F.state r i).share (.wire w)) := by
  have x : HasField P.inputs (F.branch C) A w := e ▸ x.mono b
  cases w with
  | input a b => rw [x.2]; exact h.input_field _ _ _ _
  | coin j =>
    obtain ⟨s, _, e⟩ := h.draw_at x.1 fun _ => rfl
    rw [x.2]
    exact h.plain_field (s := s) (by rw [e]; exact List.mem_singleton_self _) (fun _ _ u => by cases u) (fun _ u => by cases u) r i
  | mask m => exact h.mask_field' x r i
  | result m => obtain ⟨p, y, rfl, -, rfl⟩ := x; exact h.result_field y r i
theorem Good.drawn_field (h : F.Good C P D) {s e} (x : e ∈ (F.op s).draws) (r i) :
    InField e.2 ((F.state r i).share e.1) ∧ e.2.proj ((F.state r i).plus e.1) = (F.state r i).plus e.1 := by
  refine ⟨?_, ?_⟩
  · generalize e' : F.op s = op at x
    cases op with
    | draw l _ =>
      obtain ⟨a', j, b', _, y, -, -, ⟨_, rfl, -, rfl⟩ | ⟨_, _, rfl, -, rfl⟩ | ⟨extra, c, rfl⟩⟩ := h.place e'
      · obtain rfl := List.mem_singleton.1 x
        exact h.wire_field (List.append_nil _).symm (w := .coin _) ⟨by simp [y], rfl⟩ r i
      · obtain rfl := List.mem_singleton.1 x
        exact h.mask_field' (by simp [y]) r i
      · have : e.2 = .big := by
          rcases mem_certDraw.1 x with x | rfl | ⟨_, -, rfl⟩
          · obtain ⟨_, -, rfl⟩ := c.stock x; rfl
          · rfl
          · rfl
        rw [this]; exact fun _ => by simp
    | layer ps k v _ =>
      obtain ⟨p, mp, -, rfl⟩ := mem_results.1 x
      exact h.result_field (h.products_mem (r := s) (by rw [e']; exact mp)) r i
    | _ => cases x
  · induction r with
    | zero => exact Subfield.proj_zero _
    | succ r ih =>
      rw [state_raw, Me.update_plus_eq _ _ _ fun _ t => by have := h.draws_role ⟨_, x⟩; rw [h.takes_role t] at this; cases this]
      exact ((F.me r i).drawn_field _ _ fun B y => h.draw_eq (s := s) x y).2 ih
theorem Good.certified_field (h : F.Good C P D) {s q k o fresh e} (x : F.op s = .certify q k o fresh) (y : e ∈ fresh) (r i) :
    InField e.2 ((F.state r i).share e.1) := by
  obtain ⟨a, j, b, _, extra, z, c, -, -, -, -, rfl⟩ := h.place x
  rcases List.mem_append.1 y with y | y
  · obtain ⟨w, u, f⟩ := freshAt_field y
    rw [u]; exact h.wire_field z f r i
  · obtain ⟨_, -, rfl⟩ := c.stock y; exact fun _ => by simp
theorem Good.word_field (h : F.Good C P D) {r p} (x : p ∈ (F.op r).products) (i) :
    p.field.proj ((F.me r i).word (F.op r) p) = (F.me r i).word (F.op r) p := by
  have op (l : Lin) (k) : p.field.proj ((F.me r i).operand p l k) = (F.me r i).operand p l k := by simp [Me.operand]
  refine Subfield.mem_add (Subfield.mem_add (sum_mem fun k => Subfield.mem_mul (op _ k) (op _ k)) (sum_mem (op _))) ?_
  split
  · rename_i m
    exact Subfield.mem_add (sum_mem (h.mask_field (h.products_mem x) m r i)) (Source.zero_field ..)
  · exact Source.additive_field ..

end Full
end Faest.Shamir
