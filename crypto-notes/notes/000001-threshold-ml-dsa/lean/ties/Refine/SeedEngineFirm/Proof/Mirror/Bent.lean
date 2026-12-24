import Refine.SeedEngineFirm.Proof.Mirror.Blanks
import Refine.SeedEngine.Proof.Terms.Form
/-! # The plan of a mirror -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word vec)
namespace Mirror
variable {P : Plan} {b : Bool}

theorem vec_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (vec l).val = l := by rw [Build.vec, dif_pos h, alloc.vec.Vec.from_val]
theorem vec_eq {α : Type} {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : v = vec l := by
  subst h; exact alloc.vec.Vec.ext _ _ (vec_val v.property).symm
theorem word_val {n : ℕ} (h : n ≤ Usize.max) : (word n).val = n := usize_mk_val n h
theorem word_eq {x : Usize} {n : ℕ} (h : x.val = n) : x = word n := UScalar.eq_of_val_eq (by rw [word_val (by scalar_tac), h])

/-- A wire of a mirror, whose factors stand from number a on. -/
def bentNode (b : Bool) (a : ℕ) (n : Node) : Node := if b then { n with known := 0#u32 } else
  { n with op := bentOp n a, known := if ∃ U, n.op = .OfSet U then n.known else 0#u32 }
theorem bent_nodes : (bent P b).nodes.val = P.nodes.val.map (bentNode b P.publics.val.length) := by
  cases b <;> exact vec_val (by simp)
theorem bent_len : (bent P b).nodes.val.length = P.nodes.val.length := by simp [bent_nodes]
theorem bent_node {w} (h : w < P.nodes.val.length) : node (bent P b) w = bentNode b P.publics.val.length (node P w) := by
  rw [← node_eq (by rwa [bent_len]), ← node_eq h]; simp [bent_nodes]
theorem bent_far {w} (h : ¬ w < P.nodes.val.length) : node (bent P b) w = node P w := by
  rw [node, node, getElem!_neg (bent P b).nodes.val w (by rwa [bent_len]), getElem!_neg P.nodes.val w h]
theorem bent_shape (w) : (node (bent P b) w).ring = (node P w).ring ∧ (node (bent P b) w).count = (node P w).count ∧
    (node (bent P b) w).ready = (node P w).ready ∧ (node (bent P b) w).slot = (node P w).slot := by
  by_cases h : w < P.nodes.val.length
  · rw [bent_node h]; cases b <;> simp [bentNode]
  · simp [bent_far h]
@[simp] theorem bent_ring (w) : (node (bent P b) w).ring = (node P w).ring := (bent_shape w).1
@[simp] theorem bent_count (w) : (node (bent P b) w).count = (node P w).count := (bent_shape w).2.1
@[simp] theorem bent_ready (w) : (node (bent P b) w).ready = (node P w).ready := (bent_shape w).2.2.1
@[simp] theorem bent_slot (w) : (node (bent P b) w).slot = (node P w).slot := (bent_shape w).2.2.2
/-- The operations that a mirror neither changes nor makes. -/
def Fixed : Op → Prop
  | .Not _ | .Flip .. | .Sum .. | .And .. | .Concat _ => False
  | _ => True
theorem bent_op {o : Op} (ho : Fixed o) (w) : (node (bent P b) w).op = o ↔ (node P w).op = o := by
  by_cases h : w < P.nodes.val.length
  · rw [bent_node h]
    cases b
    · simp only [bentNode, bentOp, Bool.false_eq_true, if_false]
      split <;> rename_i e <;> first | rfl | (rw [e]; exact iff_of_false (fun c => by subst c; exact ho) fun c => by subst c; exact ho)
    · rfl
  · rw [bent_far h]
@[simp] theorem bent_drawn (w r a) : (node (bent P b) w).op = .Drawn r a ↔ (node P w).op = .Drawn r a := bent_op (by trivial) w
@[simp] theorem bent_second (w r a) : (node (bent P b) w).op = .Second r a ↔ (node P w).op = .Second r a := bent_op (by trivial) w
@[simp] theorem bent_low (w a) : (node (bent P b) w).op = .Low a ↔ (node P w).op = .Low a := bent_op (by trivial) w
@[simp] theorem bent_ofSet (w U) : (node (bent P b) w).op = .OfSet U ↔ (node P w).op = .OfSet U := bent_op (by trivial) w
@[simp] theorem bent_given (w) : (node (bent P b) w).op = .Given ↔ (node P w).op = .Given := bent_op (by trivial) w
@[simp] theorem bent_shown (w) : (node (bent P b) w).op = .Shown ↔ (node P w).op = .Shown := bent_op (by trivial) w
@[simp] theorem bent_terms : (bent P b).terms = P.terms := by cases b <;> rfl
@[simp] theorem bent_steps : (bent P b).steps = P.steps := by cases b <;> rfl
@[simp] theorem bent_regions : (bent P b).regions = P.regions := by cases b <;> rfl
@[simp] theorem bent_folds : (bent P b).folds = P.folds := by cases b <;> rfl
@[simp] theorem bent_deg : deg (bent P b) = deg P := by cases b <;> rfl
@[simp] theorem bent_step (p) : step (bent P b) p = step P p := by cases b <;> rfl
@[simp] theorem bent_region (r) : region (bent P b) r = region P r := by cases b <;> rfl
@[simp] theorem bent_bits : checkBits (bent P b) = checkBits P := by cases b <;> rfl
@[simp] theorem bent_held (w) : heldBits (bent P b) w = heldBits P w := by
  have : held (bent P b) = held P := by cases b <;> rfl
  simp only [heldBits, FromSmall, bent_ring, bent_drawn, bent_region, this]
  congr
@[simp] theorem bent_pieces (w) : pieces (node (bent P b) w) = pieces (node P w) := by simp only [Batch.pieces, bent_ring, bent_count]

/-! ## Public vectors -/
theorem twice (h : Mirrored P) : 2 * P.publics.val.length ≤ Usize.max := by have := h.served.2.2; rw [cap_eq] at this; scalar_tac
theorem bent_publics (h : Mirrored P) : (bent P b).publics.val =
    P.publics.val ++ if b then [] else P.publics.val.map fun u => { u with given := true } := by
  have := twice h
  cases b
  · exact vec_val (by simp; omega)
  · simp [bent]
theorem bent_shownLow (h : Mirrored P) {p} (hp : p < P.publics.val.length) : p < (bent P b).publics.val.length ∧ shown (bent P b) p = shown P p := by
  have l : p < (bent P b).publics.val.length := by rw [bent_publics h, List.length_append]; omega
  exact ⟨l, by rw [← shown_eq l, ← shown_eq hp]; simp [bent_publics h, List.getElem_append_left hp]⟩
theorem bent_shownHigh (h : Mirrored P) {p} (hp : p < P.publics.val.length) : p + P.publics.val.length < (bent P false).publics.val.length ∧
    shown (bent P false) (p + P.publics.val.length) = { shown P p with given := true } := by
  have l : p + P.publics.val.length < (bent P false).publics.val.length := by rw [bent_publics h]; simp; omega
  exact ⟨l, by rw [← shown_eq l, ← shown_eq hp]; simp [bent_publics h, List.getElem_append_right]⟩

/-! ## Rules that a mirror keeps -/
theorem bent_pieceOk {w} (h : PieceOk P w) : PieceOk (bent P b) w := by
  unfold PieceOk at h ⊢
  dsimp only at h ⊢
  split <;> rename_i e
  · rw [(bent_drawn ..).1 e] at h; simpa using h
  · rw [(bent_second ..).1 e] at h; simpa using h
  · trivial
theorem bent_drawable (h : Drawable P) : Drawable (bent P b) := by
  have s : seconds (bent P b) = seconds P := by funext r; simp only [seconds, bent_len, bent_second]
  refine ⟨by simpa using h.terms, by simpa [bent_len] using h.lengths, fun w hw => bent_pieceOk (h.nodes w (bent_len ▸ hw)), by simpa using h.bits,
    ?_, by simpa only [bent_terms, bent_regions] using h.regions, by simpa only [bent_regions, bent_region] using h.copies,
    by simpa only [bent_regions, bent_region] using h.apart, by simpa only [bent_len, bent_drawn, bent_pieces] using h.order,
    by simpa only [bent_len, bent_second, bent_pieces, bent_region] using h.second⟩
  simpa only [WideRegion, LargeRegion, bent_regions, bent_region, s, bent_ring, bent_second, bent_len, bent_pieces] using h.units
theorem total_eq {aes k rid G a h f y} {n n' : Node} (e : n.ring = n'.ring) (e' : n.count = n'.count) :
    total aes k rid G n a h f y = total aes k rid G n' a h f y := by
  simp only [total, e, e']
theorem bent_allDrawn (aes k names) : allDrawn aes (bent P b) k names = allDrawn aes P k names := by
  have t (w) {aes k rid G a h f y} : total aes k rid G (node (bent P b) w) a h f y = total aes k rid G (node P w) a h f y :=
    total_eq (bent_ring w) (bent_count w)
  unfold allDrawn
  dsimp only
  congr 1 <;> funext w <;> by_cases c : ∃ r a, (node P w).op = .Drawn r a
  · obtain ⟨r, a, e⟩ := c
    simp only [e, (bent_drawn w r a).2 e, drawnOn, t, bent_region, bent_held, bent_terms]
  · split
    · exact absurd ⟨_, _, (bent_drawn ..).1 ‹_›⟩ c
    · split
      · exact absurd ⟨_, _, ‹_›⟩ c
      · rfl
  · obtain ⟨r, a, e⟩ := c
    simp only [e, (bent_drawn w r a).2 e, drawnOn, t, bent_region, bent_held, bent_terms]
  · split
    · exact absurd ⟨_, _, (bent_drawn ..).1 ‹_›⟩ c
    · split
      · exact absurd ⟨_, _, ‹_›⟩ c
      · rfl
/-- The rules on a wire stay, but for the values of a set in a shadow. -/
theorem bent_near (h : Mirrored P) {w} (hw : w < P.nodes.val.length) (hs : b = true → ∀ U, (node P w).op ≠ .OfSet U) :
    Terms.Near (bent P b) w := by
  refine ⟨by simpa using h.framed.terms, ?_, fun a ha => by simpa using (h.framed.nodes a (bent_len ▸ ha)).2.2.1⟩
  obtain ⟨k1, k2, k3, k4, ok⟩ := h.framed.nodes w hw
  refine ⟨by simpa, by simpa, by simpa, by simpa, ?_⟩
  have two := twice h
  have e := bent_node (b := b) hw
  have zero (hn : ∀ U, (node P w).op ≠ .OfSet U) : (node (bent P b) w).known.val = 0 := by
    rw [e]; cases b <;> simp [bentNode, if_neg (not_exists.2 hn)]
  have feeds (hs : ∀ U, (node P w).op ≠ .OfSet U) {a} (f : Feeds P w a) : Feeds (bent P b) w a :=
    ⟨f.1, by simpa using f.2.1, by simpa using f.2.2.1, fun j hj => by simp [zero hs] at hj⟩
  have same (hb : b = false) (hs : ∃ U, (node P w).op = .OfSet U) : (node (bent P b) w).known = (node P w).known := by
    rw [e, hb]; simp [bentNode, hs]
  have low {p c} (f : IsShown P p .Bit c) : IsShown (bent P b) p .Bit c := by
    obtain ⟨l, e⟩ := bent_shownLow (b := b) h f.1
    exact ⟨l, e ▸ f.2⟩
  have eo : (node (bent P b) w).op = if b then (node P w).op else bentOp (node P w) P.publics.val.length := by rw [e]; cases b <;> rfl
  rw [eo]
  simp only [bent_ring, bent_count, bent_ready, bent_slot, bent_pieces, bent_region, bent_regions, bent_terms]
  unfold bentOp
  generalize (node P w).op = op at *
  cases op with
  | Drawn | Zero => simpa using ok
  | Given | Shown => simp
  | Second => rw [ite_self]; exact ⟨ok.1, ok.2.1, ok.2.2.1, zero (by simp), ok.2.2.2.2⟩
  | Low => rw [ite_self]; exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, zero (by simp)⟩
  | OfSet U =>
    cases b
    · rw [ite_self, same rfl ⟨U, rfl⟩]; exact ok
    · exact absurd rfl (hs rfl U)
  | Xor => rw [ite_self]; exact ⟨ok.1, ⟨feeds (by simp) ok.2.1.1, ok.2.1.2⟩, feeds (by simp) ok.2.2.1, ok.2.2.2⟩
  | Concat => rw [ite_self]; exact ⟨ok.1, ok.2.1, fun x hx => ⟨feeds (by simp) (ok.2.2 x hx).1, (ok.2.2 x hx).2⟩⟩
  | Sum => cases b <;> exact ⟨ok.1, ok.2.1, fun x hx => ⟨feeds (by simp) (ok.2.2 x hx).1, (ok.2.2 x hx).2⟩⟩
  | Pick l p =>
    obtain ⟨l1, l2⟩ := bent_shownLow (b := b) h ok.2.2.1
    rw [ite_self]
    exact ⟨ok.1, zero (by simp), l1, l2 ▸ ok.2.2.2.1, l2 ▸ ok.2.2.2.2.1, l2 ▸ ok.2.2.2.2.2.1, fun x hx => feeds (by simp) (ok.2.2.2.2.2.2.1 x hx),
      ok.2.2.2.2.2.2.2⟩
  | Not a =>
    cases b
    · simp only [Bool.false_eq_true, if_false, vec_val (l := [(a, 0#usize, (node P w).count)]) (by scalar_tac)]
      exact ⟨ok.1, by simp, by simpa using ⟨feeds (by simp) ok.2.1, by rw [ok.2.2]⟩⟩
    · exact ⟨ok.1, feeds (by simp) ok.2.1, ok.2.2⟩
  | Flip a p =>
    cases b
    · simp only [Bool.false_eq_true, if_false, vec_val (l := [(a, 0#usize, (node P w).count)]) (by scalar_tac)]
      exact ⟨ok.1, by simp, by simpa using ⟨feeds (by simp) ok.2.1.1, by rw [ok.2.1.2]⟩⟩
    · exact ⟨ok.1, ⟨feeds (by simp) ok.2.1.1, ok.2.1.2⟩, low ok.2.2.1, ok.2.2.2⟩
  | And a p =>
    cases b
    · obtain ⟨l1, l2⟩ := bent_shownHigh h ok.2.2.1.1
      have := ok.2.2.1.1
      simp only [Bool.false_eq_true, if_false, word_val (show p.val + P.publics.val.length ≤ Usize.max by omega), IsShown, l2]
      exact ⟨ok.1, ⟨feeds (by simp) ok.2.1.1, ok.2.1.2⟩, ⟨l1, ok.2.2.1.2.1, ok.2.2.1.2.2.1, not_picks (by rw [ok.2.2.1.2.1]; simp)⟩, ok.2.2.2⟩
    · exact ⟨ok.1, ⟨feeds (by simp) ok.2.1.1, ok.2.1.2⟩, low ok.2.2.1, ok.2.2.2⟩

/-! ## Kept wires -/
/-- The place that keeps a wire has a reply, and the wire, its mask and the reply have one ring and count. -/
theorem kept_place (h : Framed P) {w p a} (e : keptAs P w = some (p, a)) : p < P.steps.val.length ∧ w < P.nodes.val.length ∧
    IsWire P a (node P w).ring (node P w).count.val ∧ (IsDrawn P a ∨ ∃ u, (node P a).op = .Low u) ∧
    ∃ u, (step P p).public = some u ∧ IsShown P u.val (node P w).ring (node P w).count.val := by
  obtain ⟨⟨p', z⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨m, c⟩ := List.mem_filter.1 (List.mem_of_getLast? e1)
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, decide_eq_true_eq] at m c e2
  obtain ⟨p, hp, ⟨w', a'⟩, m, rfl, rfl⟩ := m
  obtain ⟨rfl, rfl⟩ := e2
  subst c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, also, mask, out, pub, -, -, -, kind⟩ := h.steps _ hp
  have fin {o u} (ho : IsWire P o (step P p).ring (step P p).count.val) (hu : (step P p).public = some u) :
      ∃ u, (step P p).public = some u ∧ IsShown P u.val (node P o).ring (node P o).count.val := ⟨u, hu, ho.2.1 ▸ ho.2.2 ▸ (pub u hu).1⟩
  rcases List.mem_append.1 m with m | m
  · simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at m
    obtain ⟨o, eo, c, ec, rfl, rfl⟩ := m
    have ho := out o eo
    refine ⟨hp, ho.1, ho.2.1 ▸ ho.2.2 ▸ (mask c ec).1, (mask c ec).2, ?_⟩
    split at kind
    · obtain ⟨-, -, -, _, _, u, -, -, hu, -⟩ := kind; exact fin ho hu
    · simp [eo] at kind
    · obtain ⟨⟨_, _, u, -, -, hu, -⟩, -⟩ := kind; exact fin ho hu
    all_goals simp [eo] at kind
  · obtain ⟨c, hc, ec⟩ := List.mem_map.1 m
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ec
    obtain ⟨k, -, h1, h2, h3, -⟩ := also.2 c hc
    rw [k] at kind
    obtain ⟨⟨_, _, u, -, -, hu, -⟩, -⟩ := kind
    exact ⟨hp, h2.1, h2.2.1 ▸ h2.2.2 ▸ h1, .inl h3, fin h2 hu⟩

end Mirror

end Refine.SeedEngineFirm.Proof
