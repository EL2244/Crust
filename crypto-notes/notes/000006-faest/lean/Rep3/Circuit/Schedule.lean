import Rep3.Circuit.ScheduleBase
import Rep3.Spec.Schedules
/-! The program logic for `Build` is sound, for every arrangement of the netlist. -/
namespace Faest.Rep3.Sched
attribute [local irreducible] K.bit K.coord Subfield.proj
variable {α : Type}

abbrev prod (g : Name × Gate) : Product := g.2.product g.1

/-! ## Checks may go anywhere -/

def _root_.Faest.Rep3.withoutChecks (l : List Instr) : List Instr := l.filter fun | .check => false | _ => true

def Step (N : Netlist) (body before : List Instr) : Instr → Prop
  | .mask n F => (∃ g, (n, g) ∈ N ∧ g.masked = true ∧ g.field = F) ∧ .mask n F ∉ before
  | .layer ps => ∀ p ∈ ps, (p.masked = true → .mask p.name p.field ∈ before) ∧ ∀ l ∈ p.operands,
    l.ReadsOnly (fun w => Made body w → Made before w) fun n => Publishes (products body) n → Publishes (products before) n
  | .check => True
  | _ => False

theorem arranges_iff {N body} : Arranges N body ↔ (∃ M : Netlist, M.Perm N ∧ products body = M.map prod ∧
    (M.filter (·.2.masked)).Pairwise fun g g' => g.2.rank ≤ g'.2.rank) ∧ Each (Step N body) body :=
  ⟨fun h => ⟨h.1, fun b i a e => by have := h.2 b i a e; cases i <;> exact this⟩,
    fun h => ⟨h.1, fun b i a e => by have := h.2 b i a e; cases i <;> exact this⟩⟩

theorem each_filter {P : List α → α → Prop} {f : α → Bool} {l : List α} :
    Each P (l.filter f) ↔ Each (fun b i => f i = true → P (b.filter f) i) l := by
  induction l generalizing P with
  | nil => simp
  | cons x l ih => cases h : f x <;> simp [each_cons, h, ih]

theorem arranges_strip {N body} : Arranges N (withoutChecks body) ↔ Arranges N body := by
  have p (l) : products (withoutChecks l) = products l := by
    induction l with
    | nil => rfl
    | cons i l ih => cases i <;> first | exact ih | exact congrArg (_ ++ ·) ih
  have m (l n F) : .mask n F ∈ withoutChecks l ↔ .mask n F ∈ l := by simp [withoutChecks]
  have d (l w) : Made (withoutChecks l) w ↔ Made l w := by cases w <;> simp only [Defined, p, m]; simp [withoutChecks]
  have s (b i) : Step N (withoutChecks body) (withoutChecks b) i ↔ Step N body b i := by cases i <;> simp only [Step, p, m, d]
  rw [arranges_iff, arranges_iff, p]
  refine and_congr_right' (each_filter.trans ⟨(·.imp fun b i h => ?_), (·.imp fun b i h _ => (s b i).2 h)⟩)
  cases i <;> first | exact (s b _).1 (h rfl) | trivial

theorem _root_.Faest.Rep3.checksAnywhere (sched sched' : Scheduler) (h : sched.Sound)
    (e : ∀ N, withoutChecks (sched' N) = withoutChecks (sched N)) : sched'.Sound :=
  fun N k => arranges_strip.1 (e N ▸ arranges_strip.2 (h N k))

theorem arranges_check {N body} (h : Arranges N body) : Arranges N (body ++ [.check]) :=
  arranges_strip.1 (by simpa [withoutChecks] using arranges_strip.2 h)

/-! ## The netlist of a `Build` -/

theorem run_names (stage) (b : Build α) (i) : ((b.run stage i).2.map (·.1)).Nodup ∧ ∀ g ∈ (b.run stage i).2, ∃ j, i ≤ j ∧ g.1 = [stage, j] := by
  induction b generalizing i with
  | pure a => simp [Build.run]
  | gate g k ih =>
    have ⟨a, b⟩ := ih [stage, i] (i + 1)
    simp only [Build.run, List.map_cons, List.nodup_cons, List.mem_map, List.forall_mem_cons]
    refine ⟨⟨fun ⟨g, h, e⟩ => ?_, a⟩, ⟨i, Nat.le_refl _, rfl⟩, fun g h => (b g h).imp fun _ k => ⟨by omega, k.2⟩⟩
    obtain ⟨j, _, e'⟩ := b g h
    cases e.symm.trans e'; omega

theorem holds_run {Γ : Frame} {b : Build α} {Q} (h : Holds Γ b Q) (stage i) (k : ∀ g ∈ (b.run stage i).2, Γ.Fits g.2 → Γ.has g.1 g.2) :
    (∀ g ∈ (b.run stage i).2, Γ.Fits g.2) ∧ Q (b.run stage i).1 := by
  induction h generalizing i with
  | pure q => exact ⟨nofun, q⟩
  | gate f _ ih =>
    have := ih _ (k _ (.head _) f) (i + 1) fun g h => k g (.tail _ h)
    exact ⟨List.forall_mem_cons.2 ⟨f, this.1⟩, this.2⟩

theorem rounds_le {N : Netlist} {t} : N.rounds ≤ t ↔ ∀ g ∈ N, g.2.round < t := by
  induction N with
  | nil => simp [Netlist.rounds]
  | cons g N ih => rw [List.forall_mem_cons, ← ih]; exact Nat.max_le

/-! ## One stage -/

structure Stage where
  P : Program
  stage : Nat
  l : List Instr
  N : Netlist
  last : Nat
  inv : Inv P stage l
  nodup : (N.map (·.1)).Nodup
  new : ∀ g ∈ N, g.1.headD 0 = stage

def wireOf (g : Name × Gate) : Wire := if g.2.masked then .mask g.1 else .result g.1

namespace Stage
variable (S : Stage) {g : Name × Gate} {w : Wire} {n : Name} {t ρ : Nat}

def Spent (ρ : Nat) (n : Name) : Prop := Publishes (products S.l) n ∨ ∃ g ∈ S.N, g.1 = n ∧ g.2.masked = true ∧ g.2.rank < ρ
def Known (t : Nat) (n : Name) : Prop := Publishes (products S.l) n ∨ ∃ g ∈ S.N, g.1 = n ∧ g.2.masked = true ∧ g.2.round < t
def Ready (t : Nat) (w : Wire) : Prop := Defined S.P.inputs S.l w ∨ ∃ g ∈ S.N, wireOf g = w ∧ (g.2.masked = false → g.2.round < t)
def all : List Product := products S.l ++ S.N.map prod
def R (t ρ : Nat) : Quads State := Rel (fun w => S.Ready t w ∧ Clean S.all (S.Spent ρ) w) (S.Known t)

theorem new_name (h : g ∈ S.N) {p} (hp : p ∈ products S.l) : p.name ≠ g.1 := fun e =>
  Nat.ne_of_lt (S.inv.old p hp) (e ▸ S.new g h)
theorem new_pub (h : g ∈ S.N) : ¬ Publishes (products S.l) g.1 := fun ⟨_, a, b, _⟩ => S.new_name h a b
theorem new_wire (h : g ∈ S.N) : ¬ Defined S.P.inputs S.l (wireOf g) := by
  unfold wireOf; split
  · exact fun k => by cases S.inv.clean _ k with | mask k => exact S.new_pub h k
  · exact fun ⟨_, a, b, _⟩ => S.new_name h a b

theorem operands {R : Quads State} {g : Gate} (x : Aff R g.x) (y : Aff R g.y) (a : Aff R g.a) : ∀ l ∈ (g.product n).operands, Aff R l := by
  simp [Product.operands, Gate.product, *]

theorem clean_uses {p : Product} (h : ∀ l ∈ p.operands, Aff (S.R t ρ) l) (w) : p.Uses w → Clean S.all (S.Spent ρ) w :=
  fun ⟨l, a, u⟩ => (of_uses (readsOnly (h l a)) u).2

def frame (s : State) : Frame where
  has n g := (n, g) ∈ S.N ∧ Solved (g.product n) s
  last := S.last
  R := S.R
  s := s
  mono ht hρ := Rel.mono (fun _ k => ⟨k.1.imp_right (·.imp fun _ ⟨a, b, c⟩ => ⟨a, b, fun o => Nat.lt_of_lt_of_le (c o) ht⟩),
    k.2.mono (fun _ => id) fun _ k => k.imp_right (·.imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, Nat.lt_of_lt_of_le d hρ⟩)⟩)
    fun _ k => k.imp_right (·.imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, Nat.lt_of_lt_of_le d ht⟩)
  result {n g _} h o x y a := ⟨aff_wire ⟨.inr ⟨_, h.1, by simp [wireOf, o], fun _ => Nat.lt_succ_self _⟩,
    .result (p := g.product n) (List.mem_append_right _ (List.mem_map_of_mem (f := prod) h.1)) (S.clean_uses (operands x y a))⟩,
    (ite_eq_right (by simp [Gate.product, o])).symm.trans h.2⟩
  masked h o := ⟨aff_wire ⟨.inr ⟨_, h.1, ite_eq_left o, by simp [o]⟩, .mask (.inr ⟨_, h.1, rfl, o, Nat.lt_succ_self _⟩)⟩,
    ⟨fun q => q.2 _ (.inr ⟨_, h.1, rfl, o, Nat.lt_succ_self _⟩)⟩, (ite_eq_left o).symm.trans h.2⟩

structure Fit (g : Name × Gate) : Prop where
  round : g.2.round < S.last
  order : g.2.order < 16
  aff : ∃ ρ, (g.2.masked = true → ρ ≤ g.2.rank) ∧ ∀ l ∈ (prod g).operands, Aff (S.R g.2.round ρ) l

theorem fit {s} (h : (S.frame s).Fits g.2) : S.Fit g := ⟨h.1, h.2, h.3.imp fun _ ⟨k, x, y, a⟩ => ⟨k, operands x y a⟩⟩

theorem Fit.reads {S : Stage} (h : S.Fit g) {x} (hx : x ∈ (prod g).operands) : x.ReadsOnly (S.Ready g.2.round) (S.Known g.2.round) :=
  have ⟨_, _, k⟩ := h.aff; reads_mono (readsOnly (k x hx)) (fun _ => (·.1)) fun _ => id

/-- The instructions write nothing but what belongs to the netlist. -/
structure Inside (body : List Instr) : Prop where
  wire : ∀ w, Made body w → ∃ g ∈ S.N, wireOf g = w
  prod : ∀ p ∈ products body, ∃ g ∈ S.N, prod g = p

theorem Inside.old {S : Stage} {body} (h : S.Inside body) (k : Defined S.P.inputs S.l w) : ¬ Made body w := fun m =>
  have ⟨_, a, e⟩ := h.wire w m; S.new_wire a (e ▸ k)
theorem Inside.oldPub {S : Stage} {body} (h : S.Inside body) (k : Publishes (products S.l) n) : ¬ Publishes (products body) n := by
  rintro ⟨p, hp, rfl, _⟩
  obtain ⟨g, a, rfl⟩ := h.prod p hp
  exact S.new_pub a k

theorem Inside.enter {S : Stage} {body} (h : S.Inside body) (coins masks s) :
    Extends (Rel (Defined S.P.inputs S.l) (Publishes (products S.l))) s (S.R 0 0) (runAll coins masks body s) :=
  extend (fun w k => ⟨⟨.inl k, (S.inv.clean w k).mono (fun _ => List.mem_append_left _) fun _ => .inl⟩, run_val (h.old k)⟩)
    fun _ k => ⟨.inl k, run_pub (h.oldPub k)⟩

/-! ### Round by round -/

def row (t : Nat) : Netlist := (List.range 16).flatMap fun o => S.N.filter fun g => g.2.round = t ∧ g.2.order = o
def layers (ts : List Nat) : List Instr := ts.map fun t => .layer ((S.row t).map prod)
def draws : List Instr := (S.N.filter (·.2.masked)).map fun g => .mask g.1 g.2.field

theorem byRound_eq : byRound S.N = S.draws ++ S.layers (List.range S.N.rounds) := by
  simp only [byRound, draws, layers, row, List.map_flatMap]

theorem mem_row : g ∈ S.row t ↔ g ∈ S.N ∧ g.2.round = t ∧ g.2.order < 16 := by
  simp only [row, List.mem_flatMap, List.mem_filter, List.mem_range]; grind

theorem products_layers (ts) : products (S.layers ts) = (ts.flatMap S.row).map prod := by
  simp only [products, layers, List.flatMap_map, List.map_flatMap, Instr.products]

theorem mem_layers {ts p} : p ∈ products (S.layers ts) ↔ ∃ g ∈ S.N, prod g = p ∧ g.2.round ∈ ts ∧ g.2.order < 16 := by
  simp only [products_layers, List.mem_map, List.mem_flatMap, mem_row]
  exact ⟨fun ⟨g, ⟨_, a, b, c, d⟩, e⟩ => ⟨g, b, e, c ▸ a, d⟩, fun ⟨g, a, b, c, d⟩ => ⟨g, ⟨_, c, a, rfl, d⟩, b⟩⟩

theorem made_layers {ts} (h : Made (S.layers ts) w) : ∃ g ∈ S.N, w = .result g.1 ∧ g.2.masked = false ∧ g.2.round ∈ ts := by
  cases w with
  | result n =>
    obtain ⟨p, hp, rfl, o⟩ := h
    obtain ⟨g, a, rfl, b, _⟩ := S.mem_layers.1 hp
    exact ⟨g, a, rfl, o, b⟩
  | _ => simp [Defined, layers] at h

theorem inside_layers (ts) : S.Inside (S.layers ts) :=
  ⟨fun _ h => (S.made_layers h).imp fun _ ⟨a, b, c, _⟩ => ⟨a, by simp [wireOf, b, c]⟩, fun _ h => (S.mem_layers.1 h).imp fun _ k => ⟨k.1, k.2.1⟩⟩

theorem solved_layers (coins masks s) (hg : g ∈ S.N) (f : S.Fit g) : Solved (prod g) (runAll coins masks (S.layers (List.range S.last)) s) := by
  obtain ⟨b, a, e⟩ := List.append_of_mem (List.mem_range.2 f.round)
  have later := (List.pairwise_cons.1 (List.pairwise_append.1 (e ▸ List.pairwise_lt_range)).2.1).1
  have le {t} (h : t ∈ g.2.round :: a) : ¬ t < g.2.round := by grind
  rw [e, layers, List.map_append, runAll_append]
  refine solved (l := S.layers a) (List.mem_map_of_mem (S.mem_row.2 ⟨hg, rfl, f.order⟩)) (fun q hq e => ?_) (fun q hq e => ?_)
    (fun x hx => reads_mono (f.reads hx) (fun w k (m : Made (S.layers (_ :: a)) w) => ?_)
      fun n k (m : Publishes (products (S.layers (_ :: a))) n) => ?_) fun _ (m : Made (S.layers (_ :: a)) _) => ?_
  · obtain ⟨g', h, rfl⟩ := List.mem_map.1 hq
    rw [unique S.nodup (S.mem_row.1 h).1 hg e]
  · obtain ⟨g', h, rfl, r, _⟩ := S.mem_layers.1 hq
    cases unique S.nodup h hg e
    exact Nat.lt_irrefl _ (later _ r)
  · rcases k with k | ⟨g', h, rfl, r⟩
    · exact (S.inside_layers _).old k m
    obtain ⟨g'', h', e, o, r'⟩ := S.made_layers m
    cases unique S.nodup h h' (by unfold wireOf at e; split at e; cases e; exact Wire.result.inj e)
    exact le r' (r o)
  · rcases k with k | ⟨g', h, rfl, _, r⟩
    · exact (S.inside_layers _).oldPub k m
    obtain ⟨p, hp, e, _⟩ := m
    obtain ⟨g'', h', rfl, r', _⟩ := S.mem_layers.1 hp
    cases unique S.nodup h' h e
    exact le r' r
  · obtain ⟨_, _, e, _⟩ := S.made_layers m; cases e

theorem arranges_byRound (f : ∀ g ∈ S.N, S.Fit g) : Arranges S.N (byRound S.N) := by
  have none : products S.draws = [] := by simp [products, draws, List.flatMap_map, Instr.products]
  have drawn {g} (h : g ∈ S.N) (o : g.2.masked = true) : .mask g.1 g.2.field ∈ S.draws :=
    List.mem_map.2 ⟨g, List.mem_filter.2 ⟨h, o⟩, rfl⟩
  have nd : S.N.Nodup := (List.pairwise_map.1 S.nodup).imp fun h e => h (congrArg _ e)
  have inside : S.Inside (S.draws ++ S.layers (List.range S.N.rounds)) := by
    refine ⟨fun w h => (defined_append.1 h).elim (fun h => ?_) ((S.inside_layers _).wire w), ?_⟩
    · cases w with
      | mask n =>
        obtain ⟨F, h⟩ := h
        obtain ⟨g, hg, e⟩ := List.mem_map.1 h
        have hg := List.mem_filter.1 hg
        exact ⟨g, hg.1, (Instr.mask.inj e).1 ▸ ite_eq_left hg.2⟩
      | result n => simp [Defined, none] at h
      | _ => simp [Defined, draws] at h
    · rw [products_append, none]; exact (S.inside_layers _).prod
  have sorted : ((List.range S.N.rounds).flatMap S.row).Pairwise fun g g' => g ≠ g' ∧ g.2.rank ≤ g'.2.rank := by
    clear f none drawn inside
    refine List.pairwise_flatMap.2 ⟨fun t _ => List.pairwise_flatMap.2 ⟨fun o _ => List.pairwise_filter.2 (nd.imp ?_),
      List.pairwise_lt_range.imp ?_⟩, List.pairwise_lt_range.imp ?_⟩ <;> simp only [mem_row, List.mem_filter, Gate.rank] <;> grind only
  rw [byRound_eq]
  refine arranges_iff.2 ⟨⟨_, (List.perm_ext_iff_of_nodup (sorted.imp (·.1)) nd).2 fun g => ?_, ?_, (sorted.imp (·.2)).filter _⟩,
    each_append.2 ⟨each_map.2 fun b g a e => ?_, each_map.2 (each_range (fun t p hp => ?_) _)⟩⟩
  · simp only [List.mem_flatMap, mem_row, List.mem_range]
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, rounds_le.1 (Nat.le_refl _) g h, h, rfl, (f g h).order⟩⟩
  · rw [products_append, none, products_layers]; rfl
  · have h := List.mem_filter.1 (show g ∈ S.N.filter (·.2.masked) by simp [e])
    refine ⟨⟨g.2, h.1, h.2, rfl⟩, fun k => ?_⟩
    obtain ⟨g', k, e'⟩ := List.mem_map.1 k
    have ne := (List.pairwise_map.1 S.nodup).filter fun g : Name × Gate => g.2.masked
    rw [e] at ne
    exact (List.pairwise_append.1 ne).2.2 g' k g (.head _) (Instr.mask.inj e').1
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h, rfl, _⟩ := S.mem_row.1 hg
    have early {g'} (h : g' ∈ S.N) (r : g'.2.round < g.2.round) : prod g' ∈ products (S.draws ++ S.layers (List.range g.2.round)) := by
      rw [products_append]; exact List.mem_append_right _ (S.mem_layers.2 ⟨g', h, rfl, List.mem_range.2 r, (f _ h).order⟩)
    refine ⟨fun o => List.mem_append_left _ (drawn h o), fun x hx => reads_mono ((f g h).reads hx) ?_ ?_⟩
    · rintro w (k | ⟨g', h, rfl, r⟩) m
      · exact (inside.old k m).elim
      unfold wireOf; cases o : g'.2.masked
      · exact ⟨_, early h (r o), rfl, o⟩
      · exact ⟨_, List.mem_append_left _ (drawn h o)⟩
    · rintro n (k | ⟨g', h, rfl, o, r⟩) m
      · exact (inside.oldPub k m).elim
      exact ⟨_, early h r, rfl, o⟩

/-! ### Any arrangement -/
section
variable {S} {body : List Instr} (A : Arranges S.N body)
include A

theorem mem_body {p} : p ∈ products body ↔ ∃ g ∈ S.N, prod g = p := by
  obtain ⟨M, h, e, _⟩ := A.same
  simp only [e, List.mem_map, h.mem_iff]

theorem step_of {i} (h : i ∈ body) : ∃ b, (∀ j ∈ b, j ∈ body) ∧ Step S.N body b i := by
  obtain ⟨b, a, e⟩ := List.append_of_mem h
  exact ⟨b, fun _ k => e ▸ List.mem_append_left _ k, (arranges_iff.1 A).2 b i a e⟩

theorem inside : S.Inside body := by
  refine ⟨fun w h => ?_, fun _ => (mem_body A).1⟩
  cases w with
  | input => cases h
  | coin j => obtain ⟨_, _, k⟩ := step_of A h; cases k
  | mask n => obtain ⟨F, h⟩ := h; obtain ⟨_, _, ⟨g, h, o, _⟩, _⟩ := step_of A h; exact ⟨_, h, ite_eq_left o⟩
  | result n =>
    obtain ⟨p, hp, rfl, o⟩ := h
    obtain ⟨g, h, rfl⟩ := (mem_body A).1 hp
    exact ⟨g, h, ite_eq_right (Bool.ne_true_of_eq_false o)⟩

theorem ready (r : S.Ready t w) : Defined S.P.inputs S.l w ∨ Made body w := r.imp_right <| by
  rintro ⟨g, h, rfl, _⟩
  have hp := (mem_body A).2 ⟨g, h, rfl⟩
  unfold wireOf; cases o : g.2.masked
  · exact ⟨_, hp, rfl, o⟩
  obtain ⟨ps, h, hp⟩ := mem_products.1 hp
  obtain ⟨b, sub, k⟩ := step_of A h
  exact ⟨_, sub _ ((k _ hp).1 o)⟩

theorem known (h : S.Known t n) : Publishes (products S.l) n ∨ Publishes (products body) n :=
  h.imp_right fun ⟨g, h, e, o, _⟩ => ⟨_, (mem_body A).2 ⟨g, h, rfl⟩, e, o⟩

theorem leave (s) : Extends (S.R t ρ) s (Rel (Defined S.P.inputs (S.l ++ body)) (Publishes (products (S.l ++ body)))) s :=
  extend (fun _ k => ⟨defined_append.2 (ready A k.1), rfl⟩) fun _ k => ⟨products_append ▸ publishes_append.2 (known A k), rfl⟩

theorem allowed (f : ∀ g ∈ S.N, S.Fit g) : Each (Instr.Allowed S.P.inputs S.P.coins) (S.l ++ body) := by
  refine each_append.2 ⟨S.inv.allowed, fun b i a e => ?_⟩
  have k := (arranges_iff.1 A).2 b i a e
  cases i with
  | mask n F =>
    obtain ⟨⟨g, h, o, rfl⟩, k⟩ := k
    refine fun d => (defined_append.1 d).elim (by simpa [wireOf, o] using S.new_wire h) fun ⟨F, d⟩ => ?_
    obtain ⟨_, _, ⟨g', h', _, rfl⟩, _⟩ := step_of A (i := .mask n F) (e ▸ List.mem_append_left _ d)
    cases unique S.nodup h h' rfl; exact k d
  | layer ps =>
    refine fun p hp => ⟨fun x hx => ?_, fun o => List.mem_append_right _ ((k p hp).1 o)⟩
    obtain ⟨g, h, rfl⟩ := (mem_body A).1 (mem_products.2 ⟨ps, by simp [e], hp⟩)
    obtain ⟨_, _, aff⟩ := (f g h).aff
    exact ⟨affine (aff x hx), reads_mono (reads_both ((f g h).reads hx) ((k _ hp).2 x hx))
      (fun _ k => defined_append.2 ((ready A k.1).imp_right k.2))
      fun _ k => products_append ▸ publishes_append.2 ((known A k.1).imp_right k.2)⟩
  | check => trivial
  | _ => cases k

theorem next (f : ∀ g ∈ S.N, S.Fit g) (checked : unchecked (S.l ++ body) = []) : Inv S.P (S.stage + 1) (S.l ++ body) := by
  have ⟨⟨M, perm, e, sorted⟩, _⟩ := arranges_iff.1 A
  have sub (p) (h : p ∈ S.all) : p ∈ products S.l ++ products body :=
    List.mem_append.2 ((List.mem_append.1 h).imp_right fun h => (mem_body A).2 (List.mem_map.1 h))
  have spent {ρ} (n) (h : S.Spent ρ n) : Publishes (products S.l ++ products body) n :=
    publishes_append.2 (h.imp_right fun ⟨g, h, e, o, _⟩ => ⟨_, (mem_body A).2 ⟨g, h, rfl⟩, e, o⟩)
  refine ⟨allowed A f, ?_, ?_, ?_, ?_, checked⟩ <;> rw [products_append]
  · rw [List.map_append, e, List.map_map]
    refine List.nodup_append.2 ⟨S.inv.names, (perm.map _).nodup_iff.2 S.nodup, ?_⟩
    simp only [List.forall_mem_map]
    exact fun p hp g h => S.new_name (perm.mem_iff.1 h) hp
  · refine fun p h => (List.mem_append.1 h).elim (fun h => Nat.lt_succ_of_lt (S.inv.old p h)) fun h => ?_
    obtain ⟨g, hg, rfl⟩ := (mem_body A).1 h
    exact Nat.lt_succ_of_le (Nat.le_of_eq (S.new g hg))
  · rw [e] at sub ⊢
    refine each_append.2 ⟨S.inv.masks.imp fun _ _ h o w u => (h o w u).mono (fun _ => List.mem_append_left _) fun _ => id,
      each_map.2 fun b g a eM o w u => ?_⟩
    obtain ⟨ρ, le, aff⟩ := (f g (perm.mem_iff.1 (by simp [eM]))).aff
    refine (S.clean_uses aff w u).mono sub fun n k => publishes_append.2 (k.imp_right fun ⟨g', h, e, o', r⟩ =>
      ⟨prod g', List.mem_map_of_mem ?_, e, o'⟩)
    have le := le o
    rw [← perm.mem_iff, eM, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact h
    · omega
    rw [List.pairwise_filter, eM] at sorted
    have := (List.pairwise_cons.1 (List.pairwise_append.1 sorted).2.1).1 g' h o o'
    omega
  · refine fun w d => (defined_append.1 d).elim (fun h => (S.inv.clean w h).mono (fun _ => List.mem_append_left _)
      fun _ h => publishes_append.2 (.inl h)) fun m => ?_
    obtain ⟨g, h, rfl⟩ := (inside A).wire w m
    obtain ⟨ρ, _, aff⟩ := (f g h).aff
    unfold wireOf; split
    next o => exact .mask (spent _ (.inr ⟨g, h, rfl, o, Nat.lt_succ_self _⟩))
    next => exact (Clean.result (List.mem_append_right _ (List.mem_map_of_mem h)) (S.clean_uses aff)).mono sub spent
end

end Stage
end Faest.Rep3.Sched
