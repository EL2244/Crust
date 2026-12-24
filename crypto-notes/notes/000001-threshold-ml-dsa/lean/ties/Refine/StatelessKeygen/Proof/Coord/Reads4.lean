import Refine.StatelessKeygen.Proof.Coord.Reads2
import Refine.StatelessKeygen.Proof.Write
/-! # Requests on the products, and the next step of a party -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP ControlFlow
open Refine.Stateless (Words64 str8 ascii)
variable [Outside]

/-- A step that can be written, in at most 2^45 bytes. -/
def Wide (s : keygen.wire.Request) : Prop := LowStep s ∧ (toStep s).bytes.length ≤ 2 ^ 45
theorem Wide.of_good {s} (h : GoodStep s) : Wide s := ⟨h.low, (step_le h).trans (by norm_num)⟩

theorem any_branch {α : Type} {p : Prop} [Decidable p] {x y : Result α} {P : α → Prop} (hx : x ⦃ P ⦄) (hy : y ⦃ P ⦄) :
    (if p then x else y) ⦃ P ⦄ := by split <;> assumption
theorem then_any {α β : Type} {m : Result α} {f : α → Result β} {P : β → Prop} (hm : m ⦃ _ => True ⦄) (hf : ∀ a, f a ⦃ P ⦄) :
    (m >>= f) ⦃ P ⦄ := spec_bind hm fun a _ => hf a
theorem returns_of {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : m ⦃ _ => True ⦄ := spec_mono h fun _ _ => trivial
theorem cell_returns {T : Type} {N : Usize} (a : Std.Array T N) {i : Usize} (h : i.val < N.val) : Array.index_usize a i ⦃ _ => True ⦄ := by
  step*
theorem ok_returns {α : Type} (a : α) : ok a ⦃ _ => True ⦄ := (spec_ok _).2 trivial
theorem no_ask : (ok none : Result (Option Ask)) ⦃ a => ∀ x ∈ a, GoodAsk x ⦄ := (spec_ok _).2 nofun
theorem an_ask {a : Ask} (h : GoodAsk a) : (ok (some a) : Result (Option Ask)) ⦃ a => ∀ x ∈ a, GoodAsk x ⦄ :=
  (spec_ok _).2 (by rintro _ ⟨⟩; exact h)

variable {B : ℕ} (c : Coordinator)

theorem opening_loop (a) (j s : Usize) (v : RustVectors) (t) (hj : j.val < 4) (hs : s.val < 2) :
    circuit.Coordinator.opening_request_loop ⟨0#usize, params.PARTIES⟩ a j s v t none ⦃ _ o =>
      GoodVectors v → ∀ x ∈ o, x.1.val < 4 ∧ GoodVector x.2 ⦄ := by
  unfold circuit.Coordinator.opening_request_loop
  refine turns _ (fun _ (y : _ × Option (Usize × alloc.vec.Vec U32)) => GoodVectors v → ∀ x ∈ y.2, x.1.val < 4 ∧ GoodVector x.2)
    _ _ _ _ four_le (by simp) ?_ ?_
  · rintro k it it' ⟨t, o⟩ hi e h
    have hi := lt_four hi
    simp only [circuit.Coordinator.opening_request_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have m := mem_at v k.val (by simpa using hi)
    rw [← ex] at m
    rcases x with _ | ⟨y, z⟩ <;> step*
    intro g x hx
    cases hx
    exact ⟨hi, by simpa [*] using g _ m _ rfl⟩
  · rintro it it' ⟨t, o⟩ e h
    simp only [circuit.Coordinator.opening_request_loop.body, e, bind_tc_ok]
    step*
@[step] theorem opening_request_total (j s : Usize) (hj : j.val < 4) (hs : s.val < 2) :
    circuit.Coordinator.opening_request c j s ⦃ r => GoodCircuit c.circuit → ∀ x ∈ r, GoodStep x ⦄ := by
  unfold circuit.Coordinator.opening_request
  split
  all_goals
    simp only [bind_tc_ok]
    step with opening_loop _ j s _ _ hj hs as ⟨t, o, h⟩
    rcases o with _ | x
    · simp
    · simp only [spec_ok]
      rintro g _ ⟨⟩
      first | exact h g.vectors.1 x rfl | exact h g.vectors.2 x rfl
@[step] theorem ends_request_spec (j : Usize) (hj : j.val < 4) (h : GoodCircuit c.circuit) :
    circuit.Coordinator.ends_request c j ⦃ r => GoodStep r ⦄ := by
  unfold circuit.Coordinator.ends_request circuit.Coordinator.ends_request_loop
  have := usize_big
  refine spec_bind (turns _ (fun k l => l.val.length ≤ k ∧ ∀ x ∈ l.val, x.1.val < 4 ∧ GoodProof x.2.1 ∧
      ∀ s ∈ x.2.2.2, s.val.length = 3309) (fun l => GoodStep (.Ends l)) _ _ _ four_le (by simp) ?_ ?_) fun l hl => by simpa using hl
  · intro k it it' l hi e hl
    have hi := lt_four hi
    simp only [circuit.Coordinator.ends_request_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have m := h.check.proofs _ (mem_at c.circuit.check.proofs k.val (by simpa using hi))
    have s := h.check.sigs _ (mem_at c.circuit.check.sigs k.val (by simpa using hi))
    rw [← ex] at m
    rcases x with _ | ⟨y, z⟩ <;> step*
    refine ⟨by simp_all, fun x hx => ?_⟩
    rw [proofs1_post, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hl.2 x hx
    · exact ⟨hi, by simpa [*] using m _ rfl, by simpa [*] using s⟩
  · intro it it' l e hl
    simp only [circuit.Coordinator.ends_request_loop.body, e, bind_tc_ok]
    step*
    exact ⟨parties ▸ hl.1, hl.2⟩
@[step] theorem cubes_request_spec (j : Usize) (hj : j.val < 4) (h : GoodCircuit c.circuit) (g : GoodSigned c.chosen.commits) :
    circuit.Coordinator.cubes_request c j ⦃ r => GoodStep r ⦄ := by
  unfold circuit.Coordinator.cubes_request circuit.Coordinator.cubes_request_loop
  have := usize_big
  refine spec_bind (turns _ (fun k l => l.val.length ≤ k ∧ ∀ x ∈ l.val, x.1.val < 4 ∧ GoodVector x.2.1)
    (fun y => y.1 = c ∧ y.2.val.length ≤ 4 ∧ ∀ x ∈ y.2.val, x.1.val < 4 ∧ GoodVector x.2.1) _ _ _ four_le (by simp) ?_ ?_) ?_
  · intro k it it' l hi e hl
    have hi := lt_four hi
    simp only [circuit.Coordinator.cubes_request_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have m := h.check.ends _ (mem_at c.circuit.check.ends k.val (by simpa using hi))
    rw [← ex] at m
    rcases x with _ | ⟨y, z⟩ <;> step*
    refine ⟨by simp_all, fun x hx => ?_⟩
    rw [ends1_post, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hl.2 x hx
    · exact ⟨hi, by simpa [*] using m _ rfl⟩
  · intro it it' l e hl
    simp only [circuit.Coordinator.cubes_request_loop.body, e, bind_tc_ok]
    step*
    exact ⟨parties ▸ hl.1, hl.2⟩
  · rintro ⟨_, l⟩ ⟨rfl, hl⟩
    simp only [commits, bind_tc_ok]
    step*
    exact ⟨by assumption, hl⟩
@[step] theorem next_step_spec (j : Usize) (hj : j.val < 4) : Coordinator.next_step c j ⦃ a => ∀ x ∈ a, GoodAsk x ⦄ := by
  have hj' : j.val < (4#usize).val := hj
  have h0 : (0#usize).val < (2#usize).val := by simp
  have h1 : (1#usize).val < (2#usize).val := by simp
  have empty {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v ⦃ _ => True ⦄ := by step*
  have points0 := points_due_spec c 0#usize j h0 hj
  have points1 := points_due_spec c 1#usize j h1 hj
  have opening := returns_of (opening_request_total c j 1#usize hj h1)
  have finals := returns_of (signers_spec c.circuit.finals)
  have commits' := returns_of (signers_spec c.chosen.commits)
  have waits := waits_spec c j hj
  have proofs := all_proofs_spec c
  have three : keygen.seeds.COMMITS ⦃ _ => True ⦄ := by simp
  unfold Coordinator.next_step
  repeat' first
    | with_reducible refine any_branch ?_ ?_
    | with_reducible refine then_any ?_ fun _ => ?_
    | with_reducible exact ok_returns _
    | with_reducible exact no_ask
    | exact an_ask trivial
    | with_reducible exact cell_returns _ hj'
    | with_reducible exact cell_returns _ h0
    | with_reducible exact cell_returns _ h1
    | with_reducible exact empty _
    | with_reducible assumption
    | split
@[step] theorem late_spec (j : Usize) (hj : j.val < 4) : circuit.Coordinator.late c j ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.late
  step as ⟨o, ho⟩
  have : GoodAsk .Sign := trivial
  rcases o with _ | a
  · step*
  · have := ho a rfl
    step*
@[step] theorem has_bytes_spec (j : Usize) (b : Bool) (hj : j.val < 4) : circuit.Coordinator.has_bytes c j b ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.has_bytes
  step*
@[step] theorem may_enter_spec (j : Usize) (b : Bool) (hj : j.val < 4) : circuit.Coordinator.may_enter c j b ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.may_enter
  step*
theorem misses_without_spec (l : Usize) (b : Bool) (h : ∀ x ∈ c.misses.val, x.val ≤ B) (hB : B < 2 ^ 32) (w : Words64) :
    circuit.Coordinator.misses_without c l b ⦃ _ => True ⦄ := by
  have big := big64 w
  unfold circuit.Coordinator.misses_without circuit.Coordinator.misses_without_loop0
  refine then_any (turns _ (fun k (y : Bool × Usize) => y.2.val ≤ k * B) _ _ _ _ four_le (by simp) ?_ ?_) ?_
  · rintro k it it' ⟨x, n⟩ hi e hn
    have hi := lt_four hi
    have m := h _ (mem_at c.misses k.val (by simpa using hi))
    have : k.val * B ≤ 3 * B := Nat.mul_le_mul_right _ (by omega)
    have inner (y : Bool) : circuit.Coordinator.misses_without_loop0_loop0 ⟨0#usize, k⟩ c.ids c.pi c.key c.secret c.coordinators
        c.stage c.paused c.asked c.sent c.sent_whole c.replies c.shown c.shown_version c.marks_due c.took_over c.marks c.named
        c.open c.whole c.misses c.fails c.level c.best c.moved c.idle c.lambda c.dealt c.chosen c.circuit c.ending c.rounds
        c.refusals c.stamps c.counts l b y k ⦃ _ => True ⦄ := by
      unfold circuit.Coordinator.misses_without_loop0_loop0
      refine returns _ _ _ _ (by simp) ?_ ?_
      · intro t it it' s ht e
        have : t.val < 4 := by omega
        simp only [circuit.Coordinator.misses_without_loop0_loop0.body, e, bind_tc_ok]
        step*
      · intro it it' s e
        simp only [circuit.Coordinator.misses_without_loop0_loop0.body, e, bind_tc_ok]
        step*
    dsimp only at hn
    simp only [circuit.Coordinator.misses_without_loop0.body, e, bind_tc_ok]
    rw [Nat.succ_mul]
    refine any_branch ?_ ?_
    · refine then_any (any_branch (may_enter_spec c k b hi) (ok_returns _)) fun y => ?_
      step as ⟨i, ei⟩
      step as ⟨s, es⟩
      exact then_any (inner y) fun _ => (spec_ok _).2 ⟨rfl, by scalar_tac⟩
    · exact (spec_ok _).2 ⟨rfl, by dsimp only; omega⟩
  · rintro it it' ⟨x, n⟩ e _
    simp only [circuit.Coordinator.misses_without_loop0.body, e, bind_tc_ok]
    step*
  · rintro ⟨x, n⟩
    exact any_branch (ok_returns _) (ok_returns _)
@[step] theorem choose_spec (b : Bool) (h : ∀ x ∈ c.misses.val, x.val ≤ B) (hB : B < 2 ^ 32) (w : Words64) :
    circuit.Coordinator.choose c b ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.choose circuit.Coordinator.choose_loop
  refine then_any (misses_without_spec c _ b h hB w) fun o => ?_
  simp only [options_eq, bind_tc_ok]
  refine any_branch (ok_returns _) (spec_bind (turns _ (fun _ (y : Option Usize × Usize) => ∀ x ∈ y.1, x.val < 4)
    (fun y => ∀ x ∈ y, x.val < 4) _ _ _ four_le (by simp) ?_ ?_) fun y hy => ?_)
  · rintro k it it' ⟨x, n⟩ hi e hx
    have hi := lt_four hi
    simp only [circuit.Coordinator.choose_loop.body, e, bind_tc_ok]
    refine then_any (misses_without_spec c _ b h hB w) fun o => ?_
    cases o <;> step*
  · rintro it it' ⟨x, n⟩ e hx
    simp only [circuit.Coordinator.choose_loop.body, e, bind_tc_ok]
    step*
  · rcases y with _ | x
    · exact ok_returns _
    · have := hy x rfl
      step*
@[step] theorem stuck_spec (r m : Usize) (b : Bool) (hr : r.val < 2) (hm : m.val < 4) :
    circuit.Coordinator.stuck c r m b ⦃ _ => True ⦄ := by
  have hm' : m.val < (4#usize).val := hm
  have hr' : r.val < (2#usize).val := hr
  have h0 : (0#usize).val < (2#usize).val := by simp
  have h1 : (1#usize).val < (2#usize).val := by simp
  unfold circuit.Coordinator.stuck
  refine then_any (cell_returns _ hm') fun _ => then_any (cell_returns _ hm') fun _ => then_any ?_ fun (_, _) => then_any (cell_returns _ hm') fun _ => ?_
  all_goals repeat' first
    | with_reducible refine any_branch ?_ ?_
    | with_reducible refine then_any ?_ fun _ => ?_
    | with_reducible exact ok_returns _
    | with_reducible exact cell_returns _ hm'
    | with_reducible exact cell_returns _ hr'
    | with_reducible exact cell_returns _ h0
    | with_reducible exact cell_returns _ h1
    | with_reducible exact late_spec _ m hm
    | with_reducible exact held_up_spec _ m hm
    | with_reducible exact points_due_spec _ r m hr hm
    | with_reducible exact signature_due_spec _ m hm
    | with_reducible exact returns_of (member_spec ..)
    | dsimp only
theorem ask_eq (a b : Option Ask) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq Ask.Insts.CoreCmpPartialEqAsk a b ⦃ _ => True ⦄ := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, spec_ok]
  simp only [Ask.Insts.CoreCmpPartialEqAsk.eq]
  refine any_branch ?_ (ok_returns _)
  cases a <;> cases b <;> first | exact ok_returns _ | exact then_any (ok_returns _) fun _ => any_branch (ok_returns _) (ok_returns _)
/-- A list of at most n asks. -/
def Asks (n : ℕ) (l : alloc.vec.Vec Ask) : Prop := l.val.length ≤ n ∧ ∀ x ∈ l.val, GoodAsk x
theorem Asks.more {n l} (h : Asks n l) : Asks (n + 1) l := ⟨h.1.trans n.le_succ, h.2⟩
theorem Asks.push {n l a} (h : Asks n l) (ha : GoodAsk a) (hn : n ≤ 100) : alloc.vec.Vec.push l a ⦃ r => Asks (n + 1) r ⦄ := by
  have := usize_big
  have := h.1
  step as ⟨r, e⟩
  exact ⟨by simp [e, h.1], fun x hx => by
    rw [e, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (h.2 x) (· ▸ ha)⟩
theorem Asks.maybe {n l a} {p : Prop} [Decidable p] (h : Asks n l) (ha : GoodAsk a) (hn : n ≤ 100) :
    (if p then alloc.vec.Vec.push l a else ok l) ⦃ r => Asks (n + 1) r ⦄ := any_branch (h.push ha hn) ((spec_ok _).2 h.more)
theorem forwards_loop (j : Usize) (hj : j.val < 4) (l) (h : Asks 3 l) :
    Coordinator.choices_loop0 ⟨0#usize, params.PARTIES⟩ c j l ⦃ c' r => c = c' ∧ Asks 7 r ⦄ := by
  unfold Coordinator.choices_loop0
  refine turns _ (fun k l => Asks (3 + k) l) _ _ _ _ four_le h ?_ ?_
  · intro k it it' l hi e hl
    have hi := lt_four hi
    have := hl.more
    have push := hl.push (a := .Forward k) hi (by omega)
    simp only [Coordinator.choices_loop0.body, e, bind_tc_ok]
    step
    split
    · step
      split
      · step
        split
        · step with push
          assumption
        · step*
      · step*
    · step*
  · intro it it' l e hl
    simp only [Coordinator.choices_loop0.body, e, bind_tc_ok]
    step*
    simpa [parties] using hl
theorem again_loop (j : Usize) (hj : j.val < 4) (l) (h : Asks 8 l) (steps levels) (hs : ∀ x ∈ steps.val, GoodAsk x) :
    Coordinator.choices_loop1 ⟨0#usize, 3#usize⟩ c j l steps levels ⦃ c' r => c = c' ∧ Asks 11 r ⦄ := by
  unfold Coordinator.choices_loop1
  refine turns _ (fun k (y : Coordinator × alloc.vec.Vec Ask) => c = y.1 ∧ Asks (8 + k) y.2) _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro k it it' ⟨c', l⟩ hi e ⟨ec, hl⟩
    have hi : k.val < 3 := hi
    dsimp only at ec hl
    subst ec
    have more := hl.more
    have push := hl.push (hs _ (mem_at steps k.val (by simpa using hi))) (by omega)
    simp only [Coordinator.choices_loop1.body, e, bind_tc_ok]
    step
    refine spec_bind (Pₘ := fun y => c = y.1 ∧ it' = y.2.1) (any_branch (spec_bind (Pₘ := fun y => c = y.1)
      (any_branch ((spec_ok _).2 rfl) (then_any (cell_returns _ hj) fun _ => (spec_ok _).2 rfl)) fun (_, _) h => (spec_ok _).2 ⟨h, rfl⟩)
      ((spec_ok _).2 ⟨rfl, rfl⟩)) ?_
    rintro ⟨_, _, held⟩ ⟨rfl, rfl⟩
    step
    step
    split
    · step
      step
      split
      · split
        · step*
        · step as ⟨x, ex⟩
          subst ex
          step with push
          assumption
      · step*
    · step*
  · rintro it it' ⟨_, l⟩ e hl
    simp only [Coordinator.choices_loop1.body, e, bind_tc_ok]
    step*
@[step] theorem choices_spec (j : Usize) (hj : j.val < 4) (h : ∀ a ∈ c.fails.val, ∀ x ∈ a.val, x.val ≤ B) (hB : B < 2 ^ 32)
    (w : Words64) : Coordinator.choices c j ⦃ l => ∀ x ∈ l.val, GoodAsk x ⦄ := by
  have big := big64 w
  have nil : Asks 0 (alloc.vec.Vec.new Ask) := ⟨by simp, by simp⟩
  unfold Coordinator.choices
  step as ⟨s, hs⟩
  refine then_any (ask_eq ..) fun b => spec_bind (Pₘ := fun y => c = y.1) (by step*) ?_
  rintro ⟨_, early⟩ rfl
  refine spec_bind (Pₘ := fun y => Asks 1 y.1) ?_ ?_
  · rcases s with _ | s
    · exact (spec_ok _).2 nil.more
    · exact spec_bind (any_branch ((spec_ok _).2 nil.more) (nil.push (hs s rfl) (by omega))) fun _ h => (spec_ok _).2 h
  rintro ⟨l, early⟩ hl
  refine then_any (signature_due_spec _ j hj) fun _ => spec_bind (hl.maybe trivial (by omega)) fun l hl => ?_
  refine then_any (owes_deal_spec _ j hj) fun _ => spec_bind (hl.maybe trivial (by omega)) fun l hl => ?_
  refine spec_bind (forwards_loop _ j hj l hl) ?_
  rintro ⟨_, l⟩ ⟨rfl, hl⟩
  refine spec_bind (Pₘ := fun y => c = y.1 ∧ Asks 8 y.2) (any_branch ?_ ?_) ?_
  · exact spec_bind (hl.push trivial (by omega)) fun _ h => (spec_ok _).2 ⟨rfl, h⟩
  · refine then_any (cell_returns _ hj) fun _ => spec_bind (Pₘ := fun y => c.dealt = y.1 ∧ Asks 8 y.2) (any_branch ?_ ?_) ?_
    · exact then_any (cell_returns _ hj) fun _ => spec_bind (hl.maybe trivial (by omega)) fun _ h => (spec_ok _).2 ⟨rfl, h⟩
    · exact (spec_ok _).2 ⟨rfl, hl.more⟩
    · rintro ⟨_, l⟩ ⟨rfl, h⟩
      exact (spec_ok _).2 ⟨rfl, h⟩
  rintro ⟨_, l⟩ ⟨rfl, hl⟩
  refine spec_bind (again_loop _ j hj l hl _ _ (by simp [Array.make, GoodAsk])) ?_
  rintro ⟨_, l⟩ ⟨rfl, hl⟩
  refine then_any ?_ fun (_, _) => any_branch (any_branch (then_any (returns_of (signers_spec _)) fun _ =>
    spec_mono (hl.maybe trivial (by omega)) fun _ h => h.2) ((spec_ok _).2 hl.2)) ((spec_ok _).2 hl.2)
  rcases s with _ | s
  · exact ok_returns _
  · have := hs s rfl
    have : GoodAsk .Marks := trivial
    have row := h _ (mem_at c.fails j.val (by simpa using hj))
    step*
    all_goals
      have : i3.val ≤ B := row _ (by simp [*])
      scalar_tac
@[step] theorem run_ask_spec (j : Usize) (hj : j.val < 4) (h : Shape B c) (hB : B < 2 ^ 32) (w : Words64) :
    Coordinator.run_ask c j ⦃ a => ∀ x ∈ a, GoodAsk x ⦄ := by
  unfold Coordinator.run_ask Coordinator.run_ask_loop
  refine then_any (cell_returns _ hj) fun _ => any_branch (an_ask trivial) (then_any (cell_returns _ hj) fun _ => any_branch (an_ask trivial)
    (then_any (cell_returns _ hj) fun _ => any_branch (an_ask trivial) (then_any (cell_returns _ hj) fun _ => any_branch
      (then_any (owes_deal_spec _ j hj) fun _ => any_branch (an_ask trivial) no_ask)
      (spec_bind (choices_spec c j hj h.fails hB w) fun l hl => ?_))))
  refine turns _ (fun _ (y : Option Ask × Usize) => ∀ x ∈ y.1, GoodAsk x) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨b, n⟩ hi e hb
    have hi : k.val < l.val.length := by simpa using hi
    have good := hl _ (List.getElem_mem hi)
    simp only [Coordinator.run_ask_loop.body, e, bind_tc_ok]
    step
    step as ⟨a, ea⟩
    subst ea
    step*
  · rintro it it' ⟨b, n⟩ e hb
    simp only [Coordinator.run_ask_loop.body, e, bind_tc_ok]
    step*
@[step] theorem ask_for_spec (j : Usize) (hj : j.val < 4) (h : Shape B c) (hB : B < 2 ^ 32) (w : Words64) :
    Coordinator.ask_for c j ⦃ a => ∀ x ∈ a, GoodAsk x ⦄ := by
  unfold Coordinator.ask_for
  simp only [options_eq, bind_tc_ok]
  refine then_any (cell_returns _ hj) fun _ => any_branch no_ask ?_
  split
  · exact run_ask_spec c j hj h hB w
  · exact no_ask
  · exact tags_ask_spec c j h.ending
  · exact any_branch (an_ask trivial) (then_any (cell_returns _ hj) fun _ => any_branch (an_ask trivial) no_ask)
  · exact then_any (owes_deal_spec c j hj) fun _ => any_branch (an_ask trivial) no_ask
  · exact repair_forward_ask_spec c j hj h.ending
  · exact any_branch (an_ask trivial) no_ask
  · exact then_any (returns_of (pair_item_spec c j hj h.ending)) fun _ => any_branch (an_ask trivial) no_ask
  · exact no_ask
  · exact no_ask

end Refine.StatelessKeygen.Coord
