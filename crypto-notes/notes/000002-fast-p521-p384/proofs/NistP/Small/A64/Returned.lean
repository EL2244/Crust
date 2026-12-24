import NistP.Small.A64.Settled
import NistP.Small.A64.Writers
import NistP.Small.Check.ReturnA64
/-! # The way to the return, and the stack after the run that reads the digest -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
variable {env : Env} {p pq : Program} {C : Curve} {R : C.S} {X : Format C.p} {U : Setup} {d : Done}

/-- Where a trap lies at instruction a, the call reaches it with the return address in x30 and the stack pointer of the caller; if lap, also with out on in0 or in1. -/
def Arrives (env : Env) (pc : Program) (a : ℕ) (g : Call) (dit : W) (lap : Bool) : Prop :=
  ∃ c f, (if lap then ValidOver env pc c (pc.data.length + 6) [pc.data.length + 4, pc.data.length + 5] f else Isa.Valid env pc c f fun _ => True) ∧ g.opens (aapcs dit) pc.data.length c ∧
    c.exit = .code a ∧ (Place.reg (xLoc 30), Val.inp g.nArg) ∈ c.post ∧ (Place.reg spLoc, Val.ptr pc.data.length (.ofNat 64 g.stack)) ∈ c.post

/-- The call returns, and what it has computed or read stays only in T2, the status and the registers that calls on secrets clear. -/
def Stacks (env : Env) (p : Program) (g : Call) (dit : W) : Prop :=
  ∃ c f, Isa.Valid env p c f (fun _ => True) ∧ g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ keeps dit c ∧ stacked g p.data.length c

theorem arrives_sound {pc} (hl : Loaded env pc) {F : Calls} (hp : ∀ i x, F.pre i x) (G : d.Good X (ideal C R) F env pc) {lap x g dit} (h : arrives pc p d lap x g dit) : Arrives env pc (authAt p) g dit lap := by
  unfold arrives at h
  obtain ⟨n, h⟩ := foundOk_elim h
  obtain ⟨⟨c, f⟩, w, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨calls, e⟩, a⟩, b⟩ := h
  refine ⟨full g (aapcs dit) pc.data.length c, f.eval F, ?_⟩
  have hu (u) (hu : u ∈ d.uses.reverse) := G.uses u (List.mem_reverse.1 hu)
  split at w <;> rename_i s
  · have v := check2_sound hl w hu (calls_pre hp calls)
    simp only [check2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at w
    obtain ⟨_, -, _, -, _, -, _, -, _, ef, -, rfl⟩ := w
    obtain ⟨p1, p2, o⟩ := opens_full (shape ef)
    exact ⟨by rw [if_pos s]; exact over_full p1 p2 v, o, e, lookup_mem a, lookup_mem b⟩
  · obtain ⟨p1, p2, o⟩ := opens_full (n := 0) (uses := d.uses.reverse) (check_shape w)
    exact ⟨by rw [if_neg s]; exact valid_full p1 p2 ((check_sound hl w hu).mono (fun y _ => calls_pre hp calls y) fun _ _ => rfl), o, e, lookup_mem a, lookup_mem b⟩

theorem Arrives.keeping {pc a dit o l} {g : Call} (h : Arrives env pc a { g with keeps := l } dit o) : Arrives env pc a g dit o := h

theorem stacks_sound (hl : Loaded env p) {F : Calls} (hp : ∀ i x, F.pre i x) (G : d.Good X (ideal C R) F env p) {x g dit} (h : stacksOk p d x g dit) : Stacks env p g dit := by
  unfold stacksOk at h
  obtain ⟨n, h⟩ := foundOk_elim h
  obtain ⟨⟨c, f⟩, w, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨calls, r⟩, k⟩, b⟩ := h
  obtain ⟨p1, p2, o⟩ := opens_full (n := 0) (uses := d.uses.reverse) (check_shape w)
  exact ⟨full g (aapcs dit) p.data.length c, f.eval F, valid_full p1 p2 ((check_sound hl w fun u hu => G.uses u (List.mem_reverse.1 hu)).mono (fun y _ => calls_pre hp calls y) fun _ _ => rfl), o, r, k, b⟩

/-- On any program q with the same quiet instructions. -/
theorem arrivePasses_elim {q pc quiet} (hl : Loaded env q) (e : only quiet q = pq) (P : Planned (onlyEnv quiet env) pq C R X d) {D ms k run} (h : arrivePasses p pq pc U d D ms k run) : ∀ m ∈ ms,
    ∃ (d' : Done) (F : Calls) (x : Body), (∀ i y, F.pre i y) ∧ d'.Good X (ideal C R) F env q ∧
      arrives pc p d' k.over x (call p U.F (run (forMode D m.1))) m.2 ∧ (k.unwritten → stacksOk p d' x (call p U.F (run (forMode D m.1))) m.2) := fun m hm => by
  subst e
  obtain ⟨F, hp, G⟩ := P
  replace G : (k.units d).Good X (ideal C R) F (onlyEnv quiet env) (only quiet q) := by
    unfold Kind.units; split_ifs <;> first | exact G | exact ⟨fun u hu => G.uses u (List.mem_filter.1 hu).1, G.same, G.lanes, G.opened⟩
  unfold arrivePasses at h
  generalize k.units d = d at G h
  obtain ⟨x, h⟩ := foundOk_elim h
  obtain ⟨r, e, t⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true, List.all_eq_true (l := ms)] at t
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, u⟩, t⟩ := t
  obtain ⟨F', hp', G', -⟩ := extend_good (only_loaded hl) hp G e a b c u
  exact ⟨_, F', x, hp', good_all G', (t m hm).1, fun z => by simpa [z] using (t m hm).2⟩

/-- The checks of a field -/
structure Returning (p pq pc : Program) (U : Setup) (d : Done) (D : Dump) (groups : List (List Mode)) : Prop where
  programs : groups.all fun ms => (numbers' D).all fun i => arrivePasses p pq pc U d D ms (numbered D i).1 (numbered D i).2
  writers : groups.all fun ms => (writerPrograms D).all fun l => arrivePasses p pq pc U d D ms public' (writerRun · l)

/-- All runs arrive: the programs (those on secrets with overlap), the writers of combs, the runs that read digests, and END 1 alone. -/
def AllArrive (env : Env) (p : Program) (F : Field) (E : Dump) (dit : W) : Prop :=
  (∀ i < 19, Arrives env (cutAt p) (authAt p) (call p F (E.run i)) dit (E.run i).secret) ∧
    ∀ r ∈ ((List.range 4).flatMap E.pieces).map (writerRun E ·.1) ++ (List.range (E.form.size + 1)).map (digestRun E) ++ [wipeRun E], Arrives env (cutAt p) (authAt p) (call p F r) dit false

variable {D : Dump} {groups : List (List Mode)} {m : Mode}

set_option maxRecDepth 8000 in
theorem Returning.arrive (h : Returning p pq (cutAt p) U d D groups) (hl : Loaded env (cutAt p)) (e : only quiet (cutAt p) = pq) (P : Planned (onlyEnv quiet env) pq C R X d) (hm : m ∈ groups.flatten) (cpu pace) :
    AllArrive env p U.F (inMode D m.1 cpu pace) m.2 := by
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  have one {k run} (t : arrivePasses p pq (cutAt p) U d D ms k run) : Arrives env (cutAt p) (authAt p) (call p U.F (run (forMode D m.1))) m.2 k.over := let ⟨_, _, _, a, b, c, _⟩ := arrivePasses_elim hl e P t m hs; arrives_sound hl a b c
  have num (i) (hi : i ∈ numbers' D) := one (List.all_eq_true.1 (List.all_eq_true.1 h.programs ms s) i hi)
  refine ⟨fun i hi => ?_, fun r hr => ?_⟩
  · have := num i (List.mem_append_left _ (List.mem_range.2 hi))
    simp only [numbered, hi, if_true] at this
    rw [call_run, show ((inMode D m.1 cpu pace).run i).secret = (kind D i).over by simp only [inMode, run_with, kind]; split <;> simp [*, secret, public']]
    exact this
  simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_range] at hr
  rcases hr with (⟨x, hx, rfl⟩ | ⟨n, hn, rfl⟩) | rfl
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    have : x.1 ∈ writerPrograms D := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨i, hi, List.mem_map_of_mem hx⟩)
    exact (call_in (writerRun D x.1)).symm ▸ one (List.all_eq_true.1 (List.all_eq_true.1 h.writers ms s) _ this)
  · have := num (100 + n) (List.mem_append_right _ (List.mem_range'_1.2 ⟨by omega, by change n < D.form.size + 1 at hn; omega⟩))
    simp only [numbered, show ¬ 100 + n < 19 by omega, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left] at this
    have e := call_in (p := p) (F := U.F) (D := D) (m := m.1) (a := cpu) (b := pace) { digestRun D n with keeps := [] }
    refine Arrives.keeping (l := unasked (digestRun D n) ++ []) ?_
    simp only [digestRun] at e
    simp only [digestRun, ← e] at this
    exact this
  · have := num 99 (List.mem_append_right _ (List.mem_range'_1.2 ⟨by omega, by omega⟩))
    exact (call_in (wipeRun D)).symm ▸ this

theorem Returning.stack {pc} (h : Returning p pq pc U d D groups) (hl : Loaded env p) (e : only quiet p = pq) (P : Planned (onlyEnv quiet env) pq C R X d) (hm : m ∈ groups.flatten) (cpu pace) :
    ∀ n ≤ D.form.size, Stacks env p (call p U.F { digestRun (inMode D m.1 cpu pace) n with keeps := [] }) m.2 := fun n hn => by
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  have := List.all_eq_true.1 (List.all_eq_true.1 h.programs ms s) (100 + n) (List.mem_append_right _ (List.mem_range'_1.2 ⟨by omega, by omega⟩))
  simp only [numbered, show ¬ 100 + n < 19 by omega, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left] at this
  obtain ⟨_, _, _, a, b, -, c⟩ := arrivePasses_elim hl e P this m hs
  exact (call_in { digestRun D n with keeps := [] }).symm ▸ stacks_sound hl a b (c rfl)

end NistP.Small.A64
