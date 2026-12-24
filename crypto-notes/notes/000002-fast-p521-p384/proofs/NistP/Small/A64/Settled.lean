import NistP.Small.A64.Whole
import NistP.Small.Settle
import NistP.Small.Check.SettleA64
/-! # Calls of machine_aarch64.S on public data, with all that they leave in the memory -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
variable {env : Env} {p : Program} {C : Curve} {R : C.S} {X : Format C.p} {U : Setup} {d : Done}

theorem bare (hl : Loaded env p) {n rs l} (h : bareUnits p n rs l = some d) (ok : d.ok) (hr : ∀ r ∈ rs, r.Ok X (ideal C R) env p) : Planned env p C R X d :=
  plan_sound hl h ok hr fun _ _ _ _ _ _ _ e => by cases e; exact ⟨fun _ _ => nofun, fun _ => rfl⟩

theorem leftPasses_sound (hl : Loaded env p) (P : Planned env p C R X d) {D ms run} (h : leftPasses p U d D ms run) :
    ∀ m ∈ ms, ∃ f, Settled env p (aapcs m.2) (call p U.F (run (forMode D m.1))) f := fun m hm => by
  obtain ⟨F, hp, G⟩ := P
  unfold leftPasses at h
  obtain ⟨x, e⟩ := foundOk_elim h
  obtain ⟨r, e, t⟩ := Option.any_eq_true .. |>.1 e
  simp only [Bool.and_eq_true, List.all_eq_true (l := ms)] at t
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, u⟩, t⟩ := t
  obtain ⟨F', hp', G', -⟩ := extend_good hl hp G e a b c u
  replace t := t m hm
  unfold leftRuns at t
  obtain ⟨n, t⟩ := foundOk_elim t
  obtain ⟨⟨c, f⟩, w, t⟩ := Option.any_eq_true .. |>.1 t
  simp only [Bool.and_eq_true, beq_iff_eq] at t
  obtain ⟨⟨⟨calls, ret⟩, nIn⟩, st⟩ := t
  obtain ⟨p1, p2, o⟩ := opens_full (n := 0) (uses := (extend d r).uses.reverse) (check_shape w)
  exact ⟨f.eval F', _, valid_full p1 p2 ((check_sound hl w fun u hu => G'.uses u (List.mem_reverse.1 hu)).mono (fun y _ => calls_pre hp' calls y) fun _ _ => rfl), o, ret, st,
    fun x => nIn ▸ Inv.eval_cut _ x⟩

/-- The programs on public data and the runs of the writers of combs -/
def publicRuns (D : Dump) : List Run := publics.map D.run ++ ((List.range 4).flatMap D.pieces).map (writerRun D ·.1)

theorem halves {α} {l : List α} {q : α → Bool} {k} (a : (l.take k).all q) (b : (l.drop k).all q) : l.all q := by rw [← l.take_append_drop k, List.all_append, a, b]; rfl

theorem left_all (hl : Loaded env p) (P : Planned env p C R X d) {D} {groups : List (List Mode)} (a : groups.all fun ms => publics.all fun i => leftPasses p U d D ms (·.run i))
    (b : groups.all fun ms => (writerPrograms D).all fun l => leftPasses p U d D ms (writerRun · l)) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ r ∈ publicRuns (inMode D m.1 cpu pace), ∃ f, Settled env p (aapcs m.2) (call p U.F r) f := fun m hm cpu pace r hr => by
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  rcases List.mem_append.1 hr with h | h <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  · rw [call_run]; exact leftPasses_sound hl P (List.all_eq_true.1 (List.all_eq_true.1 a ms s) x hx) m hs
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    have : x.1 ∈ writerPrograms D := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨i, hi, List.mem_map_of_mem hx⟩)
    exact (call_in (writerRun D x.1)).symm ▸ leftPasses_sound hl P (List.all_eq_true.1 (List.all_eq_true.1 b ms s) _ this) m hs

end NistP.Small.A64
