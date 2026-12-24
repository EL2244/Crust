import SeedEngine.Specified.Witness.PassesKeyed
import SeedEngine.Witness.ProgramLate
/-! # Strings that lack the lists of their party and hold its private replies -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting
variable {G : Setting} (code : G.Msg → G.Str) (decode : G.Str → Option G.Msg)

/-- A party reads its private replies of the round from the string. It writes its own lists in, and drops all that is no part of the reply. -/
def coded : Intake G where
  split P j r e := (decode e).elim [] fun m =>
    (univ.filter fun x => P.round x = r ∧ P.target x = some j).toList.map fun x => ⟨x, m (.prog x)⟩
  fill P j r sent e := (decode e).elim e fun m => code fun x => if P.when x = r ∧ P.owner x = some j then sent x else P.keep r m x

/-- What the coordinator sends to `j`: zero at the lists of `j`, the private replies toward `j`, and the reply at all other places. -/
def toParty (P : G.Program) (j : G.H) (r : ℕ) (m : G.Msg) : G.Msg := fun x =>
  if P.when x = r ∧ P.owner x = some j then 0
  else if ∃ y, x = .prog y ∧ P.round y = r ∧ P.target y = some j then m x else P.keep r m x

variable {code decode}

/-- **These strings serve.** -/
theorem wraps_coded (back : ∀ m, decode (code m) = some m) {p : G.Plan} (hp : ∀ r, p.write r = code) :
    Wraps p (fun j r m => code (toParty p.prog j r m)) (coded code decode) := fun j r m _ _ _ _ => by
  refine ⟨fun sent own => ?_, ?_, fun y => ?_⟩
  · simp only [coded, back, Option.elim, hp]
    refine congrArg code (funext fun x => ?_)
    split_ifs with c
    · exact (own x c.1 c.2).symm
    · unfold Program.keep
      split_ifs with k
      · rw [toParty, if_neg c, if_neg fun ⟨y, e, _, t⟩ => by simp [k.2.2.2 y e] at t]
        exact if_pos k
      · rfl
  · simp only [coded, back, Option.elim, List.map_map]
    exact (List.map_id _).symm ▸ nodup_toList _
  · have val (x) (a : p.prog.round x = r) (b : p.prog.target x = some j) : toParty p.prog j r m (.prog x) = m (.prog x) := by
      refine (if_neg fun c => ?_).trans (if_pos ⟨x, rfl, a, b⟩)
      have := c.2
      simp only [Program.target, Program.owner] at b this
      split at b
      · simp_all
      · cases b
    simp only [coded, back, Option.elim, List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨x, ⟨a, b⟩, e⟩ => e ▸ ⟨a, b, val x a b⟩, fun ⟨a, b, e⟩ => ⟨y.1, ⟨a, b⟩, by rw [val _ a b, ← e]⟩⟩

/-- A message as a number. -/
def asNumber (m : G.Msg) : ℕ := Fintype.equivFin _ m
/-- The message of a number. -/
def ofNumber (i : ℕ) : Option G.Msg := if h : i < Fintype.card G.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none

theorem ofNumber_asNumber (m : G.Msg) : ofNumber (asNumber m) = some m :=
  (dif_pos (Fintype.equivFin _ m).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply m))

/-! ## A private reply -/
section Private
open SeedEngine.Witness SeedEngine.Witness.Late
variable (Z : SeedEngine.Witness.Sizes) (x : Fin Z.N → ZMod q)

/-- The plan for the program with an input, a kept sum and a tag toward holder 1. -/
def tagPlan : (Late.G Z).Plan where
  prog := prog Z false false
  known := Classical.arbitrary _
  lasting _ _ := some (0, 0)
  priv := x
  salt _ := 0
  name ν := (ν, false, false)
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ := asNumber
  lead := 0

/-- **A private reply reaches its target in the string of its round.** The coordinator sends no reply apart. For each hash, each form of streams and
each keyed function the batch always passes, and an honest holder 1 keeps the tag that honest code gives. -/
theorem tag_passes (Y : Hashing (Late.G Z)) (S : Streaming Y) (F : S.short.Fn) (T k z) :
    let p := tagPlan Z x
    p.prog.target .tag = some 1 ∧ ∀ r ∈ (keyed (X Z) (coded (G := Late.G Z) asNumber ofNumber) {(Late.G Z).plus} F T
      (keyedRun (X Z) p (fun j r m => asNumber (toParty p.prog j r m)) F k z)).support,
      Done p r ∧ (1 ∉ Z.corrupt → ∃ o ∈ r.2.2 1, o.shown .tag = r.2.1 .tag) := by
  refine ⟨rfl, fun r hr => ?_⟩
  have := keyed_sure (late_ok Z).1 (p := tagPlan Z x) good ⟨fun _ _ => rfl, fun _ c => c.elim, fun _ _ => trivial, fun _ _ _ => rfl,
      fun s l v y e => by cases e; exact ⟨zero_mem _, Points.Shares.zero ..⟩, fun _ m _ _ _ => ofNumber_asNumber m, nofun⟩
    (by rintro t a (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩); exacts [k trivial, not_linked k])
    (wraps_coded (G := Late.G Z) ofNumber_asNumber fun _ => rfl) (fun _ => rfl) (fun U hU => mem_singleton.1 hU ▸ Z.within) F T k z r hr
  refine ⟨this, fun h => ?_⟩
  obtain ⟨_, -, -, _, _, -, out⟩ := this
  exact ⟨_, out 1 ⟨mem_univ _, h⟩, if_pos rfl⟩
end Private

end SeedEngine.Specified.Witness
