import Refine.Seed.Proof.BatchTop.Machine.NotesBase

/-! # Names, runs and digests of one round, on both sides -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

open _root_.Refine.Seed.Batch.Proof (Unjoined joinsAfter second runAfter fourth)

variable {st : setup.Setup} {G : Given st}

namespace Setting
variable {S : Setting G} (f : S.Fine)
include f

theorem inv_rest : Inv (rest S.T S.Nm S.y S.m 0 S.j) st (ground G) S.π S.c S.d S.t := by
  rw [d, down_known]; exact f.good.inv S.c f.batch f.left
theorem first_noted {s l x} (h : S.t.first s l = some x) :
    l ∈ S.A ∧ s.noted ∧ (s = .deal → S.m.joins.isSome) := by
  obtain ⟨a, k, -, -, u⟩ := (inv_rest f).first s l x h
  refine ⟨a, u.noted, ?_⟩
  rintro rfl
  simpa [d, down, bare] using u.1

/-- The joins of the member, and those under which the round runs, are those of all active parties. -/
theorem joined : ∀ L ∈ S.m.joins, Joined S.H S.A (joinsDown L) := fun L hL =>
  joined_valid (H := rest S.T S.Nm S.y S.m 0 S.j) rfl ((inv_rest f).joins (joinsDown L) (congrArg (Option.map joinsDown) hL))
theorem name_down {n : Member F (τ G)} (h1 : n.batch = S.m.batch) (h2 : n.out = S.m.out) :
    nameOf S.qA (S.dn n) = S.Nm (S.m.batch, S.m.out) := by
  obtain ⟨_, e⟩ := S.H_eq
  show S.qA.name n.batch n.out = _
  rw [h1, h2]
  exact name_is e f.ok _ f.good.out.2
theorem run_dn {n : Member F (τ G)} (h1 : n.batch = S.m.batch) (h2 : n.out = S.m.out)
    (h3 : ∀ L ∈ n.joins, Joined S.H S.A (joinsDown L)) :
    (runOf S.qA (S.dn n)).1 = runOf S.q n ∧ (n.joins.isSome → (runOf S.qA (S.dn n)).2 = S.A) := by
  obtain ⟨_, e⟩ := S.H_eq
  have eA : runOf S.qA (S.dn n) = S.qA.run (nameOf S.qA (S.dn n)) (joinsDown (n.joins.getD fun _ => none)) := by
    show S.qA.run _ ((n.joins.map joinsDown).getD _) = _
    cases n.joins <;> rfl
  have eB : runOf S.q n = S.h (.run ((S.m.batch, S.m.out), n.joins.getD fun _ => none)) := by
    rw [← h1, ← h2]; rfl
  rw [eA, eB]
  refine ⟨run_is e f.ok _ fun l hl => ?_, fun a => ?_⟩
  · cases hj : n.joins with
    | none => rfl
    | some L =>
      have := mt ((h3 L hj).1 l).1 fun k => hl (mem_parties k)
      simpa [joinsDown] using this
  · obtain ⟨L, hj⟩ := Option.isSome_iff_exists.1 a
    rw [hj]
    ext l
    simp only [qA, planOf, plan, mem_filter, Option.getD_some, (h3 L hj).1]
    exact ⟨fun h => h.2, fun h => ⟨(mem_sdiff.1 h).1, h⟩⟩
theorem id_dn (hl : S.m.last ≠ none) {n : Member F (τ G)} (h1 : n.batch = S.m.batch) (h2 : n.out = S.m.out)
    (h3 : ∀ L ∈ n.joins, Joined S.H S.A (joinsDown L)) (hj : n.joins.isSome) {l d} (a : l ∈ S.A) (c : Canon S.h S.A l d) :
    S.qA.id (runOf S.qA (S.dn n)) l d = S.q.id (runOf S.q n) l d := by
  obtain ⟨_, e⟩ := S.H_eq
  obtain ⟨r1, r2⟩ := run_dn f h1 h2 h3
  rw [show runOf S.qA (S.dn n) = (runOf S.q n, S.A) from Prod.ext r1 (r2 hj)]
  exact id_is e f.ok (many f hl) a _ c
/-- The digest of the held dealings, where no held dealing has the digest of a malformed one. -/
theorem counted_dn (hl : S.m.last ≠ none) {n : Member F (τ G)} (h1 : n.batch = S.m.batch) (h2 : n.out = S.m.out)
    (h3 : ∀ L ∈ n.joins, Joined S.H S.A (joinsDown L))
    (h4 : ∀ l, ∀ d ∈ n.held l, l ∈ S.A ∧ n.joins.isSome ∧ Canon S.h S.A l d ∧
      junk S.T S.Nm S.vk S.j S.b S.y S.g l ≠ some (S.q.id (runOf S.q n) l d)) :
    countedOf S.qA (S.dn n) = countedOf S.q n := by
  obtain ⟨_, e⟩ := S.H_eq
  have x : (fun l => ((S.dn n).held l).map (S.qA.id (runOf S.qA (S.dn n)) l)) =
      fun l => (n.held l).map (S.q.id (runOf S.q n) l) := funext fun l => by
    show (n.held l).map _ = _
    cases hd : n.held l with
    | none => rfl
    | some d => exact congrArg some (id_dn f hl h1 h2 h3 (h4 l d hd).2.1 (h4 l d hd).1 (h4 l d hd).2.2.1)
  unfold countedOf
  rw [x]
  refine (counted_is e f.ok _ fun l hp => ?_).trans ?_
  · cases hd : n.held l with
    | none => rfl
    | some d => exact absurd (mem_parties (h4 l d hd).1) hp
  · rw [(run_dn f h1 h2 h3).1, q_counted]
    refine congrArg (fun u => S.h (.counted (_, u))) (funext fun l => ?_)
    cases hd : n.held l with
    | none => rfl
    | some d => exact congrArg some (if_neg (h4 l d hd).2.2.2)
theorem dn_self : S.dn S.m = S.d := by
  have : (S.dn S.m).seen = S.d.seen := funext fun s => funext fun l => by
    rw [dn_seen rfl (.inr rfl), d_seen]
    cases h : S.t.first s l with
    | none => rw [f.good.unseen s l h]; rfl
    | some x => rfl
  exact congrArg (fun u => ({ bare S.m with seen := u } : Member F (types st))) this
omit f in
theorem own_context' {n : Member F (τ G)} (h1 : n.batch = S.m.batch) (h2 : n.out = S.m.out) (s) :
    Own S.m (context S.q n s) := fun u e => by
  cases s <;> cases e <;> rw [← h1, ← h2] <;> rfl
theorem own_context (s) : Own S.m (S.K s) := by
  by_cases h : S.m.last = some .reveal
  · have : S.K s = _ := if_neg (not_not.2 h)
    rw [this]
    split
    · exact fun _ e => nomatch e
    · obtain ⟨a, d, e, -⟩ := Batch.Proof.catchUp_shape S.q S.m (inboxAt S.h S.T S.Nm S.vk S.g.known S.m S.t S.j S.b (context S.q S.m))
      refine own_context' ?_ ?_ s <;> rw [e]
  · rw [K_early h]; exact own_context' rfl rfl s
theorem name_d : nameOf S.qA S.d = S.Nm (S.m.batch, S.m.out) := dn_self f ▸ name_down f rfl rfl
/-- Before a seed leaves, the member's own contexts agree. -/
theorem early_context (h : S.m.last ≠ some .reveal) (hl : S.m.last ≠ none) (s) :
    contextOf st (context S.qA S.d s) = contextOf st (ctxDown S.Nm S.m (context S.q S.m s)) ∧
    ((s ≠ .deal ∧ s ≠ .state) ∨ S.m.joins.isSome → context S.qA S.d s = ctxDown S.Nm S.m (context S.q S.m s)) := by
  obtain ⟨_, e⟩ := S.H_eq
  have r := run_dn f rfl rfl (joined f)
  have c := counted_dn f hl rfl rfl (joined f) fun l d hd =>
    ⟨((inv_rest f).held l).1 (Option.isSome_iff_exists.2 ⟨d, hd⟩), (f.good.held l d hd).1, (f.good.held l d hd).2,
      by rw [junk_none h]; nofun⟩
  rw [dn_self f] at r c
  have g : S.qA.go (countedOf S.qA S.d) (S.d.squares.getD 0) = S.q.go (countedOf S.q S.m) (S.m.squares.getD 0) := by
    rw [c]
    refine go_is e f.ok _ fun u hu => ?_
    show S.m.squares.getD 0 u = 0
    cases hq : S.m.squares with
    | none => rfl
    | some v => exact f.good.squares v hq u hu
  have a : ∀ s, s ≠ .deal ∧ s ≠ .state → context S.qA S.d s = ctxDown S.Nm S.m (context S.q S.m s) := fun s hs => by
    cases s
    all_goals first
      | exact absurd rfl hs.1 | exact absurd rfl hs.2 | exact congrArg Ctx.name (name_d f) | exact congrArg Ctx.counted c
      | exact congrArg Ctx.go g | rfl
  by_cases k : s ≠ .deal ∧ s ≠ .state
  · exact ⟨by rw [a s k], fun _ => a s k⟩
  have k' : s = .deal ∨ s = .state := by rwa [not_and_or, not_not, not_not] at k
  rcases k' with rfl | rfl <;>
    exact ⟨r.1, fun u => congrArg Ctx.run (Prod.ext r.1 (r.2 (u.resolve_left k)))⟩
/-- Where the contexts have one digest, both sides read the same posts, up to parts. -/
theorem pair {s} (hs : Reads S.m s) (hk : contextOf st (S.KA s) = contextOf st (ctxDown S.Nm S.m (S.K s))) (l : F) :
    (S.PA s l = none ∧ S.P s l = none) ∨ ∃ x' x, S.PA s l = some x' ∧ S.P s l = some x ∧ strip x' = strip x := by
  have := posts_alike f hs hk l
  cases h1 : S.PA s l <;> cases h2 : S.P s l <;> simp only [PA, P] at h1 h2 <;> rw [h1, h2] at this
  · exact .inl ⟨rfl, rfl⟩
  · cases this
  · cases this
  · exact .inr ⟨_, _, rfl, rfl, Option.some.inj this⟩
end Setting

end Refine.Seed.BatchTop.Proof.Machine
