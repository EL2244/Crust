import Refine.Seed.Proof.BatchTop.Machine.Notes

/-! # Tools for the steps on both sides -/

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

variable {st : setup.Setup} {G : Given st}

theorem Setting.Noting.batch {S : Setting G} {n} (h : S.Noting n) : n.batch = S.m.batch := by rw [h]
theorem Setting.Noting.out {S : Setting G} {n} (h : S.Noting n) : n.out = S.m.out := by rw [h]
theorem Setting.Noting.last {S : Setting G} {n} (h : S.Noting n) : n.last = S.m.last := by rw [h]
theorem Setting.Noting.joins {S : Setting G} {n} (h : S.Noting n) : n.joins = S.m.joins := by rw [h]

namespace Late
open Setting

theorem ite_both {α : Sort _} {p : Prop} {i j : Decidable p} {a b c : α} (h : p → a = b) : @ite α p i a c = @ite α p j b c := by
  by_cases e : p
  · rw [if_pos e, if_pos e, h e]
  · rw [if_neg e, if_neg e]

section Bodies
variable {T : Posts} {y : Y G} {j : F}
theorem reading_body (Nm : Names st) (known : List (Part F (τ G))) {m n : Member F (τ G)} (ho : n.out = m.out) {s : Step}
    (hs : s.noted ∨ n.squares = m.squares) (l : F) (x : Log.Message) :
    (bodyOf (reading y.2.2.1 T known n) st (proc G j) (bare n) s l x).1 = bodyA T y m j s l x :=
  body_is (Nm := Nm) (K := known) (μ := n) (J := fun _ => none) (ρ := 0) (jk := fun _ => none) (sk := 0)
    (H := callsOf T Nm known n y (fun _ => none) 0 (fun _ => none) 0 j) rfl (u := bare n) ho hs l rfl
theorem gotUp_bodyA (Nm : Names st) (known : List (Part F (τ G))) (m : Member F (τ G)) (s : Step) (l : F) (x : Log.Message) :
    (gotUp y.2.2.1 T known m j s l x).1 = bodyUp y.2.2.1 x.id l (bodyA T y m j s l x) := by
  rw [← reading_body Nm known rfl (.inr rfl)]
  unfold gotUp
  dsimp only
  split
  · rfl
  · split <;> rfl
theorem pointList_cut_at {a : ℕ} (κ : Bool) (p : Point F (τ G)) :
    pointList (len st κ a) (cutPoint a κ p) = pointList (st := st) (len st κ a) p := by
  unfold pointList
  refine congrArg (· ++ _) (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  simp only [List.length_take, List.length_ofFn] at h1
  simp only [List.getElem_take, List.getElem_ofFn, cutPoint, cut]
  exact if_pos (by omega)
theorem partBytes_down (a : ℕ) (p : Option (Part F (τ G))) :
    partBytes (st := st) a (p.map (partDown a)) = partBytes (st := st) a (p.map fun p => (ctBytes p.1, p.2)) := by
  rcases p with _ | ⟨c, r⟩
  · rfl
  show (if _ then _ else _) = if _ then _ else _
  refine if_congr Iff.rfl (congrArg (_ ++ ·) (congrArg (List.flatMap · _) (funext fun κ => ?_))) rfl
  dsimp only [partDown]
  rcases r κ with _ | u
  · rfl
  · exact congrArg packF (pointList_cut_at κ u)
end Bodies

variable {S : Setting G}

theorem dn_seen_at {n n' : Member F (τ G)} (h1 : n'.out = n.out) (h2 : n'.seen = n.seen) (h3 : n'.squares = n.squares) :
    (S.dn n').seen = (S.dn n).seen := by
  funext s l
  have e : ctxDown S.Nm n' = ctxDown S.Nm n := funext fun k => by cases k <;> simp only [ctxDown, h1]
  simp only [dn, down, h2, e, reading_body S.Nm S.g.known h1 (.inr h3), reading_body S.Nm S.g.known rfl (.inr rfl)]
theorem dn_with {n n' : Member F (τ G)} (h1 : n'.out = n.out) (h2 : n'.seen = n.seen) (h3 : n'.squares = n.squares) :
    S.dn n' = { bare n' with seen := (S.dn n).seen } := by
  rw [← dn_seen_at h1 h2 h3]; rfl

theorem rel_posted {a : Member F (types st)} {m' : Member F (τ G)} {oA o} (h1 : m'.last ≠ none) (h2 : a = S.dn m')
    (h3 : m'.batch = S.m.batch) (h4 : m'.out = S.m.out) (h5 : contextOf st oA.1 = contextOf st (ctxDown S.Nm S.m o.1))
    (h6 : o.1 matches .sid ↔ m'.last = some .show)
    (h7 : bodyBytes st S.π a oA.2.1 = bodyBytes st S.π (bare m') (postDown o).2.1) (h8 : partsBytes st a oA = partsOf m' o) :
    S.Rel (some (a, some oA)) (some (m', some o)) :=
  ⟨a, some oA, rfl, fun h => absurd h h1, fun _ => ⟨h2, h3, h4⟩, h5, h6, h7, h8⟩
theorem rel_paused {m' : Member F (τ G)} (h1 : m'.last ≠ none) (h3 : m'.batch = S.m.batch) (h4 : m'.out = S.m.out) :
    S.Rel (some (S.dn m', none)) (some (m', none)) :=
  ⟨_, none, rfl, fun h => absurd h h1, fun _ => ⟨rfl, h3, h4⟩, trivial⟩

theorem actA (n : Member F (τ G)) (h : n.out = S.m.out) : active S.qA (S.dn n) = S.A := by
  rw [Batch.Proof.active_planOf]; exact congrArg (committee st \ ·) h
theorem actB (n : Member F (τ G)) (h : n.out = S.m.out) : active S.q n = S.A := by rw [q_active, h]
theorem activeD : active S.qA S.d = S.A := Batch.Proof.active_planOf ..
theorem meA : (env S.H st S.π).me = S.j := ZMod.natCast_zmod_val S.j
theorem reads_it {s} (h : S.m.last = some s) : Reads S.m s := ⟨s, h, .inl rfl⟩
theorem KA_eq (h : S.m.last ≠ some .reveal) (s) : S.KA s = context S.qA S.d s := if_pos h
theorem K_eq (h : S.m.last ≠ some .reveal) (s) : S.K s = context S.q S.m s := if_pos h
theorem H_known (h : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal) : ∃ ρ, S.H = callsOf S.T S.Nm S.g.known S.m S.y
    ((host S.y).listed S.m S.i) ρ (junk S.T S.Nm S.vk S.j S.b S.y S.g) S.sk S.j := by
  obtain ⟨ρ, e⟩ := S.H_eq
  rw [fresh_nil h, List.nil_append] at e
  exact ⟨ρ, e⟩
theorem bodyOf_known (h : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal) (s l x) :
    bodyOf S.H st S.π S.d s l x = bodyOf (reading S.h S.T S.g.known S.m) st S.π (bare S.m) s l x := by
  obtain ⟨ρ, e⟩ := H_known h
  rw [e]
  rfl

variable (f : S.Fine)
include f
theorem core : Core (rest S.T S.Nm S.y S.m 0 S.j) st (ground G) S.c (down S.h S.T S.Nm [] S.m S.t S.j) S.t.posted :=
  (f.good.inv S.c f.batch f.left).toCore
theorem dn_d {n : Member F (τ G)} (h1 : n.out = S.m.out) (h2 : n.seen = S.m.seen) (h3 : n.squares = S.m.squares) :
    S.dn n = { bare n with seen := S.d.seen } := by
  rw [dn_with h1 h2 h3, dn_self f]
theorem mine_in (h : S.m.last ≠ none) : S.j ∈ S.A := (f.good.joined h).2.2
theorem context_last (h : S.m.last ≠ some .reveal) {s} (hl : S.m.last = some s) :
    contextOf st (context S.qA S.d s) = contextOf st (ctxDown S.Nm S.m (context S.q S.m s)) := by
  rw [← KA_eq h, ← K_eq h]; exact context_digest f (reads_it hl)
/-- Both sides read a post or neither does, and the game's body is the code's, carried up. -/
theorem bodies (h : S.m.last ≠ some .reveal) {s} (hs : Reads S.m s) (l : F) :
    (S.XA s l = none ∧ S.X s l = none) ∨ ∃ x a c a' c', S.P s l = some x ∧
      S.XA s l = some (bodyA S.T S.y S.m S.j s l x, a, c) ∧
      S.X s l = some (bodyUp S.h x.id l (bodyA S.T S.y S.m S.j s l x), a', c') := by
  have e1 := view_down f h hs l
  have e2 := view_up f h s l
  rcases hx : S.P s l with _ | x <;> rw [hx] at e1 e2
  · exact .inl ⟨Option.map_eq_none_iff.1 e1, e2⟩
  · obtain ⟨⟨u, a, c⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e1
    have e5 := gotUp_bodyA (T := S.T) (y := S.y) (j := S.j) S.Nm S.g.known S.m s l x
    refine .inr ⟨x, a, c, (gotUp S.h S.T S.g.known S.m S.j s l x).2.1, (gotUp S.h S.T S.g.known S.m S.j s l x).2.2, rfl,
      e3.trans (by rw [← show u = _ from e4]), e2.trans (by rw [← e5]; rfl)⟩
end Late

end Refine.Seed.BatchTop.Proof.Machine
