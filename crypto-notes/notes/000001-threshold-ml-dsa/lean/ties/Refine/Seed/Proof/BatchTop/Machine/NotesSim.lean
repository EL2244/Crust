import Refine.Seed.Proof.BatchTop.Machine.NotesCore

/-! # One note on both sides -/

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
variable {S : Setting G}

/-- What a state of the round has noted: the trail's first post, or the delivery's under the round's context. -/
def Notes (S : Setting G) (n : Member F (τ G)) : Prop := ∀ s l,
  (∀ x ∈ S.t.first s l, n.seen s l = S.m.seen s l) ∧
  (S.t.first s l = none → n.seen s l = none ∨ ∃ x ∈ S.P s l, s.noted ∧ S.KA s = ctxDown S.Nm S.m (S.K s) ∧
    n.seen s l = some (S.K s, bodyUp S.h x.id l (bodyA S.T S.y S.m S.j s l x)))
/-- The code's state a is the game's state n, up to the marks of second posts, and with them if R holds. -/
structure Sim (S : Setting G) (R : Prop) (a : Member F (types st)) (n : Member F (τ G)) : Prop where
  eq : a = { S.dn n with twice := a.twice }
  twice : R → a.twice = n.twice
  batch : n.batch = S.m.batch
  out : n.out = S.m.out
  squares : n.squares = S.m.squares
  notes : S.Notes n

variable {R : Prop} {a : Member F (types st)} {n : Member F (τ G)}
theorem Sim.seen (h : S.Sim R a n) : a.seen = (S.dn n).seen := by rw [h.eq]
theorem Sim.outA (h : S.Sim R a n) : a.out = S.m.out := by rw [h.eq]; exact h.out
theorem Sim.full (h : S.Sim R a n) (r : R) : a = S.dn n := by rw [h.eq, h.twice r]; rfl
theorem Sim.joins (h : S.Sim R a n) (J : Option (F → Option (Block 1568))) :
    S.Sim R { a with joins := J.map joinsDown } { n with joins := J } := by
  refine ⟨?_, h.twice, h.batch, h.out, h.squares, h.notes⟩
  have : (S.dn n).seen = (S.dn { n with joins := J }).seen := funext fun s => funext fun l => by
    rw [dn_seen h.out (.inr h.squares), dn_seen (n := { n with joins := J }) h.out (.inr h.squares)]
  rw [h.eq]
  exact congrArg (fun u => ({ bare { n with joins := J } with seen := u, twice := a.twice } : Member F (types st))) this

variable (f : S.Fine)
include f
/-- What a state that has noted holds of the post of l, on both sides. -/
theorem Notes.cases (h : S.Notes n) (ho : n.out = S.m.out) (hq : n.squares = S.m.squares) (s l) :
    (n.seen s l = none ∧ (S.dn n).seen s l = none ∧ S.t.first s l = none) ∨
    ∃ x k, (S.t.first s l <|> S.P s l) = some x ∧ l ∈ S.A ∧ s.noted ∧ Own S.m k ∧
      n.seen s l = some (k, bodyUp S.h x.id l (bodyA S.T S.y S.m S.j s l x)) ∧
      (S.dn n).seen s l = some (ctxDown S.Nm S.m k, bodyA S.T S.y S.m S.j s l x) ∧
      (S.t.first s l = none → k = S.K s ∧ S.KA s = ctxDown S.Nm S.m (S.K s)) ∧
      ∀ u ∈ S.t.first s l, S.d.seen s l = (S.dn n).seen s l := by
  rw [dn_seen ho (.inr hq), d_seen]
  cases e : S.t.first s l with
  | some x =>
    obtain ⟨k, o, u⟩ := f.good.seen s l x e
    have v := (h s l).1 x e
    obtain ⟨a1, a2, -⟩ := first_noted f e
    exact .inr ⟨x, k, rfl, a1, a2, o, v.trans u, by rw [v, u]; rfl, nofun, fun _ _ => by rw [v]; rfl⟩
  | none =>
    rcases (h s l).2 e with v | ⟨x, hx, a1, a2, v⟩
    · exact .inl ⟨v, by rw [v]; rfl, rfl⟩
    · exact .inr ⟨x, _, hx, (P_active hx).1, a1, own_context f s, v, by rw [v, Option.mem_def.1 hx]; rfl,
        fun _ => ⟨rfl, a2⟩, nofun⟩
theorem notes_self : S.Notes S.m := fun s l => ⟨fun _ _ => rfl, fun e => .inl (f.good.unseen s l e)⟩
theorem sim_self : S.Sim R S.d S.m := ⟨by rw [dn_self f], fun _ => rfl, rfl, rfl, rfl, notes_self f⟩

variable {s : Step} (hs : Reads S.m s) (hn : s.noted) (hk : S.KA s = ctxDown S.Nm S.m (S.K s))
include hs hn hk
theorem note_sim (hl : S.m.last = some s ∨ S.m.last = some .reveal)
    (hR : R → ¬ Repeats S.H st (ground G) S.π S.d S.c S.t S.b) (h : S.Sim R a n) :
    S.Sim R (note S.qA a S.iA (S.KA s) s) (note S.q n S.i (S.K s) s) := by
  have eB : ∀ l, (note S.q n S.i (S.K s) s).seen s l = (n.seen s l <|> if l ∈ S.A then
      (S.P s l).map fun x => (S.K s, bodyUp S.h x.id l (bodyA S.T S.y S.m S.j s l x)) else none) := fun l => by
    simp only [note, Function.update_self, activeB h.out, under_one, Option.map_map, Function.comp_def, got_body S.Nm]
  have eA : ∀ l, (note S.qA a S.iA (S.KA s) s).seen s l = ((S.dn n).seen s l <|> if l ∈ S.A then
      (S.PA s l).map fun x => (S.KA s, (bodyOf S.H st S.π S.d s l x).1) else none) := fun l => by
    simp only [note, Function.update_self, activeA h.outA, underA_one, Option.map_map, Function.comp_def, h.seen]
  have pr := pair f hs (congrArg _ hk)
  have N : S.Notes (note S.q n S.i (S.K s) s) := fun s' l => by
    by_cases e : s' = s
    swap
    · rw [Batch.Proof.note_seen _ _ _ _ e]; exact h.notes s' l
    subst e
    rw [eB]
    refine ⟨fun x hx => ?_, fun hx => ?_⟩
    · obtain ⟨k, -, u⟩ := f.good.seen _ l x hx
      rw [(h.notes _ l).1 x hx, u]; rfl
    · rcases (h.notes _ l).2 hx with v | ⟨x, hx, a1, a2, v⟩
      · rw [v]
        cases hp : S.P s' l with
        | none => exact .inl (by simp)
        | some x => exact .inr ⟨x, rfl, hn, hk, by simp [(P_active hp).1]⟩
      · exact .inr ⟨x, hx, a1, a2, by rw [v]; rfl⟩
  refine ⟨?_, fun r => ?_, h.batch, h.out, h.squares, N⟩
  · have : (note S.qA a S.iA (S.KA s) s).seen = (S.dn (note S.q n S.i (S.K s) s)).seen := funext fun s' => funext fun l => by
      rw [dn_seen (n := note S.q n S.i (S.K s) s) h.out (.inr h.squares)]
      by_cases e : s' = s
      swap
      · rw [Batch.Proof.note_seen _ _ _ _ e, Batch.Proof.note_seen _ _ _ _ e, h.seen, dn_seen h.out (.inr h.squares)]
      subst e
      rw [eA, eB]
      rcases h.notes.cases f h.out h.squares s' l with ⟨c1, c2, c3⟩ | ⟨x, k, c1, -, -, -, c2, c3, -⟩
      · rw [c1, c2, c3]
        rcases pr l with ⟨p1, p2⟩ | ⟨x', x, p1, p2, p3⟩ <;> rw [p1, p2]
        · simp
        · simp [(P_active p2).1, hk, bodyA_of p3]
      · rw [c1, c2, c3]; rfl
    have e := h.eq
    show ({ a with seen := (note S.qA a S.iA (S.KA s) s).seen, twice := (note S.qA a S.iA (S.KA s) s).twice } :
      Member F (types st)) = _
    rw [this]
    generalize (note S.qA a S.iA (S.KA s) s).twice = w
    rw [e]
    rfl
  · ext l
    simp only [note, mem_union, mem_filter, activeA h.outA, activeB h.out, h.twice r, h.seen]
    refine or_congr_right (and_congr_right fun hA => ?_)
    rw [under_one, underA_one]
    rcases pr l with ⟨p1, p2⟩ | ⟨x', x, p1, p2, p3⟩ <;> rw [p1, p2]
    · simp
    have i1 : x'.id = x.id := congrArg (·.id) p3
    have i2 : x'.twice = x.twice := congrArg (·.twice) p3
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    have t1 := under_two p2
    have t2 := underA_two p1
    simp only [Option.mem_def] at t1 t2
    rw [t1, t2, i1, i2, got_body S.Nm, bodyA_of p3]
    by_cases c : x.twice ∨ ∃ u, S.t.first s l = some u ∧ u.id ≠ x.id
    · exact iff_of_true (.inl c) (.inl c)
    simp only [c, false_or]
    rcases h.notes.cases f h.out h.squares s l with ⟨c1, c2, -⟩ | ⟨u, k, c1, -, -, o, c2, c3, c4, c5⟩
    · simp [c1, c2]
    rw [c2, c3]
    simp only [Option.some.injEq, exists_eq_left']
    cases e : S.t.first s l with
    | none =>
      rw [e, p2] at c1
      obtain rfl := Option.some.inj c1
      rw [(c4 e).1, hk]
      simp
    | some v =>
      rw [e] at c1
      obtain rfl := Option.some.inj c1
      have iu : v.id = x.id := by_contra fun g => c (.inr ⟨v, e, g⟩)
      have rp : S.d.seen s l = some (S.KA s, (bodyOf S.H st S.π S.d s l x').1) := by_contra fun g =>
        hR r ⟨s, l, hl, x', p1, v, e, iu.trans i1.symm, g⟩
      rw [c5 v e, c3, hk, bodyA_of p3] at rp
      obtain ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj rp)
      rw [hk, ctxDown_inj o (own_context f s) q1, q2, iu]
      simp
theorem late_sim (hl : S.m.last = some s ∨ S.m.last = some .reveal)
    (hR : R → ¬ Repeats S.H st (ground G) S.π S.d S.c S.t S.b) (h : S.Sim R a n) :
    S.Sim R (late S.qA a S.iA (S.KA s) s) (late S.q n S.i (S.K s) s) := by
  have c : (¬ S.qA.timely ∨ ∀ l ∈ active S.qA a, ((under S.iA (S.KA s)).1 s l).isSome → (a.seen s l).isSome) ↔
      (¬ S.q.timely ∨ ∀ l ∈ active S.q n, ((under S.i (S.K s)).1 s l).isSome → (n.seen s l).isSome) := by
    rw [activeA h.outA, activeB h.out, h.seen]
    refine or_congr Iff.rfl (forall₂_congr fun l _ => imp_congr ?_ ?_)
    · rw [under_one, underA_one]
      rcases pair f hs (congrArg _ hk) l with ⟨p1, p2⟩ | ⟨x', x, p1, p2, -⟩ <;> simp [p1, p2]
    · rcases h.notes.cases f h.out h.squares s l with ⟨c1, c2, -⟩ | ⟨u, k, -, -, -, -, c1, c2, -⟩ <;> simp [c1, c2]
  unfold late
  split
  · rw [if_pos (c.1 ‹_›)]; exact note_sim f hs hn hk hl hR h
  · rw [if_neg (mt c.2 ‹_›)]; exact h
end Setting

end Refine.Seed.BatchTop.Proof.Machine
