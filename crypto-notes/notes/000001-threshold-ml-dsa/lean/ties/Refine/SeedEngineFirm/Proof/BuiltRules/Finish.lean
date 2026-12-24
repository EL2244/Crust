import Refine.SeedEngineFirm.Proof.BuiltRules.Link
import Refine.SeedEngineFirm.Proof.Builder.Closes.Stages
/-! # What stands in the plan of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Tidy
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need told bare addNode addShown addStep Makes word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Unturned plainUse gives mem_get get_left get_right prefix_get addRow addNodes drawnIn apart maskedIn maskedStep toldStep
  mem_vec lone slotOf)
open Build (opening)
open Full (everyLine)
open Full.Closed (Good)
open Closing
variable {c d e : Program} {m n : ℕ}

/-- The plan of a batch, with the lines l before the rows of the link, whose given wires have numbers from b on. -/
structure Ended (P : Plan) (l : List Line) (b : ℕ) : Prop where
  gives : (P.steps.val.flatMap gives).Nodup
  slots : (∀ x ∈ P.nodes.val, NodeAt P x) ∧ ∀ s ∈ P.steps.val, StepAt P s
  tests : ∀ k ∈ tallies P, ∀ t ∈ k.tests.val, TestAt 0 P t ∧ (t.blocks.val ≠ [] → P.parties.folds)
  streams : ∀ G ∈ P.regions.val, Unturned G.stream
  lines : P.lines.val = l ++ (dealers P).flatMap dealerRows ∧ (l.filterMap (·.wire)).Nodup ∧ (l.filterMap (·.public)).Nodup ∧
    ∀ L ∈ l, (∀ w ∈ rowWires L, w < b) ∧ Kinded P L
  late : ((dealers P).flatMap lateOf).Nodup ∧ ∀ w ∈ (dealers P).flatMap lateOf, b ≤ w
  forms : ∀ s ∈ P.steps.val, ∀ f ∈ s.form, s.inner = none → ∀ w ∈ nats s.mask.toList ++ formWires f ++ dotWires s, w < b
  given : ∀ w < P.nodes.val.length, Marked (node P w).op → w < P.own_wires.val ∨ w ∈ (dealers P).flatMap lateOf
  link : ∀ D ∈ dealers P, (∀ u ∈ D.sums.val, P.own_wires.val ≤ u.quotients.val) ∧
    ∀ w ∈ nuWires D ++ [listWire P D, D.left.val, D.right.val, D.claims.val], (node P w).slot.val = 0
  numbers : ∀ x ∈ P.numbers.val, ∀ a ∈ x.bits.val, a.1.val < P.own_wires.val
/-- The same for a program x, which has grown from z after the link by places with no form and wires that are not given. -/
theorem ended_of {z x : Program} (T : Tidied c) (run : c.plan.run = false) (st : ∀ G ∈ c.plan.regions.val, Unturned G.stream) (J : Joined c e z)
    (a : Neat z x m []) (ok : x.refused = false) (h1 : Ungiven z x) (h2 : ∀ s ∈ x.plan.steps.val, s ∈ z.plan.steps.val ∨ s.form = none)
    (h3 : x.plan.link = z.plan.link ∧ x.plan.own_wires.val = c.plan.nodes.val.length)
    (h4 : ∀ y ∈ x.plan.numbers.val, ∀ a ∈ y.bits.val, a.1.val < c.plan.nodes.val.length)
    (h5 : ∀ k ∈ tallies x.plan, ∀ t ∈ k.tests.val, TestAt 0 x.plan t ∧ (t.blocks.val ≠ [] → x.plan.parties.folds)) :
    Ended x.plan e.plan.lines.val e.plan.nodes.val.length := by
  obtain ⟨⟨⟨_, _, j1⟩, j2, j3⟩, ⟨_, D⟩, j4⟩ := J
  have ed : dealers x.plan = dealers z.plan := by rw [dealers, h3.1]; rfl
  have b := D.neat.then a
  have oke := b.up.refused ok
  obtain ⟨r1, r2⟩ := j3 T.rows oke
  have sl := (j1.slots T.slots oke).2
  refine ⟨((j1.trans b).gives T.gives).1, (j1.trans b).slots T.slots ok, h5, (j1.trans b).up.streams st,
    ⟨ed ▸ b.lines, (r2 (j1.up.run.1.trans run)).1, (r2 (j1.up.run.1.trans run)).2, fun L hL => ⟨(r1 L hL).1.1, (r1 L hL).2.up (fun _ => (r1 L hL).1) b.up⟩⟩,
    ed ▸ ⟨D.late.1, fun w hw => (D.late.2 w hw).1⟩, fun s hs f hf _ w hw => ?_, fun w hw o => ?_, fun y hy => ?_, h3.2 ▸ h4⟩
  · have y := sl s (((h2 s hs).elim (D.steps s) .inr).resolve_right fun y => by simp [y] at hf)
    rw [List.append_assoc] at hw
    refine (List.mem_append.1 hw).elim (fun o => ?_) fun o => ((y.2.2 f hf).1 w o).1
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 o
    exact ((y.1 v (Option.mem_toList.1 hv)).2 (by simp [show s.form = some f from hf])).1
  · rw [h3.2, ed]
    refine (Nat.lt_or_ge ..).imp id fun q => ?_
    have q1 : w < z.plan.nodes.val.length := by_contra fun y => h1 w hw (by omega) o
    have o1 : Marked (node z.plan w).op := (a.up.nodes.2 w q1).1 ▸ o
    exact D.given w q1 (by_contra fun y => j2 w (by omega) q ((D.neat.up.nodes.2 w (by omega)).1 ▸ o1)) o1
  · rw [ed] at hy
    have y1 := j4 (a.up.refused ok) y hy
    refine ⟨fun u hu => h3.2 ▸ (y1 u hu).2, fun w hw => congrArg (·.val) (show At x.plan 0#usize w from ?_).2⟩
    refine (List.mem_append.1 hw).elim (fun o => ?_) ((zero_up a.up (D.zero y hy)).2 w)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 o
    exact (y1 u hu).1.up a.up
theorem Ended.placed {x : Program} {l b v} (y : Ended x.plan l b) (h : Firm x m) :
    Ended { x.plan with regions := vec (Build.placed x.plan.regions.val), rounds := v } l b := by
  have := h.room
  have e : (vec (Build.placed x.plan.regions.val)).val = Full.placedBy blocksOf x.plan.regions.val :=
    vec_val (by rw [Full.placed_of, Full.placedBy_length]; omega)
  have p := Full.placedBy_spec blocksOf x.plan.regions.val (fun H hH => let ⟨r, hr, y⟩ := Full.Closed.region_mem hH
    y ▸ Full.blocksOf_le (h.regions r hr).1 _) fun r hr => (h.regions r hr).2.2.1
  have len := Full.placedBy_length blocksOf x.plan.regions.val
  refine { y with tests := fun k hk t ht => ⟨(y.tests k hk t ht).1.moved rfl rfl fun _ o => o.moved rfl (e ▸ len) fun r hr z => ?_,
    (y.tests k hk t ht).2⟩, streams := fun G hG => ?_ }
  · simp only [region, e] at z ⊢
    obtain ⟨p1, -, p2⟩ := p r hr
    refine ⟨by rw [p1]; exact z, by rw [p1], fun i hi le o => ?_⟩
    rw [p1, (p i.val (le.trans_lt hr)).1, p2 i hi, o]
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hG
    simp only [e] at hr ⊢
    rw [← getElem!_pos _ r hr, (p r (len ▸ hr)).1]
    exact y.streams x.plan.regions.val[r]! (mem_get (len ▸ hr))
theorem tallied_same (h : Firm c n) {lines : List ℕ} (hl : lines.Nodup ∧ ∀ i ∈ lines, i < c.plan.lines.val.length) {after : ℕ}
    (hs : n + after + 2 ^ 19 < 2 ^ 32 - 2 ^ 22) : let d := (tallied lines after c).2
    Ungiven c d ∧ (∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none) ∧ d.plan.numbers = c.plan.numbers ∧
      d.plan.own_wires = c.plan.own_wires ∧ d.plan.link = c.plan.link ∧ d.plan.parties = c.plan.parties := by
  have M : Moves _ _ _ _ (tests c lines after).2 _ := tests_moves h hl hs (.refl _)
  obtain ⟨N, U, L, a, -, a3, a4⟩ := M.app
  rw [tallied_eq]
  generalize (tests c lines after).2 = x at *
  refine ⟨ungiven_of (N := N) a.nodes fun y hy z => ?_, fun s hs => (List.mem_append.1 (a.steps ▸ hs)).imp id fun y => (a3 s y).1.1,
    a.same.2.1, a.same.2.2.2.2.1, a.same.2.2.2.2.2.2.1, a.wider.parties⟩
  rcases (a4 y hy).2.2 with q | ⟨_, _, q⟩ <;> rw [q] at z <;> exact absurd z (unmarked nofun nofun)
theorem ended (h : Built c n) (hn : n + 2 ^ 24 < 2 ^ 31) : ∀ P ∈ finish c, ∃ l b, Ended P l b := fun P e => by
  have S := h.sound
  unfold finish at e
  split at e
  swap
  · cases e
  obtain ⟨ok0, hr, -, -, -, ok⟩ := ‹_ ∧ _›
  obtain rfl := Option.some.inj e
  obtain ⟨g, r, u⟩ := S.ruled ok0
  have nb := u.streams hr
  obtain ⟨E0, f0⟩ := widened_edit S.firm
  have G1 := E0.good ⟨S.firm, fun _ => ⟨g, r, hr, fun G hG => by rcases nb G hG with y | y <;> rw [y] <;> rfl⟩⟩ f0
  have cl : closed c = let d := weigh (if c.plan.ties.val ≠ [] then Full.link (opening (Builder.widened c)) else opening (Builder.widened c))
      ending (tallied (everyLine d.plan) d.plan.weighed.val (searched d)).2 := by
    obtain ⟨o, b, y⟩ := E0.same
    unfold closed; rw [y]; rfl
  have t0 : tallies (Builder.widened c).plan = [] := E0.fixed.2.trans (List.map_eq_nil_iff.1 ((S.rest ok0).tallies.batch hr))
  have au := (fixed_parts E0.fixed.1).2.1.2
  have bk := E0.back
  obtain ⟨o, b', e0⟩ := E0.same
  rw [e0] at G1 cl t0 au bk
  obtain ⟨i1, k1, o1, -⟩ := Full.Closed.linked_spec G1 S.small (fun _ => nb) u.none
  have a0 : Neat c (opening { c with plan.firm := o, refused := b' }) n [] := (Neat.refl (few_of S.firm)).same bk au
  have T := (tidied h).neat a0 ((congrArg (List.map _) t0).trans ((S.rest ok0).tallies.batch hr).symm)
  obtain ⟨e, J⟩ : ∃ e, Joined (opening { c with plan.firm := o, refused := b' }) e (if c.plan.ties.val ≠ [] then
      Full.link (opening { c with plan.firm := o, refused := b' }) else opening { c with plan.firm := o, refused := b' }) := by
    split
    · exact joined_link a0.few rfl S.small
    · have z : dealers (opening { c with plan.firm := o, refused := b' }).plan = [] := by simp [dealers, opening, u.none.2]
      exact ⟨_, ⟨⟨_, _, .refl a0.few⟩, fun _ a b => absurd a (not_lt.2 b), id⟩, ⟨_, by
        rw [z]; exact deals_all 0 [] [] _ n a0.few rfl (by have := S.small; simp; omega)⟩, by simp [z]⟩
  dsimp only at cl
  generalize (if c.plan.ties.val ≠ [] then Full.link (opening { c with plan.firm := o, refused := b' }) else
    opening { c with plan.firm := o, refused := b' }) = d0 at *
  obtain ⟨-, w2⟩ := weighed_facts i1.1
  have wv : (weigh d0).plan.weighed.val = weighedOf d0 := word_val (n := weighedOf d0) (by omega)
  obtain ⟨i2, -⟩ : Good (weigh d0) (n + 2 ^ 20) ∧ Full.Closed.Grown d0 (weigh d0) := Full.Closed.retag_spec i1 d0.plan.own_wires (word (weighedOf d0))
    d0.plan.link (.inl rfl) i1.1.lengths.2.2.2.2.1 fun y => ((need_refused ..).1 y).1
  have f2 : Firm (searched (weigh d0)) (n + 2 ^ 20) := firm_onSame (i2.1.need _)
    ({ · with owners := vec (owners (weigh d0).plan) }) (fun _ => rfl) fun F y => { i2.1.extra F y with }
  have a1 : Neat d0 (searched (weigh d0)) (n + 2 ^ 20) [] :=
    (((Neat.refl (few_of i1.1)).same (e := weigh d0) fun y => ((need_refused ..).1 y).1).need _).onFirm _
  have t1 : tallies (searched (weigh d0)).plan = [] := by
    have E1 : Edit (weigh d0) (searched (weigh d0)) := edit_onFirm _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => rfl
    rw [E1.fixed.2, ← t0, tallies, show (weigh d0).plan.firm = _ from k1.firm.1]; rfl
  have hl : (everyLine (weigh d0).plan).Nodup ∧ ∀ i ∈ everyLine (weigh d0).plan, i < (searched (weigh d0)).plan.lines.val.length :=
    ⟨List.nodup_range, fun _ => List.mem_range.1⟩
  have hs : n + 2 ^ 20 + (weigh d0).plan.weighed.val + 2 ^ 19 < 2 ^ 32 - 2 ^ 22 := by omega
  obtain ⟨a2, k, e1, e2, e3⟩ := neat_tallied f2 hl hs
  obtain ⟨en, es, ea⟩ := tallied_same f2 hl hs
  have f3 := f2.tallied hl hs
  rw [cl] at ok ⊢
  replace ok := ((need_refused ..).1 ok).1
  unfold ending
  dsimp only
  generalize (tallied (everyLine (weigh d0).plan) (weigh d0).plan.weighed.val (searched (weigh d0))).2 = x at *
  refine ⟨_, _, (ended_of T hr (fun G hG => (nb G hG).imp id .inl) J (a1.then a2) ok en es ⟨ea.2.2.1, ea.2.1 ▸ o1⟩
    (fun y hy => ?_) fun j hj t ht => ?_).placed f3⟩
  · rw [ea.1, show (searched (weigh d0)).plan.numbers = _ from k1.same.2.1] at hy
    exact (S.firm.numbers y hy).2.2
  · obtain rfl : j = k := by simpa [e1, t1] using hj
    obtain ⟨y1, y2, y3⟩ := e3 ok t ht
    exact ⟨⟨fun p hp => ⟨⟨Nat.zero_le _, (y1 p hp).1.2⟩, (y1 p hp).2⟩, fun p hp => ⟨Nat.zero_le _, (y2 p hp).2⟩, y3⟩, ea.2.2.2 ▸ e2 t ht⟩

end Refine.SeedEngineFirm.Builder.Tidy
