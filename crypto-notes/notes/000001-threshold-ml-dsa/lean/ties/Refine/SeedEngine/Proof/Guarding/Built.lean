import Refine.SeedEngine.Proof.Apart
import Refine.SeedEngine.Proof.Guarding.Rule
import Refine.SeedEngine.Proof.Honest.OneBlind
import Refine.SeedEngine.Proof.Honest.SealedRuns
/-! # The plans of the builder without their guards -/
noncomputable section
namespace Refine.SeedEngine.Batch.Guarding
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Whole
open seed_engine.program hiding Ring Unit
variable {P : Plan} {c : Program} {n : ℕ}

theorem plain_bare (h : Plain P) : Plain (barePlan P) :=
  ⟨⟨⟨h.terms, h.parties, h.lengths, h.nodes, h.steps, h.publics, h.rounds⟩, h.batch, h.rings, h.kind.1, Nat.zero_and _⟩, h.whole⟩
theorem folds_bare {R : Type} [CommRing R] {C : Check.Checks R} {f} (h : Check.FoldsOk C P f) : Check.FoldsOk C (barePlan P) f :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩
theorem check_bare (h : Check.CheckOk P) : Check.CheckOk (barePlan P) := ⟨h.1, fun f hf => by
  have a := h.2 f hf
  cases e : f.ring <;> simp only [e] at a ⊢
  case L => exact ⟨⟨a.ring.ring, a.ring.lines, a.ring.size, a.ring.blocks, a.ring.last⟩, a.small, a.lines, a.counts, a.levels, a.last, a.further⟩
  case Six | Large6 => exact ⟨folds_bare a.1, a.2⟩
  all_goals exact folds_bare a⟩
theorem link_bare (h : LinkOk P) : LinkOk (barePlan P) :=
  ⟨h.link, h.lengths, h.ties, h.numbers, fun d hd => let a := h.dealers d hd; ⟨a.numbers, a.moduli, a.sums, a.depth, a.list, a.rows⟩⟩
theorem run_bare (h : RunOk P) : RunOk (barePlan P) :=
  ⟨plain_bare h.plain, ⟨h.draw.units, h.draw.regions, h.draw.copies, h.draw.apart, h.draw.order, h.draw.second⟩, h.readers, check_bare h.check, by
    have := h.link
    show if P.link.isSome then _ else _
    split <;> rename_i e <;> simp only [e, if_true, if_false, Bool.false_eq_true] at this
    exacts [⟨link_bare this.1, this.2⟩, this], h.blinds, h.batch⟩

open Build in
theorem fields_bare (h : Build.Built c n) (e : P ∈ finish c) (hp : ∀ x ∈ c.plan.nodes.val, PlainRing x.ring) : OnFields (barePlan P) := by
  obtain ⟨-, tn, ok, rfl⟩ := finish_some e
  have s := staged h
  have pl := h.plainClosed
  unfold closed at ok ⊢
  generalize checked (weigh (linked (opening c))) = d at *
  have hs := s.inv.1
  obtain ⟨a, b⟩ := pl hp
  have sm := hs.simple (s.runOk ok tn).plain.toRegular
  refine ⟨plain_bare (s.runOk ok tn).plain, ⟨a.1, a.2, a.3, a.4, fun G hG => ?_, b⟩, ⟨sm.batch, sm.steps, sm.lines, sm.picks⟩, rfl⟩
  obtain ⟨r, hr, rfl⟩ := mem_get hG
  rw [show (barePlan (settle d).plan).regions = (settle d).plan.regions from rfl, settle_length hs] at hr
  rw [show (barePlan (settle d).plan).regions.val[r]! = _ from settle_region hs hr]
  exact (a.5 _ (get_mem hr) :)

/-- The blinds of a ring hold one value in all slots, if the table covers what all targets draw under one name. -/
theorem one_blind {aes k setup seed id} {T : Table} {mem : ℕ → Mem} (ok : RunOk P) (hP : OnFields P) (pl : Placed P) (ap : Apart P) (wi : T.Wired P)
    (A : Agree P.terms setup seed k) (cov : ∀ j ∈ allTargets P, T.Covers j (drawn aes P (k j) .Blind id (mem j))) :
    ∀ f ∈ P.folds.val, ∀ w ∈ f.further.val, T.values w.val = T.values f.blinds.val := by
  intro f hf w hw
  have card : P.terms.f.val < (members (preparers P)).card := by have := hP.parties.2.2.1; omega
  have val (v : ℕ) (hv : v < P.nodes.val.length) (r a) (o : (node P v).op = .Drawn r a) (u : (region P r.val).stream = .Blind) :
      T.values v = pieceSum aes P.terms setup seed id (region P r.val) (node P v) a.val := by
    have d := (drawShares_holds aes P setup seed k .Blind id mem hP A v hv r a o u).1 _ hP.preparers_lt
    have s := wi.shared v hv fun c => by have := (pl.sums v hv).2.2.1 c; rw [o] at this; cases this
    exact shares_unique hP card s (d.congr (fun j hj => (cov j (target_of hj)).points v (d.2.1 j hj).there) rfl)
  obtain ⟨⟨lt, i', a', o', -, u, -⟩, i, o, more⟩ := ap.blinds f hf
  obtain ⟨r, o1, cp⟩ := more w hw
  rw [o] at o'
  cases o'
  obtain ⟨w1, w2, w3⟩ := (ok.blinds f hf).2.2 w (List.mem_cons_of_mem _ hw)
  obtain ⟨-, b2, b3⟩ := (ok.blinds f hf).2.2 f.blinds List.mem_cons_self
  obtain ⟨-, -, -, -, g1, g2, g3, -, g4, -⟩ := (ap.copies r.val (ap.wires _ w1 r _ o1).1 _ cp).1
  rw [val _ w1 r _ o1 (g3.trans u), val _ lt _ _ o u]
  simp only [pieceSum, overAll, w2, w3, b2, b3, g1, g2, g3, g4]

theorem built_holds : Built := fun b n h P e => by
  obtain ⟨R, F, -⟩ := Build.finish_ok h e
  refine ⟨fun hp => ⟨fields_bare h e hp, fun g => ⟨fields_bare h e hp, fun z => ?_, R.plain.kind.2⟩⟩, fun aes k T c x z x' m wi go pre S cl ti => ?_⟩
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 g
    have := (build_rule h e s hs).1
    rw [guards, hs] at z
    simp [show s.guards.val = 0 from z, members] at this
  have pl := builtPlaced_holds b n h P e
  have dl := builtDealing_holds b n h P e
  have ap := laidApart_holds b n h P e
  have pl' : Placed (barePlan P) := ⟨pl.panels, pl.apart, pl.sums, pl.masks, pl.lines, pl.folds, pl.link⟩
  refine ⟨⟨run_bare R, ⟨F.weighed, F.drawn, F.shown, F.masks, F.also, F.forms, F.lines, F.folds, F.link⟩, pl', builtPanels_holds b n h P e,
    ⟨dl.once, dl.apart, dl.wires⟩, wi⟩, ?_, go, pre, S, cl, ti⟩
  obtain ⟨y, go', _, -, tw⟩ := Twins.to_plain go
  obtain ⟨id, hid⟩ := LinkRun.one_name go'
  obtain ⟨setup, seed, A⟩ := S.keys
  refine one_blind (P := barePlan P) (aes := aes) (id := id) (mem := fun j => (z j).mem) (run_bare R) S.plan.fields pl'
    ⟨ap.regions, ap.copies, ap.wires, ap.masks, ap.last, ap.blinds, ap.coins⟩ wi A.bare fun j hj => ?_
  have a := (pre j hj).2.2
  obtain ⟨_, _, t⟩ := (tw j hj).1.1
  have r : (z j).rid = id := (LinkRun.prepare_alike (pre j hj).1).rid.trans (by rw [← hid j hj, t]; rfl)
  rw [Party.withBlinds, (S.state j hj).1, r] at a
  exact a

end Refine.SeedEngine.Batch.Guarding
