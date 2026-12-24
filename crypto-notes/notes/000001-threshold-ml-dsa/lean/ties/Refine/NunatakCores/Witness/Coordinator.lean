import Refine.NunatakCores.Proof.Armed
import Refine.NunatakCores.Proof.Coordinator.Hosts
import Refine.NunatakCores.Proof.Coordinator.Round
import Refine.NunatakCores.Witness.Party
/-! # A coordinator that fits, takes a batch and sends Start -/
noncomputable section
namespace Refine.NunatakCores.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.NunatakCores.Proof Classical
open nunatak_cores.coordinator (Coordinator)
open Common (Bytes)

/-- A batch in work on the order with one attempt, and what it shows: g of the nonce and D, all zeros. -/
def oneWork : coordinator.Work := ⟨none, oneOrder, zero64⟩
def zeroSeen : items.Seen := ⟨zero64, one (0#usize, copies 1280 0#u8 (by omega)), one (false, copies 1536 0#u32 (by omega))⟩
def noBoard : Board := ⟨[], [], [], (0, 0), none, [], none, none, none, none, false, [], none, [], ⟨0, 0, 0, 0, 0, 0⟩⟩

theorem seen_fits : FitSeen oneOrder zeroSeen ∧ Fresh { noBoard with work := some oneWork } oneOrder zeroSeen := by
  refine ⟨⟨by simp only [zeroSeen, one_val, oneOrder_named]; rfl, fun a ha => ?_, by simp only [zeroSeen, one_val]; simp⟩,
    by simp [Board.ids, noBoard], by simp [Board.pending, Board.flights, noBoard], fun y hy => ?_, fun a ha _ => ?_⟩
  · simp only [zeroSeen, one_val, List.mem_singleton] at ha
    rw [ha, copies_val, List.length_replicate]
  · simp only [zeroSeen, one_val, List.mem_singleton] at hy
    rw [hy, copies_val]
    refine ⟨by rw [bytes_length, List.length_replicate], fun x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    rw [List.eq_of_mem_replicate hz]; decide
  · simp only [oneOrder_named, List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at ha
    exact ⟨_, by simp only [zeroSeen, one_val]; exact List.mem_singleton_self _, by simp [ha]⟩

/-- After this pass one attempt is ready, and nothing else has changed that signing reads. -/
theorem seen_passes : let b := Board.pass { noBoard with work := some oneWork } oneWork zeroSeen
    (∃ names d, b.ready = [⟨(List.replicate 64 0, 0), names, d⟩]) ∧ b.items.length = 2 ∧ b.spent = [] ∧ b.dropped = [] ∧ b.closing = [] ∧
    b.current = none ∧ b.ahead = none ∧ b.counts = ⟨0, 0, 0, 0, 0, 0⟩ := by
  have g : bytes zero64.val = List.replicate 64 0 := by simp [zero64, bytes]; rfl
  simp [Board.pass, Board.hold, placeOf, noBoard, oneWork, namesOf, oneOrder_named, zeroSeen, one_val, g, List.range_succ, List.filter_cons]


/-- **The premises on a coordinator hold together**, with a batch in work and what it shows. -/
theorem coordinator [nunatak_cores.Ext] (W : Words64) : ∃ c w s, c.work = some w ∧ FitCoordinator c ∧ Room (board c) ∧ Tracked c (board c) ∧
    FitSeen w.order s ∧ Fresh (board c) w.order s ∧ c.group.profile = oneBlock ∧ c.approvers = 0#u32 ∧
    w = oneWork ∧ s = zeroSeen ∧ board c = { noBoard with work := some oneWork } := by
  obtain ⟨sh, k, hs, -, ⟨⟨serves, holders, -⟩, -⟩, ep, -⟩ := share oneBlock oneBlock_row 0#usize (by decide)
  obtain ⟨r, -, hr⟩ := spec_imp_exists (Coord.founds_holds W sh.group k.terms zero64 3#u32 7#u32 0#u32 hs.group)
  rw [if_pos ⟨serves, holders, ep ▸ oneOrder_ordered.approvers, by
    rw [ep]; show (members 3).card = 2 ∧ (members 7).card = 3 ∧ members 3 ⊆ members 7 ∧ 7 < 2 ^ 3; decide +kernel⟩] at hr
  obtain ⟨c, -, h, eg, -, -, -, -, ea, -, eb⟩ := hr
  have ep : c.group.profile = oneBlock := eg ▸ ep
  have eb' : board { c with work := some oneWork } = { noBoard with work := some oneWork } :=
    congrArg (fun b : Board => { b with work := some oneWork }) eb
  refine ⟨{ c with work := some oneWork }, oneWork, zeroSeen, rfl, ⟨h.group, h.key, h.limits, h.roles, h.approvers, h.asked, h.parts, h.ready,
    h.current, h.ahead, h.macs, fun w hw => ?_, h.ended⟩, ?_, ?_, seen_fits.1, eb' ▸ seen_fits.2, ep, ea, rfl, rfl, eb'⟩
  · cases hw
    simp [oneWork, oneOrder_named, ep, oneBlock]
  · rw [eb']; simp [Room, noBoard]
  · rw [eb']
    refine ⟨?_, ?_, ?_, fun w hw => ?_, ?_⟩
    any_goals simp [Board.ids, Board.pending, Board.flights, noBoard]
    cases hw
    simp [oneWork, carried, carriedAt, oneOrder_named, ep, oneBlock]

/-- **After a pass, begin sends Start to both signers.** Control: a round on no answers is then refused. -/
theorem sends [nunatak_cores.Ext] (W : Words64) : ∃ (c c' c'' : Coordinator) (ctx M : Slice U8) (m : alloc.vec.Vec (alloc.vec.Vec U8)) (answers : Slice (alloc.vec.Vec U8)),
    FitCoordinator c ∧ Room (board c) ∧ Tracked c (board c) ∧ Coordinator.begin c ctx M = .ok (.Ok (.Send m), c') ∧
    strings m.val = List.replicate 2 (head 0 (List.replicate 64 0, 0)) ∧ Armed c' (board c') ∧
    Coordinator.round c' answers = .ok (.Err .Malformed, c'') := by
  obtain ⟨d, _, _, hw, hd, hr, ht, hs, hf, ep, ea, rfl, rfl, eb⟩ := coordinator W
  obtain ⟨c, -, sc, hc, ec⟩ := spec_imp_exists (Coord.pass_spec W d oneWork oneWork zeroSeen (board d) hw ⟨rfl, rfl⟩ (by rw [eb]) hd hr hs)
  have tc : Tracked c (board c) := by
    have := ((((staysArmed_holds d).2 _ ht).2.2.2.2.2.2.2.2 oneWork hw).2 _ hs hf).1
    rw [ec]
    exact ⟨this.apart, sc.1 ▸ this.finds, sc.1 ▸ this.nonces, sc.1 ▸ this.work, this.ended⟩
  obtain ⟨⟨names, dif, e1⟩, e2, e3, e4, e5, e6, e7, e8⟩ := seen_passes
  rw [← eb, ← ec] at e1 e2 e3 e4 e5 e6 e7 e8
  have rc : Room (board c) := by simp [Room, e1, e2, e3, e4, e5, e6, e8]
  have pc : T c.group.profile = 2 := by rw [sc.1, ep]; rfl
  have ac : c.approvers.val = 0 := by rw [sc.2.2.2.2.2.2.1, ea]; rfl
  let none' : Slice U8 := (alloc.vec.Vec.new U8).deref
  let no : Slice (alloc.vec.Vec U8) := (alloc.vec.Vec.new _).deref
  obtain ⟨⟨r, c'⟩, er, hr, sc', hc', ec'⟩ := spec_imp_exists ((Coord.coordinates_holds W c hc rc).1 none' none')
  have tc' : Armed c (board c') := ec' ▸ ((staysArmed_holds c).2 _ (((staysArmed_holds c).2 _ tc).2.1 _ _).1).1
  simp [none', Board.begin, Board.closeFlights, Board.closeIf, Board.unapprove, Board.goOn, Board.opens, Board.unapproved, Board.closed,
    Board.start, e1, e5, e6, e7, ac, pc, Option.filter] at hr ec'
  have rc' : Room (board c') := by rw [ec']; simp [Room, e2, e3, e4, e8]
  have ac' : Armed c' (board c') := fun f h => sc'.1 ▸ tc' f h
  obtain ⟨⟨x, c''⟩, ex, hx, -⟩ := spec_imp_exists (((Coord.coordinates_holds W c' hc' rc').2.2 no).2 ac')
  rw [ec'] at hx
  simp [no, Board.round, Board.answered, Sizes, strings, sc'.1, pc, Board.refuse] at hx
  rcases r with (m | _ | _ | _) | _ <;> try cases hr
  rcases x with _ | why <;> cases hx
  exact ⟨c, c', c'', none', none', m, no, hc, rc, tc, er, Next.send.inj hr, ac', ex⟩

end Refine.NunatakCores.Witness
