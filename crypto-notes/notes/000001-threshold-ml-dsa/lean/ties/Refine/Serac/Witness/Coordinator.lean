import Refine.Serac.Proof.Coordinator
import Refine.Serac.Witness.Keys
import Refine.SeedEngine.Witness.Plan
/-! # A coordinator that fits, takes a pool of kits and sends Start -/
noncomputable section
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Refine.Serac.Proof Classical
open serac.coordinator (Coordinator)
open serac.profile (Profile)
open Refine.NunatakCores (head)
open Refine.NunatakCores.Witness (copies copies_val)
open seed_engine.relay (Relay)


/-- **Under each row a new coordinator fits.** -/
theorem coordinator (W : Words64) (p : Profile) (h : Row p) : ∃ c, FitCoordinator c ∧ c.group.profile = p ∧ board c = empty := by
  have s := h.sizes
  obtain ⟨sh, k, hs, -, ⟨⟨serves, holders, -⟩, -⟩, rfl, -, -⟩ := share p h 0#usize (by show 0 < N p; omega)
  have : 2 ^ T sh.group.profile ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨S, eS⟩ : ∃ S : U32, S.val = 2 ^ T sh.group.profile - 1 := ⟨⟨BitVec.ofNat 32 _⟩, u32_mk_val _ (by omega)⟩
  obtain ⟨r, -, hr⟩ := spec_imp_exists (Coord.founds_holds W sh.group k.terms S hs.group)
  rw [if_pos ⟨eS ▸ chosen _ h, serves, holders⟩] at hr
  obtain ⟨c, -, h, eg, -, -, -, eb, -⟩ := hr
  exact ⟨c, h, by rw [eg], eb⟩

/-- **Some batch that has ended passes with one kit.** Control: with no ended batch, passed refuses. In the proof the kit is of the second kind. -/
theorem passes [serac.Ext] (W : Words64) (ended : Bool) : ∃ c c' answers r, FitCoordinator c ∧ Room (board c) ∧ Ended (board c) ended ∧
    Coordinator.passed c answers = .ok (r, c') ∧
    if ended then r = .Ok () ∧ (board c').pools.map (·.free.length) = [1] else r = .Err .Order ∧ (board c').pools = [] := by
  obtain ⟨c, hc, ep, eb⟩ := coordinator W threeOfFour rows.2.1
  let P := Batch.Witness.adder
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Usize.add_spec (x := P.rounds.len) (y := 2#usize) (by
    have := usize_big; have : P.rounds.val.length ≤ 99 := by decide +kernel
    simp; omega))
  let w : coordinator.Work := ⟨⟨P, .new _, Array.repeat 64#usize 0#u8, if ended then n else 0#usize, .new _,
    ⟨.new _, .new _, .new _, none, .new _⟩, false⟩, none, c.signers, .Kits 1#usize⟩
  let answers := (copies 4 (alloc.vec.Vec.new U8) (by omega)).deref
  have eb' : board { c with work := some w } = { empty with work := some w } := congrArg (fun b : Board => { b with work := some w }) eb
  have fit : FitCoordinator { c with work := some w } :=
    { hc with work := by rintro _ ⟨⟩; exact ⟨by simp [w, countOf], by simp [w, named], by simp [w, kindOf]⟩ }
  have room : Room (board { c with work := some w }) := by rw [eb']; simp [Room, empty]
  have e : Ended (board { c with work := some w }) ended := by
    rintro _ ⟨⟩
    cases ended <;> simp [w, Relay.ended, seed_engine.program.Plan.impl.rounds, en, UScalar.eq_equiv, hn]
  have := ((Coord.hosts_holds W _ fit room).2.1 ended e).2 answers
  rw [eb'] at this
  cases ended <;> simp [Board.deposits, answers, strings, copies_val, ep, threeOfFour, N, w, Option.filter] at this
  · obtain ⟨⟨r, c'⟩, er, h1, -, -, h2⟩ := spec_imp_exists this
    exact ⟨_, c', answers, r, fit, room, e, er, h1, by rw [h2]; rfl⟩
  · obtain ⟨⟨r, c'⟩, er, h1, -, -, h2⟩ := spec_imp_exists (this [] ⟨rfl, by simp, by simp [kindOf]⟩)
    exact ⟨_, c', answers, r, fit, room, e, er, h1, by rw [h2]; simp [Board.pass, empty]⟩

/-- **begin sends Start to both signers.** Control: a round on some answers is then refused. In the proof there are no answers. -/
theorem sends [serac.Ext] (W : Words64) : ∃ (c c' c'' : Coordinator) (ctx M : Slice U8) (m : alloc.vec.Vec (alloc.vec.Vec U8)) (answers : Slice (alloc.vec.Vec U8)),
    FitCoordinator c ∧ Room (board c) ∧ Coordinator.begin c ctx M = .ok (.Ok (.Send m), c') ∧
    strings m.val = List.replicate 2 (head 0 (List.replicate 64 0, 0)) ∧ Armed c' (board c') ∧
    Coordinator.round c' answers = .ok (.Err .Malformed, c'') := by
  obtain ⟨d, hd, ep, eb⟩ := coordinator W twoOfThree rows.1
  let g := Array.repeat 64#usize 0#u8
  have eg : bytes g.val = List.replicate 64 0 := by simp [g, bytes]; rfl
  let a : coordinator.Ready := ⟨g, 0#usize, copies 3 ⟨g, 0#usize⟩ (by omega), copies 1536 0#u32 (by omega)⟩
  let c := { d with ready := copies 1 a (by omega) }
  have ec : board c = { empty with ready := [due a] } := by rw [← eb]; simp [c, board, copies_val]
  have hc : FitCoordinator c := by
    refine { hd with ready := ?_ }
    rw [ec]; rintro _ (_ | ⟨_, ⟨⟩⟩)
    exact ⟨by
      rw [show c.group.profile = _ from ep]; simp only [due, a, copies_val, List.length_map, List.length_replicate]; rfl, by simp only [due, a, copies_val, nats_length, List.length_replicate]⟩
  have rc : Room (board c) := by rw [ec]; simp [Room, empty]
  have pc : T c.group.profile = 2 := by rw [show c.group.profile = _ from ep]; rfl
  let none' : Slice U8 := (alloc.vec.Vec.new U8).deref
  let no : Slice (alloc.vec.Vec U8) := (alloc.vec.Vec.new _).deref
  obtain ⟨⟨r, c'⟩, er, hr, sc', hc', ec'⟩ := spec_imp_exists ((Coord.coordinates_holds W c hc rc).1 none' none')
  simp [ec, empty, none', Board.begin, Board.closeFlights, Board.closeIf, Board.cutIf, Board.retell, Board.goOn, Board.settle, Board.promote, Board.opens, Board.closed,
    Board.start, Board.tried, pc] at hr ec'
  have rc' : Room (board c') := by rw [ec']; simp [Room]
  have ac' : Armed c' (board c') := by rw [ec']; rintro _ _ ⟨⟩ h; simp at h
  have two := Coord.listed_length hc'.signers
  rw [sc'.1, pc] at two
  obtain ⟨⟨x, c''⟩, ex, hx, -⟩ := spec_imp_exists ((Coord.coordinates_holds W c' hc' rc').2.2 no _ ac' (by
    rw [ec', Board.round]
    exact if_pos fun e => by simpa [no, strings, two] using congrArg List.length e))
  rcases r with (m | _ | _) | _ <;> try cases hr
  rcases x with _ | why <;> cases hx
  exact ⟨c, c', c'', none', none', m, no, hc, rc, er, by simpa [due, a, eg] using Next.send.inj hr, ac', ex⟩

end Refine.Serac.Witness
