import MoulinHelped.Model.Bytes.Coordinator
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (S : Finset (Party G)) (K : Size) (key : KeyInfo) (x y : ℕ × ℕ) (i : Party G)

abbrev rk (x : ℕ × ℕ) : KeyInfo := { key with runNo := x.1, keyNo := x.2 }
abbrev tk (x : ℕ × ℕ) : Task G := .batch S (rk key x) K
namespace Twin
theorem old : Task.parties (tk S K key x) = Task.parties (tk S K key y) := rfl
theorem k : Task.slots (tk S K key x) = Task.slots (tk S K key y) := rfl
theorem f : Task.f (tk S K key x) = Task.f (tk S K key y) := rfl
theorem tries : Task.attempts (tk S K key x) = Task.attempts (tk S K key y) := rfl
theorem row : Task.row (tk S K key x) = Task.row (tk S K key y) := rfl
theorem holders : Task.holders (tk S K key x) = Task.holders (tk S K key y) := by rcases K with ⟨K, _ | k, w, T⟩ <;> rfl
theorem guards : Task.macCount (tk S K key x) = Task.macCount (tk S K key y) := rfl
theorem dealers : Task.dealers (tk S K key x) = Task.dealers (tk S K key y) := by rcases K with ⟨K, _ | k, w, T⟩ <;> rfl

theorem rounders : Task.rounders (tk S K key x) = Task.rounders (tk S K key y) := by rcases K with ⟨K, _ | k, w, T⟩ <;> rfl

theorem tplan : Task.plan (tk S K key x) = Task.plan (tk S K key y) := rfl
theorem olds : Task.partyList (tk S K key x) = Task.partyList (tk S K key y) := rfl
theorem audits : Task.audits (tk S K key x) = Task.audits (tk S K key y) := rfl
theorem cands : Task.candidates (tk S K key x) = Task.candidates (tk S K key y) := rfl
theorem live : candidateOf (tk S K key x) = candidateOf (tk S K key y) := rfl
theorem rounded : MoulinHelped.rounded (tk S K key x) = MoulinHelped.rounded (tk S K key y) := rfl
theorem coin : openCoin (tk S K key x) = openCoin (tk S K key y) := by rcases K with ⟨K, _ | k, w, T⟩ <;> rfl

theorem ppoints : Plan.points (tk S K key x) = Plan.points (tk S K key y) := by rcases K with ⟨K, _ | k, w, T⟩ <;> rfl

theorem d : deg (tk S K key x) = deg (tk S K key y) := by
  delta deg; simp only [k S K key x y, f S K key x y]
theorem c : polysPerUnit (tk S K key x) = polysPerUnit (tk S K key y) := by
  delta polysPerUnit; simp only [k S K key x y]
theorem T : attemptGroups (tk S K key x) = attemptGroups (tk S K key y) := by
  delta attemptGroups; simp only [k S K key x y, tries S K key x y]
theorem B : polysPerVector (tk S K key x) = polysPerVector (tk S K key y) := by
  delta polysPerVector; simp only [tries S K key x y, c S K key x y]
theorem width : Packed.width (tk S K key x) = Packed.width (tk S K key y) := by
  delta Packed.width; simp only [old S K key x y, f S K key x y]
theorem roots : Packed.roots (tk S K key x) = Packed.roots (tk S K key y) := by
  delta Packed.roots; simp only [T S K key x y, B S K key x y]
theorem mixing : Packed.mixing (tk S K key x) = Packed.mixing (tk S K key y) := by
  delta Packed.mixing; simp only [tries S K key x y, c S K key x y, width S K key x y]
theorem tied : Packed.tied (tk S K key x) = Packed.tied (tk S K key y) := by
  delta Packed.tied; simp only [cands S K key x y, c S K key x y, T S K key x y, width S K key x y]
theorem mixAt : Packed.mixAt (tk S K key x) = Packed.mixAt (tk S K key y) := by
  delta Packed.mixAt; simp only [c S K key x y, width S K key x y]
theorem tieAt : Packed.tieAt (tk S K key x) = Packed.tieAt (tk S K key y) := by
  delta Packed.tieAt; simp only [k S K key x y, width S K key x y]
theorem rest : Packed.rest (tk S K key x) = Packed.rest (tk S K key y) := by
  delta Packed.rest; simp only [k S K key x y, width S K key x y, mixing S K key x y, tied S K key x y]
theorem zeroed : Packed.zeroed (tk S K key x) = Packed.zeroed (tk S K key y) := by
  delta Packed.zeroed; simp only [T S K key x y, B S K key x y, roots S K key x y]
theorem start : Packed.start (tk S K key x) = Packed.start (tk S K key y) := by
  delta Packed.start; simp only [zeroed S K key x y]
theorem ahead : Packed.ahead (tk S K key x) = Packed.ahead (tk S K key y) := by
  delta Packed.ahead; simp only [B S K key x y]
theorem shown : openedIn (tk S K key x) = openedIn (tk S K key y) := by
  delta openedIn; simp only [T S K key x y, zeroed S K key x y, ahead S K key x y]
theorem coverings : coverDealings (tk S K key x) = coverDealings (tk S K key y) := by
  delta coverDealings; simp only [width S K key x y, mixing S K key x y, tied S K key x y, start S K key x y]
theorem plan : Packed.plan (tk S K key x) = Packed.plan (tk S K key y) := by
  delta Packed.plan; simp only [tries S K key x y, tplan S K key x y, c S K key x y, T S K key x y, B S K key x y]
theorem count : Packed.count (tk S K key x) = Packed.count (tk S K key y) := by
  delta Packed.count; simp only [tries S K key x y, cands S K key x y, rest S K key x y, start S K key x y, plan S K key x y, guards S K key x y]

theorem gives : Packed.gives (tk S K key x) = Packed.gives (tk S K key y) := by
  delta Packed.gives; simp only [k S K key x y, B S K key x y, roots S K key x y, zeroed S K key x y, count S K key x y]
theorem place : Packed.place (tk S K key x) = Packed.place (tk S K key y) := by
  delta Packed.place; simp only [gives S K key x y]
theorem seats : dealtTo (tk S K key x) = dealtTo (tk S K key y) := by
  delta dealtTo; simp only [old S K key x y, holders S K key x y]
theorem degree : Packed.degree (tk S K key x) = Packed.degree (tk S K key y) := by
  delta Packed.degree; simp only [f S K key x y, d S K key x y]
theorem opened : openParties (tk S K key x) = openParties (tk S K key y) := by
  delta openParties; simp only [seats S K key x y, degree S K key x y]
theorem told : toldParties (tk S K key x) = toldParties (tk S K key y) := by
  delta toldParties; simp only [seats S K key x y, opened S K key x y]
theorem poly : Packed.poly (tk S K key x) = Packed.poly (tk S K key y) := by
  delta Packed.poly; simp only [seats S K key x y, told S K key x y]
theorem entry : Packed.entry (tk S K key x) = Packed.entry (tk S K key y) := by
  delta Packed.entry; simp only [width S K key x y, count S K key x y, told S K key x y, poly S K key x y]
theorem outputs : Packed.outputs (tk S K key x) = Packed.outputs (tk S K key y) := by
  delta Packed.outputs; simp only [old S K key x y, width S K key x y]
theorem points : Packed.points (tk S K key x) = Packed.points (tk S K key y) := by
  delta Packed.points; simp only [count S K key x y, place S K key x y, seats S K key x y, poly S K key x y, outputs S K key x y]
theorem held : eval (tk S K key x) = eval (tk S K key y) := by
  delta eval; simp only [points S K key x y]
theorem cx : nonceMask (tk S K key x) = nonceMask (tk S K key y) := by
  delta nonceMask; simp only [c S K key x y, tieAt S K key x y, points S K key x y]
theorem tie : Packed.tie (tk S K key x) = Packed.tie (tk S K key y) := by
  delta Packed.tie; simp only [k S K key x y, c S K key x y, mixing S K key x y, tied S K key x y, poly S K key x y]
theorem cover : Packed.cover (tk S K key x) = Packed.cover (tk S K key y) := by
  delta Packed.cover; simp only [old S K key x y, tie S K key x y]
theorem toldCovers : Packed.toldCovers (tk S K key x) = Packed.toldCovers (tk S K key y) := by
  delta Packed.toldCovers; simp only [old S K key x y, k S K key x y, coverings S K key x y, tie S K key x y, cover S K key x y]
theorem covers : Packed.covers (tk S K key x) = Packed.covers (tk S K key y) := by
  delta Packed.covers; simp only [outputs S K key x y, cover S K key x y]
theorem pcx : Plan.nonceMask (tk S K key x) = Plan.nonceMask (tk S K key y) := by
  delta Plan.nonceMask; simp only [k S K key x y, ppoints S K key x y, cx S K key x y]
theorem rounding : Plan.weightedMask (tk S K key x) = Plan.weightedMask (tk S K key y) := by
  delta Plan.weightedMask; simp only [rounders S K key x y, pcx S K key x y]
theorem share : Plan.additiveShare (tk S K key x) = Plan.additiveShare (tk S K key y) := by
  delta Plan.additiveShare; simp only [rounders S K key x y, rounding S K key x y]
theorem py : Plan.roundedShare (tk S K key x) = Plan.roundedShare (tk S K key y) := by
  delta Plan.roundedShare; simp only [rounded S K key x y, share S K key x y]
theorem field : Plan.roundingMessage (tk S K key x) = Plan.roundingMessage (tk S K key y) := by
  delta Plan.roundingMessage; simp only [rounders S K key x y, cands S K key x y, rounding S K key x y, py S K key x y]
theorem paudit : Plan.audit (tk S K key x) = Plan.audit (tk S K key y) := by rcases K with ⟨K, _ | k, w, T⟩ <;> rfl

theorem padded : PartyState.padded (tk S K key x) = PartyState.padded (tk S K key y) := by
  delta PartyState.padded; simp only [dealers S K key x y]
theorem given : Packed.given (tk S K key x) = Packed.given (tk S K key y) := by
  delta Packed.given; simp only [place S K key x y]
theorem a : plainValue (tk S K key x) = plainValue (tk S K key y) := by
  delta plainValue; simp only [rest S K key x y]
theorem kept : keptValue (tk S K key x) = keptValue (tk S K key y) := by
  delta keptValue; simp only [rest S K key x y]
theorem tiedOf : Packed.tiedOf (tk S K key x) = Packed.tiedOf (tk S K key y) := by
  delta Packed.tiedOf; simp only [cands S K key x y, live S K key x y, c S K key x y, T S K key x y]
theorem coverOf : Packed.coverOf (tk S K key x) = Packed.coverOf (tk S K key y) := by
  delta Packed.coverOf; simp only [T S K key x y, B S K key x y, width S K key x y, mixing S K key x y, tied S K key x y, mixAt S K key x y, start S K key x y, ahead S K key x y, tiedOf S K key x y]
theorem out : Packed.out (tk S K key x) = Packed.out (tk S K key y) := by
  delta Packed.out; simp only [B S K key x y, start S K key x y, given S K key x y, a S K key x y]
theorem mixed : Packed.mixed (tk S K key x) = Packed.mixed (tk S K key y) := by
  delta Packed.mixed; simp only [mixAt S K key x y, given S K key x y]
theorem nx : nonceSlot (tk S K key x) = nonceSlot (tk S K key y) := by
  delta nonceSlot; simp only [k S K key x y, tieAt S K key x y, given S K key x y, tiedOf S K key x y]
theorem inBlock : Packed.inBlock (tk S K key x) = Packed.inBlock (tk S K key y) := by
  delta Packed.inBlock; simp only [c S K key x y]
theorem sign : Packed.sign (tk S K key x) = Packed.sign (tk S K key y) := by
  delta Packed.sign; simp only [roots S K key x y, given S K key x y, a S K key x y]
theorem signs : Packed.signs (tk S K key x) = Packed.signs (tk S K key y) := by
  delta Packed.signs; simp only [inBlock S K key x y, sign S K key x y]
theorem program : Packed.program (tk S K key x) = Packed.program (tk S K key y) := by
  delta Packed.program; simp only [c S K key x y, T S K key x y, B S K key x y, zeroed S K key x y, out S K key x y, inBlock S K key x y, sign S K key x y, signs S K key x y]
theorem leading : Packed.leading (tk S K key x) = Packed.leading (tk S K key y) := by
  delta Packed.leading; simp only [c S K key x y, ahead S K key x y, out S K key x y, mixed S K key x y, nx S K key x y, inBlock S K key x y, signs S K key x y]
theorem nxOf : nonceCoeffs (tk S K key x) = nonceCoeffs (tk S K key y) := by
  delta nonceCoeffs; simp only [c S K key x y, nx S K key x y]
theorem us : crossRelations (tk S K key x) = crossRelations (tk S K key y) := by
  delta crossRelations; simp only [tries S K key x y, row S K key x y, kept S K key x y, nxOf S K key x y]
theorem showing : covered (tk S K key x) = covered (tk S K key y) := by
  delta covered; simp only [held S K key x y, covers S K key x y, coverOf S K key x y]
theorem echo : Packed.echo (tk S K key x) = Packed.echo (tk S K key y) := by
  delta Packed.echo; simp only [old S K key x y, holders S K key x y]
theorem omega : mixWeight (tk S K key x) = mixWeight (tk S K key y) := by
  delta mixWeight; simp only [k S K key x y, c S K key x y]
theorem first : packedPart (tk S K key x) = packedPart (tk S K key y) := by
  delta packedPart; simp only [tries S K key x y, c S K key x y, roots S K key x y, zeroed S K key x y, mixed S K key x y, omega S K key x y]
theorem second : plainPart (tk S K key x) = plainPart (tk S K key y) := by
  delta plainPart; simp only [k S K key x y]
theorem summing : Packed.foldRound (tk S K key x) = Packed.foldRound (tk S K key y) := by
  delta Packed.foldRound; simp only [old S K key x y, k S K key x y, dealers S K key x y]
theorem fitOf : Packed.fitOf (tk S K key x) = Packed.fitOf (tk S K key y) := by
  delta Packed.fitOf; simp only [count S K key x y, place S K key x y, points S K key x y]
theorem check : Packed.check (tk S K key x) = Packed.check (tk S K key y) := by
  delta Packed.check; simp only [old S K key x y, k S K key x y, f S K key x y, tries S K key x y, dealers S K key x y, cands S K key x y, coin S K key x y, holders S K key x y, d S K key x y, rest S K key x y, plan S K key x y, count S K key x y, points S K key x y, held S K key x y, echo S K key x y, first S K key x y, second S K key x y, summing S K key x y, fitOf S K key x y, guards S K key x y]

theorem dy : RoundLog.roundingSum (tk S K key x) = RoundLog.roundingSum (tk S K key y) := by
  delta RoundLog.roundingSum; simp only [rounders S K key x y]
theorem haudit : RoundLog.audit (tk S K key x) = RoundLog.audit (tk S K key y) := by rcases K with ⟨K, _ | k, w, T⟩ <;> rfl

theorem read : RoundLog.read (tk S K key x) = RoundLog.read (tk S K key y) := by
  delta RoundLog.read; simp only [old S K key x y, k S K key x y, outputs S K key x y, coverOf S K key x y]
theorem give : givenPoint (tk S K key x) = givenPoint (tk S K key y) := by
  delta givenPoint; simp only [f S K key x y, seats S K key x y]
theorem hgives : RoundLog.gives (tk S K key x) = RoundLog.gives (tk S K key y) := by
  delta RoundLog.gives; simp only [k S K key x y, c S K key x y, B S K key x y, roots S K key x y, outputs S K key x y, read S K key x y, give S K key x y]
theorem squared : RoundLog.SquaresOk (tk S K key x) = RoundLog.SquaresOk (tk S K key y) := by
  delta RoundLog.SquaresOk; simp only [k S K key x y, roots S K key x y, read S K key x y]
theorem word : RoundLog.word (tk S K key x) = RoundLog.word (tk S K key y) := by
  delta RoundLog.word; simp only [live S K key x y, rounded S K key x y, c S K key x y, dy S K key x y, read S K key x y]
theorem clear : RoundLog.clear (tk S K key x) = RoundLog.clear (tk S K key y) := by
  delta RoundLog.clear; simp only [k S K key x y, read S K key x y]
theorem vectors : MoulinHelped.vectors (tk S K key x) = MoulinHelped.vectors (tk S K key y) := by
  delta MoulinHelped.vectors; simp only [count S K key x y, gives S K key x y]
theorem toldAt : MoulinHelped.toldAt (tk S K key x) = MoulinHelped.toldAt (tk S K key y) := by
  delta MoulinHelped.toldAt; simp only [width S K key x y, seats S K key x y, told S K key x y]
theorem gotAt : MoulinHelped.gotAt (tk S K key x) = MoulinHelped.gotAt (tk S K key y) := by
  delta MoulinHelped.gotAt; simp only [f S K key x y, width S K key x y, seats S K key x y, opened S K key x y]
theorem packing : MoulinHelped.packing (tk S K key x) = MoulinHelped.packing (tk S K key y) := by
  delta MoulinHelped.packing; simp only [k S K key x y, shown S K key x y, coverings S K key x y, vectors S K key x y, toldAt S K key x y]
theorem body : Parts.body (tk S K key x) = Parts.body (tk S K key y) := by
  delta Parts.body; simp only [k S K key x y, shown S K key x y, coverings S K key x y, vectors S K key x y, toldAt S K key x y]
theorem hands : Task.receives (tk S K key x) = Task.receives (tk S K key y) := by
  delta Task.receives; simp only [k S K key x y, place S K key x y]
theorem placed : MoulinHelped.placed (tk S K key x) = MoulinHelped.placed (tk S K key y) := by
  delta MoulinHelped.placed; simp only [vectors S K key x y, gotAt S K key x y]
theorem shows (r) (p : Program Affine β) : ∀ n seen u,
    openings (tk S K key x) i r p n seen u = openings (tk S K key y) i r p n seen u := by
  induction p with
  | done b => exact fun _ _ _ => rfl
  | fail => exact fun _ _ _ => rfl
  | step c f ih =>
    intro n seen u
    simp only [openings, ih, leading S K key x y, tplan S K key x y, paudit S K key x y, showing S K key x y, a S K key x y,
      start S K key x y, padded S K key x y, tries S K key x y, us S K key x y, held S K key x y, out S K key x y, echo S K key x y,
      k S K key x y, T S K key x y, tieAt S K key x y, tiedOf S K key x y]
theorem engine : Packed.engine (tk S K key x) i = Packed.engine (tk S K key y) i := by
  simp only [Packed.engine, shows S K key x y, entry S K key x y, toldCovers S K key x y, echo S K key x y, showing S K key x y,
    roots S K key x y, a S K key x y, tplan S K key x y, field S K key x y, audits S K key x y, cands S K key x y, program S K key x y,
    given S K key x y, check S K key x y, us S K key x y, holders S K key x y, tries S K key x y, k S K key x y, held S K key x y,
    kept S K key x y, nxOf S K key x y, points S K key x y, live S K key x y]
  rfl
theorem flights : Task.rounds (tk S K key x) = Task.rounds (tk S K key y) := by
  rcases K with ⟨K, _ | k, w, T⟩
  · rfl
  simp only [Task.rounds, olds S _ key x y, rounders S _ key x y, seats S _ key x y, plan S _ key x y, cands S _ key x y,
    dealers S _ key x y, shown S _ key x y]
end Twin
end MoulinHelped.ByteBlame.Road
