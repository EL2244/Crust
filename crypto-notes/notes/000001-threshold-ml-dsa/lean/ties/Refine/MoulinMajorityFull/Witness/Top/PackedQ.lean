import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStepAdm
import Refine.MoulinMajorityFull.Proof.PartySound
import Refine.MoulinMajorityFull.Witness.Top.PackedSet
import Refine.MoulinMajorityFull.Witness.Top.Prem
/-! # The model of the party's calls starts the packed task

The objects are those of Witness.Top.PackedSet, at each table of kitP and for words of 64 bits. The model of the
party's calls starts on the seed of party 3 and the committee, with a disk that holds the stored share. It admits the
start of the packed task, and its first step waits with a message. That message is the first message of the game's
wire at a state that is written down here, and it is the helper's nonce of 64 bytes. No play is shown to reach that
state. -/
open MoulinMajority MoulinMajority.Check MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common

variable (X : Tables)
/-- The disk of party 3's host. It holds the bytes of shareP under the hash of the committee, and nothing else. -/
def diskP : Dig → Option Bytes := fun a => if a = digOf (X.hashed "cohort" [committeeP]) then some (shareP.bytes X) else none
/-- The public part of the stored share as the game holds it: run 0, key 0, committee 0, and ρ and t of zeros. -/
def infoP : KeyInfo := ⟨0, 0, 0, 0, 0⟩
def tP : MoulinMajority.Task five := .batch univ infoP ⟨4, 2, 3⟩
/-- The open state of the game: the host keys, the committee with its hash, and the stored share of party 3 with its name.
Each of its pair keys is the safe's first. -/
def wsP : Wires five := { pk := pkP, committees := [(0, committeeP, X.hashed "cohort" [committeeP])], stored := [(jP, nameP, infoP, fun _ => 0)] }
/-- The state of the game over ideal channels: no run, and the zero share of party 3. -/
def wholeP : GameState five := (⟨[], [], [], []⟩, ⟨[], [], [(jP, infoP, 0)], [], [], 0⟩)
/-- The safe, the layer of the game that holds the secrets: the host keys, the hedge with the count 0, and one pair key of
64 zero bytes. -/
def safeP : Safe five := { pk := pkP, hedge := (hedgeP, 0), pairs := [List.replicate 64 0] }
def safeH : Safe five := { safeP with hedge := (hedgeP, upTo 2 0) }
def osP : OnState five := ((wsP X, ((), wholeP)), (safeH, (seedP, [])))

def boxP (u : Fin 3 → Sixty) : Box := ⟨u, calmP, diskP X, 0⟩

def hostP (b0 : Box) : Host :=
  ⟨fun i => (List.ofFn (seedP jP)).getD i.val 0, hedgeP, 0, b0.tape, if b0.fault.fails then 0 else 3, true, b0.disk, b0.faults⟩
def qP (b0 : Box) : SignerQ moulin_majority_full.batch.Ready Signing := SignerQ.fresh X (hostP b0) committeeP
def tkP : Asked := askedP (X.hashed "cohort" [committeeP]) (X.keyHash 0 0)
def needP : NeedQ := .batch shareP (shareP.bytes X)
def runP : RunOf five := { c := 0, party := jP, kind := 2, owner := 1, parts := (tkP X).parts, slots := 2, w := 3 }
def pickP : Pick := fun _ _ p => p.support_nonempty.some

variable (r : Rest) (dr : Drawn)

theorem hostP_seed (b0 : Box) : (hostP b0).seed = seedP jP := by
  funext i
  show (List.ofFn (seedP jP)).getD i.val 0 = seedP jP i
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

theorem olds_tP : tP.partyList = List.finRange five.n := by
  show (univ : Finset (Fin five.n)).sort (· ≤ ·) = _
  exact Fin.sort_univ _

theorem committeeTakes_P : Words.committeeTakes (Tables.of kitP r dr) committeeP :=
  ⟨committeeFits_P, fun _ _ => decide_eq_true trivial⟩

theorem q_spawn (hw : System.Platform.numBits = 64) (b0 : Box) :
    SignerQ.first (B := moulin_majority_full.batch.Ready) (W := Signing) (Tables.of kitP r dr) (List.ofFn (seedP jP)) hedgeP committeeP 0 b0 = .ok (some (qP (Tables.of kitP r dr) b0)) := by
  unfold SignerQ.first
  have hl : committeeP.length ≤ Aeneas.Std.Usize.max := by
    rw [committeeP_length]; simp [Aeneas.Std.Usize.max, Aeneas.Std.UScalarTy.numBits, Aeneas.Std.Usize.numBits, hw]
  rw [if_neg (by norm_num), if_neg (not_not.2 hl), if_neg (not_not.2 (committeeTakes_P r dr)),
    if_pos ⟨by rw [List.length_ofFn], by simp [hedgeP, -List.reduceReplicate]⟩]
  rfl

theorem partsP (X : Tables) : (askedP (X.hashed "cohort" [committeeP]) (X.keyHash 0 0)).parts = [version, [4], [4], X.hashed "cohort" [committeeP], MoulinMajority.counted [1, 2, 3, 4, 5], nameP,
    [2, 3], X.keyHash 0 0] := rfl

theorem partiesP_all : (five.members 0).filter (fun i => (MoulinMajority.counted [1, 2, 3, 4, 5]).tail.contains (.ofNat 256 (five.point i))) = univ := by
  rw [five_on, if_pos rfl]; ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; fin_cases i <;> decide

theorem numbersP : ((univ : Finset (Party five)).sort (· ≤ ·)).map five.point = [1, 2, 3, 4, 5] := by
  rw [Fin.sort_univ]; rfl

theorem tP_ok : tP.Ok := by
  have hc : (univ : Finset (Party five)).card = 5 := by rw [card_univ, Fintype.card_fin]; rfl
  have hf : tP.f = 1 := rfl
  refine ⟨fun j _ => by rw [show tP.committee = 0 from rfl, five_on, if_pos rfl]; exact mem_univ _, ⟨jP, mem_univ _⟩, ?_, ?_⟩
  · show five.threshold 0 ≤ #(univ : Finset (Party five)); rw [hc]; decide
  · refine ⟨by norm_num, by norm_num, by norm_num, .inr ⟨le_rfl, ?_, le_rfl, ?_⟩⟩
    · rw [hf]; show 2 * (1 + 2 - 1) + 1 ≤ #(univ : Finset (Party five)); rw [hc]
    · show 3 ≤ #(univ : Finset (Party five)); rw [hc]; decide

theorem hostAt_ne (p : ℕ) (hp : p < 5) (h : p ≠ 3) : hostAt committeeP p ≠ pkP jP := by
  rw [hostAt_P p hp, show pkP jP = keysP[3]'(by decide) from rfl]
  intro e
  exact h ((keysP_nodup.getElem_inj_iff).1 e)

theorem partyOf_P : partyOf committeeP (pkP jP) = some 4 := by
  unfold partyOf
  rw [committeeN_P, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  have h3 : hostAt committeeP 3 = pkP jP := by rw [hostAt_P 3 (by decide)]; rfl
  simp only [List.find?_cons, hostAt_ne 0 (by decide) (by decide), hostAt_ne 1 (by decide) (by decide),
    hostAt_ne 2 (by decide) (by decide), h3, decide_false, decide_true, Option.map_some]

theorem toldAt_le (t : MoulinMajority.Task five) (i : Party five) (x : Bool × Bool × ℕ) :
    (toldAt t i x).length ≤ 5 * ceilDiv x.2.2 (Packed.width t) := by
  have hs : (holders t x.1).length ≤ 5 := by
    unfold holders
    rw [Finset.length_sort]
    exact (card_le_univ _).trans (by rw [Fintype.card_fin]; rfl)
  unfold toldAt
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (ceilDiv x.2.2 (Packed.width t)) ?_).trans ?_
  · intro n hn
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs

theorem width_P : Packed.width tP = 4 := by
  show #(univ : Finset (Party five)) - 1 = 4
  rw [card_univ, Fintype.card_fin]; rfl
theorem start11_P : Packed.start tP 11 = 146186 := by decide
theorem start12_P : Packed.start tP 12 = 146190 := by decide
theorem k1_P : (plan tP).k1 = 512 := by decide
theorem k2_P : (plan tP).k2 = 916 := by unfold Plan.k2; rw [k1_P]; decide
theorem mixing_P : mixing tP = 1408 := by unfold mixing; rw [width_P]; decide
theorem tied_P : tied tP = 2937 := by unfold tied; rw [width_P]; decide
theorem count_P : count tP false = (151842, 0) ∧ count tP true = (50224, 22560) := by
  simp only [count, Packed.rest, width_P, mixing_P, tied_P, start11_P, k1_P, k2_P, Bool.false_eq_true, if_false, if_true]
  decide
theorem coverings_P : coverDealings tP = 40893 := by
  unfold coverDealings; rw [mixing_P, tied_P, start12_P, width_P]; decide

theorem carriedPacked_P : CarriedPacked (G := five) tP := by
  intro i _
  have h1 := toldAt_le tP i (false, false, 151842)
  have h2 := toldAt_le tP i (true, false, 50224)
  have h3 := toldAt_le tP i (true, true, 22560)
  have hk : tP.slots = 2 := rfl
  rw [width_P] at h1 h2 h3
  simp only [ceilDiv] at h1 h2 h3
  simp -implicitDefEqProofs only [packing, vectors, gives, count_P.1, count_P.2, coverings_P, hk, ne_eq, not_true_eq_false, if_false, if_true,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, Form.size, List.sum_cons, List.sum_nil, MoulinMajority.width,
    Bool.false_eq_true]
  omega

theorem framed_P :
    ([1, 2, 3, 4, 5].all (fun s => decide (1 ≤ s ∧ s ≤ 5)) && (batchAttempts 4 && packsQ 5 1 3 2 3) && decide (2 * 1 < 5)) = true := by
  decide

theorem admit_P (hw : System.Platform.numBits = 64) (b0 : Box) (u : Fin 3 → Sixty) :
    PartyQ.admitAny ((qParts extOf).rd (Tables.of kitP r dr)) (Tables.of kitP r dr) { (qP (Tables.of kitP r dr) b0).party with host := (qP (Tables.of kitP r dr) b0).party.host.enter (boxP (Tables.of kitP r dr) u) } (ddP (Tables.of kitP r dr))
      (tkP (Tables.of kitP r dr)) false = some (3, needP (Tables.of kitP r dr), true) := by
  have hsound := partyQParts_sound hw extOf (fun _ => rfl) topMet.2.1
  have hpk : packedTask (ddP (Tables.of kitP r dr)) = true := by
    unfold packedTask; rw [decodeParts_ddP, partsP]; rfl
  have hfil : (five.members 0).filter (fun i => five.point i ∈ (tkP (Tables.of kitP r dr)).parties) = univ := by
    rw [five_on, if_pos rfl]; ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
    show five.point i ∈ [1, 2, 3, 4, 5]
    fin_cases i <;> decide
  have hcar : ((qParts extOf).rd (Tables.of kitP r dr)).carried (tkP (Tables.of kitP r dr)) committeeP = true := by
    refine (hsound.carriedPacked five (Tables.of kitP r dr) (tkP (Tables.of kitP r dr)) 0 committeeP 2 3 (askedP_fits' (Tables.of kitP r dr)) rfl rfl laid_committeeP five_ok hw ?_ (by decide) ?_).2 ?_
    · intro s hs
      have hs' : s ∈ [1, 2, 3, 4, 5] := hs
      have : 1 ≤ s ∧ s ≤ 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'; omega
      refine ⟨⟨s - 1, by show s - 1 < 5; omega⟩, by rw [five_on, if_pos rfl]; exact mem_univ _, ?_⟩
      show s - 1 + 1 = s
      omega
    · rw [hfil]; exact tP_ok
    · rw [hfil]; exact carriedPacked_P
  have hek : ((qP (Tables.of kitP r dr) b0).party.host.enter (boxP (Tables.of kitP r dr) u)).ek (Tables.of kitP r dr) = pkP jP := by
    show (kem2.gen ((hostP b0).seed)).1 = _
    rw [hostP_seed]; rfl
  have hsv : savedIn (Tables.of kitP r dr) nameP (shareP.bytes (Tables.of kitP r dr)) = some shareP := by
    have := savedIn_bytes (Tables.of kitP r dr) recP_fits
    rwa [recP_clear] at this
  have hrec : PartyQ.keyShareOf (Tables.of kitP r dr) ({ (qP (Tables.of kitP r dr) b0).party with host := (qP (Tables.of kitP r dr) b0).party.host.enter (boxP (Tables.of kitP r dr) u) })
      (tkP (Tables.of kitP r dr)).committee nameP = some (shareP, shareP.bytes (Tables.of kitP r dr)) := by
    have hd : ((qP (Tables.of kitP r dr) b0).party.host.enter (boxP (Tables.of kitP r dr) u)).files (digOf (tkP (Tables.of kitP r dr)).committee) = some (shareP.bytes (Tables.of kitP r dr)) := if_pos rfl
    have hs : partyOf shareP.committee (pkP jP) = some 4 := partyOf_P
    have h4 : shareP.party = 4 := rfl
    simp only [PartyQ.keyShareOf, PartyQ.partyIn, hd, hsv, hek, hs, h4, if_true]
  have hr : (tkP (Tables.of kitP r dr)).keyShare = some nameP := rfl
  have hpl : placeIn (tkP (Tables.of kitP r dr)) false shareP.party = some 3 := by
    show List.findIdx? (fun x => decide (x = 4)) [1, 2, 3, 4, 5] = some 3
    decide
  have hfr : framedPacked (tkP (Tables.of kitP r dr)) shareP.committee = true := by
    show framedPacked (tkP (Tables.of kitP r dr)) committeeP = true
    unfold framedPacked committeeHolds
    rw [committeeT_P, committeeN_P]
    exact framed_P
  have hkey : (tkP (Tables.of kitP r dr)).key = some (Tables.keyHash (Tables.of kitP r dr) shareP.rho shareP.t) := rfl
  have hT3 : committeeThreshold shareP.committee ≤ (tkP (Tables.of kitP r dr)).parties.length := by
    show committeeThreshold committeeP ≤ 5
    rw [committeeT_P]; decide
  have hro : (tkP (Tables.of kitP r dr)).committee = Tables.hashed (Tables.of kitP r dr) "cohort" [shareP.committee] := rfl
  have hcar' : ((qParts extOf).rd (Tables.of kitP r dr)).carried (tkP (Tables.of kitP r dr)) shareP.committee = true := hcar
  unfold PartyQ.admitAny
  rw [if_pos hpk]
  unfold PartyQ.admitPacked
  rw [if_neg (by decide), hr, Option.bind_some, hrec, Option.map_some, Option.bind_some]
  simp only [PartyQ.partyFits, Option.bind_some, hpl, hfr, if_true, decide_eq_true hkey, hcar', decide_eq_true hT3,
    decide_eq_true hro, Bool.and_self]
  rfl

theorem tests_P : testsOf (Tables.of kitP r dr) (wsP (Tables.of kitP r dr)) jP (ddP (Tables.of kitP r dr)) = some ((tkP (Tables.of kitP r dr)).parts, tP, fun _ => 0) := by
  unfold testsOf
  rw [decodeParts_ddP, partsP, show (tkP (Tables.of kitP r dr)).parts = (askedP (Tables.hashed (Tables.of kitP r dr) "cohort" [committeeP]) (Tables.keyHash (Tables.of kitP r dr) 0 0)).parts from rfl, partsP]
  simp only [wsP, List.find?_cons, decide_true, Option.map_some, List.find?_nil, partiesP_all, numbersP]
  have hh : infoP.committee = 0 := rfl
  have hk : Tables.keyHash (Tables.of kitP r dr) 0 0 = startKeyHash (Tables.of kitP r dr) infoP := rfl
  have h4 : ((4 : Fin 256) : ℕ) = 4 := rfl
  simp only [hh, true_and, implies_true, decide_true, Fin.isValue, h4]
  rw [if_pos ⟨by decide, hk⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [if_pos (show version = text "moulin-m-1" from rfl)]
  rfl

theorem openTargets_P : openTargets tP jP = [] := by
  unfold openTargets
  rw [List.flatMap_eq_nil_iff]
  intro f hf
  have hf' : f ∈ tP.rounds.getD 0 [] := List.mem_of_mem_filter hf
  have e : tP.rounds.getD 0 [] = [.nonces, .octets ((tP.rounders).sort (· ≤ ·))] := rfl
  rw [e] at hf'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
  rcases hf' with rfl | rfl <;> rfl

theorem pair_P (i : Party five) : shareP.pair (five.point i) = List.replicate 64 0 := by
  show (List.drop (64 * (i.val + 1 - 1)) (List.replicate (64 * 5) 0)).take 64 = _
  rw [List.drop_replicate, List.take_replicate]
  congr 1
  have := i.isLt
  change i.val < 5 at this
  omega

theorem opens_P : OpensAt kitP (osP (Tables.of kitP r dr)) jP tP (fun _ => 0) (needDuty tP (tkP (Tables.of kitP r dr)) jP (needP (Tables.of kitP r dr))) := by
  refine ⟨⟨tP_ok, ?_, by show (0 : ℕ) < 2 ^ 64; norm_num, ?_, fun _ => by show 0 < 2 ^ 64; norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mem_sdiff, mem_union]
    exact ⟨.inl (mem_univ _), by decide⟩
  · show ((if jP ∈ tP.parties then ((([(jP, infoP, 0)] : List (Party five × KeyInfo × Vals)).find? fun y => y.1 = jP ∧ y.2.1 = infoP).map (·.2.2))
      else some 0)).isSome = true
    simp
  · intro i hi; rw [openTargets_P] at hi; simp at hi
  · intro i hi; rw [openTargets_P] at hi; simp at hi
  · rw [openTargets_P]; show 0 + 0 ≤ 2 ^ 20; norm_num
  · rw [openTargets_P]; show 32 * 0 + 64 * (1 + (4 + max 4 (4 / 4))) ≤ 2 ^ 25; norm_num
  · intro i _ _ _ _ _
    refine ⟨?_, by show 0 < 1; norm_num⟩
    show [List.replicate 64 0].getD 0 [] = shareP.pair (five.point i)
    rw [pair_P]; rfl

theorem takes_P (b0 : Box) : (qP (Tables.of kitP r dr) b0).Takes (Tables.of kitP r dr) :=
  ⟨committeeTakes_P r dr, fun _ _ h => by simp [qP, SignerQ.fresh] at h, fun _ _ h => by simp [qP, SignerQ.fresh] at h⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem q_call (hw : System.Platform.numBits = 64) (b0 : Box) (u : Fin 3 → Sixty) (hu : ∀ i, u i ≠ 0) :
    ∃ a q', (qP (Tables.of kitP r dr) b0).call (qParts extOf) (Tables.of kitP r dr) (.start (ddP (Tables.of kitP r dr))) (boxP (Tables.of kitP r dr) u) = .ok (.started (some (0, 1)) (emptyNone a), q') ∧
      q'.party.host.files = diskP (Tables.of kitP r dr) ∧
      ∀ ch : Pick, (wireAt kitP (Tables.of kitP r dr) ch (.start jP (ddP (Tables.of kitP r dr))) (wsP (Tables.of kitP r dr)) (wholeP, safeH, (seedP, [])) ⟨List.ofFn u, 0⟩).1 = some a := by
  have hsnd : ((qP (Tables.of kitP r dr) b0).party.host.enter (boxP (Tables.of kitP r dr) u)).sound = true := rfl
  have htk : taskIn (ddP (Tables.of kitP r dr)) = some (tkP (Tables.of kitP r dr)) := taskIn_ddP (Tables.of kitP r dr)
  have hadm := admit_P r dr hw b0 u
  have hsound := partyQParts_sound hw extOf (fun _ => rfl) topMet.2.1
  have hmeets : StartMeets (qParts extOf) (Tables.of kitP r dr) ((qParts extOf).run (Tables.of kitP r dr) (dutyOf (ddP (Tables.of kitP r dr)) 3 (needP (Tables.of kitP r dr)))) (needDuty tP (tkP (Tables.of kitP r dr)) jP (needP (Tables.of kitP r dr)))
      tP jP (tkP (Tables.of kitP r dr)).parts :=
    hsound.starts five (Tables.of kitP r dr) (qP (Tables.of kitP r dr) b0) (boxP (Tables.of kitP r dr) u) (tkP (Tables.of kitP r dr)) false 3 (needP (Tables.of kitP r dr)) (ddP (Tables.of kitP r dr)) (wsP (Tables.of kitP r dr)) jP (tkP (Tables.of kitP r dr)).parts tP (fun _ => 0)
      five_ok (fun j => by show j.val + 1 ≤ (five.members 0).card; rw [five_on, if_pos rfl, card_univ]; exact j.isLt) (fun _ => rfl)
      (fun _ hy => hy) (by intro key c; show (List.ofFn c ++ List.replicate 1536 0).length = 1568; rw [List.length_append, List.length_ofFn, List.length_replicate])
      (takes_P r dr b0) (fun a jq n h => by simp [qP, SignerQ.fresh] at h) htk hadm (tests_P r dr) tP_ok (by rw [olds_tP]; rfl)
      (by intro x hx; simp only [wsP, List.mem_singleton] at hx; subst hx; exact ⟨rfl, laid_committeeP⟩)
      (by intro x hx x' hx' _; simp only [wsP, List.mem_singleton] at hx hx'; rw [hx, hx'])
      (by intro e he; simp only [wsP, List.mem_singleton] at he; subst he; simp [nameP, -List.reduceReplicate])
      ⟨_, List.mem_singleton_self _, rfl⟩
      (by
        intro r' b' hn e he _ _
        simp only [wsP, List.mem_singleton] at he; subst he
        rcases hn with hn | ⟨nr, hn⟩
        · simp only [needP, NeedQ.batch.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn
          refine ⟨rfl, rfl, ⟨_, List.mem_singleton_self _, rfl, rfl⟩, rfl, ?_⟩
          show savedIn _ shareP.called (shareP.bytes _) = some shareP
          rw [savedIn_bytes _ recP_fits, recP_clear]
        · simp [needP] at hn)
      (fun _ _ _ h => by simp [needP] at h) (fun _ h => by simp [needP] at h)
  obtain ⟨γ, rest, view, R, hR, hview, hmeet, hseam, hlast, hns, hshort, hplan⟩ :=
    startMeets_uniform (qParts extOf) five_ok (Tables.of kitP r dr) _ _ tP jP (tkP (Tables.of kitP r dr)).parts (runP (Tables.of kitP r dr)) tP_ok (fun _ => by simp [runP]) rfl
      ⟨rfl, rfl, rfl, rfl, by simp⟩ (by intro key c; show (List.ofFn c ++ List.replicate 1536 0).length = 1568; rw [List.length_append, List.length_ofFn, List.length_replicate]) hmeets
  have hH := hostIs_enteredS kitP (hst := (qP (Tables.of kitP r dr) b0).party.host) (j := jP) (wh := wholeP) (sf := safeP) (rg := (seedP, []))
    u calmP (diskP (Tables.of kitP r dr)) 0 (hostP_seed b0) (if tP.attempts = 0 then 0 else 2)
  obtain ⟨hg1, hg2⟩ := gives_enter (qP (Tables.of kitP r dr) b0).party.host u calmP (diskP (Tables.of kitP r dr)) 0 rfl rfl hu
  have hm0 := hmeet [] ((qP (Tables.of kitP r dr) b0).party.host.enter (boxP (Tables.of kitP r dr) u)) (shortPast_start _)
  have hcore := fun ch : Pick =>
    admitted_core (D := DutyQ moulin_majority_full.batch.Ready Signing) kitP (Tables.of kitP r dr) ch (s := osP (Tables.of kitP r dr)) (tests_P r dr) (opens_P r dr) rest
      ((qP (Tables.of kitP r dr) b0).party.host.enter (boxP (Tables.of kitP r dr) u)) ⟨List.ofFn u, 0⟩ hH five_ok (by simp) (by show (0 : ℕ) + 5 < 2 ^ 64; norm_num) hg1 (fun _ => hg2)
      (fun _ _ => trivial) ((qParts extOf).run (Tables.of kitP r dr) (dutyOf (ddP (Tables.of kitP r dr)) 3 (needP (Tables.of kitP r dr)))) (dutyOf (ddP (Tables.of kitP r dr)) 3 (needP (Tables.of kitP r dr))) endKindQ R endKindQ_err hR
      hm0
  obtain ⟨a, c', h', p', L, hstep, hdq, hnx, hh'e, htape, -⟩ := hcore pickP
  have hh' : h'.sound = true := by
    rw [hh'e, if_neg (by simp [tP, Task.attempts])]
    exact fresh_sound _ hg1
  have hgood0 : ∀ z ∈ pointsAsked (Tables.of kitP r dr) ((startRun (Tables.of kitP r dr).K (needDuty tP (tkP (Tables.of kitP r dr)) jP (needP (Tables.of kitP r dr))) rest).run
      (Here.begin jP tP (tkP (Tables.of kitP r dr)).parts)).run (Line.start [] (some ((qP (Tables.of kitP r dr) b0).party.host.enter (boxP (Tables.of kitP r dr) u)))), Risky z → ¬ Bad (Tables.of kitP r dr) z :=
    fun z hz hr => absurd (start_points (Tables.of kitP r dr) _ _ rest jP tP (tkP (Tables.of kitP r dr)).parts _ rfl [] z hz hr) List.not_mem_nil
  have hfit := first_fits (run := fun _ => (qParts extOf).run (Tables.of kitP r dr) (dutyOf (ddP (Tables.of kitP r dr)) 3 (needP (Tables.of kitP r dr)))) hshort
    (noSpent_start (Tables.of kitP r dr).K (needDuty tP (tkP (Tables.of kitP r dr)) jP (needP (Tables.of kitP r dr))) _ hns) rfl hm0 hgood0 hstep
  have hcall := call_admitted (qParts extOf) (Tables.of kitP r dr) (qP (Tables.of kitP r dr) b0) (boxP (Tables.of kitP r dr) u) false (ddP (Tables.of kitP r dr)) hsnd (by show (0 : ℕ) < 2 ^ 39; norm_num)
    (by show (0 : ℕ) + 1 < 2 ^ 64; norm_num) htk hadm hstep hh' hfit
  refine ⟨a, _, hcall, ?_, fun ch => ?_⟩
  · show h'.files = diskP (Tables.of kitP r dr)
    rw [hh'e, if_neg (by simp [tP, Task.attempts])]
    exact (fresh_keeps _).1
  · obtain ⟨a2, c2, h2, p2, L2, hstep2, -, -, -, -, hga, -⟩ := hcore ch
    have e := hstep.symm.trans hstep2
    simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq, Stood.waiting.injEq, Option.some.injEq] at e
    rw [e.1]
    exact hga

theorem wire_nonce (ch : Pick) (u : Fin 3 → Sixty) {a : Bytes}
    (h : (wireAt kitP (Tables.of kitP r dr) ch (.start jP (ddP (Tables.of kitP r dr))) (wsP (Tables.of kitP r dr)) (wholeP, safeH, (seedP, [])) ⟨List.ofFn u, 0⟩).1 = some a) :
    a.length = 64 := by
  have hO := opens_P r dr
  have e0 : (wireAt kitP (Tables.of kitP r dr) ch (.start jP (ddP (Tables.of kitP r dr))) (wsP (Tables.of kitP r dr)) (wholeP, safeH, (seedP, [])) ⟨List.ofFn u, 0⟩).1 =
      (Msg.runW kitP (Tables.of kitP r dr) ch (MoulinMajority.startRun kitP jP (ddP (Tables.of kitP r dr))) (wsP (Tables.of kitP r dr)) (wholeP, safeH, (seedP, [])) ⟨List.ofFn u, 0⟩).1.1 := rfl
  have e2 : Msg.runW kitP (Tables.of kitP r dr) ch (MoulinMajority.startRun kitP jP (ddP (Tables.of kitP r dr))) (wsP (Tables.of kitP r dr)) (wholeP, safeH, (seedP, [])) ⟨List.ofFn u, 0⟩ =
      Msg.runW kitP (Tables.of kitP r dr) ch (openWith (wsP (Tables.of kitP r dr)) jP (ddP (Tables.of kitP r dr)) (openRest kitP (wsP (Tables.of kitP r dr)) jP)) (wsP (Tables.of kitP r dr)) (wholeP, safeH, (seedP, []))
        ⟨List.ofFn u, 0⟩ := by
    rw [opening_eq, Msg.runW_bind]
    rfl
  rw [e0, e2, open_tests, tests_P] at h
  simp only at h
  rw [show List.ofFn u = u 0 :: u 1 :: [u 2] from by simp [List.ofFn_succ],
    openRest_run kitP (Tables.of kitP r dr) ch (wsP (Tables.of kitP r dr)) wholeP safeH (seedP, []) (u 0) (u 1) [u 2] 0 jP tP _ _ hO.core (fun _ _ => trivial) hO.pos
      hO.room (fun _ _ _ => rfl)] at h
  simp only at h
  generalize ho : openOut kitP (Tables.of kitP r dr) ch (wsP (Tables.of kitP r dr)) wholeP safeH (seedP, []) (u 0) (u 1) [u 2] 0 jP tP (tkP (Tables.of kitP r dr)).parts (fun _ => 0) = o at h
  have hf : o.1.fields = [.nonces, .octets ((tP.rounders).sort (· ≤ ·))] := by rw [← ho]; rfl
  have hs : o.1.party = jP := by rw [← ho]; rfl
  have ht : o.1.task = tP := by rw [← ho]; rfl
  have hn : o.1.nonce.length = 64 := by rw [← ho]; show (Stream.read _ _ 64).length = 64; simp [Stream.read]
  have h1 : jP ∈ (Field.nonces : MoulinMajority.Field five).senders tP := List.mem_append_left _ ((mem_sort _).2 (mem_univ _))
  have h2 : jP ∉ (Field.octets ((tP.rounders).sort (· ≤ ·)) : MoulinMajority.Field five).senders tP := by
    show jP ∉ (tP.rounders).sort (· ≤ ·)
    rw [mem_sort]
    show jP ∉ (tP.partyList.take 3).toFinset
    rw [olds_tP]; decide
  have hm : o.1.message {} = pure o.1.nonce := by
    unfold Link.message
    rw [hf, hs, ht]
    simp [h1, h2, Link.entry]
  rw [hm, Msg.runW_pure] at h
  exact Option.some_inj.1 h ▸ hn
end Refine.MoulinMajorityFull.TopWitness
