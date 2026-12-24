import Refine.MoulinMajorityFull.Proof.PartyRefines
import Refine.MoulinMajorityFull.Witness.Top.PackedQ
import Refine.MoulinMajorityFull.Witness.Top.Start
/-! # A packed batch starts on the translated Signer, at a state written by hand

The witness of Witness.Top.Start is the start of a key generation. PackedAdmits says that the game on code also lets a
packed batch start, at one world that is written down directly. No play from the empty world is shown to reach it: a
batch starts only on a stored share, so a play would first run a whole key generation. The stored share has the form
that a key generation stores, with a zero key, share and pair keys.

The setup has five parties with threshold 3, so f = 1. Five is the least number for a batch of two slots, since k
slots need 2 (f + k - 1) + 1 parties. The party that starts is a helper, whose first message is its nonce. The game
beside the code is taken at a state that holds the same committee and stored share in each layer. That this state and
the world meet Tied is not stated. The proof takes words of 64 bits as a premise. -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common

/-- The world before the process starts: the host keys with their seeds, the committee, and the stored share on the disk
of party 3. -/
def diskWorld (X : Tables) : World (signerProgram (G := five) extOf) X :=
  { pk := pkP, seeds := seedP, committees := [(0, committeeP)], disk := update (fun _ _ => none) jP (diskP X) }
/-- The move that starts the process of party 3's host on the committee, with hedgeP and the count 0 of its source. -/
abbrev spawnP : Move five := .spawn jP committeeP hedgeP 0 calmP
/-- The call that starts the packed task at party 3's host. -/
abbrev startP (X : Tables) : Move five := .ask jP (.start (ddP X)) calmP 0
/-- The relay's view of that process, as its start leaves it. -/
def procP : Proc five := { number := 0, committee := committeeP, hedge := hedgeP, count := 0 }
/-- The state of the relay: the host keys, the committee, the process and the stored share. -/
def stP (X : Tables) : St five :=
  { pk := pkP, committees := [(0, committeeP, X.hashed "cohort" [committeeP])], procs := update (fun _ => none) jP (some procP), made := 1,
    stored := [⟨jP, X.hashed "cohort" [committeeP], nameP, jP, 0, 0, X.keyHash 0 0⟩] }
/-- The state of the layer of approvals: the host keys, the hash of the committee, and the report of the stored share on
the disk of party 3. -/
def heldP (X : Tables) : Approvals.Hosts five :=
  { pk := pkP, committees := [(0, X.hashed "cohort" [committeeP])], disk := [(jP, shareP.report X)] }
/-- The game beside the code at kitP: the relay over the layer of approvals and the game on bytes, with the event of level
0. -/
abbrev sideP (N : ℕ) := besideFed kitP (relayPlain kitP N (finEnd (G := five))) outEnd (lost 0)
/-- Its state: the relay, the layer of approvals, the open state, the game over ideal channels, the safe, and the seeds of
the host keys with no ciphertext made. -/
def besideP (N : ℕ) (X : Tables) : Beside kitP N (finEnd (G := five)) outEnd (lost 0) :=
  (stP X, heldP X, (wsP X, (), wholeP), safeP, (seedP, []))

/-- This holds at each table, for each cap N ≥ 1 on calls, and for three fresh values of the start of which none is zero.
The kit is well formed, party 3 is honest, its process starts, the stored share stands, and the start of the task of
kind 4 passes World.Passes. The translated Signer then shows the handle (0, 1) and a message that is not empty, the
world is not broken, and each result of the step of the game beside it shows the same handle and message. -/
def PackedAdmits : Prop := ∀ N : ℕ, 1 ≤ N → ∀ (r : Rest) (dr : Drawn) (u₀ u : Fin 3 → Sixty), (∀ i, u i ≠ 0) →
  let X := Tables.of kitP r dr
  let w := World.move kitP N (signerProgram (G := five) extOf) X u₀ spawnP (diskWorld X)
  let z := World.move kitP N (signerProgram (G := five) extOf) X u (startP X) w.2
  kitP.Ok ∧ jP ∉ five.corrupt ∧ taskKind (ddP X) = [4] ∧ w.1 = true ∧
    w.2.Stored kitP nameP (hashOf X committeeP) (X.keyHash 0 0) ∧ w.2.Passes kitP N jP (.start (ddP X)) ∧
    ∃ m : Bytes, m ≠ [] ∧ z.1 = .started (some (0, 1)) (some m) ∧ z.2.broke = false ∧
      ∀ res ∈ ((sideP N).step X (startP X) u (besideP N X)).support, res.1 = .started (some (0, 1)) (some m)

theorem kind_ddP (X : Tables) : taskKind (ddP X) = [4] := by
  unfold taskKind; rw [decodeParts_ddP, partsP]; rfl

theorem ddP_length (X : Tables) : (ddP X).length < 2 ^ 60 :=
  (Asked.short (askedP_fits' X)).trans (by norm_num)

theorem fit_diskP (X : Tables) : Fit (diskP X) := by
  intro a b h
  unfold diskP at h
  split_ifs at h
  obtain rfl := Option.some_inj.1 h
  exact (Saved.bytes_length recP_fits).trans (by norm_num)

theorem good_kitP (hw : System.Platform.numBits = 64) (r : Rest) (d : Drawn) : RefTop.partyGood (Tables.of kitP r d) :=
  fun s => good_kitB hw r d s

theorem readTask_ddP (X : Tables) : readTask (ddP X) = some ⟨4, X.hashed "cohort" [committeeP], nameP, []⟩ := by
  rw [readTask_of_taskIn (taskIn_ddP X)]; rfl

theorem stPasses_P {N : ℕ} (hN : 1 ≤ N) (X : Tables) : (stP X).Passes kitP N jP procP (.start (ddP X)) := by
  refine ⟨rfl, ?_, by simp [Public.nums], hN, by show 0 < 2 ^ 39; norm_num, ?_, fun d h => (nomatch h), fun d h => ?_⟩
  · intro b hb; obtain rfl := List.mem_singleton.1 hb; exact ddP_length X
  · refine ⟨_, decodeParts_ddP X, ?_, ?_⟩ <;> rw [partsP]
    · exact ⟨_, List.mem_singleton_self _, rfl⟩
    · intro h; exact absurd (show ([4] : Bytes) = [3] from h) (by decide)
  · obtain rfl : ddP X = d := by rcases h with h | h <;> cases h; rfl
    rw [kind_ddP]
    exact ⟨fun h => absurd h (by decide), fun _ h => absurd h (by decide), fun _ h => absurd h (by decide)⟩

theorem capped_P (X : Tables) (p : Proc five) :
    ((stP X).put jP p).Capped (ddP X) ⟨4, X.hashed "cohort" [committeeP], nameP, []⟩ := by
  refine ⟨fun h => absurd (show (4 : ℕ) = 2 from h) (by decide), fun _ => ⟨tP, ?_, carriedPacked_P⟩, fun _ => ?_⟩
  · show ((stP X).put jP p).batchTask (ddP X) = some tP
    unfold St.batchTask
    rw [decodeParts_ddP, partsP, Option.bind_some]
    have e : ((stP X).put jP p).committeeBy (X.hashed "cohort" [committeeP]) = some (0, committeeP) := by
      simp only [St.committeeBy, St.put, stP, List.find?_cons, decide_true, Option.map_some]
    show (((stP X).put jP p).committeeBy (X.hashed "cohort" [committeeP])).map _ = _
    rw [e, Option.map_some]
    show some (Task.batch ((five.members 0).filter fun i => (MoulinMajority.counted [1, 2, 3, 4, 5]).tail.contains (.ofNat 256 (five.point i))) _ _) = _
    rw [partiesP_all]
    rfl
  · rw [decodeParts_ddP, partsP, Option.getD_some]
    refine ⟨by show (2 : ℕ) ≠ 0; decide, _, List.mem_singleton_self _, rfl, ?_⟩
    show (MoulinMajority.counted [1, 2, 3, 4, 5]).tail = (((five.members 0).filter fun i =>
      (MoulinMajority.counted [1, 2, 3, 4, 5]).tail.contains (.ofNat 256 (five.point i))).sort (· ≤ ·)).map fun i => (.ofNat 256 (five.point i) : Fin 256)
    rw [partiesP_all, Fin.sort_univ]
    decide

theorem needs_P (X : Tables) : StartNeeds kitP X (heldP X) jP (ddP X) none (shareP.report X) := by
  refine (startNeeds_iff kitP ((decodeParts_ddP X).trans (congrArg some (partsP X))) _ _).2 ⟨by simp, .inl (.inr rfl), ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have e : (heldP X).read kitP (kitP.host jP) (X.hashed "cohort" [committeeP]) = some (jP, shareP.report X) := by
    have h : kitP.host jP = kitP.host jP ∧ (shareP.report X).committee = X.hashed "cohort" [committeeP] := ⟨rfl, rfl⟩
    simp only [Approvals.Hosts.read, heldP, List.find?_cons, h, and_self, decide_true]
  rw [e]
  simp

theorem beside_shows {N : ℕ} (hN : 1 ≤ N) (X : Tables) (u : Fin 3 → Sixty) {a : Bytes}
    (ha : ∀ ch : Pick, (wireAt kitP X ch (.start jP (ddP X)) (wsP X) (wholeP, safeH, (seedP, [])) ⟨List.ofFn u, 0⟩).1 = some a) :
    ∀ res ∈ ((sideP N).step X (startP X) u (besideP N X)).support, res.1 = .started (some (0, 1)) (leaving a) := by
  intro res hres
  have hp : (besideP N X).st.procs jP = some procP := by
    show update (fun _ => none) jP (some procP) jP = _
    simp
  obtain ⟨s0, d', b', hpath, -⟩ := live_path kitP N finEnd outEnd (lost 0) X jP false (ddP X) calmP 0 (besideP N X) u procP hp
    ⟨stPasses_P hN X, by show 0 + 5 < 2 ^ 64; norm_num, fun h => absurd h (by decide)⟩ res hres
  have hj : (readTask (ddP X)).bind (((stP X).put jP { procP with calls := procP.calls + 1 }).partyFor jP
      { procP with calls := procP.calls + 1 } false) = some jP := by
    rw [readTask_ddP, Option.bind_some]
    simp [St.partyFor, St.put, stP]
  rcases start_cases kitP (lost 0) X ((besideP N X).1.put jP { procP with calls := procP.calls + 1 }) jP
      { procP with calls := procP.calls + 1 } rfl 0 false (ddP X) hpath with
    ⟨-, -, -, hnof⟩ | ⟨x', j, hx', hj', -, -, z1, yh, yy, hh1, hh2, -, hsome⟩
  · exact absurd ⟨_, jP, readTask_ddP X, hj, ⟨by simp [Proc.Approves], by simp [St.Free]⟩, capped_P X _⟩ hnof
  · obtain rfl : jP = j := Option.some_inj.1 (hj.symm.trans hj')
    obtain rfl := Option.some_inj.1 ((readTask_ddP X).symm.trans hx')
    obtain ⟨d1, b1, l1⟩ := z1
    obtain ⟨rfl, rfl, rfl⟩ := gateRun_hedged hh1
    have key : ∀ {y : Option Bytes} {l l' : List Point}, LowerAct kitP (lost 0) X (.start jP (ddP X))
        ((feedBelow (besideP N X) u).hedged hedgeP (upTo 2 0), l) y (b', l') → y = some a := by
      intro y l l' hact
      obtain ⟨ch, -, pts, hby, -⟩ := lowerAct_by kitP (lost 0) X _ _ _ _ b' l' hact
      have hw := (lowerBy_wireAt' kitP (lost 0) X ch (.start jP (ddP X)) ((feedBelow (besideP N X) u).hedged hedgeP (upTo 2 0)) 0).1
      rw [hby] at hw
      exact hw.trans (ha (Packed ch))
    rcases starting_post kitP (lost 0) X jP (ddP X) _ _ [] yy d' b' _ hh2 with
      ⟨hno, -⟩ | ⟨g, rr, -, qq, hact, -⟩ | ⟨g, rr, -, qq, m, hact, hy, -⟩
    · exact absurd ⟨_, _, needs_P X⟩ hno
    · exact absurd (key hact) (by simp)
    · obtain rfl : m = a := Option.some_inj.1 (key hact)
      exact (hsome m hy).1

section
variable {G : Setup} {k : Kit G} {N : ℕ} {P : Program G} {g : Tables} {u : Fin 3 → Sixty} {w : World P g} {h : Party G}
theorem move_spawn {committee hedge : Bytes} {c : ℕ} {f : Fault} {s : P.σ g}
    (hc : k.host h = h ∧ (∃ x ∈ w.committees, x.2 = committee) ∧ hedge.length = 64 ∧ c < 2 ^ 64)
    (hs : P.start g (List.ofFn (w.seeds h)) hedge committee c ⟨u, f, w.disk h, c⟩ = .ok (some s))
    {y : Bool × World P g} (hy : World.move k N P g u (.spawn h committee hedge c f) w = y) :
    y.1 = true ∧ y.2.proc h = some s ∧ y.2.calls h = 0 ∧ y.2.disk = w.disk ∧ y.2.committees = w.committees ∧ y.2.broke = w.broke := by
  subst hy
  simp only [World.move, if_pos hc, World.spawn, hs, returned_of_ok, update_self, and_self]
theorem move_ask {x : Public} {c : ℕ} {f : Fault} {s s' : P.σ g} {z : Shown} (hp : w.proc h = some s)
    (hc : w.Passes k N h x ∧ x.lastCount c < 2 ^ 64 ∧ (f.fails = true → ∀ d, x ≠ .start d ∧ x ≠ .join d))
    (hs : P.call g x ⟨u, f, w.disk h, c⟩ s = .ok (z, s')) (hd : P.disk g s' = w.disk h) (hf : Fit (w.disk h))
    {y : Shown × World P g} (hy : World.move k N P g u (.ask h x f c) w = y) : y.1 = z ∧ y.2.broke = w.broke := by
  subst hy
  have hk : ¬ ¬ (Keeps' (w.disk h) (P.disk g s') ∧ Fit (P.disk g s')) := not_not.2 (by rw [hd]; exact ⟨fun _ _ => rfl, hf⟩)
  simp only [World.move, hp, if_pos hc, World.take, hs, returned_of_ok, if_neg hk, and_self]
theorem partyQ_start {B W : Type} (p : QParts B W) (seed hedge committee : Bytes) (c : ℕ) (box : Box) :
    (partyQ (G := G) p).start g seed hedge committee c box = SignerQ.first g seed hedge committee c box := rfl
end

set_option maxRecDepth 4000 in
theorem packed_admits (hw : System.Platform.numBits = 64) : PackedAdmits := by
  intro N hN r dr u₀ u hu X w z
  obtain ⟨R, hst, hcall, hdisk⟩ := signerProgram_refines (G := five) hw extOf (fun _ => rfl) topMet.2.1 X (good_kitP hw r dr)
  have hq0 := (partyQ_start (G := five) (g := X) (qParts extOf) _ _ _ _ _).trans (q_spawn r dr hw (boxP X u₀))
  have hc0 : ∀ v, (boxP X v).count < 2 ^ 64 := fun _ => by show 0 < 2 ^ 64; norm_num
  have hf0 : ∀ v, Fit (boxP X v).disk := fun _ => fit_diskP X
  obtain ⟨p0, hp0, hnone, hR⟩ := hst (List.ofFn (seedP jP)) hedgeP committeeP 0 (boxP X u₀) _ (hf0 u₀) (hc0 u₀) hq0
  obtain ⟨σ, rfl⟩ : ∃ σ, p0 = some σ := Option.ne_none_iff_exists'.1 fun h => by simpa using hnone.1 h
  have hRσ := hR σ _ rfl rfl
  have hd0 : (diskWorld X).disk jP = diskP X := by simp only [diskWorld, update_self]
  have hcs : kitP.host jP = jP ∧ (∃ x ∈ (diskWorld X).committees, x.2 = committeeP) ∧ hedgeP.length = 64 ∧ 0 < 2 ^ 64 :=
    ⟨rfl, ⟨(0, committeeP), List.mem_singleton_self _, rfl⟩, List.length_replicate, by norm_num⟩
  have hps : (signerProgram (G := five) extOf).start X (List.ofFn ((diskWorld X).seeds jP)) hedgeP committeeP 0
      ⟨u₀, calmP, (diskWorld X).disk jP, 0⟩ = .ok (some σ) := by
    have e : (diskWorld X).seeds = seedP := rfl
    rw [hd0, e]
    exact hp0
  have hwd : World.move kitP N (signerProgram (G := five) extOf) X u₀ spawnP (diskWorld X) = w := rfl
  have hzd : World.move kitP N (signerProgram (G := five) extOf) X u (startP X) w.2 = z := rfl
  clear_value z w
  obtain ⟨w1, hpw, hc, hdk, hro, hbr⟩ := move_spawn hcs hps hwd
  have hdw : w.2.disk jP = diskP X := by rw [hdk]; exact hd0
  have hpass : w.2.Passes kitP N jP (.start (ddP X)) := by
    refine ⟨rfl, ?_, by simp [Public.nums], by rw [hc]; exact hN, by rw [hc]; norm_num, ?_, fun d h => (nomatch h), fun d h => ?_⟩
    · intro b hb; obtain rfl := List.mem_singleton.1 hb; exact ddP_length X
    · refine ⟨_, decodeParts_ddP X, ?_, ?_⟩ <;> rw [partsP]
      · exact ⟨(0, committeeP), by rw [hro]; exact List.mem_singleton_self _, rfl⟩
      · intro h; exact absurd (show ([4] : Bytes) = [3] from h) (by decide)
    · obtain rfl : ddP X = d := by rcases h with h | h <;> cases h; rfl
      rw [kind_ddP]
      exact ⟨fun h => absurd h (by decide), fun _ h => absurd h (by decide), fun _ h => absurd h (by decide)⟩
  obtain ⟨a, q', hq, hfiles, hwire⟩ := q_call r dr hw (boxP X u₀) u hu
  have hlen := wire_nonce r dr pickP u (hwire pickP)
  have hne : a ≠ [] := fun h => by rw [h] at hlen; exact absurd hlen (by decide)
  obtain ⟨p', hp', hR'⟩ := hcall (.start (ddP X)) (boxP X u) σ _ hRσ ⟨hf0 u, by simp [Public.nums], hpass.2.1, hc0 u⟩ _ q' hq
  have hd' : (signerProgram (G := five) extOf).disk X p' = diskP X := (hdisk p' q' hR').trans hfiles
  have hz :=
    move_ask (k := kitP) (N := N) (u := u) (w := w.2) (h := jP) (x := .start (ddP X)) (c := 0) (f := calmP) (s' := p')
      (z := .started (some (0, 1)) (emptyNone a)) hpw
      ⟨hpass, by show 0 + 5 < 2 ^ 64; norm_num, fun h => absurd h (by decide)⟩ (by rw [hdw]; exact hp') (by rw [hdw, hd'])
      (by rw [hdw]; exact fit_diskP X) hzd
  obtain ⟨z1, z2⟩ := hz
  refine ⟨kitP_ok, by decide, kind_ddP X, w1, ?_, hpass, a, hne, ?_, z2.trans hbr, fun res hres => ?_⟩
  · refine ⟨jP, digOf (X.hashed "cohort" [committeeP]), shareP.bytes X, shareP, rfl, by rw [hdw]; exact if_pos rfl, ?_, rfl, rfl⟩
    have := savedIn_bytes X recP_fits
    rwa [recP_clear] at this
  · rw [z1, emptyNone, if_neg hne]
  · rw [beside_shows hN X u hwire res hres, leaving, if_neg hne]
end Refine.MoulinMajorityFull.TopWitness
