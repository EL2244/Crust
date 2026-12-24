import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordBridge
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordKey
import Refine.MoulinMajorityFull.Proof.ClaimStep
import Refine.MoulinMajorityFull.Witness.Top.Moves
open Common.Hop MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
open moulin_majority_full moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common MeasureTheory
open scoped ENNReal

theorem firstFormB (N : ℕ) : ∃ (A : (Party big → Dig) → Wires big) (B : (Party big → Dig) → Safe big × KemState big),
    raise ((beside kitB (relayPlain kitB N (finEnd (G := big))) outEnd (lost 0)).first ()) =
    Prog.draw (PMF.uniformOfFintype (Party big → Dig)) fun x => Prog.ret (((fun h => (kitB.K.gen (x h)).1),
      (({ pk := fun h => (kitB.K.gen (x h)).1 } : St big), (({ pk := fun h => (kitB.K.gen (x h)).1 } : Hosts big),
        ((A x, ((), (GameState.init : GameState big))), B x)))) :
        (Party big → Bytes) × (beside kitB (relayPlain kitB N (finEnd (G := big))) outEnd (lost 0)).σ) := by
  refine ⟨?A, ?B, ?h⟩
  case h =>
    simp only [beside, Layer.comp, PlainRelay.layer, relayPlain]
    rfl

theorem first_st (N : ℕ) (r : Rest) (d : Drawn) (s : Party big → Dig) (t0 : (sideB N).σ × List Point)
    (ht0 : t0 ∈ ((sideB N).first (Tables.of kitB r d) s).support) :
    t0.1.1 = ({ pk := fun h => (kitB.K.gen (s h)).1 } : St big) := by
  obtain ⟨A, B, hF⟩ := firstFormB N
  have e : ((sideB N).first (Tables.of kitB r d) s).map (·.1) = PMF.pure ((({ pk := fun h => (kitB.K.gen (s h)).1 } : St big),
      (({ pk := fun h => (kitB.K.gen (s h)).1 } : Hosts big), ((A s, ((), (GameState.init : GameState big))), B s))) :
        (beside kitB (relayPlain kitB N (finEnd (G := big))) outEnd (lost 0)).σ) := by
    show (tracedAt (Tables.of kitB r d).pt ((besideProg kitB (relayPlain kitB N finEnd) outEnd (lost 0)).first s)).map (·.1) = _
    rw [tracedAt_fst]
    show fixed _ ((fun r => r.1.2) <$> (popFeed (Party big → Dig)
      (raise ((beside kitB (relayPlain kitB N finEnd) outEnd (lost 0)).first ())) [s]).via
      (toPoint kitB (relayPlain kitB N finEnd) outEnd (lost 0))) = _
    rw [hF, popFeed_pop ⟨rfl, HEq.rfl⟩, cast_eq]
    rfl
  have ht1 : t0.1 ∈ (((sideB N).first (Tables.of kitB r d) s).map (·.1)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨t0, ht0, rfl⟩
  rw [e] at ht1
  rw [(PMF.mem_support_pure_iff _ _).1 ht1]

section
variable {N : ℕ} {r : Rest} {d : Drawn}

theorem ready_committee (t : Beside kitB N (finEnd (G := big)) outEnd (lost 0)) (pk : Party big → Bytes) (u : Fin 3 → Sixty)
    (res) (hres : res ∈ ((sideB N).step (Tables.of kitB r d) (mv1 pk) u t).support) (e1 : res.1 = true) :
    res.2.1.1 = { t.1 with committees := (0, committeeB pk, hashAtX (Tables.of kitB r d) "cohort" [committeeB pk]) :: t.1.committees } := by
  obtain ⟨s', d', b', hpath, hres2⟩ := fed_path kitB N finEnd outEnd (lost 0) (Tables.of kitB r d) (mv1 pk) u t res hres
  rw [hres2]
  simp only [mv1, St.host, Beside.st] at hpath
  rw [path_bind] at hpath
  obtain ⟨y, ⟨d1, b1, l1⟩, -, h2⟩ := hpath
  cases y with
  | none =>
    obtain ⟨e, -⟩ := h2
    obtain ⟨e', -⟩ := Prod.mk.inj e
    rw [e1] at e'; cases e'
  | some v =>
    obtain ⟨a, ha, e⟩ := Join.path_map h2
    obtain ⟨ea, -, -, -⟩ := path_hashing ha
    obtain ⟨-, e2⟩ := Prod.mk.inj e
    rw [e2, ea]

theorem ready_fn (t : Beside kitB N (finEnd (G := big)) outEnd (lost 0)) (pk : Party big → Bytes) (u : Fin 3 → Sixty)
    (res) (hres : res ∈ ((sideB N).step (Tables.of kitB r d) (mv2 pk) u t).support) :
    res.2.1.1 = t.1 ∧ res.1 = (Tables.of kitB r d).call (.hash (encode (label "cohort" :: [committeeB pk]))) := by
  obtain ⟨s', d', b', hpath, hres2⟩ := fed_path kitB N finEnd outEnd (lost 0) (Tables.of kitB r d) (mv2 pk) u t res hres
  rw [hres2]
  simp only [mv2, St.host, Beside.st] at hpath
  obtain ⟨v, hv, e⟩ := Join.path_map hpath
  obtain ⟨ev, -, -, -⟩ := gateRun_fn (path_real hv)
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact ⟨e2, by rw [e1, ev]⟩

theorem ready_spawn (t : Beside kitB N (finEnd (G := big)) outEnd (lost 0)) (pk : Party big → Bytes) (u : Fin 3 → Sixty)
    (res) (hres : res ∈ ((sideB N).step (Tables.of kitB r d) (mv3 pk) u t).support) (e3 : res.1 = true) :
    res.2.1.1 = { t.1.put jB1 ⟨processNumber, committeeB pk, List.replicate 64 0, 0, 0, false, 0, [], [], [], [], [], 0⟩ with
      made := t.1.made + 1 } := by
  obtain ⟨s', d', b', hpath, hres2⟩ := fed_path kitB N finEnd outEnd (lost 0) (Tables.of kitB r d) (mv3 pk) u t res hres
  rw [hres2]
  simp only [mv3, St.host, Beside.st] at hpath
  split_ifs at hpath
  · obtain ⟨v, -, e⟩ := Join.path_map hpath
    exact (Prod.mk.inj e).2
  · obtain ⟨e, -⟩ := hpath
    obtain ⟨e', -⟩ := Prod.mk.inj e
    rw [e3] at e'; cases e'

theorem ready_key (t : Beside kitB N (finEnd (G := big)) outEnd (lost 0)) (u : Fin 3 → Sixty) (p : Proc big)
    (hp : t.1.procs jB1 = some p) (hpass : t.1.Passes kitB N jB1 p .approveKey)
    (hst : ∀ e ∈ t.1.stored, e.host ≠ jB1)
    (res) (hres : res ∈ ((sideB N).step (Tables.of kitB r d) mv4 u t).support) (e4 : res.1 = .word true) :
    res.2.1.1 = (t.1.put jB1 { p with calls := p.calls + 1 }).put jB1 { p with calls := p.calls + 1, keygens := p.keygens + 1 } := by
  obtain ⟨s', d', b', hrun, hres2⟩ := fed_path kitB N finEnd outEnd (lost 0) (Tables.of kitB r d) mv4 u t res hres
  rw [hres2]
  simp only [mv4, St.host] at hrun
  obtain ⟨hact, -⟩ := relay_path kitB (lost 0) (Tables.of kitB r d) (relayOnly_ask kitB N t.st jB1 .approveKey trivial calmB 0) hrun
  have hPost := (relay_approveKey (k := kitB) (N := N) (X := (Tables.of kitB r d)) t.st t.held jB1 p hp calmB 0 _ _ hact).2 ⟨hpass, by norm_num⟩
  have hheld : ¬ ∃ e ∈ (t.st.put jB1 { p with calls := p.calls + 1 }).committees, e.2.1 = ({ p with calls := p.calls + 1 } : Proc big).committee ∧
      (t.st.put jB1 { p with calls := p.calls + 1 }).Has jB1 e.2.2 := by
    rintro ⟨e, -, -, ⟨x, hx, -, hxh⟩⟩
    exact hst x hx hxh
  obtain ⟨h1, h2⟩ := hPost.2.2 hheld rfl
  by_cases hr : Hosts.read kitB (t.held.saw [encode (label "cohort" :: [p.committee])]) jB1
      (List.ofFn ((Tables.of kitB r d).call (.hash (encode (label "cohort" :: [p.committee]))))) = none
  · exact (Prod.mk.inj (h1 hr).1).2
  · have := (Prod.mk.inj (h2 hr).1).1
    rw [e4] at this; cases this

end

theorem keyTask_parts_len (y : Dig) : ∀ p ∈ Asked.parts ⟨1, 0, List.ofFn y, [1, 2, 3], none, none, none, none⟩, p.length < 2 ^ 2037 := by
  have hb : (64 : ℕ) < 2 ^ 2037 := lt_of_lt_of_le (by norm_num : (64 : ℕ) < 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  intro p hp
  refine lt_of_le_of_lt ?_ hb
  simp only [Asked.parts, List.mem_append, List.mem_cons, Option.toList_none, Option.map_none, List.not_mem_nil, or_false,
    List.append_nil] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [version, text, MoulinMajority.counted, Byte.le_length] <;> decide

theorem keyTask_len (y : Dig) : (keyTask y).length < 2 ^ 60 := by
  unfold keyTask
  refine lt_of_le_of_lt (Byte.encode_length_le _ (keyTask_parts_len y)) ?_
  simp [Asked.parts, version, text, MoulinMajority.counted, Byte.le_length]

theorem keyTask_decode (y : Dig) :
    decodeParts (keyTask y) = some (Asked.parts ⟨1, 0, List.ofFn y, [1, 2, 3], none, none, none, none⟩) :=
  Code.decodeParts_encode ((keyTask_len y).trans (by norm_num))

theorem keyTask_read (y : Dig) : readTask (keyTask y) = some ⟨1, List.ofFn y, [], []⟩ := by
  unfold readTask
  rw [keyTask_decode]
  simp [Asked.parts]

theorem kem2_len (x : Dig) : (kitB.K.gen x).1.length = 1568 := by
  show (List.ofFn x ++ List.replicate 1504 0).length = 1568
  rw [List.length_append, List.length_ofFn, List.length_replicate]

theorem hdrB_len : hdrB.length = 3 := by simp [hdrB]

theorem hostAt_committeeB (pk : Party big → Bytes) (h1 : (pk jB1).length = 1568) :
    hostAt (committeeB pk) 0 = List.replicate 1568 1 ∧ hostAt (committeeB pk) 1 = pk jB1 := by
  constructor
  · unfold hostAt committeeB
    rw [List.drop_left' (by rw [hdrB_len])]
    exact List.take_left' (List.length_replicate ..)
  · unfold hostAt committeeB
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, hdrB_len, List.length_replicate])]
    exact List.take_left' h1

theorem committeeN_committeeB (pk : Party big → Bytes) : committeeSize (committeeB pk) = 3 := by
  unfold committeeSize committeeB
  rw [List.getD_append _ _ _ _ (by rw [hdrB_len]; norm_num)]
  rfl

theorem partyOf_committeeB (s : Party big → Dig) :
    partyOf (committeeB fun j => (kitB.K.gen (s j)).1) ((kitB.K.gen (s jB1)).1) = some 2 := by
  obtain ⟨e0, e1⟩ := hostAt_committeeB (fun j => (kitB.K.gen (s j)).1) (kem2_len _)
  unfold partyOf
  rw [committeeN_committeeB]
  have hne : List.replicate 1568 (1 : Fin 256) ≠ (kitB.K.gen (s jB1)).1 := by
    intro h
    have hl := congrArg (fun l : Bytes => l.getLast?) h
    change (List.replicate 1568 (1 : Fin 256)).getLast? = (List.ofFn (s jB1) ++ List.replicate 1504 0).getLast? at hl
    rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by rw [List.length_replicate]; norm_num)),
      List.getLast?_replicate, List.getLast?_replicate] at hl
    simp at hl
  show ((List.range 3).find? fun p => decide (hostAt _ p = _)).map (· + 1) = some 2
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.find?, e0, e1, hne, decide_false, decide_true]
  rfl

theorem partyAt_two : partyAt (G := big) 0 2 = some jB1 := by decide

theorem ready_after (N : ℕ) (hN : 2 ≤ N) (r : Rest) (d : Drawn) (s : Party big → Dig)
    (t0 : (sideB N).σ × List Point) (ht0 : t0 ∈ ((sideB N).first (Tables.of kitB r d) s).support)
    (u1 u2 u3 u4 : Fin 3 → Sixty) (r1 r2 r3 r4)
    (h1 : r1 ∈ ((sideB N).step (Tables.of kitB r d) (mv1 fun j => (kitB.K.gen (s j)).1) u1 t0.1).support)
    (h2 : r2 ∈ ((sideB N).step (Tables.of kitB r d) (mv2 fun j => (kitB.K.gen (s j)).1) u2 r1.2.1).support)
    (h3 : r3 ∈ ((sideB N).step (Tables.of kitB r d) (mv3 fun j => (kitB.K.gen (s j)).1) u3 r2.2.1).support)
    (h4 : r4 ∈ ((sideB N).step (Tables.of kitB r d) mv4 u4 r3.2.1).support)
    (e1 : r1.1 = true) (e3 : r3.1 = true) (e4 : r4.1 = .word true) :
    Ready N r2.1 r4.2.1 := by
  have s0 := first_st N r d s t0 ht0
  have s1 := ready_committee t0.1 (fun j => (kitB.K.gen (s j)).1) u1 r1 h1 e1
  obtain ⟨s2, y2⟩ := ready_fn r1.2.1 (fun j => (kitB.K.gen (s j)).1) u2 r2 h2
  have s3 := ready_spawn r2.2.1 (fun j => (kitB.K.gen (s j)).1) u3 r3 h3 e3
  set P0 : Proc big := ⟨processNumber, committeeB fun j => (kitB.K.gen (s j)).1, List.replicate 64 0, 0, 0, false, 0, [], [], [],
    [], [], 0⟩ with hP0
  set a := hashAtX (Tables.of kitB r d) "cohort" [committeeB fun j => (kitB.K.gen (s j)).1] with ha
  have hros3 : r3.2.1.1.committees = [(0, committeeB fun j => (kitB.K.gen (s j)).1, a)] := by
    rw [s3, s2, s1, s0]; rfl
  have hp3 : r3.2.1.1.procs jB1 = some P0 := by rw [s3]; simp [St.put]
  have hst3 : ∀ e ∈ r3.2.1.1.stored, e.host ≠ jB1 := by rw [s3, s2, s1, s0]; intro e he; cases he
  have hpass3 : r3.2.1.1.Passes kitB N jB1 P0 .approveKey := by
    refine ⟨rfl, by simp [Public.strings], by simp [Public.nums], (by show (0 : ℕ) < N; omega),
      (by show (0 : ℕ) < 2 ^ 39; norm_num), trivial, (fun _ h => by cases h), (fun _ h => by rcases h with h | h <;> cases h)⟩
  have s4 := ready_key r3.2.1 u4 P0 hp3 hpass3 hst3 r4 h4 e4
  have hy : List.ofFn r2.1 = a := by rw [y2, ha]; rfl
  have hros4 : r4.2.1.1.committees = [(0, committeeB fun j => (kitB.K.gen (s j)).1, a)] := by rw [s4]; exact hros3
  have hpk4 : r4.2.1.1.pk = fun j => (kitB.K.gen (s j)).1 := by rw [s4, s3, s2, s1, s0]; rfl
  have hcounts : r4.2.1.1.keygen = 0 ∧ r4.2.1.1.keysLed = 0 ∧ r4.2.1.1.resharingsLed = 0 := by
    rw [s4, s3, s2, s1, s0]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨{ P0 with calls := P0.calls + 1, keygens := P0.keygens + 1 }, ?_, rfl, ?_, by simp [Public.lastCount], ?_⟩
  · show r4.2.1.1.procs jB1 = _
    rw [s4]; simp [St.put]
  · show St.Passes kitB N r4.2.1.1 jB1 _ _
    refine ⟨rfl, ?_, by simp [Public.nums], (by show (0 + 1 : ℕ) < N; omega), (by show (0 + 1 : ℕ) < 2 ^ 39; norm_num), ?_,
      (fun _ h => by cases h), ?_⟩
    · intro b hb
      simp only [Public.strings, List.mem_singleton] at hb
      rw [hb]; exact keyTask_len _
    · refine ⟨_, keyTask_decode r2.1, ⟨_, by rw [hros4]; exact List.mem_singleton_self _, ?_⟩, ?_⟩
      · show a = (Asked.parts ⟨1, 0, List.ofFn r2.1, [1, 2, 3], none, none, none, none⟩).getD 3 []
        rw [← hy]; rfl
      · intro h; cases h
    · intro dd _
      refine ⟨fun _ => by rw [hcounts.1]; norm_num [kitB], fun _ _ _ => by rw [hcounts.2.1]; norm_num [big],
        fun _ _ _ => by rw [hcounts.2.2]; norm_num [big]⟩
  · refine ⟨_, keyTask_read (r2.1 : Dig), rfl, ?_, ?_, ?_⟩
    · erw [keyTask_read]
      show ((r4.2.1.1.put jB1 _).partyFor jB1 _ false ⟨1, List.ofFn r2.1, [], []⟩) = some jB1
      simp only [St.partyFor, St.committeeBy, St.put, hros4, ← hy, hpk4]
      simp only [List.find?, decide_true, Option.map_some, Option.bind_some, true_and, if_true]
      rw [partyOf_committeeB]
      simp only [Option.bind_some]
      rw [if_pos (by decide), if_pos (by rw [hP0])]
      exact partyAt_two
    · show 0 < _
      simp [Proc.Approves]
    · show ∀ e ∈ r4.2.1.1.stored, e.host ≠ jB1
      rw [s4]; exact hst3

section code
variable {N : ℕ} {r : Rest} {d : Drawn} {B' W' : Type}

theorem corruptB_ne (x : Dig) : List.replicate 1568 (1 : Fin 256) ≠ (kitB.K.gen x).1 := by
  intro h
  have hl := congrArg (fun l : Bytes => l.getLast?) h
  change (List.replicate 1568 (1 : Fin 256)).getLast? = (List.ofFn x ++ List.replicate 1504 0).getLast? at hl
  rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by rw [List.length_replicate]; norm_num)),
    List.getLast?_replicate, List.getLast?_replicate] at hl
  simp at hl

theorem hostAt_committeeB2 (pk : Party big → Bytes) (h1 : (pk jB1).length = 1568) (h2 : (pk jB2).length = 1568) :
    hostAt (committeeB pk) 2 = pk jB2 := by
  unfold hostAt committeeB
  rw [show hdrB ++ (List.replicate 1568 1 ++ (pk jB1 ++ (pk jB2 ++ List.replicate 96 0))) =
    (hdrB ++ List.replicate 1568 1 ++ pk jB1) ++ (pk jB2 ++ List.replicate 96 0) by simp only [List.append_assoc]]
  rw [List.drop_left' (by rw [List.length_append, List.length_append, hdrB_len, List.length_replicate, h1])]
  exact List.take_left' h2

theorem committeeB_len (pk : Party big → Bytes) (h1 : (pk jB1).length = 1568) (h2 : (pk jB2).length = 1568) :
    (committeeB pk).length = 3 + 1568 * 3 + 96 := by
  simp only [committeeB, List.length_append, hdrB_len, List.length_replicate, h1, h2]

theorem on_zero : big.members 0 = Finset.univ := by
  ext j; simp [Setup.members, big]

theorem keys_committeeB (s : Party big → Dig) (hc : ¬ Clash kitB s) :
    ((List.range 3).map (hostAt (committeeB fun j => (kitB.K.gen (s j)).1))).Nodup := by
  obtain ⟨e0, e1⟩ := hostAt_committeeB (fun j => (kitB.K.gen (s j)).1) (kem2_len _)
  have e2 := hostAt_committeeB2 (fun j => (kitB.K.gen (s j)).1) (kem2_len _) (kem2_len _)
  have hne : (kitB.K.gen (s jB1)).1 ≠ (kitB.K.gen (s jB2)).1 := fun h => hc ⟨jB1, jB2, rfl, rfl, by decide, h⟩
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil, e0, e1, e2, List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, List.nodup_nil, and_true, not_or]
  exact ⟨⟨corruptB_ne _, corruptB_ne _⟩, hne, fun h => h⟩

def w0B (r : Rest) (d : Drawn) (s : Party big → Dig) : World (partyQ (G := big) (qParts extOf)) (Tables.of kitB r d) :=
  { pk := fun j => (kitB.K.gen (s j)).1, seeds := s }

theorem fits_w0 (s : Party big → Dig) (hc : ¬ Clash kitB s) :
    (w0B r d s).Fits kitB 0 (committeeB fun j => (kitB.K.gen (s j)).1) := by
  have hl := committeeB_len (fun j => (kitB.K.gen (s j)).1) (kem2_len _) (kem2_len _)
  obtain ⟨e0, e1⟩ := hostAt_committeeB (fun j => (kitB.K.gen (s j)).1) (kem2_len _)
  have e2 := hostAt_committeeB2 (fun j => (kitB.K.gen (s j)).1) (kem2_len _) (kem2_len _)
  have hcard : (big.members 0).card = 3 := by rw [on_zero]; rfl
  unfold World.Fits
  simp only [hcard]
  refine ⟨List.take_left' hdrB_len, hl, keys_committeeB s hc, (fun x hx => by simp [w0B] at hx), (fun j _ => ?_)⟩
  fin_cases j
  · show ∀ i, hostAt _ 0 ≠ (kitB.K.gen (s (kitB.host i))).1
    intro i; rw [e0]; exact corruptB_ne _
  · show hostAt _ 1 = (kitB.K.gen (s (kitB.host jB1))).1
    rw [e1]; rfl
  · show hostAt _ 2 = (kitB.K.gen (s (kitB.host jB2))).1
    rw [e2]; rfl

theorem committeeT_committeeB (pk : Party big → Bytes) : committeeThreshold (committeeB pk) = 3 := by
  unfold committeeThreshold committeeB
  rw [List.getD_append _ _ _ _ (by rw [hdrB_len]; norm_num)]
  rfl

theorem committeeClass_committeeB (pk : Party big → Bytes) : committeeClass (committeeB pk) = 32 := by
  unfold committeeClass committeeB
  rw [List.getD_append _ _ _ _ (by rw [hdrB_len]; norm_num)]
  rfl

theorem takes_committeeB (s : Party big → Dig) (hc : ¬ Clash kitB s) :
    Words.committeeTakes (Tables.of kitB r d) (committeeB fun j => (kitB.K.gen (s j)).1) := by
  have hl := committeeB_len (fun j => (kitB.K.gen (s j)).1) (kem2_len _) (kem2_len _)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun p _ => ?_⟩
  · rw [committeeT_committeeB]
  · rw [committeeT_committeeB, committeeN_committeeB]
  · rw [committeeN_committeeB]; norm_num
  · exact committeeClass_committeeB _
  · rw [committeeN_committeeB, hl]
  · rw [committeeN_committeeB]; exact keys_committeeB s hc
  · simp only [Tables.of]
    exact decide_eq_true trivial

def w2B (r : Rest) (d : Drawn) (s : Party big → Dig) : World (partyQ (G := big) (qParts extOf)) (Tables.of kitB r d) :=
  { w0B r d s with committees := [(0, committeeB fun j => (kitB.K.gen (s j)).1)] }

theorem code_committee (s : Party big → Dig) (hc : ¬ Clash kitB s) (u : Fin 3 → Sixty) :
    World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u (mv1 fun j => (kitB.K.gen (s j)).1) (w0B r d s) =
      (true, w2B r d s) := by
  simp only [mv1, World.move, if_pos (fits_w0 s hc)]
  rfl

theorem code_fn (s : Party big → Dig) (u : Fin 3 → Sixty) :
    (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u (mv2 fun j => (kitB.K.gen (s j)).1) (w2B r d s)).2 = w2B r d s :=
  rfl

theorem first_committeeB (hw : System.Platform.numBits = 64) (s : Party big → Dig) (hc : ¬ Clash kitB s) (box : Box) :
    SignerQ.first (B := B') (W := W') (Tables.of kitB r d) (List.ofFn (s jB1)) (List.replicate 64 0)
      (committeeB fun j => (kitB.K.gen (s j)).1) 0 box =
    .ok (some (SignerQ.fresh (Tables.of kitB r d) ⟨fun i => (List.ofFn (s jB1)).getD i.val 0, List.replicate 64 0, 0, box.tape,
      if box.fault.fails then 0 else 3, true, box.disk, box.faults⟩ (committeeB fun j => (kitB.K.gen (s j)).1))) := by
  have hl := committeeB_len (fun j => (kitB.K.gen (s j)).1) (kem2_len _) (kem2_len _)
  unfold SignerQ.first
  rw [if_neg (by norm_num), if_neg (by rw [not_not, hl]; simp [Aeneas.Std.Usize.max, Aeneas.Std.UScalarTy.numBits,
    Aeneas.Std.Usize.numBits, hw]), if_neg (not_not.2 (takes_committeeB s hc)), if_pos ⟨by simp, by simp⟩]

def q0B (r : Rest) (d : Drawn) (s : Party big → Dig) (u : Fin 3 → Sixty) : SignerQ batch.Ready Signing :=
  SignerQ.fresh (Tables.of kitB r d) ⟨fun i => (List.ofFn (s jB1)).getD i.val 0, List.replicate 64 0, 0,
    Box.tape ⟨u, calmB, fun _ => none, 0⟩, if calmB.fails then 0 else 3, true, fun _ => none,
    Box.faults ⟨u, calmB, fun _ => none, 0⟩⟩ (committeeB fun j => (kitB.K.gen (s j)).1)

def w3B (r : Rest) (d : Drawn) (s : Party big → Dig) (u : Fin 3 → Sixty) :
    World (partyQ (G := big) (qParts extOf)) (Tables.of kitB r d) :=
  let w := w2B r d s
  { w with
    proc := update w.proc jB1 (some (q0B r d s u))
    calls := update w.calls jB1 0
    made := w.made + 1
    started := update w.started jB1 (w.made, committeeB fun j => (kitB.K.gen (s j)).1) }

theorem code_spawn (hw : System.Platform.numBits = 64) (s : Party big → Dig) (hc : ¬ Clash kitB s) (u : Fin 3 → Sixty) :
    World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u (mv3 fun j => (kitB.K.gen (s j)).1) (w2B r d s) =
      (true, w3B r d s u) := by
  have hcond : kitB.host jB1 = jB1 ∧ (∃ x ∈ (w2B r d s).committees, x.2 = committeeB fun j => (kitB.K.gen (s j)).1) ∧
      (List.replicate 64 (0 : Fin 256)).length = 64 ∧ (0 : ℕ) < 2 ^ 64 :=
    ⟨rfl, ⟨_, List.mem_singleton_self _, rfl⟩, List.length_replicate .., by norm_num⟩
  have hf : SignerQ.first (B := batch.Ready) (W := Signing) (Tables.of kitB r d)
      (List.ofFn ((w2B r d s).seeds jB1)) (List.replicate 64 0) (committeeB fun j => (kitB.K.gen (s j)).1) 0
      ⟨u, calmB, (w2B r d s).disk jB1, 0⟩ = .ok (some (q0B r d s u)) :=
    first_committeeB (r := r) (d := d) hw s hc _
  simp only [mv3, World.move, if_pos hcond, World.spawn]
  have hs : (partyQ (G := big) (qParts extOf)).start (Tables.of kitB r d) (List.ofFn ((w2B r d s).seeds jB1))
      (List.replicate 64 0) (committeeB fun j => (kitB.K.gen (s j)).1) 0 ⟨u, calmB, (w2B r d s).disk jB1, 0⟩ =
      .ok (some (q0B r d s u)) := hf
  rw [hs, returned_of_ok]
  rfl

theorem code_key (hN : 2 ≤ N) (s : Party big → Dig) (u3 u4 : Fin 3 → Sixty) :
    (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u4 mv4 (w3B r d s u3)).1 = .word true := by
  have hp : (w3B r d s u3).proc jB1 = some (q0B r d s u3) := by simp only [w3B, update_self]; rfl
  have hc0 : (w3B r d s u3).calls jB1 = 0 := by simp only [w3B, update_self]
  have hpass : (w3B r d s u3).Passes kitB N jB1 .approveKey :=
    ⟨rfl, by simp [Public.strings], by simp [Public.nums], (by rw [hc0]; omega), (by rw [hc0]; norm_num), trivial,
      (fun _ h => by cases h), (fun _ h => by rcases h with h | h <;> cases h)⟩
  have hdisk : (w3B r d s u3).disk jB1 = fun _ => none := rfl
  have hq : (q0B r d s u3).calls = 0 ∧ (q0B r d s u3).party.keyGens = 0 ∧ (q0B r d s u3).keyGens = 0 := ⟨rfl, rfl, rfl⟩
  simp only [mv4, World.move, hp]
  rw [if_pos ⟨hpass, by simp [Public.lastCount], fun h => by simp [calmB] at h⟩]
  simp only [World.take, partyQ, SignerQ.call, hq.1, Words.word, Words.approveKey, hdisk, Host.enter, Host.lacks,
    Box.faults, calmB, hq.2.1, hq.2.2, Words.top, -List.reduceReplicate]
  simp [returned_of_ok, Keeps', Fit, -List.reduceReplicate]

theorem code_replies (hw : System.Platform.numBits = 64) (hN : 2 ≤ N) (s : Party big → Dig) (hc : ¬ Clash kitB s)
    (u1 u2 u3 u4 : Fin 3 → Sixty) :
    (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u1 (mv1 fun j => (kitB.K.gen (s j)).1) (w0B r d s)).1 = true ∧
    (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u3 (mv3 fun j => (kitB.K.gen (s j)).1)
      (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u2 (mv2 fun j => (kitB.K.gen (s j)).1)
        (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u1 (mv1 fun j => (kitB.K.gen (s j)).1) (w0B r d s)).2).2).1 = true ∧
    (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u4 mv4
      (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u3 (mv3 fun j => (kitB.K.gen (s j)).1)
        (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u2 (mv2 fun j => (kitB.K.gen (s j)).1)
          (World.move kitB N (partyQ (qParts extOf)) (Tables.of kitB r d) u1 (mv1 fun j => (kitB.K.gen (s j)).1) (w0B r d s)).2).2).2).1 = .word true := by
  rw [code_committee (N := N) s hc u1]
  simp only
  rw [code_fn (N := N) s u2, code_spawn (N := N) hw s hc u3]
  exact ⟨rfl, rfl, code_key hN s u3 u4⟩

end code

end Refine.MoulinMajorityFull.TopWitness
