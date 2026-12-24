import Coordinator.Controls
import Coordinator.TakeEnd
import Honest.Plays
import Moulin.JStepLen
/-! The stores that the program text leaves after an honest batch, and the premises of Finishes in a play of the game that ends with one. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot Job
open E2E.RO E2E.Hon Fields Moulin.Spec Hon Lang Classical

/-- After an honest batch, outside its rare events, let the positions of c hold stores of their holders, and let the request be of good form on unused
items. Then each of these stores is ready and answers the request, and the values in any one store, with the head of the committee in
the family V, are agreed inputs for the coordinator. -/
def Proper : Prop := ∀ O W h o (J : Job) y k x (c : Docket) (w : World Store) (V : Num → Com), Set O W h o J → J.C.hd.kind = .batch →
  J.C.hd.kh = some k → J.C.name = some y → let U := setup W h; let R := U.par J.C.hd; let s := J.run O W o U 20
  Kept o R.places R.f J.C.file y k x → (side o U J.C.hd J.C.salt (J.C.rid o U)).wd 1 ≠ .none → ¬ FewP R (J.C.lanes o U) →
  c.M.nat.head? ≠ some 255 → c.M.nat ≠ [] → c.req.nat.length % 2 = 0 → Shape c.I → c.I ⊆ R.codes s.2.cs → (∀ i ∈ R.S, Masks U J.C.hd i (c.req.nat.take 32)) →
  (∀ n z, c.partySlots w n = some z → ∃ i ∈ R.S, i.val = (c.who n).2 ∧ z = (s.1 i).store) →
  (∀ n z, c.partySlots w n = some z → Up z ∧ Control.Answers O (fun _ => codeMachine JCode.entry) c n z) ∧
  ∀ i ∈ R.S, let a := (s.1 i).store.1; c.seen.nat = cut a 1 2592 ++ head V c.d ++ cut a 9216 128 ++
    (nonces c.I).flatMap (fun u => cut a (139552 + 8192 * u) 8192) ++ cut a 8752 (a.getD 8743 0) → c.Agreed V w

variable {o : Ops} {U : Setup} {P : SP}
section
attribute [local irreducible] Spec.sealed Spec.sumKey Spec.receive Spec.echoIn Spec.spreadIn Spec.last Spec.passed
theorem receive_rid {x sum rc} {k : Common → Y → Res} (h : ∀ c y, (k c y).2.1.rid = P.rid) : (Spec.receive o U P x sum rc k).2.1.rid = P.rid := by
  unfold Spec.receive
  exact iteInduction (motive := fun r : Res => r.2.1.rid = P.rid) (fun _ => rfl) fun _ => h ..
theorem onOk_rid {v} {k : (Place → E2E.Vec) → Res} (h : ∀ e, (k e).2.1.rid = P.rid) : (Spec.onOk P v k).2.1.rid = P.rid := by
  unfold Spec.onOk; split; rfl; rfl; exact h _
theorem echo_rid {th nm s l x} {k : (Place → E2E.Vec) → Res} (h : ∀ e, (k e).2.1.rid = P.rid) : (Spec.echoIn o U P th nm s l x k).2.1.rid = P.rid := by
  unfold Spec.echoIn; split; rfl; exact onOk_rid h
theorem spread_rid {th nm s x} {k : (Place → E2E.Vec) → Res} (h : ∀ e, (k e).2.1.rid = P.rid) : (Spec.spreadIn o U P th nm s x k).2.1.rid = P.rid := by
  unfold Spec.spreadIn; split; rfl; exact onOk_rid h
theorem last_rid {x sum rc} : (Spec.last o U P x sum rc).2.1.rid = P.rid := by
  unfold Spec.last; refine receive_rid fun _ _ => echo_rid fun _ => ?_; split <;> rfl
theorem passed_rid {cs v} : (Spec.passed o U P cs v).2.1.rid = P.rid := by unfold Spec.passed; split; rfl; rfl; split <;> rfl
theorem step_rid (inp msg : Bytes) : (call o U P .step inp msg).2.1.rid = P.rid := by
  let p : Res → Prop := fun r => r.2.1.rid = P.rid
  unfold call
  refine iteInduction (motive := p) (fun _ => rfl) fun _ => ?_
  dsimp only
  generalize Option.bind _ _ = z
  obtain _ | y := z
  · rfl
  show p (Spec.reply o U P y.1 y.2.1 y.2.2)
  unfold Spec.reply
  split
  · unfold Spec.run
    refine iteInduction (motive := p) (fun _ => rfl) fun _ => receive_rid fun c th => iteInduction (motive := p) (fun _ => rfl) fun _ => ?_
    dsimp only
    generalize (alone _ _).step _ _ _ = y
    split
    · rfl
    · exact passed_rid
    · rfl
    · rfl
  · split
    · unfold Spec.keygen
      refine iteInduction (motive := p) (fun _ => last_rid) fun _ => receive_rid fun c th => ?_
      exact iteInduction (motive := p) (fun _ => iteInduction (motive := p) (fun _ => rfl) fun _ => rfl) fun _ =>
        iteInduction (motive := p) (fun _ => echo_rid fun _ => rfl) fun _ => iteInduction (motive := p) (fun _ => spread_rid fun _ => rfl) fun _ =>
        echo_rid fun _ => iteInduction (motive := p) (fun _ => rfl) fun _ => rfl
    · unfold Spec.batch
      exact iteInduction (motive := p) (fun _ => rfl) fun _ => receive_rid fun c th =>
        iteInduction (motive := p) (fun _ => spread_rid fun _ => rfl) fun _ => echo_rid fun _ => rfl
    · exact last_rid
  · rfl
end
theorem batch_rid {C : Crew} {y k x} (snd : C.Sound U) (hk : C.hd.kind = .batch) (kept : Kept o (U.par C.hd).places (U.par C.hd).f C.file y k x)
    {i : Place} (hi : i ∈ (U.par C.hd).places) (m : Nat) (hm : 0 < m) : ((session o U C m).P i).rid = some (C.rid o U) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  clear hm
  obtain ⟨-, -, -, F, -, fs⟩ := kept
  have kp : ∀ i, keyPlaces (U.par C.hd) i = [] := fun i => by unfold keyPlaces; rw [show (U.par C.hd).kind = .batch from hk]
  have old : ∀ i ∈ (U.par C.hd).places, (C.start o U i).2.pk = (F i).pk := fun i hi => by
    show ((C.file i).map (·.pk)).getD _ = _
    rw [(fs i hi).1]; rfl
  have g : C.Good o U := ⟨snd, fun h => (by rw [hk] at h; cases h), fun i hi j hj ne _ => (by
    rw [old i hi, old j hj]; exact ((fs i hi).2.2.2.2 j hj ne).1), fun ⟨i, _, z, hz, _⟩ => by rw [start_cts', kp _] at hz; cases hz⟩
  induction n with
  | zero => obtain ⟨_, t, -, e, -⟩ := first_res g hi; rw [e]
  | succ n ih =>
    rw [session]
    simp only [Nat.succ_ne_zero, if_false]
    split
    · rw [step_rid, ih]
    · exact ih
attribute [local irreducible] session Job.run JCode.entry Crew.after Crew.lanes
/-- **After an honest batch the stores answer the request and agree on the public values.** -/
theorem proper : Proper := by
  intro O W h o J y k x c w V S hk h1 h2
  dsimp only
  intro K0 ha hs m m0 ev sh un mk at'
  have T := tie_run S 20
  have Q := batch_spec o _ J.C y k x S.2.1 hk h1 h2 K0 ha hs
  have rid := fun i (hi : i ∈ ((setup W h).par J.C.hd).S) => batch_rid S.2.1 hk K0 (List.mem_append_left _ hi) 20 (by decide)
  have L : Laid JCode.entry RepJ := by unfold RepJ; exact laid
  have k10 := (fb_k S.2.1.1.1 hk).2.1
  dsimp only at T Q
  generalize session o (setup W h) J.C 20 = z0 at T Q rid
  generalize J.run O W o (setup W h) 20 = s at T un at' ⊢
  obtain ⟨d, a, wh, rd, cd, -⟩ := Q
  rw [T.1] at un
  replace T := T.2
  let U := setup W h; let R := U.par J.C.hd
  have one : ∀ i ∈ R.S, let Q := z0.P i; let e := if i.val ∈ asked c.req.nat then Entry.begin else .assist
      outOf (call o U Q e c.req.nat c.M.nat).1 ≠ [] ∧ (s.1 i).store.1.head? = some 4 ∧
      ∃ u v, Lay o U Q (s.1 i).store (J.C.rid o U) (z0.rs.cs ++ [u, v]) k := fun i hi => by
    intro Q e
    obtain ⟨p1, p2, p3, -, -, -, ⟨u, v, p4⟩, p5, -⟩ := rd.partySlot i hi
    have lt : i.val < 128 := S.2.1.1.1.S_old i hi
    have ma : i ∈ inMask (c.req.nat.take 32) 16 ↔ i.val ∈ asked c.req.nat := by rw [mem_mask _ (by decide), asked, List.mem_filter, List.mem_range]
    have out : outOf (call o U Q e c.req.nat c.M.nat).1 ≠ [] := by
      have ce : call o U Q e c.req.nat c.M.nat = begin o U Q (z0.rs.cs ++ [u, v]) k (e = .begin) (c.req.nat.take 32) c.I c.M.nat := by
        by_cases z : i.val ∈ asked c.req.nat <;> simp only [e, z, if_true, if_false] <;> unfold call <;> dsimp only <;>
          rw [if_neg (by rw [p3]; nofun), rid i hi, p4, p1, h1] <;> exact if_pos ⟨ev, m0⟩
      rw [ce, begin_out, p1, p2, ma]
      refine ⟨m, by by_cases z : i.val ∈ asked c.req.nat <;> simp [e, z], hk, by rw [List.length_append, p5, k10]; rfl, sh,
        fun t ht => cd i hi ▸ un ht, mk i hi⟩
    have r := (T i (List.mem_append_left _ hi)).rep
    have h4 : (s.1 i).store.1.head? = some 4 := Classical.byContradiction fun z => out (by
      rw [L.mute _ _ _ _ _ r z e (by unfold e; split <;> simp [online])]; rfl)
    obtain ⟨r', cs, k', l⟩ := L.lay _ _ _ _ _ r h4 p3
    obtain ⟨-, l2, -, l4, l5, -⟩ := l.up
    cases (rid i hi).symm.trans l4; cases p4.symm.trans l2; cases h1.symm.trans (p1 ▸ l5)
    exact ⟨out, h4, u, v, l⟩
  have val : ∀ i ∈ R.S, let a := (s.1 i).store.1; let z := z0.rs
      cut a 1 2592 = k.pk ∧ cut a 9216 128 = bytesOf (J.C.rid o U) ++ bytesOf z.th ∧ cut a 8752 (a.getD 8743 0) = R.S.map (·.val) ∧
      (nonces c.I).flatMap (fun u => cut a (139552 + 8192 * u) 8192) = (nonces c.I).flatMap fun u => wRow (wFull (o.E.xa k.ρ) R z.cs wh u) := fun i hi => by
    obtain ⟨-, -, u, v, l⟩ := one i hi
    obtain ⟨p1, -, -, -, -, p2, -, p3, p4, -⟩ := rd.partySlot i hi
    obtain ⟨q1, q2, q3, q4⟩ := l.pub
    rw [p1, p4, PA.wFull_prefix hk (List.prefix_append ..) (by omega)] at q4
    rw [p1] at q3; rw [p2] at q2
    exact ⟨q1, q2, q3, Sig.Encode.flatMap_congr' fun t ht => q4 t (by obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht; omega)⟩
  refine ⟨fun n z e => ?_, fun i hi e => ⟨?_, fun n z g _ => ?_⟩⟩
  · obtain ⟨i, hi, e1, rfl⟩ := at' n z e
    obtain ⟨o1, o2, u, v, l⟩ := one i hi
    refine ⟨⟨o2, l.alive⟩, _, events_gives .., ?_⟩
    rw [← e1]
    generalize he : (if i.val ∈ asked c.req.nat then Entry.begin else .assist) = en at o1
    have he : en = .begin ∨ en = .assist := by rw [← he]; split <;> simp
    have b := ((repJ.call W h O o S.1 en (by rcases he with rfl | rfl <;> simp) _ _ _ (st_isBytes_nat c.req) (st_isBytes_nat c.M)).2 _
      (T i (List.mem_append_left _ hi)).rep).reply
    rw [(online_call (by rw [(rd.partySlot i hi).1]; exact S.2.1.1.1) (by rcases he with rfl | rfl <;> simp [online]) _ _).1, marks, replies_noLeak] at b
    rw [heard, b]; exact o1
  · rw [e, (val i hi).1, cut_is, Spec.cut, List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' (Orc.pk_facts _).1, List.take_left' (by simp [head])]
  · obtain ⟨j, hj, -, rfl⟩ := at' n z g
    obtain ⟨a1, a2, a3, a4⟩ := val i hi
    obtain ⟨b1, b2, b3, b4⟩ := val j hj
    rw [e, cut_is, a1, a2, a3, a4, b1, b2, b3, b4]

/-- J is a key generation and J' a batch on its stored shares, with nobody corrupt, and J' is outside its rare events. Make, J and J' are moves
of the game from its start, to a world with the flag down in which no session is broken, for each fit family V. Let c hold processes of J' and a
request of good form on unused items. Then the stores are ready and answer, each position whose holder owns its process has a store, and with the
values of any one store the inputs are agreed, and the coordinator that ends the phase with no outcome loses beside honest positions L that
bind the request. -/
def ProperPlay : Prop := ∀ O W h o (J J' : Job) y k x, Set O W h o J → J.C.hd.kind = .keygen → (W J.old).bad = [] → Set O W h o J' →
  J'.C.hd.kind = .batch → J'.C.hd.kh = some k → J'.C.name = some y →
  let U := setup W h; let R := U.par J'.C.hd; let s := J'.run O W o U 20; let b := (U.par J.C.hd).places.length
  J'.old = J.old ∧ J'.C.kem = J.C.kem ∧ J'.C.hedge = J.C.hedge ∧ J'.C.file = (session o U J.C 28).file ∧ R.places ⊆ (U.par J.C.hd).places ∧
    (∀ i, J'.coins i ≠ J.coins i) →
  Kept o R.places R.f J'.C.file y k x → (side o U J'.C.hd J'.C.salt (J'.C.rid o U)).wd 1 ≠ .none → ¬ FewP R (J'.C.lanes o U) →
  ∃ w, Hon.Runs O (codeMachine JCode.entry) W (start _) (J.opening O W o U ++ J'.moves O W o U b 20) w ∧ w.flag = false ∧
    ∀ V : Num → Com, (∀ d, (V d).Fit) → ¬ w.NoGood V ∧ ∀ c : Docket,
    c.M.nat.head? ≠ some 255 → c.M.nat ≠ [] → c.req.nat.length % 2 = 0 → Shape c.I → c.I ⊆ R.codes s.2.cs → (∀ i ∈ R.S, Masks U J'.C.hd i (c.req.nat.take 32)) →
    (∀ p ∈ c.hs, ∃ i ∈ R.S, p = b + R.places.idxOf i) →
    (∀ n z, c.partySlots w n = some z → Up z ∧ Control.Answers O (fun _ => codeMachine JCode.entry) c n z) ∧
    (∀ n, ∀ i ∈ R.S, c.hs[n]? = some (b + R.places.idxOf i) → c.who n = J'.who i → ∃ z, c.partySlots w n = some z) ∧
    ∀ i ∈ R.S, let a := (s.1 i).store.1; c.seen.nat = cut a 1 2592 ++ head V c.d ++ cut a 9216 128 ++
      (nonces c.I).flatMap (fun u => cut a (139552 + 8192 * u) 8192) ++ cut a 8752 (a.getD 8743 0) → c.Agreed V w ∧
      ∀ L : List Nat, L.Nodup → c.Wide V L → (∀ n ∈ L, n < min c.S.length 128 ∧ Honest V (c.who n) ∧ ∃ z, c.partySlots w n = some z) →
        Gives O (failed (fun _ => codeMachine JCode.entry) (Control.idle (Control.says 3 2 2)) V c w
          (L.foldr (fun k B => .ask (.take k) fun _ => B) (Control.deadlines 1))) true
attribute [local irreducible] Hon.coordinator marks call hello Job.moves Job.made Job.start failed Hon.side FewP Kept List.replicate
theorem batch_play {O W h o} {J J' : Job} (n : Nat) (S : Set O W h o J) (hk : J.C.hd.kind = .keygen) (hb : (W J.old).bad = []) (S' : Set O W h o J')
    (hk' : J'.C.hd.kind = .batch)
    (eqs : J'.old = J.old ∧ J'.C.kem = J.C.kem ∧ J'.C.hedge = J.C.hedge ∧ J'.C.file = (session o (setup W h) J.C 28).file ∧
      ((setup W h).par J'.C.hd).places ⊆ ((setup W h).par J.C.hd).places ∧ ∀ i, J'.coins i ≠ J.coins i) :
    let U := setup W h; let b := (U.par J.C.hd).places.length
    ∃ w, Hon.Runs O (codeMachine JCode.entry) W (start _) (J.opening O W o U ++ J'.moves O W o U b n) w ∧ w.flag = false ∧
      (∀ V : Num → Com, (∀ d, (V d).Fit) → ¬ w.NoGood V) ∧ Hon.Mirror w b (U.par J'.C.hd).places J'.who (J'.run O W o U n).1 := by
  intro U b
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := eqs
  obtain ⟨w, a1, a2, a3, a4, a5, a6⟩ := opening_run (code := JCode.entry) S hk hb fun _ _ => rfl
  have lb : w.procs.length = b := by simpa [tasks] using congrArg List.length a4
  have em : ∀ i, J'.made O i = J.made O i := fun i => by rw [Job.made, Job.made, d2, d3]
  have ew : J'.who = J.who := funext fun i => by rw [Job.who, Job.who, d1]
  have p := places_facts S (by rw [hk]; nofun); have p' := places_facts S' (by rw [hk']; nofun)
  obtain ⟨v, b1, b2, -, -, b5, -, b7, -⟩ := moves_run (code := JCode.entry) S' (by rw [hk']; nofun) (d1 ▸ hb) (fun _ _ => rfl) a2
    (fun j m => by rw [em, d1]; exact a3 j (d1 ▸ m)) (fun i m => by
      have en : J'.entry i = .batch := by rw [Job.entry, hk']
      obtain ⟨-, g2, g3, -⟩ := S'.2.2.2.2 i m
      have f := (a6 i (d5 m)).trans ((followsC O W h o J 28 S).2 i (d5 m)).2.2
      rw [Job.added, en] at g2 ⊢
      simp only [given, Option.isSome_map] at g2 ⊢
      obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 g2
      have es : J'.partySlot i = J.partySlot i := by rw [Job.partySlot, Job.partySlot, (p'.2 i m).2.2, (p.2 i (d5 m)).2.2, d1]
      rw [← d4, e, Option.map_some] at f
      obtain ⟨z, f1, f2⟩ := Option.map_eq_some_iff.1 f
      simp only [World.input, ew, e, Option.map_some, es]
      rw [find_filter f1 (decide_eq_true (by
        rw [f2, ← (g3 x e).2, Job.bytesOfFile, filePub]
        simp only [List.append_assoc]
        exact List.take_left' (length_bytesOf _))), Option.map_some, f2]
      rfl) n
  rw [lb] at b1 b7
  refine ⟨v, a1.append b1, b2.flag, fun V hV z => ?_, b7⟩
  obtain ⟨P, m, P', m', -, e, c, d⟩ := (needs_honest V v hV).2 b2.said z
  refine d (Hon.single ?_ P m P' m' e c)
  rw [b5, a4, List.map_append, List.map_map, List.map_map, ew]
  refine List.nodup_append.2 ⟨Basics.nodup_map p.1 fun i m j m' e => who_inj J i m j m' (Prod.mk.inj e).1,
    Basics.nodup_map p'.1 fun i m j m' e => who_inj J i m j m' (Prod.mk.inj e).1, fun a m a' m' e => ?_⟩
  obtain ⟨i, n, rfl⟩ := List.mem_map.1 m; obtain ⟨j, n', rfl⟩ := List.mem_map.1 m'
  obtain rfl := who_inj J i n j (d5 n') (Prod.mk.inj e).1
  exact d6 i (Prod.mk.inj e).2.symm
/-- **A play with an honest key generation and batch leaves a proper phase.** -/
theorem proper_play : ProperPlay := by
  intro O W h o J J' y k x S hk hb S' hk' h1 h2
  dsimp only
  intro eqs K0 ha hs
  obtain ⟨w, a1, a2, a3, a4⟩ := batch_play 20 S hk hb S' hk' eqs
  refine ⟨w, a1, a2, fun V hV => ⟨a3 V hV, fun c m m0 ev sh un mk hp => ?_⟩⟩
  obtain ⟨q1, q2⟩ := proper O W h o J' y k x c w V S' hk' h1 h2 K0 ha hs m m0 ev sh un mk fun n z e => by
    obtain ⟨P, u, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨u, v⟩ := Option.filter_eq_some_iff.1 u
    obtain ⟨p, g, u⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨i, hi, rfl⟩ := hp p (List.mem_of_getElem? g)
    obtain ⟨Q, r1, r2, r3⟩ := a4 i (List.mem_append_left _ hi)
    cases r1.symm.trans u
    exact ⟨i, hi, by rw [← of_decide_eq_true v, r2]; rfl, r3⟩
  refine ⟨q1, fun n i hi g e => ?_, fun i hi e => ⟨q2 i hi e, fun L nd wide hL => Control.quitter_loses (a3 V hV) (q2 i hi e) nd wide fun n m =>
    let ⟨t1, t2, z, t3⟩ := hL n m; ⟨t1, t2, z, t3, (q1 n z t3).2⟩⟩⟩
  obtain ⟨Q, r1, r2, -⟩ := a4 i (List.mem_append_left _ hi)
  exact ⟨Q.store, by rw [Docket.partySlots, g, Option.bind_some, r1, Option.filter_some, if_pos (decide_eq_true (r2.trans e.symm))]; rfl⟩
end Threshold.Moulin.Out
