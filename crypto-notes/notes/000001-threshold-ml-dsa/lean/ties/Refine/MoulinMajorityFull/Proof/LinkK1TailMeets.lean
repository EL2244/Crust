import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.LinkK1KeysCode
import Refine.MoulinMajorityFull.Proof.LinkK1Setup
import Refine.MoulinMajorityFull.Proof.LocalArcsGood
import Refine.MoulinMajorityFull.Proof.LocalCode
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem k1_onHost_past (l : Line) (is : Answer → Bool) (make : Host → Answer × Host) :
    ∀ a ∈ (l.onHost is make).2.past, a ∈ l.past := by
  unfold Line.onHost
  split_ifs
  · exact fun a h => h
  · rcases hp : l.past with _ | ⟨b, rest⟩
    · rcases l.host with _ | h <;> simp [hp]
    · simp only
      split_ifs
      · intro a ha; simp [ha]
      · simp [hp]

theorem decsFold_past (l : Line) (cts : List Bytes) : ∀ a ∈ (decsFold l cts).2.past, a ∈ l.past := by
  induction cts generalizing l with
  | nil => exact fun a h => h
  | cons c cts ih =>
    intro a ha
    have h1 := ih _ a ha
    have e : (decStep l c).2 = (Line.dec X.toTables l c).2 := by
      unfold decStep; split <;> rename_i heq <;> rw [heq]
    rw [e] at h1
    unfold Line.dec at h1
    exact k1_onHost_past _ _ _ a h1

theorem shortLine_decsFold (l : Line) (cts : List Bytes) (h : ShortLine l) : ShortLine (decsFold l cts).2 :=
  fun c p n hm => h c p n (decsFold_past l cts _ hm)

omit X in
theorem exec_run_map_ok (X : Tables) {α β : Type} (g : α → β) (x : Run G α) (H H1 : Here G) (l l' : Line) (a : α)
    (h : exec X (Run.prog x H) l = (.ok (.ok (a, H1)), l')) :
    exec X (Run.prog (g <$> x) H) l = (.ok (.ok (g a, H1)), l') := by
  simp only [Run.prog, StateT.run_map, ExceptT.run_map]
  rw [exec_map]
  simp only [Run.prog] at h
  rw [h]; rfl

omit X in
theorem exec_run_map_stop (X : Tables) {α β : Type} (g : α → β) (x : Run G α) (H : Here G) (l l' : Line)
    (h : exec X (Run.prog x H) l = (.stop, l')) : exec X (Run.prog (g <$> x) H) l = (.stop, l') := by
  simp only [Run.prog, StateT.run_map, ExceptT.run_map]
  rw [exec_map]
  simp only [Run.prog] at h
  rw [h]

theorem arcPoint_of_arcStream (H : Here G) (o i j : Party G) (u : Use) (h : Bool) (s : MoulinMajority.Stream)
    (hs : arcStream H o i j u h = some s) : ∃ z, arcPoint H o i j u h = some z := by
  unfold arcStream at hs; unfold arcPoint
  split_ifs at hs ⊢ with h1 h2
  · exact ⟨_, rfl⟩
  · rcases hy : (H.l.streamId i j u h).input with _ | y
    · rw [hy] at hs; simp at hs
    · exact ⟨_, rfl⟩
  all_goals simp at hs

structure K1Frame (H H' : Here G) : Prop where
  (n : H'.l.n = 1)
  (t : H'.l.task = H.l.task)
  (party : H'.l.party = H.l.party)
  (attempts : H'.l.attempts = H.l.attempts)
  (start : H'.l.start = H.l.start)
  (bare : H'.bare = H.bare)
  (keys : ∀ j ∈ allParties H.l.task, j ≠ H.l.party → (H'.keys j).length = 64)
  (seeds : H'.seeds = [])
  (runs : ∀ j ∈ H.l.task.partners H.l.party, (H'.runs j).length = 64)
  (named : ∀ j ∈ allParties H.l.task, j ≠ H.l.party → H'.streams j = some (arcOf H' j H'.l.party j, arcOf H' j j H'.l.party))
  (unspent : ∀ j ∈ allParties H.l.task, j ≠ H.l.party → ∀ u h s,
    (arcStream H' j H'.l.party j u h = some s ∨ arcStream H' j j H'.l.party u h = some s) →
    ∀ c < 2 ^ 21, s.Unspent' (modulus h) 0 c)

theorem k1_tail_meets (ok : G.Ok) {H H' : Here G} (ht : H'.l.task.Ok)
    (hk : (∃ ρ, H'.l.task = .keygen ρ) ∨ (∃ S key ρ, H'.l.task = .reshare S key ρ)) (hnp : NewPoints H'.l.task) (hs : Small H'.l.task)
    (f : LinkFits H'.l.task) {x x3 : link.Link} {K0 : Party G → Bytes} (hx3 : LinkIs x3 ({ H' with keys := K0 } : Here G) .early)
    (hn1 : H'.l.n = 1) (hbare : H'.bare = false)
    (hh3 : x3.line.host.isSome) (ho3 : x3.line.out = none) (hsl3 : ShortLine x3.line) (hltr : H'.l.attempts = 0)
    (hpass : x3.passed = x.passed)
    {fs : alloc.vec.Vec wire.Field} {ld : link.received.Received} {y : Landing G} (hout : SendOut fs ld H' y) (hy0 : y.n = 0)
    (d : Duty G) (u : MoulinMajority.Stream)
    (hsent : ∀ j, H'.sent j = sentAt (capsList d.hostKey u (targetsOf (atFirst H'))) j)
    (caps secs : secret.Secret (alloc.vec.Vec U8))
    (hcaps : bytes caps.val = (capsOf (fun q => d.hostKey ((allParties H'.l.task).getD q H'.l.party)) u 0
      (madePlaces H'.l.task x3.place.val)).flatMap (·.1))
    (hsecs : bytes secs.val = (capsOf (fun q => d.hostKey ((allParties H'.l.task).getD q H'.l.party)) u 0
      (madePlaces H'.l.task x3.place.val)).flatMap (fun y => List.ofFn y.2))
    (henc : ∀ key c, (X.K.enc key c).1.length = 1568) (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
    (context : Std.Array U8 64#usize) (hctx : bytes context.val = keyedCtx H')
    (keys : secret.Secret (alloc.vec.Vec U8)) (hkl : (bytes keys.val).length = 64 * (allParties H'.l.task).length)
    (hkb : ∀ p j, partyOfPlace H'.l.task p = some j → j ≠ H'.l.party → H'.keys j ≠ [] → blockAt 64 p (bytes keys.val) = H'.keys j)
    (hk64 : ∀ j ∈ allParties H'.l.task, j ≠ H'.l.party → j ∉ targetsOf (atFirst H') → (H'.keys j).length = 64)
    (eT : H'.l.task = H.l.task) (eS : H'.l.party = H.l.party) (eTr : H'.l.attempts = H.l.attempts) (eSt : H'.l.start = H.l.start)
    (eB : H'.bare = H.bare) (eSeeds : H'.seeds = []) :
    Meets X.toTables (·.line) endKind
      (moulin_majority_full.key.kem_exchange.k1_keys x3 ld context (caps.deref, secs.deref) keys >>= fun link4 => Aeneas.Std.Result.ok (core.result.Result.Ok (), link4))
      ((Functor.map Last.done (Here.takeTail X.K y)).run H') x3.line
      (fun t x' v => t = .Ok () ∧ LinkIs x' v.2 .early ∧ ShortLine x'.line ∧ x'.passed = x.passed ∧
        (bytes x'.keys.val.val).length = 64 * (allParties H.l.task).length ∧ K1Frame H v.2 ∧ ∃ y, v.1 = Last.done y) := by
  obtain ⟨kept, common, private', hld, hfs, hpl, hcut⟩ := id hout
  rw [hy0] at hcut
  rw [hbare, cutAt_false] at hcut
  have hplx := hx3.place
  have hp : x3.place.val < (allParties H'.l.task).length := by
    unfold partyOfPlace at hplx; exact (List.getElem?_eq_some_iff.1 hplx).1
  have hseat : (allParties H'.l.task)[x3.place.val] = H'.l.party := by
    unfold partyOfPlace at hplx; exact (List.getElem?_eq_some_iff.1 hplx).2
  have hl0 : (atFirst H').l.fields = H'.l.task.rounds.getD 0 [] := by simp [Link.fields, hltr]
  have hsA : H'.l.party ∈ H'.l.task.partyList ++ H'.l.task.receiverList := hseat ▸ List.getElem_mem hp
  obtain ⟨hps2, -⟩ := cut_round1 (atFirst H') ht hk hl0 hsA hcut
  have hpf := k1_privateFits_of_cut hcut
  have hfl1 : ∀ f' ∈ (atFirst H').l.fields, f' = .nonces ∨ ∃ by' to', f' = .ciphertexts by' to' := by
    rw [hl0]; rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> simp [hρ, Task.rounds]
  have hforms := round1_forms H'.l.task H'.l.party _ hfl1
  rw [round1_sources (atFirst H') ht hk hl0 hsA] at hforms
  have hplen : private'.length = 1568 * (targetsOf (atFirst H')).length := by
    have e : PrivateFits (atFirst H').l.task (atFirst H').l.party (atFirst H').l.fields private' := hpf
    unfold PrivateFits at e
    rw [← e]
    show formsSize (formsOf (privateForms H'.l.task H'.l.party) (atFirst H').l.fields) = _
    rw [hforms]; simp [formsSize, Nat.mul_comm, Form.size]
  have hctp : ∀ p ∈ y.x.ps, X.K.ct p.2 := by
    intro p hp'
    apply hct
    have hm : p.2 ∈ y.x.ps.map (·.2) := List.mem_map_of_mem hp'
    rw [hps2] at hm
    obtain ⟨kk, hkk, e⟩ := List.mem_map.1 hm
    rw [List.mem_range] at hkk
    rw [← e]
    simp only [cut, List.length_take, List.length_drop, hplen]
    omega
  unfold Meets
  intro hg
  by_cases hd : DecsOk x3.line (y.x.ps.map (·.2))
  · have he := k1_takeTail_ends X.K y H' x3.line hy0 hbare hctp hd
    rw [exec_run_map_ok X.toTables Last.done _ H' _ x3.line _ _ he.1]
    obtain ⟨x4, hx4, e1, e2, hL4, hk4, hkl4⟩ := spec_imp_exists (k1_keys_code ok ht hk hnp hs f hx3 (by omega) hbare hh3 hltr
      hout hy0 d u hsent caps.deref secs.deref (by rw [Code.deref_val]; exact hcaps) (by rw [Code.deref_val]; exact hsecs)
      henc context hctx keys hkl hkb hk64)
    refine ⟨.Ok (), x4, by rw [hx4, bind_tc_ok], e1, rfl, hL4, ?_, e2.trans hpass, by rw [hkl4, hkl, eT], ?_, ⟨_, rfl⟩⟩
    · rw [e1]; exact shortLine_decsFold _ _ hsl3
    · refine ⟨hn1, eT, eS, eTr, eSt, eB, fun j hj hne => ?_, eSeeds, fun j hj => ?_, fun j hj hne => ?_, ?_⟩
      · rw [← eT] at hj; rw [← eS] at hne; exact hk4 j hj hne
      · rw [← eT, ← eS] at hj
        show (keyedRuns H' _ j).length = 64
        unfold keyedRuns
        rw [k1_lookup_map_self]
        split_ifs <;> simp_all [Stream.read]
      · rw [← eT] at hj; rw [← eS] at hne
        show List.lookup j _ = _
        rw [k1_lookup_map_self]
        split_ifs with hm
        · rfl
        · exact absurd ((List.mem_erase_of_ne hne).2 hj) hm
      ·
        have hg' : ∀ z ∈ pointsAsked X.toTables (Run.prog (Here.takeTail X.K y) H') x3.line, Risky z → ¬ Bad X.toTables z := by
          intro z hz hr
          refine hg z ?_ hr
          simp only [Run.prog, StateT.run_map, ExceptT.run_map] at hz ⊢
          have e := pointsAsked_bind X.toTables (ExceptT.run (StateT.run (Here.takeTail X.K y) H'))
            (fun a => pure (Except.map (fun p => (Last.done p.1, p.2)) a)) x3.line
          rw [map_eq_pure_bind, e]
          exact List.mem_append_left _ hz
        have hAG := learns_tail X.K hy0 H' x3.line hg' _ _ he.1
        intro j hj hne u h s hs c hc
        rw [← eT] at hj; rw [← eS] at hne
        have hjo : j ∈ (H'.l.task.partyList ++ H'.l.task.receiverList).erase H'.l.party := (List.mem_erase_of_ne hne).2 hj
        rcases hs with hs | hs
        · obtain ⟨z, hz⟩ := arcPoint_of_arcStream _ _ _ _ _ _ _ hs
          exact arcStream_unspent _ _ _ _ _ _ _ z hs hz (hAG j hjo u h z (.inl hz)) c hc
        · obtain ⟨z, hz⟩ := arcPoint_of_arcStream _ _ _ _ _ _ _ hs
          exact arcStream_unspent _ _ _ _ _ _ _ z hs hz (hAG j hjo u h z (.inr hz)) c hc
  ·
    obtain ⟨l'', he, hout''⟩ := k1_takeTail_stop X.K y H' x3.line hy0 hbare hctp hd
    rw [exec_run_map_stop X.toTables Last.done _ H' x3.line l'' he]
    intro hstop
    exact absurd (hout''.trans ho3) hstop
end Refine.MoulinMajorityFull
