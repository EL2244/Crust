import Refine.MoulinMajorityFull.Proof.Greet
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key.kem_exchange moulin_majority_full.key_share moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code

theorem span_loop_early {σ β : Type} (body : Turns.Span × σ → Result (ControlFlow (Turns.Span × σ) β)) (I : ℕ → σ → Prop)
    (post : β → Prop) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → Turns.nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => (∃ s', r = cont (it', s') ∧ I (i.val + 1) s') ∨ (∃ y, r = done y ∧ post y) ⦄)
    (hd : ∀ it it' s, Turns.nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s ‹_› e h4) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨e2, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def madeBelow (t : MoulinMajority.Task G) (p i : ℕ) : List ℕ := (List.range i).filter fun q => q ≠ p && madeAt t p q

omit X in
theorem madeBelow_succ (t : MoulinMajority.Task G) (p i : ℕ) :
    madeBelow t p (i + 1) = madeBelow t p i ++ (if (i ≠ p && madeAt t p i) then [i] else []) := by
  simp only [madeBelow, List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]

omit X in
theorem madeBelow_split (t : MoulinMajority.Task G) (p i n : ℕ) (hi : i < n) (hm : (i ≠ p && madeAt t p i) = true) :
    ∃ rest, madeBelow t p n = madeBelow t p i ++ i :: rest := by
  have e : List.range n = List.range i ++ i :: List.range' (i + 1) (n - (i + 1)) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = i + (k + 1) := ⟨n - (i + 1), by omega⟩
    rw [show i + (k + 1) - (i + 1) = k by omega, List.range_eq_range', List.range_eq_range', ← List.range'_append]
    simp [List.range'_succ]
  refine ⟨(List.range' (i + 1) (n - (i + 1))).filter fun q => q ≠ p && madeAt t p q, ?_⟩
  simp only [madeBelow, e, List.filter_append, List.filter_cons, hm, if_true]

theorem capsOf_append (keyAt : ℕ → Bytes) (g : MoulinMajority.Stream) (start : ℕ) (A B : List ℕ) :
    capsOf keyAt g start (A ++ B) = capsOf keyAt g start A ++ capsOf keyAt g (start + 32 * A.length) B := by
  simp only [capsOf, List.zipIdx_append, List.map_append]
  congr 1
  rw [zero_add, List.zipIdx_eq_map_add, List.map_map]
  congr 1
  funext x
  simp [Nat.mul_add, Nat.add_assoc]

def CapsOut (keyAt : ℕ → Bytes) (g : MoulinMajority.Stream) (start : ℕ) (qs : List ℕ)
    (y : core.result.Result (secret.Secret (alloc.vec.Vec U8) × secret.Secret (alloc.vec.Vec U8)) End × hash.Stream) : Prop :=
  let good := qs.takeWhile fun q => X.valid (keyAt q)
  ReadsAt y.2 g (start + 32 * good.length) ∧
  if good.length = qs.length then
    ∃ caps secs, y.1 = core.result.Result.Ok (caps, secs) ∧ bytes caps.val = (capsOf keyAt g start qs).flatMap (·.1) ∧
      bytes secs.val = (capsOf keyAt g start qs).flatMap (fun y => List.ofFn y.2)
  else y.1 = core.result.Result.Err (.Failed .KemInput)

def CapsAt (t : MoulinMajority.Task G) (p : ℕ) (keyAt : ℕ → Bytes) (g : MoulinMajority.Stream) (start i : ℕ)
    (s : hash.Stream × secret.Secret (alloc.vec.Vec U8) × secret.Secret (alloc.vec.Vec U8)) : Prop :=
  (∀ q ∈ madeBelow t p i, X.valid (keyAt q)) ∧ ReadsAt s.1 g (start + 32 * (madeBelow t p i).length) ∧
  bytes s.2.1.val = (capsOf keyAt g start (madeBelow t p i)).flatMap (·.1) ∧
  bytes s.2.2.val = (capsOf keyAt g start (madeBelow t p i)).flatMap (fun y => List.ofFn y.2)

theorem secs_length (keyAt : ℕ → Bytes) (g : MoulinMajority.Stream) (start : ℕ) (l : List ℕ) :
    ((capsOf keyAt g start l).flatMap (fun y => List.ofFn y.2)).length = 32 * l.length := by
  simp only [capsOf, List.length_flatMap, List.length_ofFn, List.map_map]
  rw [show ((fun _ => 32) ∘ fun (x : ℕ × ℕ) => X.K.enc (keyAt x.1) (fix 32 (g.read (start + 32 * x.2) 32))) =
    fun _ => 32 from rfl, List.map_const', List.sum_replicate, List.length_zipIdx, smul_eq_mul, Nat.mul_comm]

theorem capsOf_single (keyAt : ℕ → Bytes) (g : MoulinMajority.Stream) (start q : ℕ) :
    capsOf keyAt g start [q] = [X.K.enc (keyAt q) (fix 32 (g.read start 32))] := by
  simp [capsOf]

theorem caps_prefix (keyAt : ℕ → Bytes) (g : MoulinMajority.Stream) (start : ℕ) (A B : List ℕ) :
    ((capsOf keyAt g start A).map (·.1.length)).sum ≤ ((capsOf keyAt g start (A ++ B)).map (·.1.length)).sum := by
  rw [capsOf_append, List.map_append, List.sum_append]
  omega

theorem encapsulate_turn (hG : G.Ok) {t : MoulinMajority.Task G} (hnp : NewPoints t) {c : quorum.Quorum}
    (hc : QuorumIs c t) (p : Usize) (hp : p.val < (allParties t).length) (old new : Committee)
    (keyAt : ℕ → Bytes) (hk : ∀ q ∈ madePlaces t p.val, ∀ s : U8, s.val = G.point ((allParties t).getD q ((allParties t)[p.val])) →
      Committee.key (if t.partyList.length ≤ q then new else old) s ⦃ k => bytes k.val = keyAt q ⦄)
    (g : MoulinMajority.Stream) (start : ℕ) (hn : start + 32 * (madePlaces t p.val).length ≤ 2 ^ 25)
    (hlen : ((capsOf keyAt g start (madePlaces t p.val)).map (·.1.length)).sum ≤ Usize.max ∧
      32 * (madePlaces t p.val).length ≤ Usize.max)
    (i : Usize) (it it' : Turns.Span) (s : hash.Stream × secret.Secret (alloc.vec.Vec U8) × secret.Secret (alloc.vec.Vec U8))
    (hi : i.val < (allParties t).length) (e : Turns.nextOf it = ok (some i, it')) (I : CapsAt t p.val keyAt g start i.val s) :
    encapsulate_loop.body c p old new it s.1 s.2.1 s.2.2 ⦃ r =>
      (∃ s', r = cont (it', s') ∧ CapsAt t p.val keyAt g start (i.val + 1) s') ∨
      (∃ y, r = done y ∧ CapsOut keyAt g start (madePlaces t p.val) y) ⦄ := by
  obtain ⟨f, caps, secs⟩ := s
  obtain ⟨Iv, If, Ic, Is⟩ := I
  unfold encapsulate_loop.body
  simp only [Turns.nextOf] at e
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
  have same : ∀ (h : (decide (i.val ≠ p.val) && madeAt t p.val i.val) = false),
      CapsAt t p.val keyAt g start (i.val + 1) (f, caps, secs) := fun h => by
    have m : madeBelow t p.val (i.val + 1) = madeBelow t p.val i.val := by
      rw [madeBelow_succ, h]; simp
    exact ⟨m ▸ Iv, m ▸ If, m ▸ Ic, m ▸ Is⟩
  by_cases hip : i = p
  · subst hip
    have hpp : (i != i) = false := by simp
    simp only [hpp, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 (Or.inl ⟨_, rfl, same (by simp)⟩)
  have hne : (i != p) = true := by simpa using hip
  have hne' : i.val ≠ p.val := fun h => hip (UScalar.eq_of_val_eq h)
  simp only [hne, if_true]
  refine spec_bind (quorum_made_spec hc p i) fun b hb => ?_
  have hb' : b = madeAt t p.val i.val := by
    rw [hb]; clear hb; revert hc; cases t <;> intro hc <;> rfl
  subst hb'
  by_cases hm : madeAt t p.val i.val = false
  · simp only [hm, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 (Or.inl ⟨_, rfl, same (by simp [hm])⟩)
  have hm' : madeAt t p.val i.val = true := by simpa using hm
  simp only [hm', if_true]
  have hmm : (decide (i.val ≠ p.val) && madeAt t p.val i.val) = true := by simp [hne', hm']
  obtain ⟨rest, hsplit⟩ := madeBelow_split t p.val i.val (allParties t).length hi hmm
  have hsplit' : madePlaces t p.val = madeBelow t p.val i.val ++ i.val :: rest := hsplit
  have hmem : i.val ∈ madePlaces t p.val := by rw [hsplit']; simp
  have hlen' := congrArg List.length hsplit'
  simp only [List.length_append, List.length_cons] at hlen'
  refine spec_bind (quorum_is_new_spec hc i) fun b1 hb1 => ?_
  subst hb1
  have er : (if decide (t.partyList.length ≤ i.val) = true then ok new else ok old : Result Committee) =
      ok (if t.partyList.length ≤ i.val then new else old) := by split <;> simp_all
  rw [er]
  simp only [bind_tc_ok]
  refine spec_bind (quorum_point_spec hG hnp hc i hi) fun seat hseat => ?_
  have hkey := hk i.val hmem seat (by rw [hseat, List.getD_eq_getElem _ _ hi])
  refine spec_bind (greet_host_spec _ seat (keyAt i.val) hkey) fun r hr => ?_
  subst hr
  by_cases hv : X.valid (keyAt i.val) = true
  · simp only [hv, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind hkey fun s hs => ?_
    try simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    have hmb := madeBelow_succ t p.val i.val
    rw [hmm, if_pos rfl] at hmb
    have hcl : caps.val.length = ((capsOf keyAt g start (madeBelow t p.val i.val)).map (·.1.length)).sum := by
      have := congrArg List.length Ic; simpa [bytes, List.length_flatMap] using this
    have hsl : secs.val.length = 32 * (madeBelow t p.val i.val).length := by
      have := congrArg List.length Is
      rw [secs_length] at this
      simpa [bytes] using this
    have hpre := caps_prefix keyAt g start (madeBelow t p.val i.val ++ [i.val]) rest
    rw [List.append_assoc, List.singleton_append, ← hsplit', capsOf_append] at hpre
    rw [capsOf_single, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hpre
    have hn1 : start + 32 * (madeBelow t p.val i.val).length + 32 ≤ 2 ^ 25 := by
      have := hn; rw [hlen'] at this; omega
    have hl1 : caps.val.length + (X.K.enc (bytes s.val)
        (fix 32 (g.read (start + 32 * (madeBelow t p.val i.val).length) 32))).1.length ≤ Usize.max := by
      rw [hs, hcl]; have := hlen.1; omega
    have hl2 : secs.val.length + 32 ≤ Usize.max := by
      have := hlen.2; rw [hlen'] at this; rw [hsl]; omega
    refine spec_bind (greet_encapsulate_to_spec s f g (start + 32 * (madeBelow t p.val i.val).length) If hn1 caps secs
      (And.intro hl1 hl2)) fun y hy => ?_
    obtain ⟨made, f1, v2, v3⟩ := y
    rw [hs] at hy
    simp only [hv, if_true] at hy
    obtain ⟨hf1, rfl, hv2, hv3⟩ := hy
    simp only [guard.hold, Std.uncurry_apply_pair, if_true, bind_tc_ok]
    refine (spec_ok _).2 (Or.inl (Exists.intro (f1, v2, v3) (And.intro rfl ?_)))
    rw [CapsAt, hmb]
    refine ⟨fun q hq => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · exact Iv q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hv
    · simpa [Nat.mul_add, Nat.add_assoc] using hf1
    · rw [capsOf_append]; simp [capsOf, hv2, Ic]
    · rw [capsOf_append]; simp [capsOf, hv3, Is]
  · simp only [hv, Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    refine (spec_ok _).2 (Or.inr ⟨_, rfl, ?_⟩)
    have htw : (madePlaces t p.val).takeWhile (fun q => X.valid (keyAt q)) = madeBelow t p.val i.val := by
      rw [hsplit', List.takeWhile_append_of_pos Iv, List.takeWhile_cons_of_neg (by simpa using hv)]
      simp
    refine ⟨by rw [htw]; exact If, ?_⟩
    rw [htw, if_neg (by omega)]
    rfl

@[step] theorem greet_encapsulate_spec (hG : G.Ok) {t : MoulinMajority.Task G} (hnp : NewPoints t) {c : quorum.Quorum}
    (hc : QuorumIs c t) (hs : Small t) (p : Usize) (hp : p.val < (allParties t).length) (old new : Committee)
    (keyAt : ℕ → Bytes) (hk : ∀ q ∈ madePlaces t p.val, ∀ s : U8, s.val = G.point ((allParties t).getD q ((allParties t)[p.val])) →
      Committee.key (if t.partyList.length ≤ q then new else old) s ⦃ k => bytes k.val = keyAt q ⦄)
    (fresh : hash.Stream) (g : MoulinMajority.Stream) (start : ℕ) (hr : ReadsAt fresh g start)
    (hn : start + 32 * (madePlaces t p.val).length ≤ 2 ^ 25)
    (hlen : ((capsOf keyAt g start (madePlaces t p.val)).map (·.1.length)).sum ≤ Usize.max ∧
      32 * (madePlaces t p.val).length ≤ Usize.max) :
    encapsulate c p (old, new) fresh ⦃ r => CapsOut keyAt g start (madePlaces t p.val) r ⦄ := by
  unfold encapsulate
  simp only [secret.Secret.new, bind_tc_ok]
  refine spec_bind (quorum_places_spec hc hs .All) fun all ha => ?_
  obtain ⟨a0, a1⟩ := ha
  have hend : all.end.val = (allParties t).length := by rw [a1]; simp [placesOf, allParties]
  have hst : all.start.val = 0 := by rw [a0]; simp [placesOf]
  unfold encapsulate_loop
  obtain ⟨s0, e0⟩ := all
  simp only at hend hst
  have hmp : madeBelow t p.val (allParties t).length = madePlaces t p.val := rfl
  refine span_loop_early _ (fun i s => CapsAt t p.val keyAt g start i s) _ s0 e0 _ (by omega) ?_ ?_ ?_
  · refine ⟨fun q hq => by simp [madeBelow, hst] at hq, by simpa [madeBelow, hst] using hr, ?_, ?_⟩ <;>
      simp [madeBelow, hst, capsOf, alloc.vec.Vec.new, bytes]
  · rintro i it it' ⟨f, cs, ss⟩ hi e I
    exact encapsulate_turn hG hnp hc p hp old new keyAt hk g start hn hlen i it it' (f, cs, ss) (by omega) e I
  · rintro it it' ⟨f, cs, ss⟩ e I
    unfold encapsulate_loop.body
    simp only [Turns.nextOf] at e
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hend] at I
    obtain ⟨Iv, If, Ic, Is⟩ := I
    rw [hmp] at Iv If Ic Is
    have htw : (madePlaces t p.val).takeWhile (fun q => X.valid (keyAt q)) = madePlaces t p.val :=
      List.takeWhile_eq_self_iff.2 fun q hq => Iv q hq
    refine ⟨by rw [htw]; exact If, ?_⟩
    rw [htw, if_pos rfl]
    exact ⟨cs, ss, rfl, Ic, Is⟩
end Refine.MoulinMajorityFull
