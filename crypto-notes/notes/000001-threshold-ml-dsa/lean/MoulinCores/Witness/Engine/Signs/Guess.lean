import MoulinCores.Witness.Engine.Signs.Each

/-! # A guess also meets the last test

In the games of `Signs/Claims` the hash `H` and the key are random. These controls show that a positive chance can come from either of them, so those claims do not
tell a right response from a guessed one. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest
open Frame.Supply (Port Post)

/-- **Control: a constant hash.** If `H` gives one value on all inputs, the stock verifier accepts each short response with at most 55 hints, under each key. -/
theorem constant_accepts (o : Out) (pk : PK) (msg : Bytes) (z : Vec 5 Fq) (h : Vec 6 Bool) (hz : size (centred z) < 524288 - 196) (hh : weight h ≤ 55) :
    Valid (fun _ => o) pk msg ⟨take 48 o, z, h⟩ := by
  simp only [Valid, accepts, verify_fixed, pure_bind]
  exact congrArg pure (eq_true ⟨⟨hz, trivial⟩, hh⟩)

/-- **Control: the zero key.** Some key of the dealer is short and passes its test, and under each hash the coordinator's signature of each short response at a zero
top verifies under it. In the proof the matrix and the secret are zero. -/
theorem zero_accepts : ∃ key ∈ (ideal Stock.key).support, size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2.1 ∧ ∀ (H : Bytes → Out) (msg : Bytes) (z : Vec 5 Fq),
    size (centred z) < 524288 - 196 → Valid H key.pub.pk msg
      (signature key.pub (commitment H key.pub.pk msg 0) (sampleInBall (H (commitment H key.pub.pk msg 0))) 0 z) := by
  have box (n) : (0 : Vec n ℤ) ∈ (boxInt n (-4) 8).support :=
    (PMF.mem_support_map_iff ..).2 ⟨fun _ => 4, PMF.mem_support_uniformOfFintype _, funext fun _ => rfl⟩
  refine ⟨((0, 0), (0, 0)), ?_, by simp [size], by simp [size], ?_, fun H msg z hz => ?_⟩
  · refine (PMF.mem_support_bind_iff ..).2 ⟨(0, 0), PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨(0, 0), ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨0, box 5, (PMF.mem_support_bind_iff ..).2 ⟨0, box 6, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  · simp [KeyTest, cross, sideSquares, Negacyclic.mul, Negacyclic.conj, Negacyclic.elt]
  · have za (v : Vec 5 Fq) : Mat.app 0 v = 0 := by funext c; simp [Mat.app, ringMul]
    have t0 : (Key.pub (((0, 0), (0, 0)) : Key)).2 = 0 := by
      funext c; simp [Key.pub, Common.image, za, modq]
    have h0 : high (0 : Vec 6 Fq) = 0 := by funext i; simp [high_form, modpm]
    have s0 : scaleUp (0 : Vec 6 (Fin 1024)) = 0 := by funext i; simp [scaleUp]
    have high0 : highBits 0 = 0 := funext fun i => (by decide +kernel : useHint false 0 = 0)
    set ct := commitment H (Key.pub (((0, 0), (0, 0)) : Key)).pk msg 0
    have e : signature (Key.pub (((0, 0), (0, 0)) : Key)) ct (sampleInBall (H ct)) 0 z = ⟨ct, z, fun _ => false⟩ := by
      rw [signature, t0, h0, s0, scale_zero, show (Key.pub (((0, 0), (0, 0)) : Key)).1.2 = 0 from rfl, za, sub_zero, high0]
      simp only [ne_eq, not_true_eq_false, decide_false]
    have w : w1At (Key.pub (((0, 0), (0, 0)) : Key)).pk ⟨ct, z, fun _ => false⟩ (H ct) = 0 := by
      rw [w1At_eq]
      show (fun i => useHint false ((Mat.app 0 z - scale _ (scaleUp (high (Key.pub (((0, 0), (0, 0)) : Key)).2))) i)) = 0
      rw [t0, h0, s0, scale_zero, za, sub_zero]; exact high0
    rw [e]
    simp only [Valid, accepts, verify_fixed, pure_bind, w]
    exact congrArg pure (eq_true ⟨⟨hz, rfl⟩, by simp [weight]⟩)

/-- **Control: a guess signs.** The claim `InSecond` also holds for a coordinator that makes the same moves, drops all that they show and outputs a string fixed in
advance, with any short response and no hint. -/
theorem guess_signs : ∃ ct : Bytes, ∀ guess : Vec 5 Fq, size (centred guess) < 524288 - 196 → ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C')
    (X : F.Rules ∅ C') (c : p.Crew) write wrap lead back z N d a₀ τ run (ε : ℝ) (g : F.Dg) (msg : Bytes) o, Fits K X c write wrap lead back z N d a₀ τ run →
    F.tagged = false → F.rings.Ok ε → Possible K X τ run fun B RB pre => second signed d.draw N o (K.ports B RB) fun _ =>
      withMessage msg ((fun _ => some ⟨ct, guess, fun _ => false⟩) <$> coordinator K X c write wrap lead back a₀ pre run g msg) := by
  obtain ⟨key, hk, o, gk, ho⟩ := exists_key
  refine ⟨take 48 o, fun guess hz p F C' K X c write wrap lead back z N d a₀ τ run ε g msg t fit bare hR => ?_⟩
  have one {B : Type} {RB : B → Type} {chance} {pre : Prog B RB Unit} (ground : Grounded K X chance pre run) (T) : 0 < chance (signing K T d.draw N
      ((fun _ => some ⟨take 48 o, guess, fun _ => false⟩) <$> coordinator K X c write wrap lead back a₀ pre run g msg) msg) := by
    obtain ⟨h, val, Z, prep⟩ := prepared (H := fun _ => o) (msg := msg) chooses parts point fit bare ground g gk ho
    have hp : Passing K fun z : K.Post B => call (R := Port.Ans RB) z.port := fun _ _ => rfl
    obtain ⟨r, hr, x, V, hd, -, ready, -, -⟩ := prep _ T hp
    obtain ⟨u, hu⟩ := PMF.support_nonempty (lawWith (stepOn N (fun _ => o) T (K.ports B RB) Z.host key)
      ((afterAt c 2 key.pub msg (leadOf a₀ r.1)).via (lateOn _ _)) r.2)
    obtain ⟨sg, -, -⟩ := signsAt p F C' c N _ T _ _ _ _ _ _ _ Z.host key msg ε 2 none hd r.2.1 r.2.2 V _ fit.joined.profile hR
      (.inl ⟨rfl, rfl, fit.room.2.1⟩) fit.room.2.2 gk.2.2 ready u hu
    refine Z.pos _ ⟨_, mem_signing (T := T) (H := fun _ => o) (r := (some ⟨take 48 o, guess, fun _ => false⟩, u.2)) hk ?_ rfl
      (constant_accepts o _ msg guess _ hz (by simp [weight])) sg⟩
    refine mem_lawWith_map.2 ⟨u, ?_, rfl⟩
    refine mem_lawWith_seq.2 ⟨_, setUp_ends Z hp _, mem_lawWith_seq.2 ⟨(some key.pub, _), ?_, mem_lawWith_seq.2 ⟨r, hr, ?_⟩⟩⟩
    · rw [act, askOn, lawWith_call]
      exact (key_step Z gk.2.2).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl
    · rw [late_eq]; exact hu
  have ht := some_table t fun z => z.law.support_nonempty.some
  obtain ⟨a, b⟩ := staged p F C' K X τ run ⟨lead⟩ fit.ok.setup fit.terms fit.ids
  exact ⟨fun D => (follows_second _ _ ht _ _).onDeal X (one (a D) _), fun W D l => (follows_second _ _ ht _ _).onKem X (one (b W D l) _)⟩

end MoulinCores.Run.Signs
