import Common.Ladder.Proof.Verify
/-! # Key-only forgery, planting, and a second signature -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {W : World}

/-- The key-only game is the real side of the distinguisher. -/
theorem nma_eq (full : Bool) (χ : PMF Pair) (ω : ℕ) (B : KeyOnly W) : W.nma full χ ω B =
    W.env.Pr (do let a ← W.matrix; toMlwe W full ω B a (image a.2 (← sample χ))) := by
  simp only [World.nma, SigScheme.nma, World.mldsa, toMlwe, bind_assoc, pure_bind, of_shown]
/-- On a uniform key, a forgery solves SelfTargetMSIS. -/
theorem uniform_le (hW : W.Consistent) (full : Bool) (ω : ℕ) (B : KeyOnly W) :
    W.env.Pr (do let a ← W.matrix; toMlwe W full ω B a (← sample (unif _))) ≤ W.stmsis65 (toStmsis W full B) := by
  refine pr_mono _ fun st => win_bind_mono _ _ _ fun a _ => win_bind_mono _ _ _ fun t _ => ?_
  simp only [toMlwe, toStmsis, bind_assoc]
  refine win_bind_mono _ _ _ fun f _ => ?_
  have := accepts_le hW ω (.of a.1 t.1) f.1.1 f.1.2 f.2 True (fun mu w1 _ c => mu.length = 64 ∧ size (centred f.1.2.z) ≤ 724481 ∧
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (a.1.2.app f.1.2.z - scale c t.1))) ≤ 724481)
    fun mu o hmu hz _ => ⟨hmu, by omega, solves _ _ _ _⟩
  simp only [and_true, bind_pure] at this
  simpa only [pure_bind] using this
theorem keyOnlyForgery : KeyOnlyForgery := fun W full χ ω B => by
  refine ⟨fun hW => ?_, ?_, fun o n k hB hk a t => ⟨?_, ?_⟩⟩
  · have := uniform_le hW full ω B
    rw [nma_eq]; simp only [World.mlwe, lwe]; linarith
  · rw [nma_eq, nma_eq]; simp only [World.mlwe65, World.mlwe, lwe]; ring
  · exact calls_bind (hB _) fun _ => calls_accepts _ _ _ hk ω
  · exact calls_bind (hB _) fun _ => calls_bind (calls_recompute _ _ _ hk) (m := 0) fun _ => calls_pure _ 0

/-- A shift keeps the uniform distribution. -/
theorem unif_shift {T : Type} [AddGroup T] [Fintype T] (u : T) : (· - u) <$> unif T = unif T := by
  ext x
  rw [PMF.monad_map_eq_map, PMF.map_apply, tsum_eq_single (x + u) fun y hy => if_neg fun c => hy (by rw [c, sub_add_cancel])]
  simp
theorem chance_eq (B : Staged W) (χ : PMF Pair) (ω : ℕ) :
    B.chance χ ω = W.env.Pr (do let a ← W.matrix; B.run ω a (image a.2 (← sample χ))) :=
  Same.pr (Same.right _ fun a => (Same.sample_comm χ (B.commit a) fun s y =>
    B.forge y.2 (image a.2 s) >>= fun f => accepts W.hash ω (.of a (image a.2 s + y.1)) f.1 f.2).symm) _
theorem run_uniform (B : Staged W) (ω : ℕ) : W.env.Pr (do let a ← W.matrix; B.run ω a (← sample (unif _))) =
    W.env.Pr (do let a ← W.matrix; toMlwe W true ω B.plant a (← sample (unif _))) := by
  refine Same.pr (Same.right _ fun a => ?_) _
  calc _ = sample (unif _) >>= fun x => B.commit a >>= fun y =>
        B.forge y.2 x >>= fun f => accepts W.hash ω (.of a (x + y.1)) f.1 f.2 := rfl
    Same _ (B.commit a >>= fun y => sample (unif _) >>= fun x =>
        B.forge y.2 x >>= fun f => accepts W.hash ω (.of a (x + y.1)) f.1 f.2) := Same.sample_comm _ _ _
    Same _ (B.commit a >>= fun y => sample (unif _) >>= fun t =>
        B.forge y.2 (t - y.1) >>= fun f => accepts W.hash ω (.of a t) f.1 f.2) := Same.right _ fun y => by
      have := Same.sample_map (unif (Vec 6 Fq)) (· - y.1) fun x =>
        B.forge y.2 x >>= fun f => accepts W.hash ω (.of a (x + y.1)) f.1 f.2
      rw [unif_shift] at this
      simpa only [sub_add_cancel] using this
    Same _ (sample (unif _) >>= fun t => B.commit a >>= fun y =>
        B.forge y.2 (t - y.1) >>= fun f => accepts W.hash ω (.of a t) f.1 f.2) := (Same.sample_comm _ _ _).symm
    _ = _ := by simp only [toMlwe, Staged.plant, bind_assoc, shown, if_true]
theorem planting : Planting := fun W B χ ω => by
  have e := run_uniform B ω
  refine ⟨fun hW => ?_, ?_⟩
  · have := uniform_le hW true ω B.plant
    rw [chance_eq]; simp only [World.mlwe, lwe]; linarith
  · rw [chance_eq, nma_eq]; simp only [World.mlwe65, World.mlwe, lwe]; linarith

/-- Two different signatures with one `c~`, one challenge and one `w₁` differ in `z` by a solution of MSIS. -/
theorem msis_of_two {k : PK} {s s' : Sig} {o : Out} (hz : size (centred s.z) < 524288 - 196)
    (hz' : size (centred s'.z) < 524288 - 196) (ne : s ≠ s') (hc : s.ct = s'.ct) (hw : w1At k s o = w1At k s' o) :
    (s.z - s'.z, -k.A.app (s.z - s'.z)) ≠ 0 ∧ k.A.app (s.z - s'.z) + -k.A.app (s.z - s'.z) = 0 ∧
      size (centred (s.z - s'.z)) ≤ 1048182 ∧ size (centred (-k.A.app (s.z - s'.z))) ≤ 1047554 := by
  refine ⟨fun c => ne ?_, add_neg_cancel _, (size_sub _ _).trans (by omega), ?_⟩
  · have ez : s.z = s'.z := sub_eq_zero.1 (congrArg Prod.fst c)
    have eh : s.h = s'.h := funext fun i => by
      have := congrFun hw i
      simp only [w1At, ez] at this
      exact useHint_inj this
    cases s; cases s'; simp_all
  · have h1 := near_w1At k s o
    have h2 := near_w1At k s' o
    rw [← hw] at h2
    have e : ∀ V T : Vec 6 Fq, -k.A.app (s.z - s'.z) = (V - (k.A.app s.z - T)) - (V - (k.A.app s'.z - T)) :=
      fun V T => by rw [app_sub]; abel
    rw [e _ _]
    exact (size_sub _ _).trans (Nat.add_le_add h1 h2)
theorem lastInput_eq (k : PK) (m : Bytes) (s : Sig) : lastInput (W := W) k m s = digest W.hash k m >>= fun mu =>
    W.hash s.ct >>= fun o => W.hash (mu ++ w1Encode (w1At k s o)) >>= fun _ => pure (mu ++ w1Encode (w1At k s o)) := by
  simp only [lastInput, recompute_eq, bind_assoc, pure_bind]
theorem secondSignature : SecondSignature := fun W B hW => by
  simp only [twice, World.msis65, World.msis, World.Pr, collision, toMsis, toCollision, bind_assoc, pure_bind]
  refine pr_le_add _ fun st => win_bind_le_add _ _ _ fun a _ => win_bind_le_add _ _ _ fun f _ => ?_
  obtain ⟨⟨t1, m, s, s'⟩, st⟩ := f
  dsimp only
  generalize hk : (⟨a.1.1, a.1.2, t1⟩ : PK) = k
  have hA : a.1.2 = k.A := by rw [← hk]
  rw [hA, win_pure]
  split_ifs with c
  · exact (win_le_one _ _ _).trans le_self_add
  rw [zero_add]
  simp only [verify_eq, lastInput_eq, bind_assoc, pure_bind, map_eq_pure_bind]
  refine win_bind_mono _ _ _ fun mu hmu => win_bind_mono _ _ _ fun o ho => win_bind_mono _ _ _ fun p hp =>
    win_bind_mono _ _ _ fun mu' hmu' => win_bind_mono _ _ _ fun o' ho' => win_bind_mono _ _ _ fun p' hp' =>
    win_pure_le fun ⟨⟨hz, hc⟩, ⟨hz', hc'⟩, ne, ec⟩ => (win_eq_one _ fun r hr => ?_).ge
  obtain ⟨x, hx, hr⟩ := mem_bind.1 hr
  obtain ⟨x', hx', hr⟩ := mem_bind.1 hr
  rw [mem_pure.1 hr]
  have e1 := again hW hp ((Reach.of hmu').trans ((Reach.of ho').trans (Reach.of hp'))) hx
  have e2 := again hW hp' (Reach.of hx) hx'
  have eo : o.1 = o'.1 := again hW ho ((Reach.of hp).trans (Reach.of hmu')) (ec ▸ ho')
  refine ⟨fun e => c (msis_of_two hz hz' ne ec (o := o.1) ?_), by rw [← e1, ← e2, ← hc, ← hc', ec]⟩
  rw [← eo] at e
  exact w1Encode_injective (List.append_inj e ((digest_length hmu).trans (digest_length hmu').symm)).2
end Common.Ladder
