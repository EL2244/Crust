import Refine.MoulinSealedBound.Keys.Fresh.Statement
import Refine.MoulinSealedBound.Keys.Main
import Refine.MoulinSealedBound.Witness.AtSize
import MoulinMajority.Sealed.OnBytes.Keys.Fresh.Bytes
/-! # A sound attacker on the code breaks neither the budget nor the caps, but for a collision -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys.Fresh
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sessions (types)
open MoulinMajority.Sealed.OnBytes.Keys.Making.Fresh (Once Always draws opened hits hits_le within)
set_option exponentiation.threshold 2100
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

theorem step_log {g i run x} {c : Config (onBytes T K G)} : ∀ r ∈ (fixed g ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer (.step i run x) c)).support,
    r.2.log = c.log ∨ ∃ y n, r.2.log = c.log.add (.step i run x y n) := by
  refine Sealed.OnBytes.leaves_at ?_
  rw [Model.answer]; split_ifs
  · exact Hop.Rule.leaves_bind (Hop.Rule.leaves_true _) fun _ _ => Hop.Rule.leaves_bind (Hop.Rule.leaves_true _) fun ⟨⟨_, _⟩, _⟩ _ => .inr ⟨_, _, rfl⟩
  · exact .inl rfl
theorem once_serve (g) (p : Prog (Call G) Call.Reply α) : ∀ L n (c : Config (onBytes T K G)), Sound p L → Law.Calls Call.makes p n → Once c.log →
    (∀ i, ∀ z ∈ draws c.log i, (i, z) ∈ L) → opened c.log + n ≤ G.maxKeys →
    ∀ r ∈ (fixed g ((p.via (passed T K)).serve (Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer c)).support, Once r.2.log := by
  induction p with
  | ret a => exact fun _ _ c _ _ o _ _ r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact o
  | draw q k ih => exact fun L n c s f o u l r m => let ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b L n c (s b mb) (f b mb) o u l r m
  | ask x k ih =>
    intro L n c s f o u l r m
    have keep (i) (z) (mz : z ∈ draws c.log i) : (i, z) ∈ named x ++ L := List.mem_append_right _ (u i z mz)
    have l' : opened c.log + (n - (Call.makes x).toNat) ≤ G.maxKeys := by omega
    cases x with
    | ora z => exact ih _ _ _ c (s.2.2 _) (f.2 _) o keep l' r m
    | fn z => exact ih _ _ _ c (s.2.2 _) (f.2 _) o keep l' r m
    | key j =>
      obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
      rw [Model.answer, if_pos nofun] at my
      cases (PMF.mem_support_pure_iff ..).1 my
      exact ih _ _ _ c (s.2.2 _) (f.2 _) o keep l' r m
    | step i run x =>
      by_cases short : MoulinSealedBound.Short x
      swap
      · simp only [Prog.via, passed, if_neg short] at m; exact ih _ _ _ c (s.2.2 none) (f.2 _) o keep l' r m
      simp only [Prog.via, passed, if_pos short] at m
      obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
      rcases step_log y my with e | ⟨w, v, e⟩
      · exact ih _ _ _ y.2 (s.2.2 _) (f.2 _) (e ▸ o) (e ▸ keep) (e ▸ l') r m
      have b (j) : draws (c.log.add (.step i run x w v)) j = (if i = j then (named (.step i run x)).map (·.2) else []) ++ draws c.log j := by
        rcases x with _ | _ | _ | _ <;> rfl
      have a : opened (c.log.add (.step i run x w v)) = (Call.makes (.step i run x)).toNat + opened c.log := by rcases x with _ | _ | _ | _ <;> rfl
      have mine (z) (mz : z ∈ (named (G := G) (.step i run x)).map (·.2)) : (i, z) ∈ named (.step i run x) := by
        rcases x with _ | _ | _ | _ <;> simp_all [named]
      have f₁ := f.1
      refine ih _ _ _ y.2 (s.2.2 _) (f.2 _) (e ▸ ⟨fun j k p p' w' n' v => (List.mem_cons.1 v).elim (fun v => by cases v; exact s.1 _ _ _ _ rfl) (o.1 _ _ _ _ _ _), fun j => ?_,
        by rw [a]; omega⟩) (e ▸ fun j z mz => ?_) (by rw [e, a]; omega) r m
      · rw [b]; split_ifs with q
        · subst q
          refine List.nodup_append.2 ⟨by rcases x with _ | _ | _ | _ <;> simp [named], o.2.1 _, fun z mz z' mz' v => s.2.1 _ (mine z mz) (u _ _ (v ▸ mz'))⟩
        · exact o.2.1 j
      · rw [b] at mz
        refine (List.mem_append.1 mz).elim (fun v => ?_) (keep j z)
        split_ifs at v with q
        exacts [q ▸ List.mem_append_left _ (mine z v), nomatch v]
theorem always {A : Adversary G α} {M S} (p : Paced A M S) (l : S ≤ G.maxKeys) (s : ∀ i, Sound (A i) []) : Always ((lift T K G α).run A) := fun g y my r mr => by
  rw [Hop.fixed_map] at my
  obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 my
  rw [lift_eq] at mr
  have d (i) : draws (T := T) (K := K) ⟨z.1, G.corrupt.toList.map .corrupt⟩ i = [] := List.flatMap_eq_nil_iff.2 fun e u => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 u; rfl
  have o : opened (T := T) (K := K) ⟨z.1, G.corrupt.toList.map .corrupt⟩ = 0 := List.sum_eq_zero fun e u => by
    rw [List.map_map] at u; obtain ⟨_, _, rfl⟩ := List.mem_map.1 u; rfl
  exact once_serve g _ [] S _ (s _) (p.2 _) ⟨fun _ _ _ _ _ _ v => by simp [Sealed.OnBytes.begun] at v, fun i => d i ▸ List.nodup_nil, o ▸ Nat.zero_le _⟩
    (fun i z v => nomatch d i ▸ v) ((congrArg (· + S) o).trans_le (by simpa using l)) r mr
theorem hits_small (hG : G.Ok) {B : Threshold.Adversary (onBytes T K G) α} {M S} (p : Making.Paced B M S) {v : Gains} (mono : Sealed.OnBytes.Mono v)
    (hv : v.Bounds Threshold.Move.isOracle ((relay T K G α).run B)) : hits B ≤ v.collide 1 (own G (M + G.n)) (1 / 2 ^ 512) + 1 / 2 ^ 1900 :=
  (hits_le hG B).trans (add_le_add (Sealed.OnBytes.Keys.Fresh.breaks_le hG mono hv ((relay_counts G T K α).2.2 0 M S B p).2.1.1) le_rfl)
theorem counted_small (hG : G.Ok) {A : Adversary G α} {n M S} (a : ∀ i, Law.Calls Call.isOra (A i) n) (p : Paced A M S) :
    hits ((lift T K G α).run A) ≤ (Gains.counted (n + 4 * M)).collide 1 (own G (M + G.n)) (1 / 2 ^ 512) + 1 / 2 ^ 1900 :=
  hits_small hG (lift_paced p) (Sealed.OnBytes.mono_counted _)
    ((Hop.meets _ _ _ _ Threshold.Move.isOracle).1 _ _ (((relay_counts G T K α).2.2 n M S _ (lift_paced p)).2.2 (lift_calls a)))
theorem forged_le (r) (hT : Suits T G K) {A : Adversary G Claim} {M S} (p : Paced A M S) (l : S ≤ G.maxKeys) (s : ∀ i, Sound (A i) []) :
    chance T K r forgedFree A ≤ reach T K forgedHere ((lift T K G _).run A) + hits ((lift T K G _).run A) := by
  refine (chance_le wishes using_holds making_holds r hT (reads_log fun f w => Stored w f.1 ∧ ¬ ExcusedHere w f.1 f.2.1) A).trans
    ((within hT.laid.ok _ (fun (f : Claim) w => Stored w f.1 ∧ ¬ ExcusedHere w f.1 f.2.1) (always p l s)).trans_eq ?_)
  simp only [and_assoc]; rfl
theorem unforgeable : Unforgeable := fun G T K r n M S A hT f a p l s => by
  intro m c B
  have h₁ := forged_le r hT p l s
  have h₂ := Making.unforgeable_here G T K n M S _ hT.kem f (lift_calls a) (lift_paced p)
  have h₃ := counted_small (T := T) (K := K) f.1.1 a p
  have : (2 : ℝ) / 2 ^ 1900 = 1 / 2 ^ 1900 + 1 / 2 ^ 1900 := by ring
  linarith
theorem first_nonneg (F) (c m : ℕ) : 0 ≤ World.rom.nma65 true F + fixedPoint c m :=
  add_nonneg ENNReal.toReal_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_two))) (pow_nonneg zero_le_two _))
theorem fromStock : FromStock := fun G T K r n M S A hT f a p l s L pre solver l₁ l₂ => by
  intro m c B F
  have := Forms.loss_mono (G := G) (fun κ => first_nonneg (F κ) c (moves m)) fun κ => add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le
    ((LowBits.Main.forStockKeys L l₁ l₂).1 pre solver (2 ^ 38) _).1).trans (add_le_add le_rfl LowBits.Main.total)) le_rfl
  exact (unforgeable G T K r n M S A hT f a p l s).trans
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add this le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
theorem fromLattices : FromLattices := fun G T K r n M S A hT f a p l s => by
  intro m c B F
  have := Forms.loss_mono (G := G) (fun κ => first_nonneg (F κ) c (moves m)) fun κ => add_le_add
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl
  exact (unforgeable G T K r n M S A hT f a p l s).trans
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add this le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
theorem quantum : UnforgeableQuantum := fun G T K r n d h M S A hT f a p l s => by
  intro m N v c B
  have g₁ := (lift_gains (T := T) (K := K) p.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)
  have g₂ := (lift_gains (T := T) (K := K) p.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a)
  have h₁ := forged_le r hT p l s
  have h₂ := (Real.sqrt_le_iff.1 (Making.unforgeable_here_by G T K n d h M S _ hT.kem f g₁ g₂ (lift_paced p))).2
  have h₃ := hits_small f.1.1 (lift_paced p) (Sealed.OnBytes.mono_relayed n d h (4 * M)) (relay_gains relay_counts g₁ g₂ (lift_paced p)).1
  exact h₁.trans ((add_le_add h₂ h₃).trans_eq (add_assoc ..).symm)
theorem found_le (r) (hT : Suits T G K) {A : Adversary G (Guess G)} {M S} (p : Paced A M S) (l : S ≤ G.maxKeys) (s : ∀ i, Sound (A i) []) :
    chance T K r found A ≤ reach T K (RealKem.exposed T.wire) ((lift T K G _).run A) + hits ((lift T K G _).run A) := by
  have e : (found : Goal (layered (T.wire (G := G))) (Guess G)) = fun a g => found a g >>= fun v => pure (v ∧ True) := by simp only [and_true, bind_pure]
  rw [e]
  refine (chance_le wishes using_holds making_holds r hT (reads_found fun _ => True) A).trans
    ((within hT.laid.ok _ (fun _ _ => True) (always p l s)).trans_eq ?_)
  simp only [true_and]; rfl
theorem secret : Secret := fun G T K r n M S pre A hT f a p l s => by
  intro m c B
  have h₁ := found_le r hT p l s
  have h₂ := Making.secret G T K n M S pre _ hT.kem f (lift_calls a) (lift_paced p)
  have h₃ := counted_small (T := T) (K := K) f.1.1 a p
  have : (2 : ℝ) / 2 ^ 1900 = 1 / 2 ^ 1900 + 1 / 2 ^ 1900 := by ring
  linarith
theorem secretQuantum : SecretQuantum := fun G T K r n d h M S pre A hT f a p l s => by
  intro m N v c B
  have g₁ := (lift_gains (T := T) (K := K) p.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)
  have g₂ := (lift_gains (T := T) (K := K) p.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a)
  have h₂ := (Real.sqrt_le_iff.1 (Making.secret_by G T K n d h M S pre _ hT.kem f g₁ g₂ (lift_paced p))).2
  have h₃ := hits_small f.1.1 (lift_paced p) (Sealed.OnBytes.mono_relayed n d h (4 * M)) (relay_gains relay_counts g₁ g₂ (lift_paced p)).1
  exact (found_le r hT p l s).trans ((add_le_add h₂ h₃).trans_eq (add_assoc ..).symm)
/-- A stand-in with the lengths of ML-KEM-1024, whose ciphertext shows the coins. -/
def shows : MoulinMajority.Kem := ⟨fun d => (List.ofFn d ++ List.replicate 1504 0, []), fun _ m => (List.ofFn m ++ List.replicate 1536 0, m),
  fun _ c i => c.getD i.val 0, fun _ => True, fun c => c.length = 1568⟩
theorem shows_reads (m : Coins) (i : Fin 32) : (List.ofFn m ++ List.replicate 1536 0).getD i.val 0 = m i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_ofFn]; exact i.2), List.getElem?_ofFn, dif_pos i.2]; rfl
theorem shows_fail : shows.fail ≤ 1 / 2 ^ 174 := by
  have : {x : Dig × Coins | shows.dec (shows.gen x.1).2 (shows.enc (shows.gen x.1).1 x.2).1 ≠ (shows.enc (shows.gen x.1).1 x.2).2} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x u => u (funext (shows_reads x.2))
  rw [Kem.fail, this, MeasureTheory.measure_empty]
  norm_num
theorem shows_spread : RealKem.spread shows ≤ 1 / 2 ^ 255 := by
  have one (d : Dig) : (⨆ ct, (unif Coins).toOuterMeasure {c | (shows.enc (shows.gen d).1 c).1 = ct}) ≤ .ofReal (1 / 2 ^ 255) := iSup_le fun ct => by
    refine (MeasureTheory.measure_mono (t := {fun i : Fin 32 => ct.getD i.val 0}) fun c u => ?_).trans ?_
    · subst u; exact funext fun i => (shows_reads c i).symm
    · rw [PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      exact ENNReal.inv_le_inv.2 (by norm_num)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  exact (Hop.avg_le_avg fun d _ => one d).trans (Hop.avg_const ..).le
theorem atSize : AtSize := fun wide R hR => by
  have fits : Fits (sized R) (2 ^ 128 + 4 * (2 ^ 59 - 25)) (2 ^ 59 - 25 + 25) :=
    ⟨⟨sized_ok, by norm_num [sized], by norm_num [sized], by norm_num [sized]⟩, ⟨hR, by norm_num [sized], by norm_num [sized], by norm_num [Sealed.OnBytes.Keys.moves]⟩,
      by norm_num [own, sized]⟩
  refine ⟨fits, ⟨⟨0, List.replicate 96 0⟩, shows, rfl, ⟨sized_laid, rfl, ⟨fun _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => .rfl⟩, fun _ => trivial, wide⟩, shows_fail, shows_spread⟩,
    fun T K r A Y Z hT fail spread a p s => ?_⟩
  intro B hY hZ
  refine (unforgeable _ T K r _ _ R A hT fits a p le_rfl s).trans ?_
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have R1 : (R : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hR
  have n : (sized R).n = 25 := rfl
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ 59 - 25 + (sized R).n = m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ 128 + 4 * (2 ^ 59 - 25) = q := ⟨_, rfl⟩
  rw [hm, hq]
  have fp : fixedPoint (q + own (sized R) m) (moves m) ≤ 1 / 2 ^ 383 := by
    rw [← hm, ← hq]; norm_num [fixedPoint, own, n, Sealed.OnBytes.Keys.moves]
  have e : (2 : ℝ) ^ 8 * 2 ^ 23 * 25 * (2 * (1 / 2 ^ 174) + 3 * secrets (sized R) m * (1 / 2 ^ 255)) ≤ 1 / 2 ^ 136 := by rw [← hm]; norm_num [secrets, n]
  have t : ((sized R).maxRuns : ℝ) / 2 ^ 329 + MoulinMajority.collision (q + own (sized R) m) (moves m) + checkError (sized R) +
      RealKem.addedTerm' (.counted q) (sized R) (own (sized R) m) m + (Gains.counted q).collide 1 (own (sized R) m) (1 / 2 ^ 512) + 2 / 2 ^ 1900 + 1 / 2 ^ 136 ≤ 1 / 2 ^ 120 := by
    rw [← hm, ← hq]
    unfold MoulinMajority.collision checkError RealKem.addedTerm' addedTerm own secrets Sealed.OnBytes.Keys.moves
    dsimp only [Gains.counted, sized]
    norm_num
  clear hm hq fits a p
  have u : ∑ κ ∈ range R, (1.07 * (World.rom.nma65 true (forgerLate _ κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint (q + own (sized R) m) (moves m)) ^ (511 / 512 : ℝ) +
      1 / 2 ^ 133) ≤ R * (1.07 * (Y + 1 / 2 ^ 383) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) := by
    refine (sum_le_card_nsmul _ _ _ fun κ mκ => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    have y := hY κ (mem_range.1 mκ)
    have y0 : 0 ≤ World.rom.nma65 true (forgerLate _ κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint (q + own (sized R) m) (moves m) :=
      add_nonneg ENNReal.toReal_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_two))) (pow_nonneg zero_le_two _))
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow y0 (add_le_add y fp) (by norm_num)) (by norm_num)) le_rfl
  have k : RealKem.kemTerm K T.wire forgedHere m R B ≤ 2 * Z + 1 / 2 ^ 136 := by
    have z₀ := hZ false; have z₁ := hZ true
    have : ((2 ^ 8 * R : ℕ) : ℝ) * (sized R).n * (2 * K.fail + 3 * secrets (sized R) m * RealKem.spread K) ≤
        2 ^ 8 * 2 ^ 23 * 25 * (2 * (1 / 2 ^ 174) + 3 * secrets (sized R) m * (1 / 2 ^ 255)) := by
      have := RealKem.fail_nonneg K; have := RealKem.spread_ge K
      have c : ((2 ^ 8 * R : ℕ) : ℝ) * (sized R).n ≤ 2 ^ 8 * 2 ^ 23 * 25 := by rw [n]; push_cast; linarith
      have s0 : (0 : ℝ) ≤ 3 * secrets (sized R) m := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      exact mul_le_mul c (add_le_add (by linarith) (mul_le_mul_of_nonneg_left spread s0)) (add_nonneg (by linarith) (mul_nonneg s0 this)) (by norm_num)
    exact (add_le_add (add_le_add z₀ z₁) (this.trans e)).trans_eq (by ring)
  have w : (R : ℝ) / 2 ^ 146 ≤ R * (1 / 2 ^ 133) := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) R0
  have e' : (1 : ℝ) / 2 ^ 132 = 1 / 2 ^ 133 + 1 / 2 ^ 133 := by norm_num
  unfold loss
  show _ + ∑ κ ∈ range R, _ + _ + (_ + (R : ℝ) / _) + _ + _ + _ + _ ≤ _
  rw [e', ← add_assoc (1.07 * _), mul_add (R : ℝ) _ (1 / 2 ^ 133)]
  linarith
end Refine.MoulinSealedBound.Keys.Fresh
