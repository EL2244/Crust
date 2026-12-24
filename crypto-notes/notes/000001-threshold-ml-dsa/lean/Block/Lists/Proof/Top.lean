import Block.Lists.Proof.Counts
import Block.Lists.Proof.Coins
import Block.Lists.Proof.Early
import Block.Signer.Proof.Figures
/-! # The claims -/
noncomputable section
namespace BlockLists
open Common Moulin Classical Real BlockSigner
open IdealSigner (Oracle Output Fresh law_flat calls_read)
open IdealSigner.Released (few_calls)
open MoulinTracked.Signer (Loss bound under_of)
open Common.Hop (spends_of leaves_bind)
set_option exponentiation.threshold 6000

theorem ε_real (n : ℕ) : (n * ε).toReal = n / 2 ^ 505 := by
  rw [ε_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), mul_one_div]
theorem counted : Counted := fun F D R C new A q v hq hv => by
  have a := marked_le F D R C new A v hv; have b := early_le F D R C new A q hq; have c := coins_step F D R C new A
  rw [ε_real] at a b; rw [add_div]; linarith
theorem vows_le {A : Adversary} {M} (h : Sends Call.isOracle A M) : Law.Calls Call.isVow (A ()) M :=
  Moulin.Proof.Chain.calls_mark (fun x e => by cases x <;> first | rfl | cases e) (h ())
theorem near {F D R C new} (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) {y : ℝ}
    (hy : (F.game D R C new).chance ((reduction D C).run A) ≤ y) : (game F D R C new).chance A ≤
      (√(y + v.freshE 1 (M + 2) M (1 / 2 ^ 505)) + v.freshX 1 (M + 2) M (1 / 2 ^ 505)) ^ 2 + M / 2 ^ 505 := by
  have a := marked_le F D R C new A M (vows_le hM)
  have b := Hop.redraws Cell Piece Signs ((low F D R C new).run A) (v.under (max · 1) (1 * (M + 2))) M (1 / 2 ^ 505) false (by positivity) (by
    convert low_gains F D R C new A v M hv hM using 2 with x; cases x <;> rfl)
  simp only [Gains.under, max_self, one_mul, zero_add] at b
  change Near (redrawn F D R C false M new A) (redrawn F D R C true M new A) _ _ at b
  rw [redrawn_eq F D R C _ M new A hM, redrawn_eq F D R C _ M new A hM] at b
  rw [ε_real] at a
  exact a.trans (add_le_add (Moulin.Proof.Chain.near_le (Hop.chance_nonneg _ _) b ((coins_step F D R C new A).trans hy)) le_rfl)
theorem near_quantum {F D R C new} (A : Quantum.Attacker Unit Call Call.Reply Output) {n d h M} (hn : A.Caps Call.isOracle 1 n d h)
    (hM : Sends Call.isOracle A.shadow M) {y : ℝ} (hy : (F.game D R C new).chance ((reduction D C).run A.shadow) ≤ y) :
    (game F D R C new).chance A.shadow ≤ (√(y + rewritten (n + h + M + 2) M) + √(rewritten (n + h + M + 2) M)) ^ 2 + M / 2 ^ 505 := by
  have := near A.shadow _ M ((Hop.meets _ _ _ _ _).2 A n d h hn) hM hy
  have e : (((1 : ℕ) : ℝ) * n + (((M + 2 : ℕ) : ℝ) + (1 : ℕ) * h)) * M * (1 / 2 ^ 505) = rewritten (n + h + M + 2) M := by
    unfold rewritten; push_cast; ring
  simpa only [Gains.quantum, e] using this
theorem superposed : Superposed := fun _ _ _ _ _ A _ _ _ _ hn hM => near_quantum A hn hM le_rfl
theorem small : Small := by
  refine ⟨fun q v h => ?_, fun s M y hs hM hy => ?_⟩
  · have : (q + v : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
  · have a : (s : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hs
    have b : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hM
    have e : rewritten s M ≤ 2 ^ 180 * 2 ^ 64 / 2 ^ 505 := div_le_div_of_nonneg_right (mul_le_mul a b (by positivity) (by positivity)) (by positivity)
    refine (add_le_add (Moulin.Proof.Chain.root_le hy (by unfold rewritten; positivity) e) (div_le_div_of_nonneg_right b (by positivity))).trans ?_
    rw [add_assoc]; exact add_le_add le_rfl (by norm_num)
variable [S : Setting]
/-- The caller that the reduction makes meets the claims on the ideal signer, with the gains of the adversary. -/
theorem secure_of (F : Form) {l : Loss} (hl : Covered l) {α : ℝ} (h1 : 1 < α) (h2 : α ≤ 2 ^ 16) (A : Quantum.Attacker Unit Call Call.Reply Output)
    {n d h M} (hn : A.Caps Call.isOracle 1 n d h) (hM : Sends Call.isOracle A.shadow M) (q : n + h + 128 * M ≤ 2 ^ 256) :
    BlockSigner.Secure F S.D S.R S.C ((reduction S.D S.C).run A.shadow) l α (.quantum n d h) (128 * M) := by
  have p := Hop.passes _ _ _ _ _ _ _ _ (reduction S.D S.C) Call.isOracle BlockSigner.Call.isOracle (max · 1)
    (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (reads S.D S.C)).1
  have hv := p.1 ⟨(.empty, fun _ => none)⟩ A.shadow _ _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ A.shadow M hM).1 _ _
    (steps S.D S.C (onBelow BlockSigner.Call.isOracle) 0 fun y e => by simp [Bool.eq_false_iff.2 e])) ((Hop.meets _ _ _ _ _).2 A n d h hn)
  have hs : Sends BlockSigner.Call.isOracle ((reduction S.D S.C).run A.shadow) (128 * M) := fun _ => sends S.D S.C hM
  have sm (k) (hk : k ≤ 34 * S.C.attempts + 6 + 34 * (128 * M + 2)) :
      Chain.Small ((Gains.quantum n d h).under (max · 1) (128 * 0 * (M + 2))) k S.C.attempts := by
    simpa only [Chain.Small, Gains.under, max_self, mul_zero, zero_mul, add_zero] using
      Chain.small_quantum (d := d) (by rw [add_comm _ h, ← add_assoc]; exact few_calls hl.attempts q hk) hl.attempts
  have : BlockSigner.Secure F S.D S.R S.C ((reduction S.D S.C).run A.shadow) l α ((Gains.quantum n d h).under (max · 1) (128 * 0 * (M + 2)))
      (128 * M) := by
    cases F
    exacts [secure_signing hl h1 h2 _ _ _ hv hs (sm _ le_self_add) (sq_nonneg _), Late.secure_late hl h1 h2 _ _ _ hv hs sm (sq_nonneg _)]
  simpa only [BlockSigner.Secure, Gains.under, max_self, mul_zero, zero_mul, add_zero] using this
omit S in
theorem secure : Secure := fun F D R C α ρ hρ hb ha h1 h2 => by
  refine ⟨fun A n M hn hM q => ?_, fun A n d h M hn hM q => ?_⟩
  · obtain ⟨a, b⟩ := counts D C A n M hn hM
    obtain ⟨x, y, z⟩ := (bound_holds D ρ hρ F R C α hb ha h1 h2).1 _ n _ a b q
    have c (new) := counted F D R C new A n M (Moulin.Proof.Chain.calls_mark (fun x e => by cases x <;> first | rfl | cases e) (hn ())) (vows_le hM)
    have m : (F.game D R C .mu).chance ((reduction D C).run A) ≤ ending F D R C ((reduction D C).run A) ρ α (.counted n) (128 * M) := le_min y x
    have e : (Gains.counted n).collide 1 (64 * (128 * M + 2)) (1 / 2 ^ 512) ≤ (n + 64 * (128 * M + 2)) ^ 2 / 2 ^ 513 := by
      simp only [Gains.counted]; push_cast
      rw [one_mul, pow_succ 2 512]
      have : (0 : ℝ) ≤ n + 64 * (128 * M + 2) := by positivity
      generalize (n + 64 * (128 * M + 2) : ℝ) = x at *
      have u : (0 : ℝ) < 2 ^ 512 := by positivity
      generalize (2 : ℝ) ^ 512 = t at *
      rw [mul_one_div, div_div, mul_comm 2]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    exact ⟨(c _).trans (add_le_add m le_rfl), (c _).trans ((add_le_add (z.trans (add_le_add m e)) le_rfl).trans_eq (add_right_comm ..))⟩
  · obtain ⟨x, y, -⟩ := @secure_of ⟨D, R, C⟩ F _ (@Covered.mk ⟨D, R, C⟩ _ hb ha ⟨ρ, hρ, rfl, le_rfl, le_rfl⟩) α h1 h2 A n d h M hn hM q
    exact near_quantum A hn hM (le_min y x)
omit S in
theorem inNumbers {D : KeySet} {N a E : ℕ} {c k p : ℝ} (H : ∀ R C, 238 * C.blocks D ≤ N → C.attempts ≤ 2 ^ 60 → @Covered ⟨D, R, C⟩ ⟨a, c, 1 / 2 ^ E⟩)
    (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131) (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) : InNumbers D N k p E := fun F R C A n d h M hb ha hQ hn hs hd q hM => by
  obtain ⟨x, y, -⟩ := @secure_of ⟨D, R, C⟩ F _ (H R C hb ha) 4096 (by norm_num) (by norm_num) A n d h M hn hs
    ((by omega : n + h + 128 * M ≤ n + h + 64 * (128 * M + 2)).trans (q.trans (by norm_num)))
  have one := Hop.chance_le_one (F.game D R C .mu) ((reduction D C).run A.shadow)
  have f0 : 0 ≤ toForgery F D R C ((reduction D C).run A.shadow) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have u : ((1 / 2 ^ 166 + 2 * (1 / 2 ^ 76)) ^ 2 + 1 / 2 ^ 199 : ℝ) ≤ 1 / 2 ^ 148 := by norm_num
  have last {y : ℝ} (e : (F.game D R C .mu).chance ((reduction D C).run A.shadow) ≤ y) : (game F D R C .mu).chance A.shadow ≤ 1.000001 * y + 1 / 2 ^ 239 :=
    have y0 := (Hop.chance_nonneg _ _).trans e
    ((near_quantum A hn hs e).trans (small.2 _ M y ((by omega : _ ≤ n + h + 64 * (128 * M + 2)).trans q) hM y0)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) y0) le_rfl)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨last (priced hQ a1 c1 hE hk p0 p1 hp one (add_nonneg (add_nonneg f0 (sq_nonneg _)) (by positivity))
      (add_le_add ((add_assoc ..).trans_le (add_le_add le_rfl ((add_le_add (search_le hd q) le_rfl).trans u))) le_rfl) x),
    last (priced hQ a1 c1 hE hk p0 p1 hp one (positive F D R C _) le_rfl y)⟩
omit S in
theorem covered {D : KeySet} (p1 r1 p2 r2 p3 r3 a c T E : ℕ) (x : ℚ) (c1 : 2 ^ 60 ≤ c) (c2 : c ≤ 2 ^ 69) {t : ℝ} (ht : (T : ℝ) / 1000 ≤ t)
    (mem : (⟨a, p1 / 2 ^ r1, p2 / 2 ^ r2, p3 / 2 ^ r3⟩ : Rate) ∈ D.rates)
    (chk : 0 < 238 ∧ 0 < a ∧ c * (p1 / 2 ^ r1 / (238 : ℕ) + p2 / 2 ^ r2 : ℚ) ≤ a * x ∧ 0 ≤ x ∧ x ≤ 1024 ∧
      (1 + x / 1024 + (x / 1024) ^ 2) ^ 1024 ≤ T / 1000 ∧ c * (p3 / 2 ^ r3 / (238 : ℕ) : ℚ) ≤ 1 / 2 ^ E) (R C)
    (hb : 238 * Caps.blocks C D ≤ c) (ha : C.attempts ≤ 2 ^ 60) : @Covered ⟨D, R, C⟩ ⟨a, t, 1 / 2 ^ E⟩ :=
  let u := under_of chk hb (ha.trans c1)
  @Covered.mk ⟨_, R, C⟩ _ (hb.trans c2) ha ⟨_, mem, rfl, u.1.trans ht, u.2⟩
omit S in
theorem figure : Figure := by
  refine ⟨fun D hD => ⟨inNumbers (c := 1.040) (covered 197 54 395 65 59 188 1680 _ 1040 130 (40769 / 2 ^ 20) le_rfl (by norm_num) (by norm_num) ?m1
      (by decide +kernel)) ?_ ?_ ?_ ?_ ?_ ?_ ?_, inNumbers (c := 1.216) (covered 45 55 275 67 29 192 672 _ 1216 131 (204694 / 2 ^ 20) (by norm_num)
      (by norm_num) (by norm_num) ?m2 (by decide +kernel)) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    inNumbers (c := 1.071) (covered 305 54 459 65 119 187 1424 _ 1071 128 (70957 / 2 ^ 20) le_rfl (by norm_num) (by norm_num) (by simp [KeySet.rates])
      (by decide +kernel)) ?_ ?_ ?_ ?_ ?_ ?_ ?_, inNumbers (c := 1.339) (covered 217 57 185 67 57 192 480 _ 1339 130 (305466 / 2 ^ 20) (by norm_num)
      (by norm_num) (by norm_num) (by simp [KeySet.rates]) (by decide +kernel)) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  case m1 => simp only [List.mem_cons, List.not_mem_nil, or_false] at hD; rcases hD with rfl | rfl <;> simp [KeySet.rates]
  case m2 => simp only [List.mem_cons, List.not_mem_nil, or_false] at hD; rcases hD with rfl | rfl <;> simp [KeySet.rates]
  all_goals norm_num
theorem light {β : Type} [Nonempty β] {L : Layer Unit BlockSigner.Call.Reply Output IdealSigner.Instance (fun _ : Bytes => Out) β} {data ans Inv}
    (r : L.Reads BlockSigner.Call.isOracle (fun _ => true) data ans (max · 1))
    (s : L.Steps BlockSigner.Call.isOracle (Sum.elim (fun _ => true) fun _ => true) Inv 64)
    (f : ∀ u, Inv u → {x | (data u).2 x ≠ none}.encard ≤ (16 * S.C.attempts : ℕ)) (u : Hop.Uniform L.ν [Out, Mat, Weights]) : Light S.D S.C L data ans := by
  obtain ⟨a, b⟩ := (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (reads S.D S.C)).2.1 _ _ _ _ _ _ _ _ _ _ r
  have t := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ (reduction S.D S.C) _ Call.isOracle BlockSigner.Call.isOracle _ _ _ _ (128 * 0) (128 * 1) 64
    (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 (steps S.D S.C _ 0 fun y e => by show y.isOracle.toNat ≤ 0; simp [Bool.eq_false_iff.2 e])
    (steps S.D S.C _ 1 fun _ _ => Bool.toNat_le _) s
  have e : (fun A => L.run ((reduction S.D S.C).run A)) = ((reduction S.D S.C).comp L).run :=
    funext fun A => (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ A).symm
  unfold Light; rw [e]
  refine Hop.reduces_layer _ _ _ _ _ _ _ _ _ ((reduction S.D S.C).comp L) _ _ _ _ _ _ (fun k => max (max k 1) 1) _ (129 * 64) 2
    ⟨a, b⟩ t (fun x i => ⟨i.1, f _ i.2⟩) ⟨?_, ?_⟩ (Hop.small_of_kinds [Out, Mat, Weights, Signs] (by
      simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, nofun⟩) ?_) (Hop.small_const Out) (.inl le_rfl)
  · rintro (p | z); exacts [⟨inferInstanceAs (Fintype Signs), inferInstanceAs (Nonempty Signs), rfl⟩, u.1 z]
  · rintro (p | z); exacts [.head _, .tail _ (u.2 z)]
  · rintro (((_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _) | y | _ | _ | _ | _) hx <;> (try cases hx) <;> simp
theorem lights {β : Type} [Nonempty β] (last : Last β) (h : ∀ c o i u, Law.Calls c (last o i u) 64) : Lights S.D S.R S.C last := by
  refine ⟨light (reduction_reads last) (reduction_steps last h) (fun _ => Sound.fits) ⟨law_flat, fun z => by cases z <;> simp [BlockSigner.reduction]⟩,
    light (Inv := fun u => BlockSigner.Sound u.1.1 u.2.1) ⟨?host, (reduction_reads last).2⟩ ⟨fun i => spends_of (fun _ _ => trivial) fun _ => sound_empty ..,
      fun x u _ hu => spends_of (Shared.Gauss.Core.calls_map _ (Law.calls_mono (Late.Second.calls_simulate _ _ _ x _) (by omega)))
        (leaves_bind (Late.Second.sound _ _ x _ hu) fun _ h => h), fun o u _ => h _ _ _ _⟩ (fun _ => Sound.fits)
      ⟨law_flat, fun z => by cases z <;> simp [lateReduction]⟩⟩
  rintro u ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, V⟩ := (u : Late.Kept)
  · simp only [lateReduction, simulateLate, simulate, BlockSigner.reading, Functor.map_map]; rfl
  · simp only [lateReduction, simulateLate, simulate, BlockSigner.reading]; split_ifs <;> rfl
  · rfl
omit S in
theorem cheap : Cheap := fun D R C => by
  letI S : Setting := ⟨D, R, C⟩
  obtain ⟨a, b, c, d⟩ := lasts_short
  exact ⟨lights _ a, lights _ b, lights _ c, lights _ fun c o i u => Law.calls_mono (Late.calls_unwritten c o i u) (by omega), lights _ d⟩
end BlockLists
