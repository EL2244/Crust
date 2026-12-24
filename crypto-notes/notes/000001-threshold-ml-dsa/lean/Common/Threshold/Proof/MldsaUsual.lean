import Common.Threshold.Proof.Mldsa
import Common.Threshold.Proof.GiveUp
import Common.LowBits.Main
import Common.LowBits.Proof.SignsSharp
import Common.Tools.Calls
/-! # ML-DSA-65 signs under usual keys, whatever few values of the hash are fixed -/
set_option exponentiation.threshold 14000
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Common GiveUp
open scoped ENNReal

theorem mldsa_costs (full : Bool) (L : ℕ) : Costs (World.rom.mldsa full Stock.key L 55) (2 * L + 4) := by
  have hh : ∀ x, (World.rom.hash x).Calls (fun _ => true) 1 := fun x => Prog.Calls.call_one (R := fun _ : Bytes => Out) x
  refine ⟨fun _ _ => trivial, fun sk m => (Prog.Calls.sign hh 55 L sk.1 sk.2 m).mono (by omega),
    fun pk m s => (Prog.Calls.accepts hh 55 _ m s).mono (by omega)⟩

theorem usual_rare (full : Bool) (L : ℕ) :
    RareOutside (World.rom.mldsa full Stock.key L 55) World.rom.env (Usual full) (1 / 2 ^ 204) := by
  refine le_trans ?_ LowBits.Main.rare
  let p : World.rom.Prog ((Rho × Mat) × Pair) := World.rom.matrix >>= fun a => sample Stock.key >>= fun s => pure (a, s)
  have hp : ∀ x ∈ (World.rom.env.law p).support, x.2 ∈ Stock.key.support := by
    intro x hx
    have e : World.rom.env.law p = (unif (Rho × Mat)).bind fun a => Stock.key.bind fun s => PMF.pure (a, s) :=
      Env.law_random _ _
    rw [e] at hx
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    obtain ⟨a, -, s, hs, rfl⟩ := hx
    exact hs
  exact World.rom.env.pr_mono_map p (A := fun x => ¬ Usual full ((x.1, shown full (image x.1.2 x.2)), x))
    (B := fun x => LowBits.Unusual x.1 x.2) fun x hx h => by_contra fun hn => h ⟨rfl, hp x hx, hn⟩

/-- Under a usual key the signer gives up seldom, from each table with few values. -/
theorem gives_up_le {L n : ℕ} (hn : n + 2 * L + 2 ≤ 2 ^ 80) (a : Rho × Mat) (s : Pair) (hs : s ∈ Stock.key.support)
    (hu : ¬ LowBits.Unusual a s) (m : Bytes) (T : Bytes → Option Out) (hT : {x | T x ≠ none}.encard ≤ n) :
    lazy (fun _ : Bytes => unif Out) ((· = none) <$> Stock.sign (call (R := fun _ : Bytes => Out)) 55 L a s m) T True ≤
      .ofReal 0.98 ^ L := by
  have hf : {x | T x ≠ none}.Finite := Set.finite_of_encard_le_coe hT
  have few : LowBits.Few LowBits.settlesRom T n := by
    refine ⟨hf.toFinset, ?_, fun x o h => hf.mem_toFinset.2 fun e => ?_⟩
    · rw [hf.encard_eq_coe_toFinset_card] at hT; exact_mod_cast hT
    · have h : T x = some o := h
      rw [e] at h; cases h
  have light : LowBits.Light (low (image a.2 s)) := not_lt.1 fun h => hu (.inl h)
  have hA : Regularity.fine a.2 ≤ 1 / 2 ^ 190 := not_lt.1 fun h => hu (.inr h)
  rw [lazy_map, lazy_eq_lawWith, ← mean_ind_true, mean_map, mean_map]
  refine (mean_lawWith_seq World.rom.env.answer _ (digest World.rom.hash (.of a (image a.2 s)) m)
    (fun mu => firstSome (Stock.attempt World.rom.hash 55 a.2 s mu) L) T).trans_le (mean_le _ fun r hr => ?_)
  have few' := LowBits.adds_digest LowBits.lazyRom _ m _ n few r hr
  exact LowBits.Sharp.loop_none LowBits.lazyRom hA (LowBits.short_key s hs) light r.1 L few' (by omega)

theorem usual_signs {full : Bool} {L n : ℕ} (hn : n + 2 * L + 2 ≤ 2 ^ 80) :
    SignsUnderRandom (World.rom.mldsa full Stock.key L 55) (fun _ => unif Out) (Usual full) n (0.98 ^ L) := by
  rintro ⟨pk, a, s⟩ ⟨e, hs, hu⟩ m (T : Bytes → Option Out) hT
  dsimp only at e hs hu
  subst e
  let p : Prog Bytes (fun _ => Out) Prop := Stock.sign (call (R := fun _ : Bytes => Out)) 55 L a s m >>=
    verifyOpt (World.rom.mldsa full Stock.key L 55) ((a, shown full (image a.2 s)), a, s) m
  change 1 - _ ≤ (lazy (fun _ : Bytes => unif Out) p T True).toReal
  have h1 : lazy (fun _ : Bytes => unif Out) (Not <$> p) T True ≤ .ofReal 0.98 ^ L := by
    refine le_trans (lazy_le_lazy (Z := Bytes) (V := fun _ => Out) _ _ _ T fun g => ?_) (gives_up_le hn a s hs hu m T hT)
    rw [fixed_map, fixed_map, map_not_true_false, ← mean_ind_true, mean_map]
    refine (congrArg (· False) (fixed_bind g _ _)).trans_le ((PMF.bind_apply _ _ _).trans_le (mean_mono _ fun o ho => ?_))
    cases o with
    | none => rw [ind_pos rfl]; exact PMF.coe_le_one _ _
    | some σ =>
      have := mldsa_correct full L g m a s hs σ ho
      change fixed g (accepts (call (R := fun _ : Bytes => Out)) 55 (PK.of a (shown full (image a.2 s))) m σ) False ≤ _
      rw [this]; simp
  have h2 : lazy (fun _ : Bytes => unif Out) p T True + lazy (fun _ : Bytes => unif Out) (Not <$> p) T True = 1 := by
    rw [lazy_map, ← mean_ind_true, ← mean_ind_true, mean_map]
    exact mean_ind_add_not _ id
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h3
  rw [← ENNReal.ofReal_pow (by norm_num)] at h1
  have h4 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  linarith

theorem mldsa_signs_under_usual : MldsaSignsUnderUsual := fun full L _ hn =>
  ⟨mldsa_costs full L, usual_rare full L, usual_signs hn⟩

theorem mldsa_verifier : MldsaVerifier := by
  refine fun full χ L ω => ⟨mldsa_plain full χ L ω, (⟨[], fun _ => 524288, fun _ => false⟩ : Sig), fun pk m => ?_⟩
  have hz : ¬ size (centred (n := 5) fun _ => (524288 : Fq)) < 524288 - 196 := by
    rw [not_lt]
    refine le_trans ?_ (Finset.le_sup (f := fun i => ((centred (n := 5) fun _ => (524288 : Fq)) i).natAbs)
      (mem_univ ⟨0, by norm_num⟩))
    have : (524288 : Fq).valMinAbs = 524288 := by
      rw [ZMod.valMinAbs_spec]; constructor <;> norm_num
    simp only [centred, this]; norm_num
  exact fun _ _ _ _ h => hz h.1.1

theorem mldsa_numbers : MldsaNumbers :=
  ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The bound under good keys gives the bound under a fresh key. -/
theorem signsExceptIn_of_good {Q : Type} {R : Q → Type} {Γ : SigScheme Q R} {ν : (x : Q) → PMF (R x)}
    {G : Γ.PK × Γ.SK → Prop} {ε δ : ℝ} {c : ℕ} (hc : Γ.keygen.Calls (fun _ => true) c) (δ0 : 0 ≤ δ)
    (hε : RareOutside Γ (.random ν) G ε) (hδ : SignsUnderRandom Γ ν G c δ) (m : Bytes) :
    SignsExceptIn Γ (.random ν) m (δ + ε) := by
  have e := Env.pr_not (.random ν) (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)
  suffices h : (Env.random ν).Pr (Not <$> (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)) ≤ δ + ε by
    unfold SignsExceptIn; linarith
  rw [RareOutside, Env.Pr, Env.law_random, ← odds_lazy] at hε
  rw [Env.Pr, Env.law_random, ← odds_lazy, Pg.map_bind, odds_bind]
  have b : mean (lawWith (ro ν) Γ.keygen fun _ => none)
      (fun r => odds (ro ν) (Not <$> (Γ.sign r.1.2 m >>= verifyOpt Γ r.1 m)) r.2) ≤
      odds (ro ν) ((¬ G ·) <$> Γ.keygen) (fun _ => none) + .ofReal δ := by
    refine (mean_le_add_bad _ (g' := fun _ => .ofReal δ) (B := fun r => ¬ G r.1) (fun _ => mean_ind_le_one _ _)
      fun r hr hG => ?_).trans (by rw [mean_const, add_comm, odds, mean_lawWith_map])
    have := ro_table_grows ν hc.law (fun _ => rfl) _ r hr
    rw [show Tab.size (V := R) (fun _ => none) = 0 by simp [Tab.size, Tab.dom], zero_add] at this
    refine (odds_lazy ν _ _).trans_le ?_
    rw [lazy_map]
    exact fails_le (hδ r.1 (not_not.1 hG) m r.2 this)
  have := toReal_le_add_ofReal (mean_ind_ne_top _ _) δ0 b
  exact this.trans (by unfold odds at hε; linarith)

theorem mldsa_signs_except : MldsaSignsExcept := fun full L m hL =>
  signsExceptIn_of_good (Q := Bytes) (R := fun _ => Out) (Γ := World.rom.mldsa full Stock.key L 55) (c := 0)
    (fun _ _ => trivial) (by positivity) (usual_rare full L)
    (usual_signs (by omega)) m
theorem mldsa_bound_small : (0.98 : ℝ) ^ 13107 + 1 / 2 ^ 204 ≤ 1 / 2 ^ 203 := by norm_num

theorem mldsa_list_reaches : MldsaListReaches := by
  intro full L N code C r i hL hcom hsub hT hi hC
  have h := list_reaches_random Bytes (fun _ => Out) N (World.rom.mldsa full Stock.key L 55) code (fun _ => unif Out) C r i _
    (mldsa_signs_except full L _ hL) hcom hsub hT hi hC
  refine ⟨h, fun hL' => ?_⟩
  subst hL'
  unfold Model.Reaches at h ⊢
  have hs : (0 : ℝ) ≤ #r.signers := Nat.cast_nonneg _
  have b := mul_le_mul_of_nonneg_left mldsa_bound_small hs
  have e : (#r.signers : ℝ) * (1 / 2 ^ 203) = #r.signers / 2 ^ 203 := by ring
  have h' := sub_le_comm.mp h
  change 1 - _ ≤ (listModel code).adv (Env.random fun _ : Bytes => unif Out) C _ _
  rw [← e]
  exact le_trans (sub_le_sub_left b 1) (sub_le_comm.mp h')

theorem mldsa_careless_loses : MldsaCarelessLoses := by
  intro full L N hN code m level hL
  exact careless_loses_random Bytes (fun _ => Out) N hN (World.rom.mldsa full Stock.key L 55) code (fun _ => unif Out) m _
    (mldsa_signs_except full L _ hL) level

/-- The premises of `MldsaListReaches` can be met: one party, the threshold 1, the party as its own signer and coordinator,
nobody corrupt, at 13,107 passes. -/
theorem mldsa_list_premises_met : ∃ (r : Request (ListTypes 1 (World.rom.mldsa false Stock.key 13107 55))) (i : Fin 1),
    (13107 : ℕ) ≤ 2 ^ 64 ∧ r.share.com = committeeOf r.share.key ∧ r.signers ⊆ r.share.key.2 ∧ r.share.key.1 ≤ #r.signers ∧
    i ∉ (∅ : Finset (Fin 1)) ∧ #(r.share.key.2 ∩ ∅) < r.share.key.1 :=
  ⟨⟨⟨(1, {0}), committeeOf (1, {0})⟩, {0}, [], ()⟩, 0, by norm_num, rfl, subset_rfl, by simp, by simp, by simp⟩
end Common.Threshold.Witness
