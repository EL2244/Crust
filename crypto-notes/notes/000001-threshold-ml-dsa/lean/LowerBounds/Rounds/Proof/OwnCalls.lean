import LowerBounds.Rounds.Proof.OneOracleAssemble
/-! The chance that a session signs at a point of the coalition is at most the family's, plus the chance that the set-up
reads the digest input of the message. The birthday bound for one coalition then gives `NamedSigner65`. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D : ℕ)
  (F : Finset (Fin n))

/-- The event of `asks`, on the message `M`, the coins `ω` and the table `O`. -/
def asksE (M : Str 64) (ω : Ω) (O : Input ℓ → Answer nb) : Prop :=
  let X := shake X₀ O
  let s := ((S.setup ω).run O).1
  ∃ σ, (S.session M (fun _ _ => True) s.2 D).run O = some σ ∧ Accepts X b s.1 M σ ∧
    ∃ w : W1, commitmentOf ml65 X b s.1.1 (σ.1.1 ++ σ.2) = some w.1 ∧
      (∃ e ∈ (S.session M (S.net.Useful D) s.2 D).tr O, e.2 ∈ F ∧ asPoint e.1 = some (digest X s.1 M, w)) ∧
      Moves X₀ b c₀ T (S.view F s) w (chalOf X b c₀ σ.1) σ.2

theorem asks_eq [Fintype Ω] : S.asks X₀ b c₀ T D F =
    pr fun x : Str 64 × Ω × (Input ℓ → Answer nb) => S.asksE X₀ b c₀ T D F x.1 x.2.1 x.2.2 := rfl

variable (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb)
include hℓ hnb

/-- On the table with the digest of `M` planted as `μ`, where the set-up reads no digest input of `M`, the real event
is the family's event of the member whose message at `μ` is `M`. -/
theorem hashes_of_real (ω : Ω) (M μ : Str 64) (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48)
    (hg : S.readsNoDigest ω M (merge Bk H))
    (hE : S.asksE X₀ b c₀ T D F M ω (plant (merge Bk H) ((S.setup ω).run (merge Bk H)).1.1 (fun _ : Unit => M)
      (fun _ => μ))) :
    S.famHashesE X₀ b c₀ T D F (Bk, fun _ => M) μ ω H := by
  set O := merge Bk H with hO
  set pk := ((S.setup ω).run O).1.1 with hpk
  set O' := plant O pk (fun _ : Unit => M) (fun _ => μ) with hO'
  have hsame := Tree.run_congr O O' (S.setup ω) fun x hx => by
    simp only [hO', plant]
    rw [dif_neg]
    rintro ⟨i, hi⟩
    exact hg x.1 (List.mem_map.2 ⟨x, hx, rfl⟩) i hi.symm
  have hfam : S.famO (Bk, fun _ => M) ω μ H = O' := by
    simp only [famO, famSetup, famTable, hO', hpk, hO]
    exact (plant_merge _ _ _ _ _).symm
  have hset : S.famSetup (Bk, fun _ => M) ω H = (S.setup ω).run O := rfl
  have hdig : digest (shake X₀ O') pk M = μ := digest_plant hℓ hnb X₀ O pk _ _ (fun _ _ _ => rfl) ()
  have hpts : points O' = H := by
    rw [hO', hO, plant_merge]; exact points_merge (by omega) (by omega) _ _
  have hstr : streamsOf O' = streamsOf Bk := by
    rw [hO', hO, plant_merge, streamsOf_merge, streamsOf_plant]
  have hfmt : ballFmt (shake X₀ O') b c₀ pk.1 = famFmt X₀ b c₀ (Bk, fun _ => M) pk := by
    rw [ballFmt_shake X₀ O' (by omega), hstr]; rfl
  obtain ⟨σ, hrun, hacc, w, hcom, he, hm⟩ := hE
  simp only [← hsame.1] at hrun hacc hcom he hm
  refine ⟨σ, w, ?_, ?_, ?_, ?_⟩
  · rw [hfam, hset]; exact hrun
  · have := tie_lands X₀ O' hℓ b c₀ pk M σ w hacc hcom
    rw [hfmt, hpts, hdig] at this
    rw [hset]; exact this
  · rw [hset]
    have hc : chalOf (shake X₀ O') b c₀ σ.1 = (famFmt X₀ b c₀ (Bk, fun _ => M) pk).chal σ.1 := by
      rw [← hfmt]; rfl
    rw [hc] at hm
    exact hm
  · rw [hfam, hset]
    rw [hdig] at he
    exact he

omit hℓ hnb in
/-- The set-up reads a digest input of a uniform message with chance at most `Q` over the number of messages. -/
theorem reads_digest_le' [Fintype Ω] {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (ω : Ω) (O : Input ℓ → Answer nb) :
    avg (fun M : Str 64 => ind (¬S.readsNoDigest ω M O)) ≤ Q / 2 ^ 512 := by
  have hc : (Fintype.card (Str 64) : ℝ) = 2 ^ 512 := by
    rw [card_str64, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  set l := ((S.setup ω).tr O).map fun e => tailMsg e.1.1 with hldef
  have hl : (l.length : ℝ) ≤ Q := by
    rw [hldef, List.length_map]; exact_mod_cast (hB.1 ω O).1
  have key : avg (fun M : Str 64 => ind (M ∈ l)) ≤ Q / 2 ^ 512 := by rw [← hc]; exact avg_mem_le l hl
  refine le_trans (avg_mono fun M => ind_mono ?_) key
  intro h
  simp only [readsNoDigest, not_forall, not_not] at h
  obtain ⟨x, hx, -, hxe⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact List.mem_map.2 ⟨e, he, by rw [hxe, tailMsg_dInB]⟩

set_option maxRecDepth 4000 in
/-- **The chance to sign at a point of the coalition, against the family.** -/
theorem asks_le_fam [Fintype Ω] [Nonempty Ω] {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) :
    S.asks X₀ b c₀ T D F ≤ avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famHashesE X₀ b c₀ T D F r x.1 x.2.1 x.2.2) + Q / 2 ^ 512 := by
  -- split on the set-up's reads
  have split : ∀ M ω O, ind (S.asksE X₀ b c₀ T D F M ω O) ≤
      ind (¬S.readsNoDigest ω M O) + ind (S.readsNoDigest ω M O ∧ S.asksE X₀ b c₀ T D F M ω O) := fun M ω O =>
    ind_le_add fun h hn hg => hn ⟨hg, h⟩
  -- the planted tables
  have plant_step : ∀ M ω, avg (fun O : Input ℓ → Answer nb =>
      ind (S.readsNoDigest ω M O ∧ S.asksE X₀ b c₀ T D F M ω O)) =
      avg fun O => avg fun μ : Str 64 => ind (S.readsNoDigest ω M O ∧
        S.asksE X₀ b c₀ T D F M ω (plant O ((S.setup ω).run O).1.1 (fun _ : Unit => M) (fun _ => μ))) := by
    intro M ω
    have := avg_plant (ι := Unit) hℓ hnb (fun O => ((S.setup ω).run O).1.1) (fun O => ((S.setup ω).tr O).map Prod.fst)
      (fun O O' h => by
        have := Tree.run_congr O O' (S.setup ω) fun q hq => h q.1 (List.mem_map.2 ⟨q, hq, rfl⟩)
        exact ⟨by rw [this.1], by rw [this.2]⟩)
      (fun _ => M) (fun _ _ _ => rfl) (S.asksE X₀ b c₀ T D F M ω)
    refine this.trans (congrArg avg (funext fun O => ?_))
    let e : Str 64 ≃ (Unit → Str 64) := ⟨fun μ _ => μ, fun ν => ν (), fun _ => rfl, fun ν => funext fun u => by cases u; rfl⟩
    exact (avg_inst _ _ _).trans (avg_equiv e _).symm
  -- each planted table is a member of the family
  have member : ∀ M ω, avg (fun O : Input ℓ → Answer nb => avg fun μ : Str 64 => ind (S.readsNoDigest ω M O ∧
      S.asksE X₀ b c₀ T D F M ω (plant O ((S.setup ω).run O).1.1 (fun _ : Unit => M) (fun _ => μ)))) ≤
      avg fun Bk => avg fun H : Str 64 → W1 → Str 48 => avg fun μ : Str 64 =>
        ind (S.famHashesE X₀ b c₀ T D F (Bk, fun _ => M) μ ω H) := by
    intro M ω
    rw [avg_merge (by omega) (by omega)]
    exact avg_mono fun Bk => avg_mono fun H => avg_mono fun μ => ind_mono fun h =>
      S.hashes_of_real X₀ b c₀ T D F hℓ hnb ω M μ Bk H h.1 h.2
  -- the family's side, in the same order
  have rhs : avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famHashesE X₀ b c₀ T D F r x.1 x.2.1 x.2.2) =
      avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 => avg fun M : Str 64 => avg fun ω : Ω =>
        avg fun H : Str 64 → W1 → Str 48 => ind (S.famHashesE X₀ b c₀ T D F (Bk, fun _ => M) μ ω H) := by
    simp only [pr_eq, avg_prod]
    refine congrArg avg (funext fun Bk => ?_)
    rw [avg_comm]
    refine congrArg avg (funext fun μ => ?_)
    exact avg_eval μ fun M => avg fun ω : Ω => avg fun H : Str 64 → W1 → Str 48 =>
      ind (S.famHashesE X₀ b c₀ T D F (Bk, fun _ => M) μ ω H)
  rw [rhs, ← avg5_perm (fun M ω Bk H μ => ind (S.famHashesE X₀ b c₀ T D F (Bk, fun _ => M) μ ω H))]
  have lhs : S.asks X₀ b c₀ T D F = avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb =>
      ind (S.asksE X₀ b c₀ T D F M ω O) := by
    rw [asks_eq, pr_eq]; simp only [avg_prod]
  rw [lhs]
  calc (avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb => ind (S.asksE X₀ b c₀ T D F M ω O))
      ≤ avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb =>
          (ind (¬S.readsNoDigest ω M O) + ind (S.readsNoDigest ω M O ∧ S.asksE X₀ b c₀ T D F M ω O)) :=
        avg_mono fun M => avg_mono fun ω => avg_mono fun O => split M ω O
    _ = (avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb => ind (¬S.readsNoDigest ω M O)) +
        avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb =>
          ind (S.readsNoDigest ω M O ∧ S.asksE X₀ b c₀ T D F M ω O) := by
        simp only [avg_add]
    _ ≤ Q / 2 ^ 512 + avg fun M : Str 64 => avg fun ω : Ω => avg fun Bk => avg fun H : Str 64 → W1 → Str 48 =>
          avg fun μ : Str 64 => ind (S.famHashesE X₀ b c₀ T D F (Bk, fun _ => M) μ ω H) := by
        refine add_le_add ?_ (avg_mono fun M => avg_mono fun ω => (plant_step M ω).le.trans (member M ω))
        rw [avg_comm]
        refine avg_le fun ω => ?_
        rw [avg_comm]
        exact avg_le fun O => S.reads_digest_le' X₀ T D hB ω O
    _ = _ := add_comm _ _

end Signer

set_option exponentiation.threshold 600 in
theorem named_signer65_proof : NamedSigner65 := by
  intro n ℓ nb Ω St Msg Cl _ _ _ _ _ S X₀ b c₀ T D f Q L K F σ p hℓ h221 hbn hF htri hB hK hKL hQ hp hσ hΓ
  refine S.falls_of_family X₀ b c₀ T hℓ h221 hbn hF htri hB hK hKL hQ hp ?_ hΓ
  have h := hσ.trans (S.asks_le_fam X₀ b c₀ T D F hℓ (by omega) hB)
  have hQ' : (Q : ℝ) ≤ 2 ^ 90 := by exact_mod_cast hQ
  have : (Q : ℝ) / 2 ^ 512 ≤ 1 / 2 ^ 400 :=
    (div_le_div_of_nonneg_right hQ' (by positivity)).trans (by norm_num)
  simp only [p]
  linarith

theorem seventeen65_proof : Seventeen65 := by
  have root : ∀ (c e : ℝ) (k a : ℕ), 0 < k → e * k = a → 0 ≤ c → c ^ k ≤ 2 ^ a → c ≤ 2 ^ e := fun c e k a hk he hc h => by
    refine le_of_pow_le_pow_left₀ hk.ne' (by positivity) ?_
    rwa [← Real.rpow_natCast (2 ^ e), ← Real.rpow_mul (by norm_num), he, Real.rpow_natCast]
  have step : ∀ x d c a e b : ℝ, 0 < d → 1 ≤ c * d → c ≤ 2 ^ e → a + e = b → x ≤ 2 ^ a → x / d ≤ 2 ^ b := by
    intro x d c a e b hd hc he hb hx
    have h0 : (0 : ℝ) < 2 ^ a := by positivity
    rw [div_le_iff₀ hd, ← hb, Real.rpow_add (by norm_num)]
    calc x ≤ 2 ^ a * (c * d) := by nlinarith
      _ ≤ 2 ^ a * (2 ^ e * d) := by gcongr
      _ = _ := by ring
  have r82 : (294 : ℝ) ≤ 2 ^ (8.2 : ℝ) := root _ _ 5 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r01 : (1.07 : ℝ) ≤ 2 ^ (0.1 : ℝ) := root _ _ 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun x σ hσ => ?_, fun x p hp => ?_⟩
  · intro p
    have h0 : (0.0585 : ℝ) ≤ p := by
      simp only [p]; push_cast; rw [le_div_iff₀ (by norm_num)]; linarith
    have h1 : (0 : ℝ) < p ^ 2 := by positivity
    have h2 : 1 ≤ 294 * p ^ 2 := by nlinarith
    exact ⟨step x _ _ _ _ _ h1 h2 r82 (by norm_num), step x _ _ _ _ _ h1 h2 r82 (by norm_num)⟩
  · have h1 : (0 : ℝ) < p ^ 2 := by positivity
    have h2 : 1 ≤ 1.07 * p ^ 2 := by nlinarith
    exact ⟨step x _ _ _ _ _ h1 h2 r01 (by norm_num), step x _ _ _ _ _ h1 h2 r01 (by norm_num)⟩

end LowerBounds.Rounds
