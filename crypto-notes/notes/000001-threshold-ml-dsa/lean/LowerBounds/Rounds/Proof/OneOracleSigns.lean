import LowerBounds.Rounds.Proof.OneOracleEvents
import LowerBounds.Rounds.Proof.OneOracleTools
/-! The protocol's chance to sign on the one oracle is at most the family's, plus the chance that the set-up reads the
digest input of the message. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

/-- An average does not depend on how the finite type is named. -/
theorem avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) : avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

/-- An average does not depend on the way in which the finite type is enumerated. -/
theorem avg_inst {α : Type} (i j : Fintype α) (f : α → ℝ) : @avg α i f = @avg α j f := by
  rw [Subsingleton.elim i j]

/-- Five averages in another order. -/
theorem avg5_perm {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (g : α → β → γ → δ → ε → ℝ) :
    (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => g a b c d e) =
      avg fun c => avg fun e => avg fun a => avg fun b => avg fun d => g a b c d e := by
  have l : (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => g a b c d e) =
      avg fun x : α × β × γ × δ × ε => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    simp only [avg_prod]
  have r : (avg fun c => avg fun e => avg fun a => avg fun b => avg fun d => g a b c d e) =
      avg fun x : γ × ε × α × β × δ => g x.2.2.1 x.2.2.2.1 x.1 x.2.2.2.2 x.2.1 := by
    simp only [avg_prod]
  let e : γ × ε × α × β × δ ≃ α × β × γ × δ × ε :=
    ⟨fun x => (x.2.2.1, x.2.2.2.1, x.1, x.2.2.2.2, x.2.1), fun y => (y.2.2.1, y.2.2.2.2, y.1, y.2.1, y.2.2.2.1),
      fun _ => rfl, fun _ => rfl⟩
  rw [l, r, ← avg_equiv e]
  rfl

/-- The message that a 130-byte input names, from its last 64 bytes. -/
def tailMsg (x : Bytes) : Str 64 := List.Vector.ofFn fun i => (x.drop 66).getD i 0

theorem tailMsg_dInB (tr M : Str 64) : tailMsg (dInB tr M) = M := by
  have e : (dInB tr M).drop 66 = M.1 := by
    simp [dInB, List.drop_append, tr.2]
  refine List.Vector.ext fun i => ?_
  simp only [tailMsg, List.Vector.get_ofFn, e]
  rw [List.getD_eq_getElem _ _ (by rw [M.2]; exact i.2)]
  rfl

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D f : ℕ)

/-- The set-up of `ω` reads no digest input of `M` under the key that it gives. -/
def readsNoDigest (ω : Ω) (M : Str 64) (O : Input ℓ → Answer nb) : Prop :=
  ∀ x ∈ ((S.setup ω).tr O).map Prod.fst, ∀ _ : Unit, x.1 ≠ dInB (trOf O ((S.setup ω).run O).1.1) M

/-- The real event of `signs`, on the message `M`, the coins `ω` and the table `O`. -/
def signsE (M : Str 64) (ω : Ω) (O : Input ℓ → Answer nb) : Prop :=
  let X := shake X₀ O
  let s := ((S.setup ω).run O).1
  ∃ σ, (S.session M (fun _ _ => True) s.2 D).run O = some σ ∧ Accepts X b s.1 M σ ∧
    ∃ w : W1, commitmentOf ml65 X b s.1.1 (σ.1.1 ++ σ.2) = some w.1 ∧ ∀ F ∈ S.sets f,
      (∃ e ∈ (S.session M (S.net.Useful D) s.2 D).tr O, e.2 ∈ F ∧ asPoint e.1 = some (digest X s.1 M, w)) →
      Moves X₀ b c₀ T (S.view F s) w (chalOf X b c₀ σ.1) σ.2

theorem signs_eq [Fintype Ω] : S.signs X₀ b c₀ T D f =
    pr fun x : Str 64 × Ω × (Input ℓ → Answer nb) => S.signsE X₀ b c₀ T D f x.1 x.2.1 x.2.2 := rfl

variable (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb)
include hℓ hnb

/-- On the table with the digest of `M` planted as `μ`, where the set-up reads no digest input of `M`, the real event
is the family's event of the member whose message at `μ` is `M`. -/
theorem fam_of_real (ω : Ω) (M μ : Str 64) (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48)
    (hg : S.readsNoDigest ω M (merge Bk H))
    (hE : S.signsE X₀ b c₀ T D f M ω (plant (merge Bk H) ((S.setup ω).run (merge Bk H)).1.1 (fun _ : Unit => M)
      (fun _ => μ))) :
    S.famSignsOk X₀ b c₀ T D f (Bk, fun _ => M) μ ω H := by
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
  obtain ⟨σ, hrun, hacc, w, hcom, hmov⟩ := hE
  simp only [← hsame.1] at hrun hacc hcom hmov
  have hsib : sampleInBall ml65 (withStream X₀ (streamsOf Bk)) b σ.1.1 ≠ none := by
    obtain ⟨c, hc⟩ := sib_of_commitmentOf b hcom
    have hct : (sigDecode ml65 (σ.1.1 ++ σ.2)).1 = σ.1.1 := by rw [ct_eq]; exact List.take_left' σ.1.2
    rw [hct, sib_shake X₀ O' (by omega) b σ.1, hstr] at hc
    rw [hc]; exact Option.some_ne_none c
  refine ⟨σ, w, ?_, ?_, fun F hF he => ?_, hsib⟩
  · rw [hfam, hset]; exact hrun
  · have := tie_lands X₀ O' hℓ b c₀ pk M σ w hacc hcom
    rw [hfmt, hpts, hdig] at this
    rw [hset]; exact this
  · rw [hfam, hset] at he
    have hm := hmov F hF (by rw [hdig]; exact he)
    rw [hset]
    have hc : chalOf (shake X₀ O') b c₀ σ.1 = (famFmt X₀ b c₀ (Bk, fun _ => M) pk).chal σ.1 := by
      rw [← hfmt]; rfl
    rw [hc] at hm
    exact hm

omit hℓ hnb in
/-- The set-up reads a digest input of a uniform message with chance at most `Q` over the number of messages. -/
theorem reads_digest_le [Fintype Ω] {Q q K : ℕ} (hB : S.Bounded X₀ T D f Q q K) (ω : Ω) (O : Input ℓ → Answer nb) :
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
/-- **(A) The chance to sign, against the family.** -/
theorem signs_le_fam [Fintype Ω] [Nonempty Ω] {Q q K : ℕ} (hB : S.Bounded X₀ T D f Q q K) :
    S.signs X₀ b c₀ T D f ≤ avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famSignsOk X₀ b c₀ T D f r x.1 x.2.1 x.2.2) + Q / 2 ^ 512 := by
  -- split on the set-up's reads
  have split : ∀ M ω O, ind (S.signsE X₀ b c₀ T D f M ω O) ≤
      ind (¬S.readsNoDigest ω M O) + ind (S.readsNoDigest ω M O ∧ S.signsE X₀ b c₀ T D f M ω O) := fun M ω O =>
    ind_le_add fun h hn hg => hn ⟨hg, h⟩
  -- the planted tables
  have plant_step : ∀ M ω, avg (fun O : Input ℓ → Answer nb =>
      ind (S.readsNoDigest ω M O ∧ S.signsE X₀ b c₀ T D f M ω O)) =
      avg fun O => avg fun μ : Str 64 => ind (S.readsNoDigest ω M O ∧
        S.signsE X₀ b c₀ T D f M ω (plant O ((S.setup ω).run O).1.1 (fun _ : Unit => M) (fun _ => μ))) := by
    intro M ω
    have := avg_plant (ι := Unit) hℓ hnb (fun O => ((S.setup ω).run O).1.1) (fun O => ((S.setup ω).tr O).map Prod.fst)
      (fun O O' h => by
        have := Tree.run_congr O O' (S.setup ω) fun q hq => h q.1 (List.mem_map.2 ⟨q, hq, rfl⟩)
        exact ⟨by rw [this.1], by rw [this.2]⟩)
      (fun _ => M) (fun _ _ _ => rfl) (S.signsE X₀ b c₀ T D f M ω)
    refine this.trans (congrArg avg (funext fun O => ?_))
    let e : Str 64 ≃ (Unit → Str 64) := ⟨fun μ _ => μ, fun ν => ν (), fun _ => rfl, fun ν => funext fun u => by cases u; rfl⟩
    exact (avg_inst _ _ _).trans (avg_equiv e _).symm
  -- each planted table is a member of the family
  have member : ∀ M ω, avg (fun O : Input ℓ → Answer nb => avg fun μ : Str 64 => ind (S.readsNoDigest ω M O ∧
      S.signsE X₀ b c₀ T D f M ω (plant O ((S.setup ω).run O).1.1 (fun _ : Unit => M) (fun _ => μ)))) ≤
      avg fun Bk => avg fun H : Str 64 → W1 → Str 48 => avg fun μ : Str 64 =>
        ind (S.famSignsOk X₀ b c₀ T D f (Bk, fun _ => M) μ ω H) := by
    intro M ω
    rw [avg_merge (by omega) (by omega)]
    exact avg_mono fun Bk => avg_mono fun H => avg_mono fun μ => ind_mono fun h =>
      S.fam_of_real X₀ b c₀ T D f hℓ hnb ω M μ Bk H h.1 h.2
  -- the family's side, in the same order
  have rhs : avg (fun r : Fam ℓ nb => pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) =>
      S.famSignsOk X₀ b c₀ T D f r x.1 x.2.1 x.2.2) =
      avg fun Bk : Input ℓ → Answer nb => avg fun μ : Str 64 => avg fun M : Str 64 => avg fun ω : Ω =>
        avg fun H : Str 64 → W1 → Str 48 => ind (S.famSignsOk X₀ b c₀ T D f (Bk, fun _ => M) μ ω H) := by
    simp only [pr_eq, avg_prod]
    refine congrArg avg (funext fun Bk => ?_)
    rw [avg_comm]
    refine congrArg avg (funext fun μ => ?_)
    exact avg_eval μ fun M => avg fun ω : Ω => avg fun H : Str 64 → W1 → Str 48 =>
      ind (S.famSignsOk X₀ b c₀ T D f (Bk, fun _ => M) μ ω H)
  rw [rhs, ← avg5_perm (fun M ω Bk H μ => ind (S.famSignsOk X₀ b c₀ T D f (Bk, fun _ => M) μ ω H))]
  have lhs : S.signs X₀ b c₀ T D f = avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb =>
      ind (S.signsE X₀ b c₀ T D f M ω O) := by
    rw [signs_eq, pr_eq]; simp only [avg_prod]
  rw [lhs]
  calc (avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb => ind (S.signsE X₀ b c₀ T D f M ω O))
      ≤ avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb =>
          (ind (¬S.readsNoDigest ω M O) + ind (S.readsNoDigest ω M O ∧ S.signsE X₀ b c₀ T D f M ω O)) :=
        avg_mono fun M => avg_mono fun ω => avg_mono fun O => split M ω O
    _ = (avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb => ind (¬S.readsNoDigest ω M O)) +
        avg fun M : Str 64 => avg fun ω : Ω => avg fun O : Input ℓ → Answer nb =>
          ind (S.readsNoDigest ω M O ∧ S.signsE X₀ b c₀ T D f M ω O) := by
        simp only [avg_add]
    _ ≤ Q / 2 ^ 512 + avg fun M : Str 64 => avg fun ω : Ω => avg fun Bk => avg fun H : Str 64 → W1 → Str 48 =>
          avg fun μ : Str 64 => ind (S.famSignsOk X₀ b c₀ T D f (Bk, fun _ => M) μ ω H) := by
        refine add_le_add ?_ (avg_mono fun M => avg_mono fun ω => (plant_step M ω).le.trans (member M ω))
        rw [avg_comm]
        refine avg_le fun ω => ?_
        rw [avg_comm]
        exact avg_le fun O => S.reads_digest_le X₀ T D f hB ω O
    _ = _ := add_comm _ _

end Signer
end LowerBounds.Rounds
