import Pingo.Engine.Proof.Offsets
/-! The messages of honest signers over the hidden pads and blinds, on one view. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


/-- If bijections of the draws shift a value, the value has the law of the shifted value. -/
theorem unif_shift {W M D : Type} [Fintype W] [Nonempty W] [Fintype D] [Nonempty D] (φ : W → M) (e : D → W → W)
    (bij : ∀ δ, Bijective (e δ)) (μ : PMF M) (law : ∀ w, (unif D).map (fun δ => φ (e δ w)) = μ) : (unif W).map φ = μ :=
  ext_mean fun g => by
    have one : ∀ δ, mean (unif W) (fun w => g (φ (e δ w))) = mean (unif W) fun w => g (φ w) := fun δ =>
      mean_unif_equiv (Equiv.ofBijective _ (bij δ)) fun w => g (φ w)
    rw [mean_map, ← mean_const (unif D) (mean (unif W) fun w => g (φ w)),
      mean_congr (unif D) fun δ _ => (one δ).symm, mean_comm, ← mean_const (unif W) (mean μ g)]
    exact mean_congr _ fun w _ => by rw [← law w, mean_map]

theorem unif_plus {β γ : Type} [Fintype β] [AddGroup β] (a : β) (f : β → γ) :
    (unif β).map (fun δ => f (a + δ)) = (unif β).map f := by
  conv_rhs => rw [← unif_map_add a, PMF.map_comp]
  rfl

theorem plus_bijective (d : G.Table) : Bijective (plus · d) := Involutive.bijective fun u => plus_plus u d

/-- Values at some places, and zero at the others. -/
def spread {β : Type} [Zero β] {Q : Fin G.T → Prop} (δ : {j // Q j} → β) (j : Fin G.T) : β := if h : Q j then δ ⟨j, h⟩ else 0

theorem spread_val {β : Type} [Zero β] {Q : Fin G.T → Prop} (δ : {j // Q j} → β) (j : {j // Q j}) : spread δ j.1 = δ j :=
  dif_pos j.2

/-- Pads of one round under one digest: the value `c j` between `l` and each other honest `j`. -/
def star (L : G.Lay) (v : G.View) (l : Fin G.T) (c : Fin G.T → G.Msg) : G.Table :=
  offset 0 (fun r g A => if r.val = v.len + 1 ∧ g = v.now then
    ∑ j with Honest L j ∧ j ≠ l, (if A = pair L l j then c j else 0) else 0) 0

theorem hid_star {L : G.Lay} {v : G.View} {l : Fin G.T} (hl : Honest L l) (c) : Hid (star L v l c) := fun A h => by
  refine ⟨fun _ => rfl, fun r g => ?_, fun _ => rfl⟩
  simp only [star, offset]
  split_ifs
  · refine sum_eq_zero fun j hj => if_neg fun e => h ?_
    rw [e, secret_pair]; exact ⟨hl, (mem_filter.1 hj).2.1⟩
  · rfl

theorem sum_star {L : G.Lay} {v : G.View} (lt : v.len < last L) {l j : Fin G.T} (hj : Honest L j) (ne : j ≠ l) (c) :
    ∑ l' ∈ univ.erase j, padOf L v (star L v l c) j l' = keep L (v.len + 1) (c j) := by
  have := last_lt L
  simp only [padOf, star, offset, entry, dif_pos (show v.len + 1 < G.circ.depth + G.top + 2 by omega), and_self, if_true]
  rw [← keep_sum, sum_comm, sum_eq_single j]
  · rw [pair_comm L l j, sum_pair L ne.symm]
  · refine fun k _ hk => sum_eq_zero fun l' _ => if_neg fun e => ?_
    rcases pair_eq e with ⟨a, -⟩ | ⟨a, -⟩
    · exact ne a
    · exact hk a.symm
  · exact fun h => absurd (by simpa using And.intro hj ne) h

theorem pads : Pads := fun G _ L v hid known l hl => by
  refine ⟨fun lt => ?_, ?_⟩
  · refine unif_shift _ (fun (δ : {j // Honest L j ∧ j ≠ l} → G.Msg) u => plus u (star L v l (spread δ)))
      (fun _ => plus_bijective _) _ fun u => ?_
    refine Eq.trans ?_ (unif_plus (fun j : {j // Honest L j ∧ j ≠ l} =>
      message L v (Table.mix { hid with pad := u.pad } known) j) _)
    congr 1; funext δ j
    have : ({ hid with pad := (plus u (star L v l (spread δ))).pad } : G.Table) =
        hid.links (plus { hid with pad := u.pad } (star L v l (spread δ))) := by
      simp [Table.links, plus, star, offset]
    rw [this, mix_plus (hid_star hl _), message_plus, sum_star lt j.2.1 j.2.2, spread_val, Pi.add_apply, keep_add, keep_message]
    rfl
  · refine unif_shift _ (fun (δ : {j // Honest L j ∧ j ≠ l} → Fin G.T → G.F) u =>
      plus u (offset 0 0 (fan L v.now l (spread δ)))) (fun _ => plus_bijective _) _ fun u => ?_
    refine Eq.trans ?_ (unif_map_add fun (j : {j // Honest L j ∧ j ≠ l}) w =>
      toward L v (Table.mix { hid with verdict := u.verdict } known) w j)
    congr 1; funext δ j w
    have : ({ hid with verdict := (plus u (offset 0 0 (fan L v.now l (spread δ)))).verdict } : G.Table) =
        hid.links (plus { hid with verdict := u.verdict } (offset 0 0 (fan L v.now l (spread δ)))) := by
      simp [Table.links, plus, offset]
    have hd : Hid (offset 0 0 (fan L v.now l (spread δ)) : G.Table) := fun _ h => ⟨fun _ => rfl, fun _ _ => rfl, fan_secret hl _ h⟩
    rw [this, mix_plus hd, toward_plus, toward_pads, sum_fan_other L _ j.2.1 j.2.2, spread_val]
    rfl

theorem blinds : Blinds := fun G ok L v hid known nz => by
  obtain ⟨l, -, -, hl, -⟩ := exists_two_honest ok L
  obtain ⟨U, hU, -⟩ := exists_secret_without ok L hl
  let t := hid.mix known
  let β : ({j // Honest L j} → Fin G.T → G.F) → Fin G.T → G.F := fun δ w =>
    (∑ j with Honest L j, spread δ j w) / delta L v.seen (values L t v.pid)
  refine unif_shift _ (fun (δ : {j // Honest L j} → Fin G.T → G.F) u =>
    plus (plus u (blindShift L v t U l (β δ))) (offset 0 0 (fan L v.now l (spread δ))))
    (fun _ => (plus_bijective _).comp (plus_bijective _)) _ fun u => ?_
  refine Eq.trans ?_ (unif_map_add fun (j : {j // Honest L j}) w => toward L v ((hid.links u).mix known) w j)
  congr 1; funext δ j w
  have hd : Hid (offset 0 0 (fan L v.now l (spread δ)) : G.Table) := fun _ h => ⟨fun _ => rfl, fun _ _ => rfl, fan_secret hl _ h⟩
  rw [mix_plus hd, mix_plus (hid_blindShift hU hl _), toward_plus, toward_plus, toward_pads, add_assoc]
  refine congrArg _ ?_
  show toward L v (t.links _) w j + _ = _
  by_cases e : j.1 = l
  · obtain ⟨j, hj⟩ := j
    obtain rfl : j = l := e
    rw [blindShift_self ok hU hl, sum_fan_self, div_mul_cancel₀ _ nz,
      ← add_sum_erase _ _ (show j ∈ univ.filter (Honest L) by simpa using hl), add_assoc,
      show (univ.filter (Honest L)).erase j = univ.filter fun k => Honest L k ∧ k ≠ j by ext k; simp [and_comm],
      CharTwo.add_self_eq_zero, add_zero]
    exact congrFun (spread_val δ ⟨j, hj⟩) w
  · rw [blindShift_other U j.2 e, zero_add, sum_fan_other L _ j.2 e, spread_val]

end Pingo.Engine.Proof
