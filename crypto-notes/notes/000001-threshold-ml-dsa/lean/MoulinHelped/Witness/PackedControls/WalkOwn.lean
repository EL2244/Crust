import MoulinHelped.Witness.PackedControls.WalkTrue
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {C : Copy} {ρ : Task G → Plan} {t : Task G} {T : Table G} {r : ℕ → Broadcast G}
  {K : Party G → Party G → PairStreams × PairStreams} {δ : Party G → ℕ → Pair} {bump : ℕ → Party G → Bool → MoulinMajority.Vals} {Gv : Gives G}

theorem ownT_runC (ok : Ok t) (hδ0 : ∀ j ∈ hon t, j ∉ t.rounders → δ j = 0) {j : Party G} (hj : j ∈ hon t) {n : ℕ} (hn : 2 ≤ n) :
    ownT T (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ n j) =
      (buildS t r T K δ bump (saidC t C) Gv n).2 j := by
  have hjC : j ∉ G.corrupt := (mem_sdiff.1 ((mem_hon t).1 hj)).2
  have hk : ((buildS t r T K δ bump (saidC t C) Gv n).2 j).streams = (own₀C T K δ j).streams := buildS_keys t r T K δ bump _ Gv n j
  have hd : ((buildS t r T K δ bump (saidC t C) Gv n).2 j).dither = δ j := buildS_dith t r T K δ bump _ Gv n j
  have hh := runC_handed ρ T (C := C) (t := t) (r := r) (K := K) (δ := δ) (bump := bump) (Gv := Gv) j n
  generalize hb : (buildS t r T K δ bump (saidC t C) Gv n).2 j = o at hk hd hh ⊢
  obtain ⟨keys, handed, dith⟩ := o
  simp only at hk hd hh
  simp only [ownT, runC_named ρ T ok j n (by omega), runC_dith ρ T ok hδ0 hj n hn, hh, hd]
  congr 1
  funext i
  rw [hk]
  by_cases hi : i ∈ G.corrupt <;> simp [hi, own₀C, hjC, runC_seat]

theorem oC_eq : oC t r T K δ bump Gv C = (buildS t r T K δ bump (saidC t C) Gv 17).2 := by
  funext j
  show fillS t bump (saidC t C) Gv _ _ 18 j = _
  unfold fillS
  have e : ∀ b i x, t.receives (18 - 1) ((buildS t r T K δ bump (saidC t C) Gv 17).2 j).received
      (fun b i => if i = j then dueS (saidC t C) Gv (buildS t r T K δ bump (saidC t C) Gv 18).1
        (buildS t r T K δ bump (saidC t C) Gv 17).2 18 b j + bump 18 j b else 0) b i x =
      ((buildS t r T K δ bump (saidC t C) Gv 17).2 j).received b i x := by
    intro b i x
    by_cases hk : t.slots = 0
    · simp only [Task.receives, if_pos hk]; rfl
    · simp only [Task.receives, if_neg hk]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have : place t b (18 - 1 + 2) = place t b (18 - 1 + 1) := by
        show place t b 19 = place t b 18
        rw [place_succ t b 18, gives_high (by omega), add_zero]
      omega
  cases hb : (buildS t r T K δ bump (saidC t C) Gv 17).2 j
  simp only [hb] at e ⊢
  congr 1
  funext b i x
  exact e b i x
end MoulinHelped.Packed.Ablation.Walk
