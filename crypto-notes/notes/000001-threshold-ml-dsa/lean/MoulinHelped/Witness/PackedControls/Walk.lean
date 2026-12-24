import MoulinHelped.Witness.PackedControls.WalkStart
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Ablation.Game (Member answerC stepC)
variable {G : Setup} {U : Above G} {C : Copy} {ρ : Task G → Plan} {t : Task G} {T : Table G} {γ : ℕ → Broadcast G}
  {p : ℕ → Party G → Private G} {v : Party G → ℕ → Pair}

theorem half_zero (ok : Ok t) : Half C ρ t T γ p v 0 ∅
    ({ (World.empty : World G) with runs := (hon t).map (runC C ρ t T γ p v 0) }) := by
  refine ⟨fun j hj => ?_, by simp, fun b hb i hi => ?_, fun h => by simp at h, fun _ => rfl, fun i hi m hm s k hs hie => ?_,
    fun h => by simp at h⟩
  · simp only [notMem_empty, if_false]
    rw [List.getElem?_map, show (hon t)[num t j]? = some j from List.getElem?_idxOf hj]
    rfl
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    obtain ⟨k, -, hr⟩ := mem_first (C := C) (ρ := ρ) (T := T) (γ := γ) (p := p) (v := v) ok j
    rw [hr]; rfl
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨k', hk', -⟩ := mem_first (C := C) (ρ := ρ) (T := T) (γ := γ) (p := p) (v := v) ok i
    simp only [afterW, LW, List.range'_zero, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at hs
    rw [← hs.1] at hie; simp at hie

theorem Half.next {n : ℕ} {w : World G} (hne : hon t ≠ []) (h : Half C ρ t T γ p v n (hon t).toFinset w) :
    Half C ρ t T γ p v (n + 1) ∅ w := by
  have hn : (hon t).toFinset.Nonempty := by
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne; exact ⟨j, List.mem_toFinset.2 hj⟩
  refine ⟨fun j hj => ?_, h.len, h.named, fun _ => h.table (.inr hn), fun h' => absurd (.inl (by omega)) h', fun i hi m hm => ?_,
    fun _ => h.tables1 (.inr hn)⟩
  · simpa [List.mem_toFinset.2 hj] using h.runs j hj
  · exact h.tags i hi m (by simpa [List.mem_toFinset.2 hi] using hm)

section Laws
variable {r : ℕ → Broadcast G} {K : Party G → Party G → PairStreams × PairStreams} {δ : Party G → ℕ → Pair} {bump : ℕ → Party G → Bool → Vals}
  {Gv : Gives G} {δh : Party G → ℕ → Pair}
def histUpTo (C : Copy) (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)
    (bump : ℕ → Party G → Bool → Vals) (Gv : Gives G) (e : ℕ) : ℕ → Party G → Message G := fun e' j =>
  if j ∈ t.parties \ G.corrupt ∧ 1 ≤ e' ∧ e' ≤ e then histC C t r T K δ bump Gv e' j else {}

theorem histUpTo_one : histUpTo C t r T K δ bump Gv 1 = fun _ _ => {} := by
  funext e' j
  unfold histUpTo
  split_ifs with h
  · obtain ⟨-, h1, h2⟩ := h
    obtain rfl : e' = 1 := by omega
    simp [histC, saidC, C.one]
  · rfl

theorem histUpTo_succ (e : ℕ) : Function.update (histUpTo C t r T K δ bump Gv e) (e + 1)
    (fun j => if j ∈ hon t then histC C t r T K δ bump Gv (e + 1) j else {}) = histUpTo C t r T K δ bump Gv (e + 1) := by
  funext e' j
  by_cases he : e' = e + 1
  · subst he
    simp only [Function.update_self, histUpTo, mem_hon]
    by_cases hj : j ∈ t.parties \ G.corrupt <;> simp [hj]
  · simp only [Function.update, he, dif_neg, not_false_eq_true, histUpTo]
    by_cases hj : j ∈ t.parties \ G.corrupt
    · simp only [hj, true_and]
      exact if_congr (by omega) rfl rfl
    · simp [hj]

theorem histUpTo_true {e : ℕ} : ∀ e', 1 ≤ e' → e' ≤ e → ∀ j ∈ t.parties \ G.corrupt,
    histUpTo C t r T K δ bump Gv e e' j = histC C t r T K δ bump Gv e' j := fun e' h1 h2 j hj => by
  simp [histUpTo, hj, h1, h2]

theorem rounds_law (μ : Mode G (Laws U)) (s : U.σ) (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) (hq : Quiet r)
    (hδ0 : ∀ j ∈ hon t, j ∉ t.rounders → δ j = 0) (hN : Names t r) (hGv : GvAlike Gv) (hδh : ∀ j ∈ G.corrupt, δh j = δ j)
    (hT : ∀ w', w'.tables = [] → μ.table w' = pure T)
    (hD : ∀ w' (b : PrepRun G), b.party ∈ t.rounders → ¬ Ablation.Game.DrewSeat b.party w' → μ.dither w' b = pure (δ b.party))
    (hne : hon t ≠ []) {α : Type} (k : (ℕ → Party G → Message G) → Prog (Move G) Move.Reply α) :
    ∀ (m e : ℕ) (w : World G), 1 ≤ e → e + m ≤ 18 →
      Half C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ (e - 1) ∅ w →
      ∃ w', Half C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ (e - 1 + m) ∅ w' ∧ w'.committed = w.committed ∧
        lawWith (stepC C.mem true ρ μ) (rounds C t r K δh bump Gv k m e (histUpTo C t r T K δ bump Gv e)) (w, s) =
          lawWith (stepC C.mem true ρ μ) (k (histUpTo C t r T K δ bump Gv (e + m))) (w', s)
  | 0, e, w, _, _, hw => ⟨w, by simpa using hw, rfl, by simp [rounds]⟩
  | m + 1, e, w, he, hm, hw => by
    obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hw ⊢
    have hhub := hubAt_true (δh := δh) ok hgo hGv hδh (hb := histUpTo C t r T K δ bump Gv (n + 1)) (n := n + 1) (by omega)
      (by omega) histUpTo_true
    rw [rounds, hhub]
    obtain ⟨w₁, hw₁, hp₁, e₁⟩ := round_law (ρ := ρ) μ s ok hgo hq hδ0 hN hT hD (n := n) (by omega)
      (fun b => rounds C t r K δh bump Gv k m (n + 1 + 1) (Function.update (histUpTo C t r T K δ bump Gv (n + 1)) (n + 1 + 1) b))
      (hon t) 0 w (fun _ => {}) List.drop_zero (by simpa using hw)
    rw [e₁]
    have hb : (fun j => if j ∈ hon t then histC C t r T K δ bump Gv (n + 2) j else (fun _ : Party G => ({} : Message G)) j) =
        fun j => if j ∈ hon t then histC C t r T K δ bump Gv (n + 1 + 1) j else {} := rfl
    rw [hb, histUpTo_succ]
    obtain ⟨w', hw', hp', e'⟩ := rounds_law μ s ok hgo hq hδ0 hN hGv hδh hT hD hne k m (n + 1 + 1) w₁ (by omega) (by omega)
      (by simpa using Half.next hne hw₁)
    refine ⟨w', by simpa [show n + (m + 1) = n + 1 + m by omega] using hw', hp'.trans hp₁, ?_⟩
    rw [e', show n + 1 + 1 + m = n + 1 + (m + 1) by omega]
end Laws

theorem worldAt_of {w : World G} (hw : Half C ρ t T γ p v 17 ∅ w) (hp : w.committed = []) : WorldAt C ρ t T γ p v 17 w := by
  have hnd : (hon t).Nodup := sort_nodup _ _
  refine ⟨List.ext_getElem? fun i => ?_, fun _ => hw.table (.inl (by omega)), hp, fun i hi m hm s k hs hie => ?_,
    fun _ => hw.tables1 (.inl (by omega))⟩
  · by_cases hi : i < (hon t).length
    · have hj := hw.runs _ (List.getElem_mem hi)
      rw [show num t (hon t)[i] = i from hnd.idxOf_getElem i hi] at hj
      rw [hj, List.getElem?_map, List.getElem?_eq_getElem hi]
      simp
    · rw [List.getElem?_eq_none (by rw [hw.len]; omega), List.getElem?_eq_none (by simp; omega)]
  · have hs' : afterW C ρ t i (LW γ m) = .send s k := by rw [afterW, ← gotsTo_eq]; exact hs
    exact hw.tags i hi m (by simpa using hm) s k hs' hie

theorem walk17 : Walk17 := by
  intro C G t ρ U μ r T K δ bump Gv δh α k s hG ok hne hnb hcap hN hq hGv hδh hδ0 hT hD hK hgo
  have e0 := starts_law (C := C) (ρ := ρ) (T := T) (γ := γC t r T K δ bump Gv C) (p := pC C t r T K δ bump Gv) (v := δ)
    μ s ok hnb hcap hK (rounds C t r K δh bump Gv k 17 1 fun _ _ => {}) (hon t) 0 World.empty List.drop_zero rfl
  obtain ⟨w', hw', hp', e'⟩ := rounds_law (ρ := ρ) (δh := δh) μ s ok hgo hq hδ0 hN hGv hδh hT hD hne k 17 1
    { (World.empty : World G) with runs := (hon t).map (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 0) }
    le_rfl (by omega) (half_zero ok)
  refine ⟨w', worldAt_of hw' hp', ?_⟩
  rw [hubC, e0, ← histUpTo_one (C := C) (t := t) (r := r) (T := T) (K := K) (δ := δ) (bump := bump) (Gv := Gv), e']
  rfl
end MoulinHelped.Packed.Ablation.Walk
