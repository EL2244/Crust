import MoulinHelped.Witness.PackedControls.WalkCalm
import MoulinHelped.Witness.PackedControls.WalkHub
import MoulinHelped.Witness.PackedControls.WalkMove
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Ablation.Game (stepC)
variable {G : Setup} {C : Copy} {t : Task G} {r : ℕ → Broadcast G} {T : Table G}
  {K : Party G → Party G → PairStreams × PairStreams} {δ : Party G → ℕ → Pair} {bump : ℕ → Party G → Bool → MoulinMajority.Vals} {Gv : Gives G}
  {δh : Party G → ℕ → Pair}

theorem hubAt_true (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) (hGv : GvAlike Gv) (hδ : ∀ j ∈ G.corrupt, δh j = δ j)
    {hb : ℕ → Party G → Message G} {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 18)
    (hhb : ∀ e, 1 ≤ e → e ≤ n → ∀ j ∈ t.parties \ G.corrupt, hb e j = histC C t r T K δ bump Gv e j) :
    hubAt C t r K δh bump Gv hb n = (γC t r T K δ bump Gv C n, fun j => pC C t r T K δ bump Gv n j) := by
  have HB := hub_build C ok hgo hGv hδ hn hhb
  obtain ⟨e1, e2⟩ := HB n le_rfl
  obtain ⟨f1, f2⟩ := HB (n - 1) (by omega)
  have hγ : (buildS t r T K δ bump (saidC t C) Gv n).1 n = γC t r T K δ bump Gv C n :=
    (buildS_fst_le t r T K δ bump _ Gv (m := n) (n := n) le_rfl hn).symm
  have hs : ∀ m, 1 ≤ m → m ≤ n → ∀ j, saidH t C hb (buildS t r T K δ bump (saidC t C) Gv n).1
      (hubBuild C t r K δh bump Gv hb (n - 1)).2 m j =
      saidC t C (buildS t r T K δ bump (saidC t C) Gv n).1 (buildS t r T K δ bump (saidC t C) Gv (n - 1)).2 m j := by
    intro m hm hmn j
    by_cases hj : j ∈ t.parties \ G.corrupt
    · simp only [saidH, if_pos hj]
      rw [hhb m hm hmn j hj]
      simp only [saidC, if_pos (mem_sdiff.1 hj).1]
      refine (said_stage C ok hgo hm (by omega) (by omega) (by omega) _ (fun e he => ?_) (mem_sdiff.1 hj).1).symm
      exact (buildS_fst_le t r T K δ bump _ Gv (m := e) (n := n) (by omega) hn).symm.trans rfl
    · simp only [saidH, if_neg hj, saidC]
      split_ifs with ho
      · rw [f2 j (by by_contra hc; exact hj (mem_sdiff.2 ⟨ho, hc⟩))]
      · rfl
  refine Prod.ext ?_ (funext fun j => ?_)
  · show (hubBuild C t r K δh bump Gv hb n).1 n = _
    rw [e1, hγ]
  · show (⟨_, fun b i => if n ≠ 1 ∧ i = j then dueS (saidH t C hb) Gv (hubBuild C t r K δh bump Gv hb n).1
      (hubBuild C t r K δh bump Gv hb (n - 1)).2 n b j + bump n j b else 0, ∅⟩ : Private G) = pC C t r T K δ bump Gv n j
    simp only [pC, e1]
    congr 1
    funext b i
    by_cases hc : n ≠ 1 ∧ i = j
    · rw [if_pos hc, if_pos hc]
      congr 1
      unfold dueS
      rw [show saidH t C hb (buildS t r T K δ bump (saidC t C) Gv n).1 (hubBuild C t r K δh bump Gv hb (n - 1)).2 n =
          saidC t C (buildS t r T K δ bump (saidC t C) Gv n).1 (buildS t r T K δ bump (saidC t C) Gv (n - 1)).2 n from
        funext (hs n h1 le_rfl)]
      refine congrFun (congrFun (hGv _ _ n _ (by omega) fun m hm hmn => ?_) b) j
      simp only [pastS]
      interval_cases m <;> simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ] <;>
        congr 2 <;> funext j' <;> exact hs _ (by omega) (by omega) j'
    · rw [if_neg hc, if_neg hc]

theorem lawWith_ask_pure {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {x : Q}
    {k : R x → Prog Q R β} {z : σ} {y : R x} {z' : σ} (hx : h x z = PMF.pure (y, z')) :
    lawWith h (.ask x k) z = lawWith h (k y) z' := by
  simp only [lawWith, hx, PMF.pure_bind]

theorem γC_nonces {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 18) : (γC t r T K δ bump Gv C n).nonces = (r n).nonces := by
  rw [γC, buildS_fst_le t r T K δ bump _ Gv (m := n) (n := n) le_rfl hn]
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [buildS_fst_new]; rfl

theorem honestP : HonestP (pC C t r T K δ bump Gv) :=
  ⟨fun _ _ => rfl, fun n j i hi => by simp [pC, hi]⟩

variable {ρ : Task G → Plan} {U : Above G} (μ : Mode G (Laws U)) (s : U.σ)
theorem round_law (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) (hq : Quiet r)
    (hδ0 : ∀ j ∈ hon t, j ∉ t.rounders → δ j = 0) (hN : Names t r)
    (hT : ∀ w', w'.tables = [] → μ.table w' = pure T)
    (hD : ∀ w' (b : PrepRun G), b.party ∈ t.rounders → ¬ Ablation.Game.DrewSeat b.party w' → μ.dither w' b = pure (δ b.party))
    {n : ℕ} (hn : n < 17) {α : Type} (k : (Party G → Message G) → Prog (Move G) Move.Reply α) (l : List (Party G)) :
    ∀ (c : ℕ) (w : World G) (b : Party G → Message G), (hon t).drop c = l →
      Half C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ n ((hon t).take c).toFinset w →
      ∃ w', Half C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ n (hon t).toFinset w' ∧ w'.committed = w.committed ∧
        lawWith (stepC C.mem true ρ μ)
          (repliesTo (γC t r T K δ bump Gv C (n + 1), fun j => pC C t r T K δ bump Gv (n + 1) j) k c l b) (w, s) =
        lawWith (stepC C.mem true ρ μ) (k fun j => if j ∈ l then histC C t r T K δ bump Gv (n + 2) j else b j) (w', s) := by
  induction l with
  | nil =>
    intro c w b hl hw
    have hc : (hon t).length ≤ c := List.drop_eq_nil_iff.1 hl
    refine ⟨w, by rwa [List.take_of_length_le hc] at hw, rfl, ?_⟩
    simp only [repliesTo, List.not_mem_nil, if_false]
  | cons j l ih =>
    intro c w b hl hw
    have hnd : (hon t).Nodup := sort_nodup _ _
    have hcl : c < (hon t).length := by
      by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hl; cases hl
    rw [List.drop_eq_getElem_cons hcl] at hl
    obtain ⟨hj_eq, hl'⟩ := List.cons.inj hl
    have hj : j ∈ hon t := hj_eq ▸ List.getElem_mem hcl
    have hnum : num t j = c := by rw [← hj_eq]; exact hnd.idxOf_getElem c hcl
    have hjl : j ∉ l := by
      have := hnd.sublist (List.drop_sublist c _)
      rw [List.drop_eq_getElem_cons hcl, hj_eq, hl'] at this
      exact (List.nodup_cons.1 this).1
    have hjD : j ∉ ((hon t).take c).toFinset := by
      rw [List.mem_toFinset]; intro hm
      have := List.disjoint_take_drop hnd (le_refl c)
      rw [List.drop_eq_getElem_cons hcl, hj_eq] at this
      exact this hm List.mem_cons_self
    obtain ⟨kf, hf⟩ := after_true (ρ := ρ) ok hgo hq (n := n + 1) (by omega) j
    have h0 : n = 0 → (γC t r T K δ bump Gv C 1).nonces j = .inl (num t j) ∧
        ∀ j' i, (γC t r T K δ bump Gv C 1).nonces j' = .inl i → i < w.runs.length := by
      intro _
      rw [γC_nonces le_rfl (by omega)]
      refine ⟨by rw [hN j, if_pos hj]; rfl, fun j' i hi => ?_⟩
      rw [hN j'] at hi
      split_ifs at hi with hj'
      · cases hi; rw [hw.len]; exact List.idxOf_lt_length_iff.2 hj'
    obtain ⟨b', w₁, hst, hb', hw₁, -, hpass, -⟩ := step_half μ s honestP (N := 18) (n := n) (by omega)
      (calm_true ok hgo hq hδ0) hw hj hjD h0 hT (fun w' a has hdr hr => has ▸ hD w' a (has ▸ hr) (has ▸ hdr)) hf
    rw [hnum] at hst
    have hb'' : b' = histC C t r T K δ bump Gv (n + 2) j := by rw [hb', body_true ρ T ok hgo hδ0 hj (by omega)]
    have e : ((hon t).take (c + 1)).toFinset = insert j ((hon t).take c).toFinset := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcl, hj_eq]
      ext i; simp [or_comm]
    obtain ⟨w', hw', hp', hlaw⟩ := ih (c + 1) w₁ (Function.update b j b') hl' (e ▸ hw₁)
    refine ⟨w', hw', hp'.trans hpass, ?_⟩
    rw [repliesTo, lawWith_ask_pure _ hst]
    simp only [bodyOf]
    rw [hlaw]
    congr 2
    funext j'
    by_cases hjj : j' = j
    · subst hjj; simp [hjl, hb'']
    · simp [hjj]
end MoulinHelped.Packed.Ablation.Walk
