import LargeTables.Statement.Engine.Wedge

/-! # A program on deals -/
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical

section
variable {H W Val : Type} [AddCommGroup W] [AddCommGroup Val] {d : Deal H W Val} {code : AddSubgroup (H → W)} {chosen : (H → W) →+ Val} {g f : ℕ}
  (s : d.Sound code chosen g f)
include s
theorem Sound.draft_zero (j : H) : d.draft j 0 0 = 0 := by
  have := (s.adds 0 0 0 0).1 j
  simpa using this
theorem Sound.list_zero : d.list 0 0 = 0 := by
  have := (s.adds 0 0 0 0).2
  simpa using this
theorem Sound.list_sub (u u' v v') : d.list (u - u') (v - v') = d.list u v - d.list u' v' := by
  have := (s.adds (u - u') u' (v - v') v').2
  simp only [sub_add_cancel] at this
  rw [this]; abel
end

theorem dealtOnGroups : DealtOnGroups := by
  intro G D₀ P g all₀
  refine ⟨fun C' card onto a d δ zero words => ?_, fun a j u hu => ?_, fun inj => Classical.axiom_of_choice (r := fun a (fix : (G.H → G.Listed) → G.H → G.Drafts) =>
    ∀ u (x : G.H → G.Priv), P.Words (fun j => P.draft a j (u, x j) - fix (fun l => P.list a l (u, x l)) j) x) fun a => ?_⟩ <;>
    obtain ⟨serves, apart, codes, sound⟩ := all₀ a
  on_goal 1 => replace onto := onto a
  on_goal 3 => replace inj := inj a
  all_goals clear all₀; generalize D₀ a = D at *
  · obtain ⟨y, hy, agree⟩ := codes.1 C' d δ (fun j hj => (zero j hj).1) words
    have each (i) := onto i (y i) (fun c => D.value i c.1 c.2 (δ ((D.part i).deal c.1).dealer))
      (fun c hc => (congrArg _ (zero _ hc).2).trans (map_zero _)) (fun r => (hy i r).1) fun r => (hy i r).2
    choose x hx mix using each
    have one (i) (n : (D.part i).D) : ∃ s : Finset G.H → ((D.part i).deal n).X, (∀ B, ¬ Disjoint B C' → s B = 0) ∧
        ((D.part i).deal n).list s (fun c => D.value i n c (δ ((D.part i).deal n).dealer)) = 0 ∧
        ∀ j c, ((D.part i).deal n).draft j s (fun c => D.value i n c (δ ((D.part i).deal n).dealer)) c = x i ⟨n, c⟩ j := by
      by_cases h : ((D.part i).deal n).dealer ∈ C'
      · have e : (fun c => D.value i n c (δ ((D.part i).deal n).dealer)) = 0 := funext fun c => by rw [(zero _ h).2, map_zero]; rfl
        refine ⟨0, fun _ _ => rfl, by rw [e]; exact Sound.list_zero (sound i n), fun j c => ?_⟩
        rw [e, Sound.draft_zero (sound i n), (hx i ⟨n, c⟩).2.2 h]; rfl
      · have e : (fun c => D.value i n c (δ ((D.part i).deal n).dealer)) = fun c => (D.part i).chosen (x i ⟨n, c⟩) :=
          funext fun c => (hx i ⟨n, c⟩).2.1.symm
        rw [e]
        exact (sound i n).hides C' (fun c => x i ⟨n, c⟩) card h fun c => (hx i ⟨n, c⟩).1
    choose s hs hl hd using one
    have pick (k : G.Key) : ∃ a : G.St, (¬ Disjoint (G.members k) C' → a = 0) ∧
        ∀ B, B.Nonempty → #B ≤ g → D.key B = k → ∀ i n, D.read i n B a = s i n B := by
      by_cases h : ∃ B, B.Nonempty ∧ #B ≤ g ∧ D.key B = k
      · obtain ⟨B, b₁, b₂, rfl⟩ := h
        have same (B') (c₁ : B'.Nonempty) (c₂ : #B' ≤ g) (e : D.key B' = D.key B) : B' = B := by
          rw [← (apart B' c₁ c₂).1, e, (apart B b₁ b₂).1]
        by_cases hB : Disjoint B C'
        · obtain ⟨a, ha⟩ := (apart B b₁ b₂).2 fun i n => s i n B
          exact ⟨a, fun h => absurd ((apart B b₁ b₂).1.symm ▸ hB) h, fun B' c₁ c₂ e => same B' c₁ c₂ e ▸ ha⟩
        · exact ⟨0, fun _ => rfl, fun B' c₁ c₂ e i n => by rw [same B' c₁ c₂ e, map_zero, hs i n B hB]⟩
      · exact ⟨0, fun _ => rfl, fun B c₁ c₂ e => absurd ⟨B, c₁, c₂, e⟩ h⟩
    choose u hu hu' using pick
    have alike (i n j) : ((D.part i).deal n).Alike g j (D.streams u i n) (s i n) := fun B hj hB => hu' _ B ⟨j, hj⟩ hB rfl i n
    refine ⟨u, hu, fun j => ?_⟩
    have own (i n) := (sound i n).own j _ _ (D.value i n · (δ j)) (fun c => D.value i n c (δ ((D.part i).deal n).dealer)) (alike i n j)
      fun e => by rw [← e]
    rw [(serves j u (δ j)).1, (serves j u (δ j)).2]
    constructor
    · rw [← map_zero D.pack]
      refine congrArg _ (funext fun i => funext fun n => ?_)
      simp only [Setting.Grouped.lists]
      split_ifs with e
      · rw [(own i n).2 e.symm, hl]; rfl
      · rfl
    · convert agree j using 3 with i
      funext r
      have := congrFun (mix i r) j
      simp only [Finset.sum_apply, Pi.smul_apply] at this
      rw [this]
      exact sum_congr rfl fun c _ => by rw [(own i c.1).1, hd]; rfl
  · have alike (i n) : ((D.part i).deal n).Alike g j (D.streams u i n) 0 := fun B hj hB => by
      simp only [Setting.Grouped.streams]
      rw [hu _ (by rw [(apart B ⟨j, hj⟩ hB).1]; exact hj), map_zero]; rfl
    have own (i n) := (sound i n).own j _ _ (D.value i n · 0) 0 (alike i n) fun _ => funext fun c => map_zero _
    rw [(serves j u 0).1, (serves j u 0).2]
    constructor
    · rw [← map_zero D.place]
      refine congrArg _ (funext fun i => funext fun r => sum_eq_zero fun c _ => ?_)
      rw [(own i c.1).1, Sound.draft_zero (sound i c.1)]; simp
    · rw [← map_zero D.pack]
      refine congrArg _ (funext fun i => funext fun n => ?_)
      simp only [Setting.Grouped.lists]
      split_ifs with e
      · rw [(own i n).2 e.symm, Sound.list_zero (sound i n)]; rfl
      · rfl
  · have back (l) (z z' : G.Streams × G.Priv) (h : P.list a l z = P.list a l z') (i n) : D.lists l z.1 z.2 i n = D.lists l z'.1 z'.2 i n := by
      have e := congrFun (congrFun (inj l (z - z').1 (z - z').2 (by rw [Prod.mk.eta, map_sub, h, sub_self])) i) n
      simp only [Setting.Grouped.lists] at e ⊢
      split_ifs at e ⊢
      · rw [← sub_eq_zero, ← Sound.list_sub (sound i n)]
        refine Eq.trans ?_ e
        congr 1
        · funext B; simp [Setting.Grouped.streams]
        · funext c; simp
      · rfl
    refine ⟨fun lists j => D.place fun i r => ∑ c, (D.part i).mix r c • (let l := ((D.part i).deal c.1).dealer; let z := invFun (P.list a l) (lists l)
      ((D.part i).deal c.1).fix (D.lists l z.1 z.2 i c.1) j c.2), fun u x => ?_⟩
    let v (i) (n : (D.part i).D) (c) := D.value i n c (x ((D.part i).deal n).dealer)
    let y (i) (c : (n : (D.part i).D) × ((D.part i).deal n).Col) (j) := ((D.part i).deal c.1).draft j (D.streams u i c.1) (v i c.1) c.2 -
      ((D.part i).deal c.1).fix (((D.part i).deal c.1).list (D.streams u i c.1) (v i c.1)) j c.2
    have fits (i c) : y i c ∈ (D.part i).code ∧ (D.part i).chosen (y i c) = v i c.1 c.2 := (sound i c.1).fits _ _ c.2
    convert codes.2 (fun i r => ∑ c, (D.part i).mix r c • y i c) x (fun i r => ⟨sum_mem fun c _ => zsmul_mem (fits i c).1 _,
      by simp only [map_sum, map_zsmul, (fits i _).2, v]⟩) using 2 with j
    rw [(serves j u (x j)).2, ← map_sub]
    refine congrArg _ (funext fun i => funext fun r => ?_)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, ← sum_sub_distrib, ← smul_sub]
    refine sum_congr rfl fun c _ => congrArg _ ?_
    rw [back _ _ (u, x _) (invFun_eq ⟨_, rfl⟩), ((sound i c.1).own j _ _ _ (v i c.1) (fun _ _ _ => rfl) fun e => by rw [e]).1]
    simp only [Setting.Grouped.lists, if_true, y, v]

end LargeTables.Proof
