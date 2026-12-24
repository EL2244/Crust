import ExactSeeds.Robust.Proof.ProgressAccountsOne
/-! Progress: accounts name faulty parties only, and a member that is not blamed has sent true items. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open RobustTools (Quad Claim Checks Affine Lies veil)
open SeedEngine (Meets)
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m : Y.X.Mem} {w w' : Desk Y} {u : Y.G.Sight}
theorem accounts_list (p : Y.G.H → Y.G.Sight → (c : Rg) → Option (Y.G.Elem c) → Prop) (l : List Y.G.H) {b₀ b : Y.G.Blame}
    (P : J.Paused m u w) (cur : ∀ j ∈ l, m.trail j ≠ [] ∧ Current J m j (p j)) (h₀ : b₀.named ∪ b₀.late ⊆ Y.X.C)
    (run : Runs (l.foldlM (fun (b : Y.G.Blame) j => (fun b' : Y.G.Blame => (⟨b.named ∪ b'.named, b.late ∪ b'.late⟩ : Y.G.Blame)) <$>
      account Y.H Y.E Y.X.pk m j (m.items j (p j))) b₀) w b w') :
    Base m w' ∧ Apart ∅ w w' ∧ b.named ∪ b.late ⊆ Y.X.C ∧ b₀.named ∪ b₀.late ⊆ b.named ∪ b.late ∧
      ∀ j ∈ l, j ∉ b.named ∪ b.late → ∀ z ∈ m.trail j, ∀ c i, p j z.u c i → TrueAt w j z c i := by
  induction l generalizing w b₀ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := runs_pure.1 run
    exact ⟨P.base, .refl _ _, h₀, Subset.rfl, nofun⟩
  | cons j l ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨b₁, w₁, r₁, run⟩ := runs_bind.1 run
    obtain ⟨b', r₂, rfl⟩ := runs_map.1 r₁
    obtain ⟨base, a, sub, tr⟩ := account_spec P (cur j List.mem_cons_self).1 (cur j List.mem_cons_self).2 r₂
    have split : (b₀.named ∪ b'.named) ∪ (b₀.late ∪ b'.late) = (b₀.named ∪ b₀.late) ∪ (b'.named ∪ b'.late) := union_union_union_comm ..
    obtain ⟨base', a', sub', grow, tr'⟩ := ih (P.apart a base) (fun i hi => cur i (List.mem_cons_of_mem _ hi))
      (split ▸ union_subset h₀ sub) run
    rw [split] at grow
    refine ⟨base', a.trans a', sub', subset_union_left.trans grow, fun i hi n z hz c e hp => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact tr (fun h => n (grow (mem_union_right _ h))) z hz c e hp
    · exact (tr' i hi n z hz c e hp).apart a
theorem accounts_spec (P : J.Paused m u w) {S : Finset Y.G.H} (p : Y.G.H → Y.G.Sight → (c : Rg) → Option (Y.G.Elem c) → Prop)
    (cur : ∀ j ∈ S, m.trail j ≠ [] ∧ ∀ z ∈ m.trail j, ∀ c i, p j z.u c i → (z.u.seen 0).name = (J.b, 0) ∧ Bears z c i) {b : Y.G.Blame}
    (run : Runs (accountsOf Y.H Y.E Y.X.pk m S fun j => m.items j (p j)) w b w') :
    Base m w' ∧ Apart ∅ w w' ∧ b.named ∪ b.late ⊆ Y.X.C ∧
      ∀ j ∈ S, j ∉ b.named ∪ b.late → ∀ z ∈ m.trail j, ∀ c i, p j z.u c i → TrueAt w j z c i :=
  let ⟨a, b, c, _, d⟩ := accounts_list p S.toList P (fun j hj => cur j (mem_toList.1 hj)) (by simp) run
  ⟨a, b, c, fun j hj => d j (mem_toList.2 hj)⟩
end ExactSeeds.Robust.Proof.Progress
