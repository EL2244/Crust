import Model.AR.FrC
namespace E2E.AR.Fr
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist Prog
variable {K : Kem1}

theorem unif_big : Dist.unif (univ Big) = unifT Big := rfl
attribute [local irreducible] unifT
def back : Sl → Om → Big → Big
  | .p k l a b, ω, z => (z.1, fun n => ω.1 (k, l, a, b, n), z.2.2)
  | .q k l a b, ω, z => (z.1, z.2.1, fun n => ω.2.1 (k, l, a, b, n), z.2.2.2)
  | .b i c, ω, z => (z.1, z.2.1, z.2.2.1, fun n => ω.2.2 (i, c, n))
theorem put_back (s : Sl) (z : Big) (ω : Om) : put s (back s ω z) (put s z ω) = ω ∧ back s (put s z ω) (back s ω z) = z := by
  obtain ⟨w1, w2, w3⟩ := ω; obtain ⟨z1, z2, z3, z4⟩ := z
  cases s with
  | p k l a b =>
    refine ⟨Prod.ext (funext fun x => ?_) rfl, Prod.ext rfl (Prod.ext (funext fun n => ?_) rfl)⟩
    · obtain ⟨x1, x2, x3, x4, x5⟩ := x
      simp only [put, back]; split
      · rename_i e; cases e; rfl
      · rfl
    · simp [put, back]
  | q k l a b =>
    refine ⟨Prod.ext rfl (Prod.ext (funext fun x => ?_) rfl), Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun n => ?_) rfl))⟩
    · obtain ⟨x1, x2, x3, x4, x5⟩ := x
      simp only [put, back]; split
      · rename_i e; cases e; rfl
      · rfl
    · simp [put, back]
  | b i c =>
    refine ⟨Prod.ext rfl (Prod.ext rfl (funext fun x => ?_)), Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun n => ?_)))⟩
    · obtain ⟨x1, x2, x3⟩ := x
      simp only [put, back]; split
      · rename_i e; cases e; rfl
      · rfl
    · simp [put, back]
theorem blank_back (s : Sl) (ω : Om) (z : Big) : blank s (back s ω z) = blank s z := by cases s <;> rfl
theorem put_one (s : Sl) (H : Om → Big → Rat) : (unifT Big).E (fun z => (unifT Om).E fun c => H (put s z c) (blank s z)) =
    (unifT Big).E fun z => (unifT Om).E fun c => H c (blank s z) := by
  rw [E_comm, E_comm (unifT Big), swap2 (β := Big) (fun x => (put s x.2 x.1, back s x.1 x.2))
    (fun x => Prod.ext (put_back s x.2 x.1).1 (put_back s x.2 x.1).2) fun c z => H c (blank s z)]
  simp only [blank_back]
theorem put_all (l : List (GK K × Sl)) (H : Om → List (GK K × Big) → Rat) : (iid (unifT Big) l.length).E (fun zs => (unifT Om).E fun c =>
    H (((l.map (·.2)).zip zs).foldr (fun e ω => put e.1 e.2 ω) c) ((l.zip zs).map fun e => (e.1.1, blank e.1.2 e.2))) =
      (iid (unifT Big) l.length).E fun zs => (unifT Om).E fun c => H c ((l.zip zs).map fun e => (e.1.1, blank e.1.2 e.2)) := by
  induction l generalizing H with
  | nil => simp only [List.map_nil, List.zip_nil_left, List.foldr_nil]
  | cons s l ih =>
    simp only [List.length_cons, iid, E_bind, E_map, List.map_cons, List.zip_cons_cons, List.foldr_cons]
    rw [E_congr _ fun z => ih fun ω r => H (put s.2 z ω) ((s.1, blank s.2 z) :: r), E_comm, E_comm (unifT Big)]
    exact E_congr _ fun zs => put_one s.2 fun ω b => H ω ((s.1, b) :: (l.zip zs).map fun e => (e.1.1, blank e.1.2 e.2))
theorem asks_new {α : Type} (ks : List (GK K)) (nd : ks.Nodup) (Γ : GT K) (h : ∀ k ∈ ks, look Γ k = none) (f : List Big → GP K α)
    (g : α × GT K → Rat) (B : List Big → Rat)
    (hB : ∀ zs Γ', (∀ k, k ∉ ks → look Γ' k = look Γ k) → ((f zs).run lzG Γ').E g ≤ B zs) :
    (((asks ks).bind f).run lzG Γ).E g ≤ (iid (unifT Big) ks.length).E B := by
  induction ks generalizing Γ f B with
  | nil => simpa [iid, asks, Prog.bind] using hB [] Γ fun _ _ => rfl
  | cons k l ih =>
    rw [List.nodup_cons] at nd
    simp only [asks, Prog.bind, run, E_bind, List.length_cons, iid, E_map]
    rw [E_lazy_none (h k (List.mem_cons_self ..)), unif_big]
    refine E_mono _ fun z => ?_
    have e : ∀ Γ', ((((asks l).map (z :: ·)).bind f).run lzG Γ').E g = (((asks l).bind fun zs => f (z :: zs)).run lzG Γ').E g := fun Γ' => by
      rw [E_run_bind, E_run_map, E_run_bind]
    rw [e]
    refine ih nd.2 _ (fun k' hk => ?_) _ _ fun zs Γ' hΓ => hB _ Γ' fun k' hk => ?_
    · have : k ≠ k' := fun x => nd.1 (x ▸ hk)
      simp only [look, if_neg this]; exact h k' (List.mem_cons_of_mem _ hk)
    · rw [hΓ k' fun x => hk (List.mem_cons_of_mem _ x)]
      have : k ≠ k' := fun x => hk (x ▸ List.mem_cons_self ..)
      simp only [look, if_neg this]

def Alike (used known : List (GK K)) (Γ Γ' : GT K) : Prop :=
  (∀ k, readable k = true ∨ k ∈ known → look Γ k = look Γ' k) ∧
    ∀ k, readable k = false → k ∉ known → look Γ' k = none ∧ (k ∉ used → look Γ k = none)
end E2E.AR.Fr
