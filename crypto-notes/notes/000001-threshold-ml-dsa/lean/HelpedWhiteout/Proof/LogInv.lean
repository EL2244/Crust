import HelpedWhiteout.Proof.Base
/-! # What holds of the record of the sessions under any code -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function
variable {G : Setting} {Q σ : Type} {R : Q → Type}

structure Log.Inv (L : Log G) : Prop where
  shapes : ∀ β ∈ L.shapes, L.Fits β
  lent : L.lent.Nodup ∧ ∀ x ∈ L.lent, ∃ β ∈ L.shapes, β.rid = x.1 ∧ x.2.2 ∈ (β.M \ β.S) \ G.C
  token : ∀ x t, L.token x = some t → ∃ β ∈ L.shapes, β.rid = x.1 ∧ x.2.2 ∈ β.S \ G.C ∧ (t.spent → t.bound ≠ none) ∧
    (t.bound = none → ∀ β' rq, (x.2.2, β', rq) ∈ L.bound → x ≠ (rq.rid, rq.k, x.2.2)) ∧
    ∀ rq, t.bound = some rq → x = (rq.rid, rq.k, x.2.2) ∧ t.sent.1 = rq.L x.2.2 ∧ (x.2.2, β, rq) ∈ L.bound
  bound : L.bound.Nodup ∧ ∀ i β rq, (i, β, rq) ∈ L.bound → β ∈ L.shapes ∧ β.rid = rq.rid ∧ i ∈ β.S \ G.C ∧
    (∃ t, L.token (rq.rid, rq.k, i) = some t ∧ t.bound = some rq) ∧ ∀ j ∈ (β.M \ β.S) \ G.C, (rq.rid, rq.k, j) ∈ L.lent
  charged : ∀ x ∈ L.charged, ∃ i t, L.token (x.1.rid, x.1.k, i) = some t ∧ t.bound = some x.1 ∧ t.spent
theorem Log.Inv.empty : (Log.empty : Log G).Inv := by
  constructor <;> simp [Log.empty]
theorem step_inv (c : Code G σ R) (x : Call G) (s : Log G × σ) (h : s.1.Inv) : Leaves (fun r => r.2.1.Inv) (step c x s) := by
  obtain ⟨L, s⟩ := s
  dsimp only at h
  have fits {β : Shape G} (f : L.Fits β) : ∀ β' ∈ β :: L.shapes, #β'.M = G.m ∧ G.T ≤ #β'.S ∧ β'.S ⊆ β'.M ∧
      ∀ β'' ∈ β :: L.shapes, β''.rid = β'.rid → β'' = β' := by
    intro β' m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨f.1, f.2.1, f.2.2.1, fun b e => (List.mem_cons.1 e).elim (fun e _ => e) (f.2.2.2 b)⟩
    · obtain ⟨a, b, c, d⟩ := h.shapes β' m
      exact ⟨a, b, c, fun b e => (List.mem_cons.1 e).elim (fun e r => e ▸ (f.2.2.2 β' m (e ▸ r.symm)).symm) (d b)⟩
  cases x with
  | h y => exact leaves_map _ fun _ => h
  | com x sd => exact leaves_map _ fun _ => h
  | lend j β k =>
    simp only [step]; split_ifs with t
    swap; · exact h
    refine leaves_map _ fun r => ⟨fits t.1, ⟨List.nodup_cons.2 ⟨t.2.2, h.lent.1⟩, fun x m => ?_⟩, fun x u e => ?_,
      ⟨h.bound.1, fun i β' rq m => ?_⟩, h.charged⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨β, List.mem_cons_self, rfl, t.2.1⟩
      · obtain ⟨b, b1, b2⟩ := h.lent.2 x m; exact ⟨b, List.mem_cons_of_mem _ b1, b2⟩
    · obtain ⟨b, b1, b2⟩ := h.token x u e; exact ⟨b, List.mem_cons_of_mem _ b1, b2⟩
    · obtain ⟨a, b, c, d, e⟩ := h.bound.2 i β' rq m
      exact ⟨List.mem_cons_of_mem _ a, b, c, d, fun j m => List.mem_cons_of_mem _ (e j m)⟩
  | commit i β k =>
    simp only [step]; split_ifs with t
    swap; · exact h
    refine leaves_map _ fun r => ⟨fits t.1, ⟨h.lent.1, fun x m => ?_⟩, fun x u e => ?_, ⟨h.bound.1, fun j β' rq m => ?_⟩, fun x m => ?_⟩
    · obtain ⟨b, b1, b2⟩ := h.lent.2 x m; exact ⟨b, List.mem_cons_of_mem _ b1, b2⟩
    · by_cases c : x = (β.rid, k, i)
      · subst c
        simp only [Log.put, update_self, Option.some.injEq] at e; subst e
        refine ⟨β, List.mem_cons_self, rfl, t.2.1, by simp, fun _ β' rq m c => ?_, by simp⟩
        obtain ⟨-, -, -, ⟨u, d, -⟩, -⟩ := h.bound.2 _ β' rq m
        rw [← c, t.2.2] at d; cases d
      · simp only [Log.put, update_of_ne c] at e
        obtain ⟨b, b1, b2⟩ := h.token x u e; exact ⟨b, List.mem_cons_of_mem _ b1, b2⟩
    · obtain ⟨a, b, c, ⟨u, d, d'⟩, e⟩ := h.bound.2 j β' rq m
      refine ⟨List.mem_cons_of_mem _ a, b, c, ⟨u, ?_, d'⟩, e⟩
      simp only [Log.put]; rwa [update_of_ne fun c => by rw [c, t.2.2] at d; cases d]
    · obtain ⟨j, u, d, d'⟩ := h.charged x m
      refine ⟨j, u, ?_, d'⟩
      simp only [Log.put]; rwa [update_of_ne fun c => by rw [c, t.2.2] at d; cases d]
  | bind i β rq =>
    simp only [step]
    rcases e₀ : L.token (rq.rid, rq.k, i) with _ | u₀
    · exact h
    simp only [Option.elim]; split_ifs with t
    swap; · exact h
    obtain ⟨b₀, c1, c2, c3, c4, c5, -⟩ := h.token _ u₀ e₀
    obtain rfl : b₀ = β := t.1.2.2.2 b₀ c1 (c2.trans t.2.1.symm)
    have other {x u} (d : L.token x = some u) (d' : u.bound ≠ none) : x ≠ (rq.rid, rq.k, i) := fun c => by
      rw [c, e₀] at d; cases d; exact d' t.2.2.1
    refine leaves_map _ fun r => ⟨h.shapes, h.lent, fun x u e => ?_,
      ⟨List.nodup_cons.2 ⟨fun m => c5 t.2.2.1 _ _ m rfl, h.bound.1⟩, fun j β' rq' m => ?_⟩, fun x m => ?_⟩
    · by_cases c : x = (rq.rid, rq.k, i)
      · subst c
        simp only [Log.put, update_self, Option.some.injEq] at e; subst e
        refine ⟨b₀, c1, c2, c3, by simp, by simp, fun rq' e => ?_⟩
        cases e; exact ⟨rfl, t.2.2.2.1, List.mem_cons_self⟩
      · simp only [Log.put, update_of_ne c] at e
        obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := h.token x u e
        refine ⟨b, b1, b2, b3, b4, fun n β' rq' m => ?_, fun rq' e => ⟨(b6 rq' e).1, (b6 rq' e).2.1, List.mem_cons_of_mem _ (b6 rq' e).2.2⟩⟩
        rcases List.mem_cons.1 m with m | m
        · obtain ⟨m1, m2⟩ := Prod.mk.inj m; obtain ⟨-, rfl⟩ := Prod.mk.inj m2; rwa [m1]
        · exact b5 n β' rq' m
    · rcases List.mem_cons.1 m with m | m
      · cases m; exact ⟨c1, t.2.1, c3, ⟨_, update_self .., rfl⟩, t.2.2.2.2⟩
      · obtain ⟨a, b, c, ⟨u, d, d'⟩, e⟩ := h.bound.2 j β' rq' m
        refine ⟨a, b, c, ⟨u, ?_, d'⟩, e⟩
        simp only [Log.put]; rwa [update_of_ne (other d (by simp [d']))]
    · obtain ⟨j, u, d, d'⟩ := h.charged x m
      refine ⟨j, u, ?_, d'⟩
      simp only [Log.put]; rwa [update_of_ne (other d (by simp [d'.1]))]
  | answer i β k sd =>
    simp only [step]
    rcases e₀ : L.token (β.rid, k, i) with _ | u₀
    · exact h
    simp only [Option.elim]
    rcases e₁ : u₀.bound with _ | rq
    · exact h
    dsimp only; split_ifs with t
    swap; · exact h
    obtain ⟨b₀, c1, c2, c3, -, -, c6⟩ := h.token _ u₀ e₀
    have keep {x u rq'} (d : L.token x = some u) (d' : u.bound = some rq') : ∃ u', update L.token (β.rid, k, i)
        (some ⟨u₀.sent, some rq, true⟩) x = some u' ∧ u'.bound = some rq' ∧ (u.spent → u'.spent) := by
      by_cases c : x = (β.rid, k, i)
      · subst c; rw [e₀] at d; cases d; exact ⟨_, update_self .., e₁.symm.trans d', fun _ => rfl⟩
      · exact ⟨u, (update_of_ne c ..).trans d, d', id⟩
    refine leaves_map _ fun r => ⟨h.shapes, h.lent, fun x u e => ?_, ⟨h.bound.1, fun j β' rq' m => ?_⟩, fun x m => ?_⟩
    · by_cases c : x = (β.rid, k, i)
      · subst c
        simp only [Log.put, update_self, Option.some.injEq] at e; subst e
        exact ⟨b₀, c1, c2, c3, by simp, by simp, fun rq' e => c6 rq' (e₁.trans e)⟩
      · simp only [Log.put, update_of_ne c] at e; exact h.token x u e
    · obtain ⟨a, b, c, ⟨u, d, d'⟩, e⟩ := h.bound.2 j β' rq' m
      obtain ⟨u', x1, x2, -⟩ := keep d d'
      exact ⟨a, b, c, ⟨u', x1, x2⟩, e⟩
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨o, -, rfl⟩ := List.mem_map.1 m
        refine ⟨i, ⟨u₀.sent, some rq, true⟩, ?_, rfl, rfl⟩
        have := (c6 rq e₁).1
        dsimp only at this ⊢; rw [← this]; exact update_self ..
      · obtain ⟨j, u, d, d', d''⟩ := h.charged x m
        obtain ⟨u', x1, x2, x3⟩ := keep d d'
        exact ⟨j, u', x1, x2, x3 d''⟩
end HelpedWhiteout.Sessions
