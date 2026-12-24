import Gyre.Adaptive.Proof.Solve
import Gyre.Adaptive.Proof.StepZero
/-! # The system at each fall has a solution -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g N : ℕ} {π : Record p} {ω₀ ω₁ ω₂ : Coins p}
  {F : Finset (Party p)} {t t' s₁ : State p} {Λ l r : List (Fall p)} {x : Fall p}

/-- The fall `x` came after the falls `l`, at the real state `t'`. -/
structure At (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) (ω : Coins p) (F : Finset (Party p)) (l : List (Fall p)) (x : Fall p)
    (t' s₁ : State p) : Prop where
  reached : Reached Γ H E ω (fell l) t'
  later : Later Γ H E ω F t' s₁
  state : x.2.1 = blank t'
  aim : x.2.2 = cut g t' (values Γ H E ω)
theorem least_spec {P : (Fin p.procs → Rows p Fq) → Prop} (h : ∃ U, P U) : P (least P) := by
  rw [least, if_pos h]
  exact (epsilon_spec (p := fun U => P U ∧ ∀ U', P U' → _ ≤ _) (Set.exists_min_image {U | P U} _ (Set.toFinite _) h)).1
theorem Bound.sub (h : Bound F) {F' : Finset (Party p)} (e : F' ⊆ F) : Bound F' := ⟨h.ok, h.none, (card_le_card e).trans h.card⟩
theorem Final.spent (G : Γ.Good) (hp : Bound F) (Z : Final Γ H E g N F π ω₁ t s₁) {sid : Sid p} :
    Spent g s₁ sid ↔ ∃ b ∈ π.batches, b.sid = sid := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨V, k, h1⟩, h2⟩ := spent_iff.1 h
    exact Z.first_in_record h1 h2
  rintro ⟨b, hb, rfl⟩
  refine spent_iff.2 ⟨(Z.batch G hp hb).2.1, ?_⟩
  rcases List.mem_cons.1 hb with rfl | hb
  · obtain ⟨M, hM, e⟩ := Z.key_sid
    exact .inl (by rw [e]; exact ⟨rfl, hM⟩)
  · rw [← Z.record] at hb
    obtain ⟨sid, h1, rfl⟩ := List.mem_map.1 hb
    obtain ⟨y, h2, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 h1)
    have : Engine.Signs g s₁ y.1 := by simpa using (List.mem_filter.1 h2).2
    exact .inr this
/-- The process of a dealer that never falls made the header of the record. -/
theorem Final.header (G : Γ.Good) (hp : Bound F) (Z : Final Γ H E g N F π ω₁ t s₁) {b : Used p} (hb : b ∈ π.batches) {D h V i n}
    (e : b.view = .dealt D h :: V) (d : Deals F b i n) : ∃ y k, s₁.procs[n]? = some y ∧ y.party = i ∧ y.task = b.sid.1 ∧
      y.members = some b.sid.2 ∧ y.own = some k ∧ h i = some k := by
  obtain ⟨D₁, h₁, V₁, e₁, hi, hC, hm⟩ := d
  rw [e] at e₁; cases e₁
  obtain ⟨-, -, ⟨j, x, hx, hV⟩, -⟩ := Z.batch G hp hb
  obtain ⟨D', h', U', e₂, -, -, ht⟩ := Z.basic.tested b.sid j x hx (by rintro e'; rw [e, e'] at hV; simp at hV)
  rw [e, e₂] at hV
  obtain ⟨e₃, -⟩ := List.cons_prefix_cons.1 hV
  cases e₃
  have := ht i
  rw [if_pos hi] at this
  obtain ⟨-, k, hk, ⟨a, -⟩ | ⟨⟨y, hy, o⟩, -⟩⟩ := this
  · exact absurd a hC
  obtain ⟨m, hm', a, b, c, d⟩ := member_spec hy
  rw [hm] at hm'; cases hm'
  exact ⟨y, k, a, b, c, d, o, hk⟩
variable (G : Γ.Good) (hp : Bound F) (Z : Final Γ H E g N F π ω₁ t s₁) {k : KeyDraw} {δ : Fin N → G.Draw}
include hp Z
theorem Final.zero (L : Linked G H E F π ω₁ ω₂ k δ) {sid j y V} (hy : s₁.member sid j = some y) (hV : V <+: y.view)
    (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4)
    (h : (skeleton Γ H E sid V).2 = false ∨ ¬ Spent g s₁ sid ∧ ∃ k, (sid, V, k) ∈ s₁.first) :
    values Γ H E ω₁ sid V = values Γ H E ω₂ sid V := by
  rcases h with h | ⟨h, k₀, hf⟩
  · exact open_zero G hp Z L hy hV h hk
  have h₀ : V ≠ [] := by rintro rfl; simp [skeleton, Plan.front] at hk
  have := Z.sharing_same G hp L (fun b hb e => h ((Z.spent G hp).2 ⟨b, hb, e⟩)) (fun name w B e e' => h (spent_iff.2 ⟨⟨V, k₀, hf⟩, .inr ?_⟩))
    hy h₀ (head_of_prefix hV h₀)
  · simp only [values, held, this]
  · obtain ⟨M, hM, e₂⟩ := Z.key_sid
    exact ⟨name, w, B, e, by rw [hM, e', e₂]⟩
theorem solved (e : fell (l ++ r) = F) (L : Linked G H E F π ω₁ (innerAt Γ H E g ω₀ (l ++ r)).coins k δ)
    (A : At Γ H E g ω₁ F l x t' s₁) : Solves Γ H E g (cut g t' (values Γ H E ω₁)) (fell l) (innerAt Γ H E g ω₀ l).coins (blank t')
      (solution Γ H E g (innerAt Γ H E g ω₀ l) x) := by
  have sub : fell l ⊆ F := e ▸ fell_mono l r
  have B := A.reached.basic (hp.sub sub) (skel_of_natural natural G)
  have ex := A.later.extends
  obtain ⟨W, hW, sup⟩ := L.moved
  rw [solution, innerAt_fallen, A.state, A.aim]
  refine least_spec ⟨fun n => if ∃ y ∈ t'.procs[n.val]?, ∃ M ∈ y.members, Spent g t' (y.task, M)
    then W n else 0, fun n => ?_, fun i sid V v hs hi sp _ => ?_⟩
  · dsimp only
    split
    swap
    · exact .inl rfl
    rename_i hc
    obtain ⟨y, hy, M, hM, sp⟩ := hc
    refine (sup n).imp id ?_
    rintro ⟨b, hb, D, h, V, i, e₁, d, tot⟩
    obtain ⟨y', k', a1, a2, -, -, a5, a6⟩ := Z.header G hp hb e₁ d
    obtain ⟨y'', b1, b2, -, b4, -⟩ := ex.procs n y hy
    rw [a1] at b1; cases b1
    obtain ⟨-, -, -, -, -, hiF, -⟩ := d
    refine ⟨y, hy, fun h => hiF (sub (by rw [← a2, b2]; exact h)), M, hM, sp, fun k₁ hk₁ => tot k₁ ?_⟩
    rw [Option.mem_def, a6, ← a5, (b4 M hM).2]; exact hk₁
  · obtain ⟨y, hy, hV, hk, -⟩ := (B.said i sid _ hs).resolve_left hi
    have h₀ : V ≠ [] := by rintro rfl; simp [skeleton, Plan.front] at hk
    have sp : Spent g t' sid := sp
    have on : ∀ sid', Spent g t' sid' → AgreeOn t' sid' (fun n => if ∃ y ∈ t'.procs[n.val]?, ∃ M ∈ y.members, Spent g t' (y.task, M)
        then W n else 0) W := fun sid' h n z a b c => if_pos ⟨z, a, _, c, by rw [b]; exact h⟩
    have sl := B.slope_congr (H := H) (E := E) hy hV h₀ (on sid sp) fun name w c e₁ => on _ (by
      obtain ⟨task, M⟩ := sid; cases e₁
      obtain ⟨_, _, _, e₂, e₃⟩ := (spent_iff.1 sp).2.resolve_left fun a => by cases a.1
      cases e₂
      exact spent_iff.2 ⟨mem_born.1 (B.key hy).1, .inl ⟨rfl, e₃⟩⟩)
    have v1 : values Γ H E (plus (innerAt Γ H E g ω₀ l).coins W (Pi.single 0 1)) = values Γ H E ω₁ := by
      rw [← values_tail G l r, hW]
      exact values_at G _ _ (by rw [one_poly, Poly.eval_zero_poly, bumpCoef_zero, eval_one])
    refine Eq.trans (values_ext G fun i => ?_) ((congrFun (congrFun v1 sid) V).trans ?_)
    · rw [values_getD, values_getD, polys_plus G _ _ _ hk, polys_plus G _ _ _ hk, sl]
    split
    · rename_i hf; exact (if_pos ⟨sp, hf⟩).symm
    · rename_i hf
      obtain ⟨y', hy', gr⟩ := ex.member hy
      rw [← values_tail' G l r]
      refine Z.zero G hp L hy' (hV.trans gr.2.2.2.1) hk (.inl ?_)
      by_contra hl
      exact hf (B.released i sid V v hs hi (by simpa using hl))
end Gyre.Adaptive
