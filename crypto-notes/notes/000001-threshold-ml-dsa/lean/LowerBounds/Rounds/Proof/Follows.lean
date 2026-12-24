import LowerBounds.Rounds.Statement.Follows
import LowerBounds.Rounds.Proof.Network
/-! One round against parties that follow the protocol: mark all queries of ticks 0 and 1 as untouched. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

section Marks
variable {L W Y O O' : Type} (R R' : W → Y)

theorem redirect_marked (t : ℕ) (f : O → Tree Bool W Y O') : ∀ P : Tree L W Y O,
    redirect (· = true) R R' t ((P.relabel (fun _ => true) id).bind f) = redirect (· = true) R R' t (f (P.run R))
  | .ret _ => rfl
  | .ask l x k => by
    have := redirect_marked t f (k (R x))
    cases t <;> simpa [Tree.relabel, Tree.bind, redirect, Tree.run] using this

theorem pinned_unmarked (w : W) (y : Y) : ∀ P : Tree L W Y O,
    pinned (· = true) R w y (P.relabel (fun _ => false) id) = pinned (fun _ => False) R w y P
  | .ret _ => rfl
  | .ask l x k => by simpa [Tree.relabel, pinned] using pinned_unmarked w y _

theorem redirect_unmarked : ∀ (t : ℕ) (P : Tree L W Y O),
    redirect (· = true) R R' t (P.relabel (fun _ => false) id) = redirect (fun _ => False) R R' t P
  | t, .ret _ => by cases t <;> rfl
  | 0, .ask l x k => by simpa [Tree.relabel, redirect] using pinned_unmarked R x (R' x) _
  | t + 1, .ask l x k => by simpa [Tree.relabel, redirect] using redirect_unmarked t _
end Marks

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} (N : Network n Ω Key St Msg M W Y C Z) (μ : M) (R : W → Y)

theorem coord_wakes (A : ℕ → Fin n → Prop) (st : Fin n → St) : ∀ r, N.wakes (N.cfg μ R A st r) N.coord
  | 0 => Or.inl rfl
  | r + 1 => by rw [cfg_succ]; exact Or.inl (coord_wakes A st r)

theorem last_turn (ω : Ω) : N.Useful 2 2 N.coord ∧ N.wakes (N.cfg μ R (N.Useful 2) (N.init ω) 2) N.coord :=
  ⟨by simp [Useful], N.coord_wakes μ R _ _ 2⟩

theorem last_run [Inhabited St] (ω : Ω) : (N.lastStep μ ((N.firstTicks μ ω).run R)).run R = N.sig 2 μ ω R := by
  rw [sig, ← (light_cone_proof n Ω Key St Msg M W Y C Z N 2 (fun _ => False) N.coord μ (N.init ω) R).1, session,
    Tree.run_map, lastStep, Tree.run_map]
  change _ = N.out ((N.cfg μ R _ _ (2 + 1)).st _)
  rw [cfg_succ]
  simp only [turn, if_pos (N.last_turn μ R ω)]
  rfl

theorem last_length (ω : Ω) : ((N.lastStep μ ((N.firstTicks μ ω).run R)).tr R).length ≤
    ((N.session μ (N.Useful 2) (N.init ω) 2).tr R).length := by
  rw [session, Tree.tr_map, tr_succ, List.length_append, lastStep, Tree.tr_map]
  refine le_add_left (le_trans (le_of_eq ?_) (List.sublist_flatten_of_mem (List.mem_ofFn.2 ⟨N.coord, rfl⟩)).length_le)
  rw [asks, if_pos (N.last_turn μ R ω), List.length_map]
  rfl

/-- The early steps of the coordinator and of `g` are clean, so the coalition finds their queries from its view. -/
theorem early_clean [Inhabited St] (ω : Ω) {g h : Fin n} (hh : h = N.coord ∨ h = g) {w : W}
    (hw : (w, h) ∈ (N.firstTicks μ ω).tr R) : (w, h) ∈ (N.session μ (fun r h => N.Useful 2 r h ∧ N.Clean (N.others g) r h)
      (fun h => if N.others g h then default else N.init ω h) 2).tr R := by
  simp only [firstTicks, session, Tree.tr_map, mem_tr] at hw ⊢
  obtain ⟨r, hr, hm⟩ := hw
  have hu : N.Useful 2 r h := by
    by_contra hn; simp [asks, hn] at hm
  have ha : N.Useful 2 r h ∧ N.Clean (N.others g) r h := ⟨hu, fun j hj => by
    have p1 := N.connected.pos_dist_of_ne hj.1.symm
    have p2 := N.connected.pos_dist_of_ne (u := j) (v := h) (by rcases hh with rfl | rfl; exacts [hj.1, hj.2])
    omega⟩
  refine ⟨r, by omega, ?_⟩
  rw [((N.cone μ R (J := N.others g) (N.closed_both 2 _) (fun _ _ h => h.1) (blank_eq _ _)
    (N.blank_asleep 2 _) r h ha).turn N μ R (fun _ _ h => h.1) (N.blank_asleep 2 _) ha).2.2.2]
  exact hm

theorem mem_lister' [Inhabited St] (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (v) (e) :
    e ∈ (N.lister D J F cls v μ).run R ↔ (∃ g, F g ∧ (e.1, g) ∈ (N.session μ
      (fun r h => N.Useful D r h ∧ N.Clean J r h) v.2 D).tr R) ∧ cls v e.1 ≠ none ∧ e.2 = R e.1 := by
  simp only [lister, Tree.run_relabel, Tree.run_map, Tree.run_logged, comp_id, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h1, h2⟩, rfl⟩
    exact ⟨⟨x.2, h1, hx⟩, h2, rfl⟩
  · rintro ⟨⟨g, h0, h1⟩, h2, h3⟩
    exact ⟨_, ⟨⟨_, h1, rfl⟩, h0, h2⟩, Prod.ext rfl h3.symm⟩

/-- The program `lister` is a lister for any deadline. -/
def toLister [Inhabited St] (D K q : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl)
    (hb : N.Bounded D J F cls K q) : Lister (N.against D J) K q :=
  have sub : ∀ ω μ R, ((N.session μ (fun r h => N.Useful D r h ∧ N.Clean J r h)
      ((N.against D J).view ω).2 D).tr R).Sublist ((N.session μ (N.Useful D) (N.init ω) D).tr R) := fun ω μ R => by
    simp only [session, Tree.tr_map]
    exact N.tr_sublist μ R (J := J) (N.closed_both D J) (fun _ _ h => h.1) (blank_eq _ J) (N.blank_asleep D J) _
  { prog := N.lister D J F cls
    calls := fun ω μ R => by
      simp only [lister, Tree.tr_relabel, Tree.tr_map, Tree.tr_logged, comp_id, List.length_map]
      exact (sub ω μ R).length_le.trans (hb ω μ R).1
    size := fun ω μ R => by
      simp only [lister, Tree.run_relabel, Tree.run_map, Tree.run_logged, comp_id, List.length_map,
        ← List.countP_eq_length_filter, List.countP_map]
      exact (sub ω μ R).countP_le.trans (hb ω μ R).2
    queried := fun ω μ R e he => by
      obtain ⟨⟨g, -, h1⟩, -, h3⟩ := (N.mem_lister' μ R D J F cls _ e).1 he
      refine ⟨?_, h3⟩
      simp only [lister, Tree.tr_relabel, Tree.tr_map, Tree.tr_logged, comp_id]
      exact List.mem_map.2 ⟨_, h1, rfl⟩ }
end Network

theorem hashes_early_proof : HashesEarly := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ N q E μ hq
  have : Inhabited St := ⟨N.init (Classical.arbitrary Ω) N.coord⟩
  rw [sub_le_iff_le_add]
  simp only [Network.signs, Network.quiet, pr_eq, avg_prod (α := Ω)]
  rw [← avg_sum, ← avg_add]
  refine avg_mono fun ω => ?_
  let P : Tree Bool W Y (Option (Y × Z)) := ((N.firstTicks μ ω).relabel (fun _ => true) id).bind fun x =>
    (N.lastStep μ x).relabel (fun _ => false) id
  have run : ∀ R, P.run R = N.sig 2 μ ω R := fun R => by
    simp only [P, Tree.run_bind, Tree.run_relabel, comp_id]; exact N.last_run μ R ω
  have tr : ∀ R, P.tr R = ((N.firstTicks μ ω).tr R).map (fun e => (e.1, true)) ++
      ((N.lastStep μ ((N.firstTicks μ ω).run R)).tr R).map fun e => (e.1, false) := fun R => by
    simp only [P, Tree.tr_bind, Tree.tr_relabel, Tree.run_relabel, comp_id, id]
  have om := omitted_query_proof Bool W Y C Z (N.fmt (N.key ω)) (· = true) P q fun R => by
    rw [tr, List.countP_append]
    rw [List.countP_eq_zero.2 (by simp), zero_add]
    exact List.countP_le_length.trans (by rw [List.length_map]; exact (N.last_length μ R ω).trans (hq ω R))
  simp only [pr_eq, P, redirect_marked, redirect_unmarked] at om
  refine le_trans ?_ (add_le_add le_rfl om)
  rw [← avg_add]
  refine avg_mono fun R => ?_
  by_cases hs : ∃ w, (N.fmt (N.key ω)).Lands R (N.sig 2 μ ω R) w ∧ E ω R w
  swap
  · rw [ind_neg hs]; exact add_nonneg ind_nonneg ind_nonneg
  rw [ind_pos hs]
  obtain ⟨w, h1, h2⟩ := hs
  by_cases hg : N.AsksEarly (fun _ => True) μ ω R w
  · rw [ind_pos ⟨w, h1, h2, hg⟩]
    exact le_add_of_nonneg_right ind_nonneg
  · refine le_trans (le_of_eq (ind_pos ?_).symm) (le_add_of_nonneg_left ind_nonneg)
    refine ⟨w, (run R).symm ▸ h1, ?_⟩
    rintro _ rfl hm
    rw [show Tree.tr R _ = _ from tr R] at hm
    simp only [List.mem_append, List.mem_map, Prod.mk.injEq, Bool.false_eq_true, and_false, exists_false, or_false,
      and_true] at hm
    obtain ⟨e, he, rfl⟩ := hm
    exact hg ⟨e.2, trivial, he⟩

theorem follows65_proof : Follows65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ N K q Q T σ η P B m m' pair μ μ' hinj hb hB hn hK0 hKq hQ hη
    hσ hom hbits
  let G : Finset (Fin n) := univ.erase N.coord
  have hG : (G.card : ℝ) = n - 1 := by
    simp only [G, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨g₀, hg₀⟩ : G.Nonempty := card_pos.1 (by exact_mod_cast hG ▸ hn')
  let a : Fin n → M → ℝ := fun g ν =>
    N.signs 2 (fun ω R w => N.Moves 2 (N.others g) T ν ω R w ∧ N.AsksEarly (pair g) ν ω R w) ν
  have hsum : ∀ ν, σ - η ≤ ∑ g ∈ G, a g ν := fun ν => by
    refine ((sub_le_sub (hσ ν) (hom ν)).trans (hashes_early_proof n Ω Key St Msg M W Y C Z N q _ _
      fun ω R => (hb g₀ (mem_erase.1 hg₀).1 ω _ R).1)).trans (le_trans (pr_mono ?_) (pr_exists_le G _))
    rintro ⟨ω, R⟩ ⟨w, h1, h2, h, -, hm⟩
    by_cases hc : h = N.coord
    · exact ⟨g₀, hg₀, w, h1, h2 g₀ (mem_erase.1 hg₀).1 ⟨h, Or.inl hc, hm⟩, h, Or.inl hc, hm⟩
    · exact ⟨h, mem_erase.2 ⟨hc, mem_univ _⟩, w, h1, h2 h hc ⟨h, Or.inr rfl, hm⟩, h, Or.inr rfl, hm⟩
  obtain ⟨g, hg, hbest⟩ : ∃ g ∈ G, m * ((σ - η) / (n - 1)) ≤ ∑ i, a g (μ i) := by
    refine exists_le_of_sum_le ⟨g₀, hg₀⟩ ?_
    rw [sum_const, nsmul_eq_mul, hG, sum_comm]
    calc ((n : ℝ) - 1) * (m * ((σ - η) / (n - 1))) = ∑ _i : Fin m, (σ - η) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      _ ≤ _ := sum_le_sum fun i _ => hsum _
  have hgc := (mem_erase.1 hg).1
  let Λ := N.toLister 2 K q (N.others g) (pair g) T.cls (hb g hgc)
  have hp : ∀ ν, a g ν ≤ ends Λ T ν := fun ν => by
    refine pr_mono ?_
    rintro ⟨ω, R⟩ ⟨w, h1, h2, h, hh, hm⟩
    exact ⟨w, h1, h2, (N.mem_lister' ν R 2 _ _ _ _ (w, R w)).2
      ⟨⟨h, hh, N.early_clean ν R ω hh hm⟩, Convert.Moves.cls_ne h2, rfl⟩⟩
  exact ⟨g, hgc, Λ, rfl, levels_proof.1 Ω _ M W Y C Z Cl _ K q Q Λ T _ μ μ' hinj (fun v => hB v.1) hK0 hKq hQ
    (div_pos (sub_pos.2 hη) hn') (hbest.trans (sum_le_sum fun i _ => hp _)) hbits⟩

end LowerBounds.Rounds
