import LowerBounds.Rounds.Witness.Triangle
/-! # Two protocols that no small coalition can list

In both, the commitment has two secret halves. In `exchange` the signers on hosts 1 and 2 hold one half each, swap them
and then hash. It takes three delays on a triangle, and the coordinator with either signer cannot list. So three delays
on a mesh can be enough. In `trio` the coordinator is itself a signer and holds one half, while hosts 1 and 2 share the
other. It takes two delays, and neither the coordinator nor the two others together can list. So the bound needs both
a corrupt coordinator and a corrupt signer on another host. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
attribute [-instance] instDecidableEqProd
variable (M W Y : Type) [Inhabited W] [Inhabited Y]

/-- Host 0 wakes hosts 1 and 2. They send each other their halves, hash the whole and echo the challenge to host 0. -/
def exchange : Network 3 (W × W) Unit (W × Option (Y × (W × W) × Y × Y)) ((W × W) × Y) M (W × W) Y Y
    ((W × W) × Y × Y) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  key _ := ()
  init ω h := (if h = 1 then ω.1 else if h = 2 then ω.2 else default, none)
  fmt _ := ⟨id, fun c z => if z.2 = (c, c) then some z.1 else none⟩
  step _ h s box :=
    if h = 0 then .ret ((s.1, (box 1).bind fun m => (box 2).map fun m' => (m.2, m.1, m.2, m'.2)), fun _ => some default)
    else match box (if h = 1 then 2 else 1) with
      | some m =>
        let x := if h = 1 then (s.1, m.1.1) else (m.1.1, s.1)
        .ask () x fun y => .ret (s, fun b => if b = 0 then some (x, y) else none)
      | none => .ret (s, fun b => if b = 0 then none else some ((s.1, s.1), default))
  out s := s.2

/-- Host 0 sends its half with the request. Hosts 1 and 2 hash the whole and echo the challenge. -/
def trio : Network 3 (W × W) Unit (W × Option (Y × (W × W) × Y × Y)) (W × Y) M (W × W) Y Y ((W × W) × Y × Y) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  key _ := ()
  init ω h := (if h = 0 then ω.1 else ω.2, none)
  fmt _ := ⟨id, fun c z => if z.2 = (c, c) then some z.1 else none⟩
  step _ h s box :=
    if h = 0 then .ret ((s.1, (box 1).bind fun m => (box 2).map fun m' => (m.2, (s.1, m.1), m.2, m'.2)),
      fun _ => some (s.1, default))
    else match box 0 with
      | some m => .ask () (m.1, s.1) fun y => .ret (s, fun b => if b = 0 then some (s.1, y) else none)
      | none => .ret (s, fun _ => none)
  out s := s.2

theorem cons_two {α : Type} (a : α) (f : Fin 2 → α) : (Fin.cons a f : Fin 3 → α) 2 = f 1 := rfl

theorem exchange_tree (μ : M) (ω : W × W) :
    (exchange M W Y).session μ ((exchange M W Y).Useful 3) ((exchange M W Y).init ω) 3 =
      .ask 1 ω fun a => .ask 2 ω fun b => .ret (some (a, ω, a, b)) := by
  simp [Network.session, Network.upTo, Network.tick, Network.wakes, Network.inbox, Network.Useful, exchange, Tree.all,
    Tree.bind, Oracle.Tree.map, Tree.relabel, SimpleGraph.dist_top, Fin.exists_fin_succ, cons_two]

omit [Inhabited W] in
theorem trio_tree (μ : M) (ω : W × W) : (trio M W Y).session μ ((trio M W Y).Useful 2) ((trio M W Y).init ω) 2 =
    .ask 1 ω fun a => .ask 2 ω fun b => .ret (some (a, ω, a, b)) := by
  simp [Network.session, Network.upTo, Network.tick, Network.wakes, Network.inbox, Network.Useful, trio, Tree.all,
    Tree.bind, Oracle.Tree.map, Tree.relabel, SimpleGraph.dist_top, Fin.exists_fin_succ]
  rfl

theorem exchange_run (μ : M) (ω : W × W) (R : W × W → Y) :
    ((exchange M W Y).session μ (fun _ _ => True) ((exchange M W Y).init ω) 3).run R = some (R ω, ω, R ω, R ω) := by
  rw [← (light_cone 3 _ _ _ _ _ _ _ _ _ (exchange M W Y) 3 (fun _ => False) 0 μ _ R).1, exchange_tree]
  rfl

theorem trio_run (μ : M) (ω : W × W) (R : W × W → Y) :
    ((trio M W Y).session μ (fun _ _ => True) ((trio M W Y).init ω) 2).run R = some (R ω, ω, R ω, R ω) := by
  rw [← (light_cone 3 _ _ _ _ _ _ _ _ _ (trio M W Y) 2 (fun _ => False) 0 μ _ R).1, trio_tree]
  rfl

omit [Inhabited W] [Inhabited Y] in
theorem lands_eq {R : W × W → Y} {ω w : W × W} (h : (⟨id, fun c z => if z.2 = (c, c) then some z.1 else none⟩ :
    Format (W × W) Y Y ((W × W) × Y × Y)).Lands R (some (R ω, ω, R ω, R ω)) w) : w = ω := by
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨h4, rfl⟩ : R ω = R w ∧ (ω, R ω, R ω) = z := by simpa using h1
  exact (by simpa [h4] using h2 : ω = w).symm

variable [Fintype Y] [Fintype W]

/-- If sessions end at the point `ω`, and the view misses one half of it, a list of `K` points holds that point with chance
at most `K` over the number of halves. -/
theorem unlisted {V C Z Cl : Type} {S : Scheme (W × W) V M (W × W) Y C Z} {K L : ℕ} (Λ : Lister S K L)
    (T : Convert V (W × W) C Z Cl) (μ : M) (hp : ∀ ω R w, (S.fmt (S.view ω)).Lands R (S.session ω μ R) w → w = ω)
    (hv : (∀ a b, S.view (a, b) = S.view (a, default)) ∨ ∀ a b, S.view (a, b) = S.view (default, b)) :
    ends Λ T μ ≤ K / Fintype.card W := by
  have one : ∀ (l : List ((W × W) × Y)) (f : (W × W) × Y → W), l.length ≤ K →
      (avg fun b : W => ind (∃ e ∈ l, f e = b)) ≤ K / Fintype.card W := fun l f hl => by
    refine (avg_mono fun b => ind_list_le l fun e => f e = b).trans ?_
    rw [avg_sum, div_eq_mul_one_div]
    exact sum_list_le l hl (by positivity) fun e => le_of_eq (by simpa using avg_single (f e) fun _ => 1)
  rw [ends, pr_eq, avg_prod, avg_comm]
  refine avg_le fun R => ?_
  rw [avg_prod]
  rcases hv with hv | hv
  · refine avg_le fun a => le_trans (avg_mono fun b => ind_mono ?_) (one _ (·.1.2) (Λ.size (a, default) μ R))
    rintro ⟨w, h1, -, h3⟩
    obtain rfl := hp _ R w h1
    exact ⟨_, hv a b ▸ h3, rfl⟩
  · rw [avg_comm]
    refine avg_le fun b => le_trans (avg_mono fun a => ind_mono ?_) (one _ (·.1.1) (Λ.size (default, b) μ R))
    rintro ⟨w, h1, -, h3⟩
    obtain rfl := hp _ R w h1
    exact ⟨_, hv a b ▸ h3, rfl⟩

/-- **Three delays can be enough.** The exchange always signs at tick 3, the length of its triangles. With either signer
honest, the omitted-query forgers win with summed chance at most three over the number of hash values, and no list of
the other two hosts holds the final point with chance above `K` over the number of halves. -/
theorem exchange_stands (μ : M) (j : Fin 3) (hj : j ≠ 0) :
    (exchange M W Y).signs 3 (fun _ _ _ => True) μ = 1 ∧ (exchange M W Y).omitted 3 (· = j) 2 μ ≤ 3 / Fintype.card Y ∧
    ∀ (Cl : Type) (K L : ℕ) (Λ : Lister ((exchange M W Y).against 3 (· = j)) K L)
      (T : Convert _ (W × W) Y _ Cl), ends Λ T μ ≤ K / Fintype.card W := by
  refine ⟨?_, ?_, fun Cl K L Λ T => unlisted M W Y Λ T μ (fun ω R w h => ?_) ?_⟩
  · rw [Network.signs, pr_eq, ← avg_const (α := (W × W) × (W × W → Y)) 1]
    congr 1; funext x
    exact ind_pos ⟨x.1, ⟨(x.1, x.2 x.1, x.2 x.1), exchange_run M W Y μ _ _, by simp [exchange]⟩, trivial⟩
  · have : ∀ t ∈ range 3, pr (fun x : (W × W) × (W × W → Y) × (W × W → Y) => ((exchange M W Y).fmt ()).Valid x.2.2
        (redirect (· = j) x.2.1 x.2.2 t ((exchange M W Y).session μ ((exchange M W Y).Useful 3)
          ((exchange M W Y).init x.1) 3))) ≤ 1 / Fintype.card Y := fun t ht => by
      rw [← agree (W × W) Y fun w : W × W => w]
      refine pr_mono ?_
      rintro ⟨ω, R, R'⟩ ⟨w, ⟨x, a, b⟩, h1, h2⟩
      rw [exchange_tree] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (a = R' w ∧ b = R' w) ∧ x = w := by simpa [exchange] using h2
      have : t = 0 ∨ t = 1 ∨ t = 2 := by have := mem_range.1 ht; omega
      fin_cases j <;> rcases this with rfl | rfl | rfl <;> simp_all [redirect, pinned] <;> aesop
    refine (sum_le_sum this).trans (le_of_eq ?_)
    simp; ring
  · change Format.Lands _ R (((exchange M W Y).session μ (fun _ _ => True) ((exchange M W Y).init ω) 3).run R) w at h
    rw [exchange_run] at h
    exact lands_eq W Y h
  · fin_cases j
    · exact absurd rfl hj
    · exact Or.inr fun a b => Prod.ext rfl (funext fun h => by fin_cases h <;> simp [Network.against, exchange])
    · exact Or.inl fun a b => Prod.ext rfl (funext fun h => by fin_cases h <;> simp [Network.against, exchange])

/-- **The coalition needs the coordinator and another host.** The trio always signs at tick 2. Neither host 0 nor hosts 1
and 2 together list the final point with chance above `K` over the number of halves. -/
theorem trio_stands (μ : M) (J : Fin 3 → Prop) (hJ : J = (· ≠ 0) ∨ J = (· = 0)) :
    (trio M W Y).signs 2 (fun _ _ _ => True) μ = 1 ∧
    ∀ (Cl : Type) (K L : ℕ) (Λ : Lister ((trio M W Y).against 2 J) K L)
      (T : Convert _ (W × W) Y _ Cl), ends Λ T μ ≤ K / Fintype.card W := by
  refine ⟨?_, fun Cl K L Λ T => unlisted M W Y Λ T μ (fun ω R w h => ?_) ?_⟩
  · rw [Network.signs, pr_eq, ← avg_const (α := (W × W) × (W × W → Y)) 1]
    congr 1; funext x
    exact ind_pos ⟨x.1, ⟨(x.1, x.2 x.1, x.2 x.1), trio_run M W Y μ _ _, by simp [trio]⟩, trivial⟩
  · change Format.Lands _ R (((trio M W Y).session μ (fun _ _ => True) ((trio M W Y).init ω) 2).run R) w at h
    rw [trio_run] at h
    exact lands_eq W Y h
  · rcases hJ with rfl | rfl
    · exact Or.inl fun a b => Prod.ext rfl (funext fun h => by fin_cases h <;> simp [Network.against, trio])
    · exact Or.inr fun a b => Prod.ext rfl (funext fun h => by fin_cases h <;> simp [Network.against, trio])

end LowerBounds.Rounds.Witness
