import LowerBounds.Rounds.Statement.Network
import LowerBounds.Rounds.Proof.Level
/-! Causality on a network, the list that it gives a coalition, and the bound on delays. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle
namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} (N : Network n Ω Key St Msg M W Y C Z) (μ : M) (R : W → Y)

/-- The network before tick `r`. -/
def cfg (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) : Config n St Msg := (N.upTo μ A st r).run R
/-- The result of host `h`'s turn at tick `r`. -/
def turn (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) (h : Fin n) : St × (Fin n → Option Msg) :=
  if A r h ∧ N.wakes (N.cfg μ R A st r) h then
    (N.step μ h ((N.cfg μ R A st r).st h) (N.inbox (N.cfg μ R A st r) h)).run R
  else ((N.cfg μ R A st r).st h, fun _ => none)
/-- The queries of host `h` at tick `r`. -/
def asks (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) (h : Fin n) : List (W × Fin n) :=
  if A r h ∧ N.wakes (N.cfg μ R A st r) h then
    ((N.step μ h ((N.cfg μ R A st r).st h) (N.inbox (N.cfg μ R A st r) h)).tr R).map fun q => (q.1, h)
  else []

theorem cfg_succ (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) : N.cfg μ R A st (r + 1) =
    ⟨fun h => (N.turn μ R A st r h).1, N.wakes (N.cfg μ R A st r), fun h => (N.turn μ R A st r h).2⟩ := by
  have : ∀ h, Tree.run R (if A r h ∧ N.wakes (N.cfg μ R A st r) h then
      (N.step μ h ((N.cfg μ R A st r).st h) (N.inbox (N.cfg μ R A st r) h)).relabel (fun _ => h) id
      else .ret ((N.cfg μ R A st r).st h, fun _ => none)) = N.turn μ R A st r h := fun h => by
    unfold turn; split_ifs
    · rw [Tree.run_relabel]; rfl
    · rfl
  rw [cfg, upTo, Tree.run_bind, tick, Tree.run_map, Tree.run_all]
  simp only [← this]; rfl

theorem tr_succ (A : ℕ → Fin n → Prop) (st : Fin n → St) (r : ℕ) : (N.upTo μ A st (r + 1)).tr R =
    (N.upTo μ A st r).tr R ++ (List.ofFn (N.asks μ R A st r)).flatten := by
  rw [upTo, Tree.tr_bind, tick, Tree.tr_map, Tree.tr_all]
  congr 3; funext h
  change Tree.tr R (if A r h ∧ N.wakes (N.cfg μ R A st r) h then _ else _) = _
  unfold asks; split_ifs
  · rw [Tree.tr_relabel]; rfl
  · rfl

theorem mem_tr {A : ℕ → Fin n → Prop} {st : Fin n → St} {w : W} {g : Fin n} : ∀ r,
    (w, g) ∈ (N.upTo μ A st r).tr R ↔ ∃ r' < r, (w, g) ∈ N.asks μ R A st r' g
  | 0 => by simp [upTo, Tree.tr]
  | r + 1 => by
    rw [tr_succ, List.mem_append, mem_tr r, List.mem_flatten]
    constructor
    · rintro (⟨r', h, hm⟩ | ⟨l, hl, hm⟩)
      · exact ⟨r', by omega, hm⟩
      · obtain ⟨h, rfl⟩ := List.mem_ofFn.1 hl
        have : h = g := by
          unfold asks at hm; split_ifs at hm
          · obtain ⟨q, -, e⟩ := List.mem_map.1 hm; exact (Prod.mk.inj e).2
          · simp at hm
        exact ⟨r, by omega, this ▸ hm⟩
    · rintro ⟨r', h, hm⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact Or.inl ⟨r', h, hm⟩
      · exact Or.inr ⟨_, List.mem_ofFn.2 ⟨g, rfl⟩, hm⟩

theorem dist_adj {a b : Fin n} (h : N.G.Adj a b) : N.G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h

/-- Nothing wakes a host before the message can reach it. -/
theorem wakes_le (A : ℕ → Fin n → Prop) (st : Fin n → St) : ∀ r h,
    N.wakes (N.cfg μ R A st r) h → N.G.dist N.coord h ≤ r
  | 0, h, hw => by
    rcases hw with hw | ⟨a, ha⟩
    · have : h = N.coord := hw
      simp [this]
    · exact absurd (by simp [inbox, cfg, upTo, Tree.run]) ha
  | r + 1, h, hw => by
    rw [cfg_succ] at hw
    rcases hw with hw | ⟨a, ha⟩
    · exact (wakes_le A st r h hw).trans (Nat.le_succ r)
    · simp only [inbox] at ha
      split_ifs at ha with hadj
      · have hwa : N.wakes (N.cfg μ R A st r) a := by
          by_contra hn
          exact ha (by simp [turn, hn])
        have := wakes_le A st r a hwa
        have t := N.connected.dist_triangle (u := N.coord) (v := a) (w := h)
        rw [N.dist_adj hadj] at t; omega
      · exact absurd rfl ha

/-- A set of steps that holds all steps which its steps read. -/
def Closed (A : ℕ → Fin n → Prop) : Prop := ∀ r h, A (r + 1) h → A r h ∧ ∀ a, N.G.Adj a h → A r a

theorem closed_useful (D : ℕ) : N.Closed (N.Useful D) := fun r h hu => by
  refine ⟨by unfold Useful at *; omega, fun a ha => ?_⟩
  have t := N.connected.dist_triangle (u := a) (v := h) (w := N.coord)
  rw [N.dist_adj ha] at t; unfold Useful at *; omega

theorem closed_both (D : ℕ) (J : Fin n → Prop) : N.Closed fun r h => N.Useful D r h ∧ N.Clean J r h := fun r h hu => by
  obtain ⟨h1, h2⟩ := N.closed_useful D r h hu.1
  refine ⟨⟨h1, fun j hj => by have := hu.2 j hj; omega⟩, fun a ha => ⟨h2 a ha, fun j hj => ?_⟩⟩
  have hc := hu.2 j hj
  have t := N.connected.dist_triangle (u := j) (v := a) (w := h)
  rw [N.dist_adj ha] at t; omega

section Cone
variable {A A' : ℕ → Fin n → Prop} {st st' : Fin n → St} {J : Fin n → Prop}

/-- What host `h` reads before tick `r` is the same in the two runs. -/
def Agree (A A' : ℕ → Fin n → Prop) (st st' : Fin n → St) (J : Fin n → Prop) (r : ℕ) (h : Fin n) : Prop :=
  (¬J h → (N.cfg μ R A st r).st h = (N.cfg μ R A' st' r).st h) ∧
  ((N.cfg μ R A st r).awake h ↔ (N.cfg μ R A' st' r).awake h) ∧
  N.inbox (N.cfg μ R A st r) h = N.inbox (N.cfg μ R A' st' r) h

theorem Agree.turn (hsub : ∀ r h, A r h → A' r h) (hJ : ∀ r h, J h → A r h → r < N.G.dist N.coord h) {r : ℕ}
    {h : Fin n} (ha : A r h) (H : N.Agree μ R A A' st st' J r h) :
    (N.wakes (N.cfg μ R A st r) h ↔ N.wakes (N.cfg μ R A' st' r) h) ∧
    (¬J h → (N.turn μ R A st r h).1 = (N.turn μ R A' st' r h).1) ∧
    (N.turn μ R A st r h).2 = (N.turn μ R A' st' r h).2 ∧ N.asks μ R A st r h = N.asks μ R A' st' r h := by
  have hw : N.wakes (N.cfg μ R A st r) h ↔ N.wakes (N.cfg μ R A' st' r) h := by
    unfold wakes; rw [H.2.1, H.2.2]
  by_cases hk : N.wakes (N.cfg μ R A st r) h
  · have hj : ¬J h := fun hj => absurd (hJ r h hj ha) (not_lt.2 (N.wakes_le μ R A st r h hk))
    simp only [Network.turn, asks, ha, hsub r h ha, hk, hw.1 hk, and_self, if_true, H.1 hj, H.2.2, implies_true]
  · have hk' : ¬N.wakes (N.cfg μ R A' st' r) h := fun h' => hk (hw.2 h')
    simp only [Network.turn, asks, hk, hk', and_false, if_false, and_self, and_true, true_and]
    exact H.1

theorem cone (hA : N.Closed A) (hsub : ∀ r h, A r h → A' r h) (hst : ∀ h, ¬J h → st h = st' h)
    (hJ : ∀ r h, J h → A r h → r < N.G.dist N.coord h) : ∀ r h, A r h → N.Agree μ R A A' st st' J r h
  | 0, h, _ => ⟨hst h, Iff.rfl, rfl⟩
  | r + 1, h, ha => by
    obtain ⟨h1, h2⟩ := hA r h ha
    have t := (cone hA hsub hst hJ r h h1).turn N μ R hsub hJ h1
    unfold Agree
    rw [cfg_succ, cfg_succ]
    refine ⟨t.2.1, t.1, funext fun a => ?_⟩
    simp only [inbox]
    split_ifs with hadj
    · rw [((cone hA hsub hst hJ r a (h2 a hadj)).turn N μ R hsub hJ (h2 a hadj)).2.2.1]
    · rfl

theorem flatten_sublist {α : Type} : ∀ {k : ℕ} {f g : Fin k → List α}, (∀ i, (f i).Sublist (g i)) →
    (List.ofFn f).flatten.Sublist (List.ofFn g).flatten
  | 0, _, _, _ => by simp
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
    exact (h 0).append (flatten_sublist fun i => h i.succ)

theorem tr_sublist (hA : N.Closed A) (hsub : ∀ r h, A r h → A' r h) (hst : ∀ h, ¬J h → st h = st' h)
    (hJ : ∀ r h, J h → A r h → r < N.G.dist N.coord h) : ∀ r,
    ((N.upTo μ A st r).tr R).Sublist ((N.upTo μ A' st' r).tr R)
  | 0 => List.Sublist.refl _
  | r + 1 => by
    rw [tr_succ, tr_succ]
    refine (tr_sublist hA hsub hst hJ r).append (flatten_sublist fun h => ?_)
    by_cases ha : A r h
    · rw [((N.cone μ R hA hsub hst hJ r h ha).turn N μ R hsub hJ ha).2.2.2]
    · simp [asks, ha]
end Cone

theorem blank_eq [Inhabited St] (st : Fin n → St) (J : Fin n → Prop) (h : Fin n) (hj : ¬J h) :
    (if J h then default else st h) = st h := if_neg hj
theorem blank_asleep (D : ℕ) (J : Fin n → Prop) (r : ℕ) (h : Fin n) (hj : J h)
    (ha : N.Useful D r h ∧ N.Clean J r h) : r < N.G.dist N.coord h := by
  simpa using ha.2 h hj
end Network

theorem light_cone_proof : LightCone := by
  intro n Ω Key St Msg M W Y C Z _ N D J g μ st R
  constructor
  · have hc : N.Useful D D N.coord := by simp [Network.Useful]
    have t := ((N.cone μ R (A' := fun _ _ => True) (st := st) (st' := st) (J := fun _ => False) (N.closed_useful D)
      (fun _ _ _ => trivial) (fun _ _ => rfl) (fun _ _ h => h.elim) D _ hc).turn N μ R (fun _ _ _ => trivial)
      (fun _ _ h => h.elim) hc).2.1 not_false
    simp only [Network.session, Tree.run_map]
    change N.out ((N.cfg μ R _ st (D + 1)).st _) = N.out ((N.cfg μ R _ st (D + 1)).st _)
    rw [Network.cfg_succ, Network.cfg_succ]
    exact congrArg N.out t
  · intro hD w hw
    simp only [Network.session, Tree.tr_map, Network.mem_tr] at hw ⊢
    obtain ⟨r, hr, hm⟩ := hw
    have hu : N.Useful D r g := by
      by_contra hn; simp [Network.asks, hn] at hm
    have ha : N.Useful D r g ∧ N.Clean J r g := ⟨hu, fun j hj => by
      have := hD j hj
      unfold Network.Useful at hu; unfold Network.triangle at this; omega⟩
    refine ⟨r, hr, ?_⟩
    rw [((N.cone μ R (J := J) (N.closed_both D J) (fun _ _ h => h.1) (Network.blank_eq st J)
      (N.blank_asleep D J) r g ha).turn N μ R (fun _ _ h => h.1) (N.blank_asleep D J) ha).2.2.2]
    exact hm

theorem triangle_proof : Triangle := by
  intro n Ω Key St Msg M W Y C Z N j g hj hg hjg
  have p1 := N.connected.pos_dist_of_ne hj.symm
  have p2 := N.connected.pos_dist_of_ne hjg
  have p3 := N.connected.pos_dist_of_ne hg
  refine ⟨by unfold Network.triangle; omega, fun hstar => ?_⟩
  have adj : ∀ a, a ≠ N.coord → N.G.Adj a N.coord := fun a ha => by
    obtain ⟨p⟩ := N.connected.preconnected a N.coord
    cases p with
    | nil => exact absurd rfl ha
    | cons h _ => exact ((hstar _ _ h).resolve_left ha) ▸ h
  have d1 := N.dist_adj (adj j hj).symm
  have d1' := N.dist_adj (adj j hj)
  have d3 := N.dist_adj (adj g hg)
  have d3' := N.dist_adj (adj g hg).symm
  have t := N.connected.dist_triangle (u := j) (v := N.coord) (w := g)
  have ne : N.G.dist j g ≠ 1 := fun h => by
    rcases hstar _ _ (SimpleGraph.dist_eq_one_iff_adj.1 h) with h | h <;> contradiction
  unfold Network.triangle; omega

theorem someone_hashes_proof : SomeoneHashes := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ N D q F E μ hq
  have : Inhabited St := ⟨N.init (Classical.arbitrary Ω) N.coord⟩
  rw [sub_le_iff_le_add]
  simp only [Network.signs, Network.omitted, Network.hashes, pr_eq, avg_prod (α := Ω)]
  rw [← avg_sum, ← avg_add]
  refine avg_mono fun ω => ?_
  have om := omitted_query_proof (Fin n) W Y C Z (N.fmt (N.key ω)) F (N.session μ (N.Useful D) (N.init ω) D) q
    fun R => List.countP_le_length.trans (hq ω R)
  simp only [pr_eq] at om
  refine le_trans ?_ (add_le_add le_rfl om)
  rw [← avg_add]
  refine avg_mono fun R => ?_
  have c1 := (light_cone_proof n Ω Key St Msg M W Y C Z N D F N.coord μ (N.init ω) R).1
  by_cases hs : ∃ w, (N.fmt (N.key ω)).Lands R (N.sig D μ ω R) w ∧ E ω R w
  swap
  · rw [ind_neg hs]; exact add_nonneg ind_nonneg ind_nonneg
  rw [ind_pos hs]
  obtain ⟨w, h1, h2⟩ := hs
  by_cases hg : N.Asks D F μ ω R w
  · rw [ind_pos ⟨w, h1, h2, hg⟩]
    exact le_add_of_nonneg_right ind_nonneg
  · rw [ind_pos (p := ∃ w, _ ∧ ∀ l, F l → _) ⟨w, c1 ▸ h1, fun l hl hm => hg ⟨l, hl, hm⟩⟩]
    exact le_add_of_nonneg_left ind_nonneg

theorem listing_proof : Listing := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ N D K q J F T hD hb
  have sub : ∀ ω μ R, ((N.session μ (fun r h => N.Useful D r h ∧ N.Clean J r h)
      ((N.against D J).view ω).2 D).tr R).Sublist ((N.session μ (N.Useful D) (N.init ω) D).tr R) := fun ω μ R => by
    simp only [Network.session, Tree.tr_map]
    exact N.tr_sublist μ R (J := J) (N.closed_both D J) (fun _ _ h => h.1) (Network.blank_eq _ J)
      (N.blank_asleep D J) _
  have mem : ∀ v μ R e, e ∈ (N.lister D J F T.cls v μ).run R ↔ (∃ g, F g ∧ (e.1, g) ∈ (N.session μ
      (fun r h => N.Useful D r h ∧ N.Clean J r h) v.2 D).tr R) ∧ T.cls v e.1 ≠ none ∧ e.2 = R e.1 := by
    intro v μ R e
    simp only [Network.lister, Tree.run_relabel, Tree.run_map, Tree.run_logged, comp_id, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h1, h2⟩, rfl⟩
      exact ⟨⟨x.2, h1, hx⟩, h2, rfl⟩
    · rintro ⟨⟨g, h0, h1⟩, h2, h3⟩
      exact ⟨_, ⟨⟨_, h1, rfl⟩, h0, h2⟩, Prod.ext rfl h3.symm⟩
  refine ⟨⟨N.lister D J F T.cls, fun ω μ R => ?_, fun ω μ R => ?_, fun ω μ R e he => ?_⟩, rfl, fun μ => ?_⟩
  · simp only [Network.lister, Tree.tr_relabel, Tree.tr_map, Tree.tr_logged, comp_id, List.length_map]
    exact (sub ω μ R).length_le.trans (hb ω μ R).1
  · simp only [Network.lister, Tree.run_relabel, Tree.run_map, Tree.run_logged, comp_id, List.length_map,
      ← List.countP_eq_length_filter, List.countP_map]
    exact (sub ω μ R).countP_le.trans (hb ω μ R).2
  · obtain ⟨⟨g, -, h1⟩, -, h3⟩ := (mem _ μ R e).1 he
    refine ⟨?_, h3⟩
    simp only [Network.lister, Tree.tr_relabel, Tree.tr_map, Tree.tr_logged, comp_id]
    exact List.mem_map.2 ⟨_, h1, rfl⟩
  · refine pr_mono ?_
    rintro ⟨ω, R⟩ ⟨w, h1, h2, g, hg, hm⟩
    exact ⟨w, h1, h2, (mem _ μ R (w, R w)).2 ⟨⟨g, hg, (light_cone_proof n Ω Key St Msg M W Y C Z N D J g μ (N.init ω)
      R).2 (fun j hj => hD j g hj hg) w hm⟩, Convert.Moves.cls_ne h2, rfl⟩⟩

theorem delays65_proof : Delays65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ N D K q Q j g T σ η P B m m' μ μ' hinj hD hb hB hK0 hKq hQ hη
    hσ hom hbits
  obtain ⟨Λ, hΛ, hp⟩ := listing_proof n Ω Key St Msg M W Y C Z Cl N D K q (· = j) (· = g) T
    (by rintro _ _ rfl rfl; exact hD) hb
  refine ⟨Λ, hΛ, levels_proof.1 Ω _ M W Y C Z Cl _ K q Q Λ T (σ - η) μ μ' hinj (fun v => hB v.1) hK0 hKq
    hQ (sub_pos.2 hη) ?_ hbits⟩
  calc (m : ℝ) * (σ - η) = ∑ _i : Fin m, (σ - η) := by simp [mul_sub]
    _ ≤ _ := sum_le_sum fun i _ => ((sub_le_sub (hσ _) (hom _)).trans
      (someone_hashes_proof n Ω Key St Msg M W Y C Z N D q _ _ _ fun ω R => (hb ω _ R).1)).trans (hp _)

theorem one_corrupt65_proof : OneCorrupt65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ N D K q Q T σ η P B m m' μ μ' hinj hD hb hB hn hK0 hKq hQ hη
    hσ hom hbits
  let G : Finset (Fin n) := univ.erase N.coord
  have hG : (G.card : ℝ) = n - 1 := by
    simp only [G, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨g₀, hg₀⟩ : G.Nonempty := card_pos.1 (by exact_mod_cast hG ▸ hn')
  let a : Fin n → M → ℝ := fun g ν => N.hashes D (· = g) (N.Moves D (N.others g) T ν) ν
  -- Some host other than the coordinator's hashes the point, so the chances of the single hosts add up to σ - η.
  have hsum : ∀ ν, σ - η ≤ ∑ g ∈ G, a g ν := fun ν => by
    refine ((sub_le_sub (hσ ν) (hom ν)).trans (someone_hashes_proof n Ω Key St Msg M W Y C Z N D q _ _ _
      fun ω R => (hb g₀ (mem_erase.1 hg₀).1 ω _ R).1)).trans (le_trans (pr_mono ?_) (pr_exists_le G _))
    rintro ⟨ω, R⟩ ⟨w, h1, h2, g, hg, hm⟩
    exact ⟨g, mem_erase.2 ⟨hg, mem_univ _⟩, w, h1, h2 g hg ⟨g, rfl, hm⟩, g, rfl, hm⟩
  obtain ⟨g, hg, hbest⟩ : ∃ g ∈ G, m * ((σ - η) / (n - 1)) ≤ ∑ i, a g (μ i) := by
    refine exists_le_of_sum_le ⟨g₀, hg₀⟩ ?_
    rw [sum_const, nsmul_eq_mul, hG, sum_comm]
    calc ((n : ℝ) - 1) * (m * ((σ - η) / (n - 1))) = ∑ _i : Fin m, (σ - η) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      _ ≤ _ := sum_le_sum fun i _ => hsum _
  have hgc := (mem_erase.1 hg).1
  obtain ⟨Λ, hΛ, hp⟩ := listing_proof n Ω Key St Msg M W Y C Z Cl N D K q (N.others g) (· = g) T
    (by rintro j _ hj rfl; exact hD j _ hgc hj) (hb g hgc)
  exact ⟨g, hgc, Λ, hΛ, levels_proof.1 Ω _ M W Y C Z Cl _ K q Q Λ T _ μ μ' hinj (fun v => hB v.1) hK0 hKq hQ
    (div_pos (sub_pos.2 hη) hn') (hbest.trans (sum_le_sum fun i _ => hp _)) hbits⟩

end LowerBounds.Rounds
