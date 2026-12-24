import LowerBounds.Rounds.Main
/-! # Two small protocols

The first signs in one round at a public commitment, with three signers. It meets every hypothesis of `OneCorrupt65`, so
the bound is not empty, and two of its three signers are honest. The second relays a secret commitment round a triangle
in three delays. There no lister of the coordinator and the hashing host succeeds, so `Delays65` needs its hypothesis on
`D`. In both, the response is an echo of the challenge that a signer saw, which is all that these forgers can be tested
against. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable (M W Y : Type) [Inhabited W] [Inhabited Y]

/-- One round at the public commitment `default`. Host 0 sends the request, hosts 1 to 3 hash the point and echo the
challenge, and host 0 outputs. -/
def oneRound : Network 4 Unit Unit (Option (Y × Y × Y × Y)) Y M W Y Y (Y × Y × Y) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  key _ := ()
  init _ _ := none
  fmt _ := ⟨id, fun c z => if z = (c, c, c) then some default else none⟩
  step _ h s box :=
    if h = 0 then
      .ret ((box 1).bind fun a => (box 2).bind fun b => (box 3).map fun c => (a, a, b, c), fun _ => some default)
    else .ask () default fun y => .ret (s, fun b => if b = 0 then some y else none)
  out s := s

theorem oneRound_tree (μ : M) : (oneRound M W Y).session μ ((oneRound M W Y).Useful 2) (fun _ => none) 2 =
    .ask 1 default fun a => .ask 2 default fun b => .ask 3 default fun c => .ret (some (a, a, b, c)) := by
  simp [Network.session, Network.upTo, Network.tick, Network.wakes, Network.inbox, Network.Useful, oneRound, Tree.all,
    Tree.bind, Oracle.Tree.map, Tree.relabel, SimpleGraph.dist_top, Fin.exists_fin_succ]
  rfl

/-- A relay. Host 0 wakes host 1, which sends its secret commitment to host 2, which hashes it and answers host 0. -/
def relay : Network 3 W Unit (W × Option (Y × W × Y)) (W × Y) M W Y Y (W × Y) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  key _ := ()
  init ω h := (if h = 1 then ω else default, none)
  fmt _ := ⟨id, fun c z => if z.2 = c then some z.1 else none⟩
  step _ h s box :=
    if h = 0 then .ret ((s.1, (box 2).map fun m => (m.2, m)), fun b => if b = 1 then some default else none)
    else if h = 1 then .ret (s, fun b => if b = 2 then some (s.1, default) else none)
    else match box 1 with
      | some m => .ask () m.1 fun y => .ret (s, fun b => if b = 0 then some (m.1, y) else none)
      | none => .ret (s, fun _ => none)
  out s := s.2

theorem relay_tree (μ : M) (ω : W) : (relay M W Y).session μ ((relay M W Y).Useful 3) ((relay M W Y).init ω) 3 =
    .ask 2 ω fun y => .ret (some (y, ω, y)) := by
  simp [Network.session, Network.upTo, Network.tick, Network.wakes, Network.inbox, Network.Useful, relay, Tree.all,
    Tree.bind, Oracle.Tree.map, Tree.relabel, SimpleGraph.dist_top, Fin.exists_fin_succ]
  rfl

variable [Fintype Y] [Fintype W]

omit [Inhabited W] in
/-- Two independent rows agree at a point with chance one over the number of hash values. -/
theorem agree {Ω : Type} [Fintype Ω] [Nonempty Ω] (w : Ω → W) :
    pr (fun x : Ω × (W → Y) × (W → Y) => x.2.1 (w x.1) = x.2.2 (w x.1)) = 1 / Fintype.card Y := by
  rw [pr_eq, avg_prod]
  have : ∀ ω, (avg fun x : (W → Y) × (W → Y) => ind (x.1 (w ω) = x.2 (w ω))) = 1 / Fintype.card Y := fun ω => by
    rw [avg_prod]
    have : ∀ R : W → Y, (avg fun R' : W → Y => ind (R (w ω) = R' (w ω))) = 1 / Fintype.card Y := fun R => by
      rw [avg_eval (w ω) fun y => ind (R (w ω) = y)]
      simpa using avg_single (R (w ω)) fun _ => 1
    simp only [this, avg_const]
  simp only [this, avg_const]

omit [Inhabited W] [Inhabited Y] [Fintype W] in
theorem balanced {Z : Type} (c : Y → Z → Option W) :
    (⟨id, c⟩ : Format W Y Y Z).Balanced (1 / Fintype.card Y) (1 / Fintype.card Y) := fun y => by
  have : pr (fun y' : Y => id y' = y) = 1 / Fintype.card Y := by
    rw [pr_eq]; simpa [eq_comm] using avg_single y fun _ => 1
  exact ⟨this.ge, this.le⟩

/-- With one commitment there is one class, and conversion changes nothing. -/
def same (V W C Z : Type) [Inhabited W] : Convert V W C Z Unit where
  cls _ w := if w = default then some () else none
  target _ _ := default
  φ _ _ := 1
  conv _ σ := σ.2

theorem same_moves {V W Y C Z : Type} [Inhabited W] {F : Format W Y C Z} {R : W → Y} {o : Option (Y × Z)} (v : V)
    (h : F.Lands R o default) : (same V W C Z).Moves F v o default := by
  obtain ⟨z, ho, hc⟩ := h
  exact ⟨(), _, z, ho, if_pos rfl, hc⟩

theorem oneRound_lands (μ : M) (R : W → Y) :
    ((oneRound M W Y).fmt ()).Lands R ((oneRound M W Y).sig 2 μ () R) default := by
  refine ⟨(R default, R default, R default), ?_, by simp [oneRound]⟩
  change ((oneRound M W Y).session μ (fun _ _ => True) (fun _ => none) 2).run R = _
  rw [← (light_cone 4 _ _ _ _ _ _ _ _ _ (oneRound M W Y) 2 (fun _ => False) 0 μ _ R).1, oneRound_tree]
  rfl

theorem oneRound_signs (μ : M) (E : Unit → (W → Y) → W → Prop) (hE : ∀ R, E () R default) :
    (oneRound M W Y).signs 2 E μ = 1 := by
  rw [Network.signs, pr_eq, ← avg_const (α := Unit × (W → Y)) 1]
  congr 1; funext x
  exact ind_pos ⟨default, oneRound_lands M W Y μ x.2, hE _⟩

theorem oneRound_omitted (μ : M) :
    (oneRound M W Y).omitted 2 (· ≠ (oneRound M W Y).coord) 3 μ ≤ 4 / Fintype.card Y := by
  have : ∀ t ∈ range 4, pr (fun x : Unit × (W → Y) × (W → Y) => ((oneRound M W Y).fmt ()).Valid x.2.2
      (redirect (· ≠ (0 : Fin 4)) x.2.1 x.2.2 t
        ((oneRound M W Y).session μ ((oneRound M W Y).Useful 2) (fun _ => none) 2))) ≤ 1 / Fintype.card Y := fun t _ => by
    rw [← agree W Y fun _ : Unit => default, oneRound_tree]
    refine pr_mono ?_
    rintro ⟨_, R, R'⟩ ⟨w, z, h1, h2⟩
    have hz : z = (R' w, R' w, R' w) := by by_contra h; simp [oneRound, h] at h2
    subst hz
    obtain rfl : default = w := by simpa [oneRound] using h2
    cases t <;> simpa [redirect] using h1
  refine (sum_le_sum this).trans (le_of_eq ?_)
  simp; ring

theorem small {η : ℝ} (h : η ≤ 1 / 2) :
    ((1 : ℕ) : ℝ) * (3 : ℕ) * Fintype.card Unit / ((1 - η) / (((4 : ℕ) : ℝ) - 1)) ^ 2 ≤ 128 := by
  rw [div_le_iff₀ (pow_pos (div_pos (by linarith) (by norm_num)) 2)]
  simp only [Fintype.card_unit, Nat.cast_one, Nat.cast_ofNat]
  nlinarith

/-- **The bound is not empty.** With ML-DSA-65's number of challenges, the one-round protocol meets the hypotheses of
`OneCorrupt65` at `K = 1`, `q = 3` and `P = 1`. So the coordinator with one of the three signers forges at a cost under
$2^{192}$ calls for each success. -/
theorem oneRound_falls (hY : Fintype.card Y = ballSize 49) :
    let m := requests 1 3 (Fintype.card Unit) (ballSize 49)
    let m' := targets 1 3 (Fintype.card Unit) (ballSize 49)
    let N := oneRound (Fin m ⊕ Fin m') W Y
    ∃ g, g ≠ 0 ∧ ∃ Λ : Lister (N.against 2 (N.others g)) 1 3,
      ((0 : ℕ) + m * (3 : ℕ) + m' : ℝ) < 2 ^ 192 * success Λ (same _ W Y _) Sum.inl Sum.inr := by
  intro m m' N
  have hB : (8 : ℝ) ≤ Fintype.card Y := by
    have : 8 ≤ ballSize 49 := by rw [ball49]; norm_num
    rw [hY]; exact_mod_cast this
  have hη : (4 : ℝ) / Fintype.card Y ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨g, hg, Λ, -, h⟩ := one_corrupt65 4 _ _ _ _ (Fin m ⊕ Fin m') _ _ _ _ Unit N 2 1 3 0 (same _ W Y _) 1
    (4 / Fintype.card Y) Sum.inl Sum.inr (by rw [Sum.elim_inl_inr]; exact injective_id)
    (fun j g hg hj => by
      have := (triangle 4 _ _ _ _ _ _ _ _ _ N j g hj.1 hg hj.2).1
      omega)
    (fun g hg ω μ R => by
      change (Tree.tr R (Network.session _ μ _ (fun _ => none) 2)).length ≤ 3 ∧
        List.countP _ (Tree.tr R (Network.session _ μ _ (fun _ => none) 2)) ≤ 1
      rw [oneRound_tree]
      fin_cases g <;> simp [Tree.tr, same])
    (fun k c => by
      have := balanced W Y (fun c z => if z = (c, c, c) then some default else none) c
      rw [← hY]
      exact ⟨le_trans (div_le_div_of_nonneg_right (by norm_num) (by linarith)) this.1,
        this.2.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))⟩)
    (by norm_num) one_pos (by norm_num) (Nat.zero_le _) (by linarith)
    (fun μ => (oneRound_signs _ W Y μ _ fun R _ _ _ => same_moves _ (oneRound_lands _ W Y μ R)).ge)
    (oneRound_omitted _ W Y)
    (by
      have h8 : (128 : ℝ) ≤ 2 ^ (154.6 : ℝ) := by
        calc (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      exact le_trans (small hη) h8)
  exact ⟨g, hg, Λ, h⟩

/-- The relay takes exactly the length of the triangle. It always signs, and the
omitted-query forgers win with summed chance two over the number of hash values. -/
theorem relay_signs (μ : M) : (relay M W Y).triangle 1 2 = 3 ∧
    (relay M W Y).signs 3 (fun _ _ _ => True) μ = 1 ∧ (relay M W Y).omitted 3 (· = 2) 1 μ ≤ 2 / Fintype.card Y := by
  refine ⟨by simp [Network.triangle, relay, SimpleGraph.dist_top], ?_, ?_⟩
  · rw [Network.signs, pr_eq, ← avg_const (α := W × (W → Y)) 1]
    congr 1; funext x
    refine ind_pos ⟨x.1, ⟨(x.1, x.2 x.1), ?_, by simp [relay]⟩, trivial⟩
    change ((relay M W Y).session μ (fun _ _ => True) ((relay M W Y).init x.1) 3).run x.2 = _
    rw [← (light_cone 3 _ _ _ _ _ _ _ _ _ (relay M W Y) 3 (· = 1) 2 μ _ x.2).1, relay_tree]
    rfl
  · have : ∀ t ∈ range 2, pr (fun x : W × (W → Y) × (W → Y) => ((relay M W Y).fmt ()).Valid x.2.2
        (redirect (· = 2) x.2.1 x.2.2 t ((relay M W Y).session μ ((relay M W Y).Useful 3) ((relay M W Y).init x.1) 3))) ≤
        1 / Fintype.card Y := fun t ht => by
      rw [← agree W Y fun w : W => w]
      refine pr_mono ?_
      rintro ⟨ω, R, R'⟩ ⟨w, z, h1, h2⟩
      rw [relay_tree] at h1
      have h3 : R ω = R' w ∧ (ω, R ω) = z := by cases t <;> simpa [redirect] using h1
      obtain ⟨h3, rfl⟩ := h3
      have : ω = w := by simpa [relay, h3] using h2
      subst this; exact h3
    refine (sum_le_sum this).trans (le_of_eq ?_)
    simp; ring

/-- In the relay, with host 1 honest, a session ends on a list of `K` points with chance at most `K` over the number of
commitments, for every lister and every conversion. So `Listing` fails once `D` reaches the length of the triangle. -/
theorem relay_unlisted {Cl : Type} {K L : ℕ} (Λ : Lister ((relay M W Y).against 3 (· = 1)) K L)
    (T : Convert _ W Y _ Cl) (μ : M) : ends Λ T μ ≤ K / Fintype.card W := by
  have view : ∀ ω, ((relay M W Y).against 3 (· = 1)).view ω = ((relay M W Y).against 3 (· = 1)).view default := fun ω => by
    refine Prod.ext rfl (funext fun h => ?_)
    by_cases e : h = 1 <;> simp [Network.against, relay, e]
  rw [ends, pr_eq, avg_prod, avg_comm]
  refine avg_le fun R => ?_
  set l := (Λ.prog (((relay M W Y).against 3 (· = 1)).view default) μ).run R
  calc _ ≤ avg fun ω : W => ∑ e ∈ l.toFinset, ind (e.1 = ω) := by
        refine avg_mono fun ω => le_trans (ind_mono ?_) (ind_list_le l fun e => e.1 = ω)
        rintro ⟨w, ⟨z, h1, h2⟩, -, h3⟩
        change ((relay M W Y).session μ (fun _ _ => True) ((relay M W Y).init ω) 3).run R = _ at h1
        rw [← (light_cone 3 _ _ _ _ _ _ _ _ _ (relay M W Y) 3 (· = 1) 2 μ _ R).1, relay_tree] at h1
        obtain ⟨h4, rfl⟩ : R ω = R w ∧ (ω, R ω) = z := by simpa [Tree.run] using h1
        have : ω = w := by simpa [Network.against, relay, h4] using h2
        exact ⟨_, view ω ▸ h3, this.symm⟩
    _ ≤ K * (1 / Fintype.card W) := by
        rw [avg_sum]
        exact sum_list_le l (Λ.size default μ R) (by positivity) fun e => le_of_eq (by
          simpa using avg_single e.1 fun _ => 1)
    _ = _ := by ring

/-- The omitted-query bound needs its clause on honest queries. If one honest party hashes the point and echoes the
challenge, the session always signs, while the forger wins with chance one over the number of hash values. -/
theorem honest_query_blocks :
    let F : Format W Y Y Y := ⟨id, fun c z => if z = c then some default else none⟩
    let P : Tree Unit W Y (Option (Y × Y)) := .ask () default fun y => .ret (some (y, y))
    (∀ R, F.Valid R (P.run R)) ∧ pr (fun x : Unit × (W → Y) × (W → Y) =>
      F.Valid x.2.2 (redirect (fun _ => True) x.2.1 x.2.2 0 P)) ≤ 1 / Fintype.card Y := by
  intro F P
  refine ⟨fun R => ⟨default, R default, rfl, by simp [F]⟩, ?_⟩
  rw [← agree W Y fun _ : Unit => default]
  refine pr_mono ?_
  rintro ⟨_, R, R'⟩ ⟨w, z, h1, h2⟩
  obtain ⟨h3, rfl⟩ : R default = R' w ∧ R default = z := by simpa [P, redirect] using h1
  obtain rfl : default = w := by simpa [F, h3] using h2
  exact h3

/-- The level of ML-DSA-65 can be read on the types of `stockFin`, the finite format of the standard's verifier. -/
example (X : Fips204.Xof) (b : Fips204.Bound) (Ω V Cl : Type) [Fintype Ω] [Nonempty Ω] [Fintype Cl] [Nonempty Cl]
    (S : Scheme Ω V (Str 64) (Str (w1Len Fips204.ml65)) (Str (Fips204.ml65.lambda / 4))
      (Set.range fun y : Str (Fips204.ml65.lambda / 4) => Fips204.sampleInBall Fips204.ml65 X b y.1) Common.Bytes) :=
  levels.1 Ω V _ _ _ _ _ Cl S

end LowerBounds.Rounds.Witness
