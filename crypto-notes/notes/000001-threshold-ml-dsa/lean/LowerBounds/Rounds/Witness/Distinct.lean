import LowerBounds.Rounds.Witness.Triangle
/-! # Votes at one point: the figures for distinct points are met, and the older counts are larger

A leader sends the request, each of the other hosts hashes the one point that the message picks and echoes the value, and
the leader outputs all echoes. Each commitment is a class of its own. The toy has no key. It has $K = L = 1$ in distinct
points on any number of hosts, so the theorems apply up to the full number of classes. The control shows that the counts
of `FewCorrupt65` grow with the number of hosts on the same toy. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable (n : ℕ) {M W : Type} (Y : Type) [Inhabited Y] (pt : M → W)

/-- One round on `n + 2` hosts, at the commitment `pt μ`. -/
def votes : Network (n + 2) Unit Unit (Option (Y × W × (Fin (n + 2) → Option Y))) Y M W Y Y
    (W × (Fin (n + 2) → Option Y)) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  key _ := ()
  init _ _ := none
  fmt _ := ⟨id, fun c z => if ∀ h ≠ 0, z.2 h = some c then some z.1 else none⟩
  step μ h s box := if h = 0 then .ret ((box 1).map fun y => (y, pt μ, box), fun _ => some default)
    else .ask () (pt μ) fun y => .ret (s, fun _ => some y)
  out s := s

/-- Each commitment is its own class and target, and conversion changes nothing. -/
def plain (V W C Z : Type) : Convert V W C Z W where
  cls _ w := some w
  target _ w := w
  φ _ _ := 1
  conv _ σ := σ.2

variable {n Y}
theorem votes_asks (μ : M) (R : W → Y) (A) (st) (r : ℕ) (h : Fin (n + 2)) :
    ((votes n Y pt).asks μ R A st r h).Sublist (if h = 0 then [] else [(pt μ, h)]) := by
  unfold Network.asks
  by_cases e : h = 0 <;> split_ifs <;> simp_all [votes, Tree.tr]

theorem votes_mem {μ : M} {R : W → Y} {A} {st} {D : ℕ} {w : W} {g : Fin (n + 2)}
    (h : (w, g) ∈ ((votes n Y pt).session μ A st D).tr R) : w = pt μ ∧ g ≠ 0 := by
  rw [Network.session, Tree.tr_map, Network.mem_tr] at h
  obtain ⟨r, -, h⟩ := h
  have := (votes_asks pt μ R A st r g).subset h
  by_cases e : g = 0 <;> simp_all

theorem votes_tr (μ : M) (R : W → Y) (A) (st) : ∀ r, (((votes n Y pt).upTo μ A st r).tr R).length ≤ r * (n + 2)
  | 0 => Nat.zero_le _
  | r + 1 => by
    have ih := votes_tr μ R A st r
    have c : ∑ h, ((votes n Y pt).asks μ R A st r h).length ≤ ∑ _h : Fin (n + 2), 1 :=
      sum_le_sum fun h _ => (votes_asks pt μ R A st r h).length_le.trans (by split_ifs <;> simp)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at c
    rw [Network.tr_succ, List.length_append]
    simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn, comp_apply]
    rw [add_mul]; omega

theorem votes_useful (g : Fin (n + 2)) (hg : g ≠ 0) : (votes n Y pt).Useful 2 1 g := by
  have : (votes n Y pt).G.dist g 0 = 1 := (votes n Y pt).dist_adj (by simpa [votes] using hg)
  change 1 + (votes n Y pt).G.dist g 0 ≤ 2
  omega

theorem votes_wakes (μ : M) (R : W → Y) (g : Fin (n + 2)) (hg : g ≠ 0) :
    (votes n Y pt).wakes ((votes n Y pt).cfg μ R ((votes n Y pt).Useful 2) (fun _ => none) 1) g := by
  have w0 : (votes n Y pt).wakes ((votes n Y pt).cfg μ R ((votes n Y pt).Useful 2) (fun _ => none) 0) 0 := Or.inl rfl
  have u0 : (votes n Y pt).Useful 2 0 0 := by simp [Network.Useful, votes]
  rw [Network.cfg_succ]
  refine Or.inr ⟨0, ?_⟩
  simp only [Network.inbox, Network.turn, if_pos (And.intro u0 w0)]
  simp [votes, Ne.symm hg, Tree.run]

/-- Each voter hashes the point in a useful step. -/
theorem votes_hash (μ : M) (R : W → Y) (g : Fin (n + 2)) (hg : g ≠ 0) :
    (pt μ, g) ∈ ((votes n Y pt).session μ ((votes n Y pt).Useful 2) (fun _ => none) 2).tr R := by
  rw [Network.session, Tree.tr_map, Network.mem_tr]
  refine ⟨1, by omega, ?_⟩
  rw [Network.asks, if_pos ⟨votes_useful pt g hg, votes_wakes pt μ R g hg⟩]
  simp [votes, hg, Tree.tr]

theorem votes_out (μ : M) (R : W → Y) : ∃ z : Fin (n + 2) → Option Y, (∀ h ≠ 0, z h = some (R (pt μ))) ∧
    ((votes n Y pt).session μ ((votes n Y pt).Useful 2) (fun _ => none) 2).run R = some (R (pt μ), pt μ, z) := by
  set N := votes n Y pt
  have c1 : N.cfg μ R (N.Useful 2) (fun _ => none) 1 = _ := N.cfg_succ μ R _ _ 0
  have c2 : N.cfg μ R (N.Useful 2) (fun _ => none) 2 = _ := N.cfg_succ μ R _ _ 1
  have c3 : N.cfg μ R (N.Useful 2) (fun _ => none) 3 = _ := N.cfg_succ μ R _ _ 2
  have box : ∀ h ≠ 0, N.inbox (N.cfg μ R (N.Useful 2) (fun _ => none) 2) 0 h = some (R (pt μ)) := fun h e => by
    rw [Network.inbox, if_pos (by simpa [N, votes] using e), c2]
    simp only [Network.turn, if_pos (And.intro (votes_useful pt h e) (votes_wakes pt μ R h e)), N]
    simp [votes, e, Tree.run]
  have w2 : N.wakes (N.cfg μ R (N.Useful 2) (fun _ => none) 2) 0 := Or.inr ⟨1, by rw [box 1 (by simp)]; simp⟩
  have u2 : N.Useful 2 2 0 := by simp [Network.Useful, N, votes]
  refine ⟨_, box, ?_⟩
  rw [Network.session, Tree.run_map]
  change (N.cfg μ R (N.Useful 2) (fun _ => none) 3).st 0 = _
  rw [c3]
  simp only [Network.turn, if_pos (And.intro u2 w2)]
  change (N.inbox (N.cfg μ R (N.Useful 2) (fun _ => none) 2) 0 1).map _ = _
  rw [box 1 (by simp)]
  rfl

theorem votes_lands (μ : M) (R : W → Y) (J : Fin (n + 2) → Prop) :
    ((votes n Y pt).fmt ()).Lands R ((votes n Y pt).sig 2 μ () R) (pt μ) ∧
      (votes n Y pt).Moves 2 J (plain _ W Y _) μ () R (pt μ) := by
  obtain ⟨z, hz, h⟩ := votes_out (n := n) pt μ R
  have e : (votes n Y pt).sig 2 μ () R = some (R (pt μ), pt μ, z) :=
    (light_cone_proof _ _ _ _ _ _ _ _ _ _ (votes n Y pt) 2 (fun _ => False) 0 μ _ R).1.symm.trans h
  have c : ((votes n Y pt).fmt ()).commit (R (pt μ)) (pt μ, z) = some (pt μ) := if_pos hz
  exact ⟨⟨_, e, c⟩, pt μ, _, _, e, rfl, c⟩

theorem votes_distinct (J F : Fin (n + 2) → Prop) : (votes n Y pt).Distinct 2 J F (fun _ w => some w) 1 1 := by
  intro ω μ R
  have one : ∀ s : Set W, (∀ w ∈ s, w = pt μ) → s.ncard ≤ 1 := fun s hs =>
    (Set.ncard_le_ncard (t := {pt μ}) hs (Set.finite_singleton _)).trans (by simp)
  exact ⟨one _ fun w ⟨_, h⟩ => (votes_mem pt h).1, one _ fun w ⟨⟨_, _, h⟩, _⟩ => (votes_mem pt h).1⟩

theorem redirect_honest {L O : Type} (hon : L → Prop) (R R' : W → Y) : ∀ (P : Tree L W Y O) (t : ℕ),
    (∀ e ∈ P.tr R, hon e.2) → redirect hon R R' t P = P.run R
  | .ret _, t, _ => by cases t <;> rfl
  | .ask l x k, t, h => by
    have hl : hon l := h (x, l) (by simp [Tree.tr])
    have ih := fun t => redirect_honest hon R R' (k (R x)) t fun e he => h e (by simp [Tree.tr, he])
    cases t <;> simp only [redirect, if_pos hl, ih, Tree.run]

variable [Fintype Y] [Fintype W]

theorem votes_omitted (q : ℕ) (μ : M) :
    (votes n Y pt).omitted 2 (· ≠ (votes n Y pt).coord) q μ ≤ (q + 1) / Fintype.card Y := by
  have : ∀ t ∈ range (q + 1), pr (fun x : Unit × (W → Y) × (W → Y) => ((votes n Y pt).fmt ()).Valid x.2.2
      (redirect (· ≠ (0 : Fin (n + 2))) x.2.1 x.2.2 t
        ((votes n Y pt).session μ ((votes n Y pt).Useful 2) (fun _ => none) 2))) ≤ 1 / Fintype.card Y := fun t _ => by
    rw [← agree W Y fun _ : Unit => pt μ]
    refine pr_mono ?_
    rintro ⟨_, R, R'⟩ ⟨w, z, h1, h2⟩
    obtain ⟨z', -, h⟩ := votes_out (n := n) pt μ R
    rw [redirect_honest _ _ _ _ _ fun e he => (votes_mem pt (w := e.1) (g := e.2) he).2, h] at h1
    obtain ⟨h3, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    have : pt μ = w := by
      simp only [votes] at h2
      split_ifs at h2
      exact Option.some.inj h2
    exact this ▸ h3
  refine (sum_le_sum this).trans (le_of_eq ?_)
  simp; ring

omit [Fintype W] in
theorem votes_balanced (hY : Fintype.card Y = ballSize 49) (k : Unit) :
    ((votes n Y pt).fmt k).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49) := fun c => by
  have := balanced W Y (fun c (z : W × (Fin (n + 2) → Option Y)) => if ∀ h ≠ 0, z.2 h = some c then some z.1 else none) c
  rw [← hY]
  exact ⟨le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) this.1,
    this.2.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩

omit [Fintype Y] [Fintype W] in
theorem votes_triangle (j g : Fin (n + 2)) (hj : j ≠ 0) (hg : g ≠ 0) (h : j ≠ g) : 2 < (votes n Y pt).triangle j g := by
  have := (triangle_proof _ _ _ _ _ _ _ _ _ _ (votes n Y pt) j g hj hg h).1
  omega

variable (n Y W) in
/-- The leader and some `f` of the `n + 1` voters forge under $2^{192}$ calls, with one call for each list. -/
def Fall (f : ℕ) : Prop :=
  let m := requests 1 1 (Fintype.card W) (ballSize 49)
  let m' := targets 1 1 (Fintype.card W) (ballSize 49)
  ∀ pt : Fin m ⊕ Fin m' → W, ∃ F : Finset (Fin (n + 2)), 0 ∉ F ∧ #F = f ∧
    ∃ Λ : Lister ((votes n Y pt).against 2 ((votes n Y pt).outside F)) 1 1,
      ((0 : ℕ) + m * (1 : ℕ) + m' : ℝ) < 2 ^ 192 * success Λ (plain _ W Y _) Sum.inl Sum.inr

/-- **The full figure.** On any number of hosts, the toy meets the premises of `NamedPoints65` at $K = L = 1$ and
$\sigma = 1$, with up to $2^{154.6}$ classes and one corrupt voter. -/
theorem votes_named [Nonempty W] (hY : Fintype.card Y = ballSize 49) (hW : (Fintype.card W : ℝ) ≤ 2 ^ (154.6 : ℝ)) :
    Fall n W Y 1 := by
  intro pt
  obtain ⟨Λ, -, h⟩ := named_points65_proof _ _ _ _ _ _ _ _ _ _ W (votes n Y pt) 2 1 1 0
    ((votes n Y pt).outside {1}) (· ∈ ({1} : Finset (Fin (n + 2)))) (plain _ W Y _) 1 Sum.inl Sum.inr
    (by rw [Sum.elim_inl_inr]; exact injective_id)
    (fun j g hj hg => votes_triangle pt j g hj.1 (by rw [mem_singleton.1 hg]; simp) fun e => hj.2 (e ▸ hg))
    (votes_distinct pt _ _) (votes_balanced pt hY) one_pos le_rfl (Nat.zero_le _) one_pos
    (fun μ => by
      rw [Network.hashes, pr_eq, ← avg_const (α := Unit × (W → Y)) 1]
      exact avg_mono fun x => (ind_pos ⟨pt μ, (votes_lands pt μ x.2 fun _ => True).1, (votes_lands pt μ x.2 _).2, 1,
        mem_singleton_self _, votes_hash pt μ x.2 1 (by simp)⟩).ge)
    (by simpa using hW)
  exact ⟨{1}, by simp, card_singleton _, Λ, h⟩

theorem near (x η : ℝ) (hx : 0 ≤ x) (hη : η ≤ 0.0001) : x ≤ 1.001 * x * (1 - η) ^ 2 := by
  have h : (0.9999 : ℝ) ^ 2 ≤ (1 - η) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  calc x ≤ 1.001 * x * 0.9999 ^ 2 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by linarith)

theorem votes_share [Nonempty W] (hY : Fintype.card Y = ballSize 49) {f : ℕ} {b : ℝ} (hf : 0 < f) (hn : f ≤ n)
    (h99 : n ≤ 99) (hs : Share f (n + 1) b) (hW : 1.001 * (Fintype.card W : ℝ) ≤ 2 ^ b) : Fall n W Y f := by
  intro pt
  have hB : (10000000 : ℝ) ≤ Fintype.card Y := by
    have : 10000000 ≤ ballSize 49 := by rw [ball49]; norm_num
    rw [hY]; exact_mod_cast this
  have hη : (((303 : ℕ) : ℝ) + 1) / Fintype.card Y ≤ 0.0001 := by
    rw [div_le_iff₀ (by linarith)]; push_cast; linarith
  obtain ⟨F, hF, Λ, -, h⟩ := few_points65_proof _ _ _ _ _ _ _ _ _ _ W (votes n Y pt) f 2 1 1 303 0
    (plain _ W Y _) 1 ((((303 : ℕ) : ℝ) + 1) / Fintype.card Y) Sum.inl Sum.inr
    (by rw [Sum.elim_inl_inr]; exact injective_id) (votes_triangle pt)
    (fun ω μ R => by
      rw [Network.session, Tree.tr_map]
      exact (votes_tr pt μ R _ _ 3).trans (by omega))
    (fun F _ => votes_distinct pt _ _) (votes_balanced pt hY) hf (by omega) one_pos le_rfl (Nat.zero_le _) (by linarith)
    (fun μ => by
      rw [Network.signs, pr_eq, ← avg_const (α := Unit × (W → Y)) 1]
      exact avg_mono fun x => (ind_pos ⟨pt μ, (votes_lands pt μ x.2 fun _ => True).1,
        fun F _ _ => (votes_lands pt μ x.2 _).2⟩).ge)
    (votes_omitted pt 303)
    (by
      generalize (((303 : ℕ) : ℝ) + 1) / Fintype.card Y = η at hη
      have := hs (Fintype.card W) (1 - η) (by linarith) (by
        refine le_trans ?_ hW
        rw [div_le_iff₀ (pow_pos (by linarith) 2)]
        exact near _ η (Nat.cast_nonneg _) hη)
      have e : (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      simpa only [e, Nat.cast_one, one_mul] using this)
  exact ⟨F, fun h0 => (mem_erase.1 ((mem_powersetCard.1 hF).1 h0)).1 rfl, (mem_powersetCard.1 hF).2, Λ, h⟩

/-- **The figures for votes and for 17 signers.** The toy meets the premises of `FewPoints65` at $K = L = 1$, up to a
thousandth below each figure of `ShareFigures` in the number of classes. -/
theorem votes_fall [Nonempty W] (hY : Fintype.card Y = ballSize 49) :
    (1.001 * (Fintype.card W : ℝ) ≤ 2 ^ (150.6 : ℝ) → Fall 3 W Y 1) ∧
    (1.001 * (Fintype.card W : ℝ) ≤ 2 ^ (152.2 : ℝ) → Fall 15 W Y 7) ∧
    (1.001 * (Fintype.card W : ℝ) ≤ 2 ^ (152.5 : ℝ) → Fall 65 W Y 32) ∧
    (1.001 * (Fintype.card W : ℝ) ≤ 2 ^ (146.4 : ℝ) → Fall 16 W Y 1) :=
  ⟨votes_share hY (by norm_num) (by norm_num) (by norm_num) share_figures_proof.1,
    votes_share hY (by norm_num) (by norm_num) (by norm_num) share_figures_proof.2.1,
    votes_share hY (by norm_num) (by norm_num) (by norm_num) share_figures_proof.2.2.1,
    votes_share hY (by norm_num) (by norm_num) (by norm_num) share_figures_proof.2.2.2⟩

omit [Fintype Y] [Fintype W] in
/-- **Control.** On the same toy, the counts of `FewCorrupt65` are at least the number of corrupt voters and the number of
all voters. -/
theorem votes_counted [Nonempty M] (F : Finset (Fin (n + 2))) (h0 : 0 ∉ F) {K q : ℕ}
    (h : (votes n Y pt).Bounded 2 ((votes n Y pt).outside F) (· ∈ F) (fun _ w => some w) K q) : #F ≤ K ∧ n + 1 ≤ q := by
  obtain ⟨μ⟩ := ‹Nonempty M›
  obtain ⟨h1, h2⟩ := h () μ fun _ => default
  have count : ∀ (G : Finset (Fin (n + 2))) (l : List (W × Fin (n + 2))), (∀ g ∈ G, (pt μ, g) ∈ l) → #G ≤ l.length :=
    fun G l hl => by
      rw [← List.length_map Prod.snd]
      exact (card_le_card fun g hg => List.mem_toFinset.2 (List.mem_map.2 ⟨_, hl g hg, rfl⟩)).trans (List.toFinset_card_le _)
  refine ⟨le_trans ?_ h2, le_trans ?_ h1⟩
  · rw [List.countP_eq_length_filter]
    exact count F _ fun g hg => List.mem_filter.2 ⟨votes_hash pt μ _ g fun e => h0 (e ▸ hg), by simp [hg]⟩
  · exact le_trans (by simp) (count (univ.erase 0) _ fun g hg => votes_hash pt μ (fun _ => default) g (mem_erase.1 hg).1)

end LowerBounds.Rounds.Witness
