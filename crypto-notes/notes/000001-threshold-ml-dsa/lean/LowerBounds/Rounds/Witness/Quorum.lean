import LowerBounds.Rounds.Witness.SameHop
import LowerBounds.Rounds.Proof.SameHopCounts
/-! # One key with fixed owners: the bound on silence at the last votes is met, and a control

Each party that is awake hashes one public point and sends an echo of the value to all. A certificate holds the echoes of
the owners `O` of one key. If the assembler takes only the echoes that arrive with its last step, a certificate forms
exactly when no owner is silent, and the bound of `SilenceMean` holds with equality up to the term in `η`. If the assembler
keeps the echoes of tick 1, silence at tick 2 does no harm. Then the adversary that drops an owner's last vote always wins, and
the bound fails without its term. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable (n : ℕ) (M W Y : Type) [Inhabited W] (O : Finset (Fin (n + 1))) (keep : Bool)

/-- The echoes that a party holds after a step: those that arrive now, and the older ones if it keeps them. -/
def held {α Y : Type} (keep : Bool) (s : Option (Y × (α → Option Y))) (box : α → Option Y) (b : α) : Option Y :=
  if keep then (box b).or (s.bind (·.2 b)) else box b

def quorum : Network (n + 1) Unit Unit (Option (Y × (Fin (n + 1) → Option Y))) Y M W Y Y (Fin (n + 1) → Option Y) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  key _ := ()
  init _ _ := none
  fmt _ := ⟨id, fun c z => if ∀ h ∈ O, z h = some c then some default else none⟩
  step _ h s box := .ask () default fun y => .ret (some (y, update (held keep s box) h (some y)), fun _ => some y)
  out s := s

variable {n M W Y}
theorem quorum_asks (μ : M) (R : W → Y) (A) (st) (r : ℕ) (h : Fin (n + 1)) :
    ((quorum n M W Y O keep).asks μ R A st r h).Sublist [(default, h)] := by
  unfold Network.asks; split_ifs
  · exact List.Sublist.refl _
  · simp

theorem quorum_tr (μ : M) (R : W → Y) (A) (st) : ∀ r, (((quorum n M W Y O keep).upTo μ A st r).tr R).length ≤ r * (n + 1)
  | 0 => Nat.zero_le _
  | r + 1 => by
    have ih := quorum_tr μ R A st r
    have c2 := (Network.flatten_sublist (quorum_asks O keep μ R A st r)).length_le
    simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn, comp_apply, List.length_cons, List.length_nil,
      zero_add, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at c2
    rw [Network.tr_succ, List.length_append]
    simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn, comp_apply]
    rw [add_mul]; omega

theorem quorum_wakes (μ : M) (R : W → Y) {A : ℕ → Fin (n + 1) → Prop} (h0 : A 0 0) (h : Fin (n + 1)) :
    ∀ r, (quorum n M W Y O keep).wakes ((quorum n M W Y O keep).cfg μ R A (fun _ => none) (r + 1)) h
  | 0 => by
    have w0 : (quorum n M W Y O keep).wakes ((quorum n M W Y O keep).cfg μ R A (fun _ => none) 0) 0 := Or.inl rfl
    rw [Network.cfg_succ]
    by_cases e : h = 0
    · exact Or.inl (e ▸ w0)
    · refine Or.inr ⟨0, ?_⟩
      simp only [Network.inbox, Network.turn, if_pos (And.intro h0 w0)]
      simp [quorum, Ne.symm e, Tree.run]
  | r + 1 => by rw [Network.cfg_succ]; exact Or.inl (quorum_wakes μ R h0 h r)

/-- The output of a party that is not silent: all echoes, but those of silent parties if old echoes are dropped. -/
theorem quorum_out (μ : M) (R : W → Y) {B : Finset (Fin (n + 1))} {a : Fin (n + 1)} (ha : a ∉ B) :
    ((quorum n M W Y O keep).hop μ () ∅ B a).run R =
      some (R default, fun b => if keep = false ∧ b ∈ B then none else some (R default)) := by
  set N := quorum n M W Y O keep
  set A : ℕ → Fin (n + 1) → Prop := fun r h => Speaks ∅ B r h ∧ (r ≤ 2 ∨ h = a)
  have w := quorum_wakes O keep μ R (A := A) (by simp [A, Speaks])
  have t : ∀ r h, A (r + 1) h → N.turn μ R A (fun _ => none) (r + 1) h =
      (some (R default, update (held keep ((N.cfg μ R A (fun _ => none) (r + 1)).st h)
        (N.inbox (N.cfg μ R A (fun _ => none) (r + 1)) h)) h (some (R default))), fun _ => some (R default)) :=
    fun r h h1 => by rw [Network.turn, if_pos ⟨h1, w h r⟩]; rfl
  have c2 : N.cfg μ R A (fun _ => none) 2 = _ := N.cfg_succ μ R A _ 1
  have c3 : N.cfg μ R A (fun _ => none) 3 = _ := N.cfg_succ μ R A _ 2
  have c4 : N.cfg μ R A (fun _ => none) 4 = _ := N.cfg_succ μ R A _ 3
  have in2 : ∀ b, b ≠ a → N.inbox (N.cfg μ R A (fun _ => none) 2) a b = some (R default) := fun b e => by
    rw [Network.inbox, if_pos (by simpa [N, quorum] using e), c2]
    simp only [t 0 b (by simp [A, Speaks])]
  have in3 : ∀ b, b ≠ a → N.inbox (N.cfg μ R A (fun _ => none) 3) a b =
      if b ∈ B then none else some (R default) := fun b e => by
    rw [Network.inbox, if_pos (by simpa [N, quorum] using e), c3]
    split_ifs with hb
    · simp only [Network.turn]; rw [if_neg fun h => h.1.1.2 ⟨hb, le_rfl⟩]
    · simp only [t 1 b (by simp [A, Speaks, hb])]
  rw [Network.hop, Tree.run_map]
  change (N.cfg μ R A (fun _ => none) 4).st a = _
  rw [c4]
  simp only [t 2 a (by simp [A, Speaks, ha]), Option.some.injEq, Prod.mk.injEq, true_and]
  funext b
  by_cases e : b = a
  · rw [e, update_self, if_neg fun h => ha h.2]
  · rw [update_of_ne e, held, in3 b e]
    cases keep
    · simp
    · have : ((N.cfg μ R A (fun _ => none) 3).st a).bind (·.2 b) = some (R default) := by
        rw [c3]
        simp only [t 1 a (by simp [A, Speaks, ha]), Option.bind_some, update_of_ne e, held, in2 b e]
        simp
      rw [this]
      by_cases hb : b ∈ B <;> simp [hb]

/-- What others hold from the honest party `h` is nothing, or the true value at the point. -/
theorem quorum_sound (μ : M) (R : W → Y) (A) (h : Fin (n + 1)) : ∀ r, Sound (· = h) R
    (fun x => (∀ b y, x.sent h b = some y → y = R default) ∧
      ∀ a ≠ h, ∀ s y, x.st a = some s → s.2 h = some y → y = R default)
    ((quorum n M W Y O keep).upTo μ A (fun _ => none) r)
  | 0 => ⟨by simp, by simp⟩
  | r + 1 => (quorum_sound μ R A h r).bind fun x hx => by
    unfold Network.tick Oracle.Tree.map
    refine Sound.bind (fun o ho => ?_) (Sound.all (Φ := fun a o =>
      (a = h → ∀ b y, o.2 b = some y → y = R default) ∧
        (a ≠ h → ∀ s y, o.1 = some s → s.2 h = some y → y = R default)) fun a => ?_)
    · exact ⟨(ho h).1 rfl, fun a ha => (ho a).2 ha⟩
    split_ifs
    · have key : ∀ y', a ≠ h → ∀ (s : Y × (Fin (n + 1) → Option Y)) y,
          some (y', update (held keep (x.st a) ((quorum n M W Y O keep).inbox x a)) a (some y')) = some s →
            s.2 h = some y → y = R default := by
        rintro y' ha _ y ⟨⟩ hs
        have box : ∀ y, (quorum n M W Y O keep).inbox x a h = some y → y = R default := fun y e => by
          simp only [Network.inbox] at e
          split_ifs at e
          exact hx.1 a y e
        simp only [update_of_ne ha.symm, held] at hs
        split_ifs at hs
        · rcases Option.or_eq_some_iff.1 hs with e | ⟨-, e⟩
          · exact box y e
          · obtain ⟨s, e1, e2⟩ := Option.bind_eq_some_iff.1 e
            exact hx.2 a ha s y e1 e2
        · exact box y hs
      exact ⟨⟨fun _ b y e => (Option.some.inj e).symm, key _⟩, fun c y' => ⟨fun e => absurd e c, key _⟩⟩
    · exact ⟨by simp, hx.2 a⟩

theorem quorum_forms (μ : M) (R : W → Y) {f : ℕ} (hO : O.card + f = n + 1) {B : Finset (Fin (n + 1))} {a : Fin (n + 1)}
    (ha : a ∉ B) (h : keep = true ∨ Disjoint O B) :
    (quorum n M W Y O keep).Forms (fun _ _ => O) f μ ∅ B () R a default := by
  refine ⟨by simp, ha, ⟨_, quorum_out O keep μ R ha, ?_⟩, hO.ge⟩
  refine if_pos fun b hb => if_neg fun c => ?_
  rcases h with h | h
  · simp [h] at c
  · exact disjoint_left.1 h hb c.2

theorem quorum_blocked (μ : M) (R : W → Y) {B : Finset (Fin (n + 1))} {a h : Fin (n + 1)} (ha : a ∉ B) (hO : h ∈ O)
    (hB : h ∈ B) {w : W} : ¬((quorum n M W Y O false).fmt ()).Lands R (((quorum n M W Y O false).hop μ () ∅ B a).run R) w := by
  rintro ⟨z, h1, h2⟩
  rw [quorum_out O false μ R ha] at h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  simp only [quorum] at h2
  split_ifs at h2 with c
  simpa [hB] using c h hO

variable [Fintype W] [Fintype Y] [Inhabited Y]
/-- The premises of `SilenceMean` that do not speak of a silent owner, and a set $X$ of at most one point. -/
theorem quorum_meets (μ : M) (f : ℕ) (h2 : 2 ≤ O.card) :
    (∀ ω R B₀ B₁ a, (((quorum n M W Y O keep).hop μ ω B₀ B₁ a).tr R).length ≤ 4 * (n + 1)) ∧
    (∀ q B₀ B₁ a h, a ≠ h → (quorum n M W Y O keep).bypass (fun _ _ => O) μ q B₀ B₁ a h ≤ (q + 1) / Fintype.card Y) ∧
    ∀ ω R, ((quorum n M W Y O keep).ready (fun _ _ => O) f μ ω R).card ≤ 1 := by
  refine ⟨fun _ R _ _ _ => by rw [Network.hop, Tree.tr_map]; exact quorum_tr O keep μ R _ _ 4,
    fun q B₀ B₁ a h hne => ?_, fun ω R => card_le_one_iff_subset_singleton.2 ⟨default, fun w hw => ?_⟩⟩
  · refine (sum_le_sum (g := fun _ => (1 : ℝ) / Fintype.card Y) fun t _ => ?_).trans (le_of_eq (by simp; ring))
    rw [← agree W Y fun _ : Unit => default]
    refine pr_mono ?_
    rintro ⟨_, R, R'⟩ ⟨w, z, h1, h2⟩
    have s := Sound.redirect (Φ := fun o : Option (Y × (Fin (n + 1) → Option Y)) =>
      ∀ s y, o = some s → s.2 h = some y → y = R default) R' t
      (P := (quorum n M W Y O keep).hop μ () B₀ B₁ a) ((quorum_sound O keep μ R _ h 4).bind fun x hx => hx.2 a hne)
    have h3 : z h = some (R' w) ∧ default = w := by
      by_cases hz : ∀ b ∈ O, z b = some (R' w)
      · have : default = w ∧ h ∈ O := by
          simpa [Format.owned, quorum, if_pos hz, Option.filter, and_comm] using h2
        exact ⟨hz h this.2, this.1⟩
      · simp [Format.owned, quorum, if_neg hz] at h2
    obtain ⟨h3, rfl⟩ := h3
    exact (s _ _ h1 h3).symm
  · obtain ⟨-, a, ha⟩ := (mem_filter.1 hw).2
    obtain ⟨h, hh, hne⟩ := exists_mem_ne (by omega : 1 < O.card) a
    obtain ⟨r, -, hm⟩ := (Network.mem_tr _ μ R 3).1
      (answer_queries_proof _ _ _ _ _ _ _ _ _ _ _ μ _ _ 3 R h w (mem_filter.1 (ha h hh hne)).2)
    have := (quorum_asks O keep μ R _ _ r h).subset hm
    simpa using this

/-- **The bound is met.** With fresh echoes alone, no certificate forms without an owner's last vote, and a certificate survives
`j` silent parties with chance exactly $\binom{f}{j} / \binom{n+1}{j}$, which is the first term of `SilenceMean`. -/
theorem quorum_tight (μ : M) {f : ℕ} (j : ℕ) (hO : O.card + f = n + 1) (h1 : O.Nonempty) :
    (∀ B h, h ∈ B → (quorum n M W Y O false).unheard (fun _ _ => O) μ B h = 0) ∧
    ∑ B₁ ∈ powersetCard j (univ : Finset (Fin (n + 1))), (pr fun x : Unit × (W → Y) =>
      ∃ a w, (quorum n M W Y O false).Forms (fun _ _ => O) f μ ∅ B₁ x.1 x.2 a w) = f.choose j := by
  constructor
  · intro B h hB
    rw [Network.unheard, pr_eq]
    refine (congrArg avg (funext fun x => ind_neg ?_)).trans (avg_const 0)
    rintro ⟨a, -, ha, w, z, e1, e2⟩
    rw [← Network.deaf_out _ μ x.1 x.2 hB ha] at e1
    obtain ⟨e3, e4⟩ := Option.filter_eq_some_iff.1 e2
    exact quorum_blocked O μ x.2 ha (by simpa using e4) hB ⟨z, e1, e3⟩
  · have each : ∀ B₁ : Finset (Fin (n + 1)), (pr fun x : Unit × (W → Y) =>
        ∃ a w, (quorum n M W Y O false).Forms (fun _ _ => O) f μ ∅ B₁ x.1 x.2 a w) = ind (Disjoint O B₁) := fun B₁ => by
      rw [pr_eq]
      refine (congrArg avg (funext fun x => ind_congr ⟨?_, fun hd => ?_⟩)).trans (avg_const _)
      · rintro ⟨a, w, -, ha, hl, -⟩
        exact disjoint_left.2 fun h hh hB => quorum_blocked O μ x.2 ha hh hB hl
      · obtain ⟨a, ha⟩ := h1
        exact ⟨a, default, quorum_forms O false μ x.2 hO (disjoint_left.1 hd ha) (Or.inr hd)⟩
    simp only [each]
    rw [sum_ind_card]
    have e : f = Oᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
    rw [e, ← card_powersetCard]
    congr 2
    ext B
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_left]
    exact and_comm

/-- **The bound is below one, and close.** Four parties, three owners, one silent party: the chance is 1/4, and
`SilenceMean` gives 1/4 plus 272 over the number of hash values. -/
theorem four_parties (μ : M) :
    let N := quorum 3 M W Y (univ.erase 3) false
    let chance := (∑ B₁ ∈ powersetCard 1 (univ : Finset (Fin 4)), pr fun x : Unit × (W → Y) =>
      ∃ a w, N.Forms (fun _ _ => univ.erase 3) 1 μ ∅ B₁ x.1 x.2 a w) / Nat.choose 4 1
    let bound := (∑ x : Unit × (W → Y), ((N.ready (fun _ _ => univ.erase 3) 1 μ x.1 x.2).card : ℝ)) /
      Fintype.card (Unit × (W → Y)) * Nat.choose 1 1 / Nat.choose 4 1 + (1 : ℕ) * 0 + (4 : ℕ) ^ 2 * (17 / Fintype.card Y)
    chance = 1 / 4 ∧ chance ≤ bound ∧ bound ≤ 1 / 4 + 272 / Fintype.card Y := by
  intro N chance bound
  obtain ⟨m1, m2, m3⟩ := quorum_meets (univ.erase (3 : Fin 4)) false (M := M) (W := W) (Y := Y) μ 1 (by decide)
  obtain ⟨t1, t2⟩ := quorum_tight (univ.erase (3 : Fin 4)) (M := M) (W := W) (Y := Y) μ (f := 1) 1 (by decide) ⟨0, by decide⟩
  refine ⟨by simp only [chance, N, t2]; norm_num, silence_mean_proof 4 _ _ _ _ _ _ _ _ _ N _ 1 1 16 μ _ 0 (by norm_num) m1
    (by positivity) (fun B₀ B₁ a h hne => (m2 16 B₀ B₁ a h hne).trans (by norm_num)) fun B _ h hh => (t1 B h hh).le, ?_⟩
  have : avg (fun x : Unit × (W → Y) => ((N.ready (fun _ _ => univ.erase 3) 1 μ x.1 x.2).card : ℝ)) ≤ 1 :=
    avg_le fun x => by exact_mod_cast m3 x.1 x.2
  rw [avg] at this
  have e : ((4 : ℕ) : ℝ) ^ 2 * (17 / Fintype.card Y) = 272 / Fintype.card Y := by push_cast; ring
  simp only [bound, e]
  norm_num at this ⊢
  linarith

/-- **Control.** If the assembler keeps the echoes of tick 1, the other premises still hold, the adversary that drops
an owner's last vote always wins, and a certificate always forms: the bound without its term in $\varepsilon_b$ is false. -/
theorem keeper_survives (μ : M) (hY : 1000 ≤ Fintype.card Y) :
    let N := quorum 3 M W Y (univ.erase 3) true
    (∀ ω R B₀ B₁ a, ((N.hop μ ω B₀ B₁ a).tr R).length ≤ 16) ∧
    (∀ B₀ B₁ a h, a ≠ h → N.bypass (fun _ _ => univ.erase 3) μ 16 B₀ B₁ a h ≤ 17 / Fintype.card Y) ∧
    N.unheard (fun _ _ => univ.erase 3) μ {0} 0 = 1 ∧
    ¬(∑ B₁ ∈ powersetCard 1 (univ : Finset (Fin 4)), pr fun x : Unit × (W → Y) =>
        ∃ a w, N.Forms (fun _ _ => univ.erase 3) 1 μ ∅ B₁ x.1 x.2 a w) / Nat.choose 4 1 ≤
      (∑ x : Unit × (W → Y), ((N.ready (fun _ _ => univ.erase 3) 1 μ x.1 x.2).card : ℝ)) /
        Fintype.card (Unit × (W → Y)) * Nat.choose 1 1 / Nat.choose 4 1 + (4 : ℕ) ^ 2 * (17 / Fintype.card Y) := by
  intro N
  obtain ⟨m1, m2, m3⟩ := quorum_meets (univ.erase (3 : Fin 4)) true (M := M) (W := W) (Y := Y) μ 1 (by decide)
  refine ⟨m1, fun B₀ B₁ a h hne => (m2 16 B₀ B₁ a h hne).trans (by norm_num), ?_, ?_⟩
  · rw [Network.unheard, pr_eq]
    refine (congrArg avg (funext fun x => ind_pos ?_)).trans (avg_const 1)
    obtain ⟨-, ha, ⟨z, e1, e2⟩, -⟩ := quorum_forms (univ.erase (3 : Fin 4)) true μ x.2 (f := 1) (by decide)
      (B := {0}) (a := 1) (by decide) (Or.inl rfl)
    refine ⟨1, by decide, ha, default, z, (Network.deaf_out N μ x.1 x.2 (mem_singleton_self 0) ha).symm.trans e1, ?_⟩
    exact Option.filter_eq_some_iff.2 ⟨e2, by simp⟩
  · have each : ∀ B₁ ∈ powersetCard 1 (univ : Finset (Fin 4)), (pr fun x : Unit × (W → Y) =>
        ∃ a w, N.Forms (fun _ _ => univ.erase 3) 1 μ ∅ B₁ x.1 x.2 a w) = 1 := fun B₁ hB => by
      obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (s := B₁) (t := univ)
        (by rw [(mem_powersetCard.1 hB).2]; decide)
      rw [pr_eq]
      exact (congrArg avg (funext fun x => ind_pos ⟨a, default,
        quorum_forms (univ.erase (3 : Fin 4)) true μ x.2 (by decide) ha (Or.inl rfl)⟩)).trans (avg_const 1)
    rw [sum_congr rfl each]
    have h1 : avg (fun x : Unit × (W → Y) => ((N.ready (fun _ _ => univ.erase 3) 1 μ x.1 x.2).card : ℝ)) ≤ 1 :=
      avg_le fun x => by exact_mod_cast m3 x.1 x.2
    rw [avg] at h1
    have h2 : (17 : ℝ) / Fintype.card Y ≤ 17 / 1000 := by gcongr; exact_mod_cast hY
    norm_num at h1 ⊢
    linarith

end LowerBounds.Rounds.Witness
