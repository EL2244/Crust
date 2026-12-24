import LowerBounds.Rounds.Witness.Triangle
import LowerBounds.Rounds.Proof.Follows
import LowerBounds.Rounds.Proof.Entry
import LowerBounds.Rounds.Proof.Prepared
import LowerBounds.Rounds.Proof.Answers
/-! # Small protocols for four remarks

The one-round protocol of `Witness/Triangle` meets the premises of `Follows65`, and those of `Entry65` at one delay when the
message reaches all hosts at once. A scheme with $2^{77}$ prepared commitments meets those of `ManyPrepared`. A host that
queries a point and sends a fixed word does not answer it, while a host that echoes the value does. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable (M W Y : Type) [Inhabited W] [Inhabited Y]

/-! ## Answers -/

/-- Host 1 hashes the point `default`, and sends `say` of the value. -/
def speaker (say : Y → Y) : Network 2 Unit Unit Unit Y M W Y Y Unit where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  key _ := ()
  init _ _ := ()
  fmt _ := ⟨id, fun _ _ => none⟩
  step _ h _ _ := if h = 0 then .ret ((), fun _ => some default) else .ask () default fun y => .ret ((), fun _ => some (say y))
  out _ := none

/-- A host that sends a fixed word queries the point and does not answer it. -/
theorem silent_reader (μ : M) (R : W → Y) :
    (default, 1) ∈ ((speaker M W Y fun _ => default).upTo μ (fun _ _ => True) (fun _ => ()) 2).tr R ∧
      ¬(speaker M W Y fun _ => default).Answers μ (fun _ _ => True) (fun _ => ()) 2 R 1 default := by
  constructor
  · simp [Network.upTo, Network.tick, Network.wakes, Network.inbox, speaker, Tree.all, Tree.bind, Oracle.Tree.map,
      Tree.relabel, Fin.exists_fin_succ, Tree.tr]
  · rintro ⟨y, r, -, ha, b, -, hne⟩
    refine hne ?_
    change _ = ((speaker M W Y fun _ => default).cfg μ R _ _ (r + 1)).sent 1 b
    rw [Network.cfg_succ]
    simp only [Network.turn]
    erw [if_pos ha]
    rfl

/-- A host that echoes the value answers the point. -/
theorem echo_answers [Nontrivial Y] (μ : M) (R : W → Y) :
    (speaker M W Y id).Answers μ (fun _ _ => True) (fun _ => ()) 2 R 1 default := by
  obtain ⟨y, hy⟩ := exists_ne (R default)
  have ha : True ∧ (speaker M W Y id).wakes (((speaker M W Y id).upTo μ (fun _ _ => True) (fun _ => ()) 1).run R) 1 := by
    simp [Network.upTo, Network.tick, Network.wakes, Network.inbox, speaker, Tree.all, Tree.bind, Oracle.Tree.map,
      Tree.relabel, Fin.exists_fin_succ, Tree.run]
  refine ⟨y, 1, by omega, ha, 0, by simp [speaker], fun h => hy ?_⟩
  change _ = ((speaker M W Y id).cfg μ R _ _ (1 + 1)).sent 1 0 at h
  rw [Network.cfg_succ] at h
  simp only [Network.turn] at h
  erw [if_pos ha] at h
  simpa [speaker, Tree.run] using h

variable [Fintype Y] [Fintype W]

omit [Inhabited W] [Inhabited Y] [Fintype W] in
theorem near_balanced {Z : Type} (hY : Fintype.card Y = ballSize 49) (c : Y → Z → Option W) :
    (⟨id, c⟩ : Format W Y Y Z).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49) := fun y => by
  have := balanced W Y c y
  rw [← hY]
  exact ⟨le_trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) this.1,
    this.2.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))⟩

theorem few_bits : (128 : ℝ) ≤ 2 ^ (154.6 : ℝ) :=
  calc (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

omit [Inhabited Y] in
theorem four_small (hY : Fintype.card Y = ballSize 49) : (4 : ℝ) / Fintype.card Y ≤ 1 / 2 := by
  have hB : (8 : ℝ) ≤ Fintype.card Y := by
    have : 8 ≤ ballSize 49 := by rw [ball49]; norm_num
    rw [hY]; exact_mod_cast this
  rw [div_le_iff₀ (by linarith)]; linarith

/-! ## Parties that follow the protocol -/

theorem oneRound_quiet (μ : M) : (oneRound M W Y).quiet 3 μ ≤ 4 / Fintype.card Y := by
  have : ∀ t ∈ range 4, pr (fun x : Unit × (W → Y) × (W → Y) => ((oneRound M W Y).fmt ()).Valid x.2.2
      (redirect (fun _ => False) x.2.1 x.2.2 t ((oneRound M W Y).lastStep μ
        (((oneRound M W Y).firstTicks μ ()).run x.2.1)))) ≤ 1 / Fintype.card Y := fun t _ => by
    rw [← agree W Y fun _ : Unit => default]
    refine pr_mono ?_
    rintro ⟨_, R, R'⟩ ⟨w, z, h1, h2⟩
    have hz : z = (R' w, R' w, R' w) := by by_contra h; simp [oneRound, h] at h2
    subst hz
    obtain rfl : default = w := by simpa [oneRound] using h2
    have e : (oneRound M W Y).lastStep μ (((oneRound M W Y).firstTicks μ ()).run R) =
        .ret (some (R default, R default, R default, R default)) := by
      simp [Network.lastStep, Network.firstTicks, Network.upTo, Network.tick, Network.wakes, Network.inbox,
        Network.Useful, oneRound, Tree.all, Tree.bind, Oracle.Tree.map, Tree.relabel, SimpleGraph.dist_top,
        Fin.exists_fin_succ, Tree.run]
      rfl
    rw [e] at h1
    cases t <;> simpa [redirect] using h1
  refine (sum_le_sum this).trans (le_of_eq ?_)
  simp; ring

/-- The coordinator and one signer, who send only what the protocol prescribes, forge under $2^{192}$ calls. -/
theorem oneRound_follows (hY : Fintype.card Y = ballSize 49) :
    let m := requests 1 3 (Fintype.card Unit) (ballSize 49)
    let m' := targets 1 3 (Fintype.card Unit) (ballSize 49)
    let N := oneRound (Fin m ⊕ Fin m') W Y
    ∃ g, g ≠ 0 ∧ ∃ Λ : Lister (N.against 2 (N.others g)) 1 3,
      ((0 : ℕ) + m * (3 : ℕ) + m' : ℝ) < 2 ^ 192 * success Λ (same _ W Y _) Sum.inl Sum.inr := by
  intro m m' N
  have hη := four_small Y hY
  obtain ⟨g, hg, Λ, -, h⟩ := follows65_proof 4 _ _ _ _ (Fin m ⊕ Fin m') _ _ _ _ Unit N 1 3 0 (same _ W Y _) 1
    (4 / Fintype.card Y) Sum.inl Sum.inr (by rw [Sum.elim_inl_inr]; exact injective_id)
    (fun g hg ω μ R => by
      change (Tree.tr R (Network.session _ μ _ (fun _ => none) 2)).length ≤ 3 ∧
        List.countP _ (Tree.tr R (Network.session _ μ _ (fun _ => none) 2)) ≤ 1
      rw [oneRound_tree]
      fin_cases g <;> simp [Tree.tr, same, N, oneRound])
    (fun _ => near_balanced W Y hY _) (by norm_num) one_pos (by norm_num) (Nat.zero_le _) (by linarith)
    (fun μ => (oneRound_signs _ W Y μ _ fun R _ _ _ => same_moves _ (oneRound_lands _ W Y μ R)).ge)
    (oneRound_quiet _ W Y) (le_trans (small hη) few_bits)
  exact ⟨g, hg, Λ, h⟩

/-! ## A message at all hosts -/

/-- The same protocol when the message reaches all hosts at tick 0. It signs after one delay. -/
def atOnce : Entry 4 Unit Unit (Option (Y × Y × Y × Y)) Y M W Y Y (Y × Y × Y) := ⟨oneRound M W Y, fun _ => True⟩

omit [Fintype Y] [Fintype W] in
theorem atOnce_tree (μ : M) : (atOnce M W Y).session μ ((atOnce M W Y).Useful 1) (fun _ => none) 1 =
    .ask 1 default fun a => .ask 2 default fun b => .ask 3 default fun c => .ret (some (a, a, b, c)) := by
  simp [Entry.session, Entry.upTo, Network.tick, Network.wakes, Network.inbox, Network.Useful, atOnce, oneRound,
    Tree.all, Tree.bind, Oracle.Tree.map, Tree.relabel, SimpleGraph.dist_top]
  rfl

omit [Fintype Y] [Fintype W] in
theorem atOnce_lands (μ : M) (R : W → Y) :
    ((atOnce M W Y).fmt ()).Lands R ((atOnce M W Y).sig 1 μ () R) default := by
  refine ⟨(R default, R default, R default), ?_, by simp [atOnce, oneRound]⟩
  change ((atOnce M W Y).session μ (fun _ _ => True) (fun _ => none) 1).run R = _
  rw [← Entry.useful_run, atOnce_tree]
  rfl

theorem atOnce_omitted (μ : M) : (atOnce M W Y).omitted 1 (· ≠ (atOnce M W Y).coord) 3 μ ≤ 4 / Fintype.card Y := by
  refine le_of_eq_of_le (sum_congr rfl fun t _ => ?_) (oneRound_omitted M W Y μ)
  exact congrArg pr (funext fun x => congrArg (fun P => ((oneRound M W Y).fmt ()).Valid x.2.2
    (redirect (· ≠ (0 : Fin 4)) x.2.1 x.2.2 t P)) ((atOnce_tree M W Y μ).trans (oneRound_tree M W Y μ).symm))

/-- At one delay, the coordinator and one signer forge under $2^{192}$ calls. -/
theorem atOnce_falls (hY : Fintype.card Y = ballSize 49) :
    let m := requests 1 3 (Fintype.card Unit) (ballSize 49)
    let m' := targets 1 3 (Fintype.card Unit) (ballSize 49)
    let N := atOnce (Fin m ⊕ Fin m') W Y
    ∃ F : Finset (Fin 4), F.card = 1 ∧ ∃ Λ : Lister (N.against 1 (N.outside F)) 1 3,
      ((0 : ℕ) + m * (3 : ℕ) + m' : ℝ) < 2 ^ 192 * success Λ (same _ W Y _) Sum.inl Sum.inr := by
  intro m m' N
  have hη := four_small Y hY
  obtain ⟨F, hF, Λ, -, h⟩ := entry65_proof 4 _ _ _ _ (Fin m ⊕ Fin m') _ _ _ _ Unit N 1 1 1 3 0 (same _ W Y _) 1
    (4 / Fintype.card Y) Sum.inl Sum.inr (by rw [Sum.elim_inl_inr]; exact injective_id)
    (fun j g _ hg hjg => (entry_walks_proof 4 _ _ _ _ _ _ _ _ _ N j g hg hjg).1)
    (fun F hF ω μ R => by
      obtain ⟨g, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hF).2
      change (Tree.tr R (Entry.session _ μ _ (fun _ => none) 1)).length ≤ 3 ∧
        List.countP _ (Tree.tr R (Entry.session _ μ _ (fun _ => none) 1)) ≤ 1
      rw [atOnce_tree]
      fin_cases g <;> simp [Tree.tr, same])
    (fun _ => near_balanced W Y hY _) one_pos (by norm_num) one_pos (by norm_num) (Nat.zero_le _) (by linarith)
    (fun μ => by
      rw [Entry.signs, pr_eq]
      exact le_avg fun x => (ind_pos ⟨default, atOnce_lands _ W Y μ x.2, fun _ _ _ =>
        same_moves _ (atOnce_lands _ W Y μ x.2)⟩).ge)
    (atOnce_omitted _ W Y) (by rw [Nat.cast_one, one_mul (1 - _)]; simpa using le_trans (small hη) few_bits)
  exact ⟨F, (mem_powersetCard.1 hF).2, Λ, h⟩

/-! ## Prepared commitments -/

/-- A secret coin picks one of `K'` public commitments, and the session echoes the challenge there. -/
def drawn {K' : ℕ} (pts : Fin K' → W) : Scheme (Fin K') (Unit × (Fin K' → W)) M W Y Y (W × Y) where
  view _ := ((), pts)
  fmt _ := ⟨id, fun c z => if z.2 = c then some z.1 else none⟩
  session ω _ R := some (R (pts ω), pts ω, R (pts ω))

omit [Inhabited W] in
/-- With $2^{77}$ prepared commitments, listing one of them forges under $2^{192}$ calls. -/
theorem drawn_falls (hY : Fintype.card Y = ballSize 49) {K' : ℕ} [NeZero K'] (hK : K' ≤ 2 ^ 77) (pts : Fin K' → W) :
    let m := requests 1 1 1 (ballSize 49)
    let m' := targets 1 1 1 (ballSize 49)
    ∃ Λ : Lister ((drawn (Fin m ⊕ Fin m') W Y pts).withIndex K') 1 1,
      ((0 : ℕ) + m * 1 + m' : ℝ) < 2 ^ 192 * success Λ plainAt Sum.inl Sum.inr := by
  intro m m'
  obtain ⟨Λ, -, h⟩ := many_prepared_proof _ _ (Fin m ⊕ Fin m') _ _ _ _ K' 0 (drawn (Fin m ⊕ Fin m') W Y pts)
    1 Sum.inl Sum.inr (by rw [Sum.elim_inl_inr]; exact injective_id)
    (fun _ => near_balanced _ Y hY _) (NeZero.pos K') (Nat.zero_le _) one_pos
    (fun ν => by
      rw [pr_eq]
      exact le_avg fun x => (ind_pos ⟨x.1, (pts x.1, x.2 (pts x.1)), rfl, by simp [drawn]⟩).ge)
    (by
      have : (K' : ℝ) ≤ 2 ^ 77 := by exact_mod_cast hK
      calc ((K' : ℝ) / 1) ^ 2 ≤ (2 ^ 77) ^ 2 := by rw [div_one]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
        _ = 2 ^ (154 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  exact ⟨Λ, h⟩

end LowerBounds.Rounds.Witness
