import LowerBounds.Resharing.Witness.Live
import LowerBounds.Common.Oracle
/-! # One share tells nothing of the key

If the old party posts no share, the view of one new party `z` depends on the world only through the share of `z`, on
every schedule that delivers no approval. That share is independent of the key. -/
noncomputable section
namespace LowerBounds.Resharing.Toy
open Classical
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Fintype K]

/-- Two states look the same to the network and to party `z`. -/
structure Alike (z : Fin 3) (c c' : Cfg (T K)) : Prop where
  board : c.board = c'.board
  clock : c.clock = c'.clock
  orc : c.orc = c'.orc
  done : ∀ q, (c.host q).done = (c'.host q).done
  tags : ∀ q, (c.queue q).map (fun m => (m.src, m.sent)) = (c'.queue q).map fun m => (m.src, m.sent)
  host : c.host (.new z) = c'.host (.new z)
  queue : c.queue (.new z) = c'.queue (.new z)
  minted : c.minted (.new z) = c'.minted (.new z)
  part : share (c.host (.old ())).poly z = share (c'.host (.old ())).poly z

theorem tags_filter {l l' : List (Msg (T K))} (h : l.map (fun m => (m.src, m.sent)) = l'.map fun m => (m.src, m.sent))
    (g : (T K).P → ℕ → Bool) : (l.filter fun m => g m.src m.sent).map (fun m => (m.src, m.sent)) =
      (l'.filter fun m => g m.src m.sent).map fun m => (m.src, m.sent) := by
  have key : ∀ l : List (Msg (T K)), (l.filter fun m => g m.src m.sent).map (fun m => (m.src, m.sent)) =
      (l.map fun m => (m.src, m.sent)).filter fun y => g y.1 y.2 := fun l => by rw [List.filter_map]; rfl
  rw [key, key, h]

theorem alike_apply {md : Mode} (hmd : md ≠ .reveal) {z : Fin 3} {c c' : Cfg (T K)} (h : Alike z c c')
    (ce : Unit × (ℕ → Unit)) (e : Ev (T K)) (he : ∀ p pick oks, e = .act p pick oks → () ∉ oks) :
    Alike z (c.apply (rule md) () sign ce e) (c'.apply (rule md) () sign ce e) := by
  cases e with
  | tick => exact ⟨h.board, by simp [Cfg.apply, h.clock], h.orc, h.done, h.tags, h.host, h.queue, h.minted, h.part⟩
  | act p pick oks =>
    obtain rfl := oks_nil (he p pick oks rfl)
    have htags : ∀ q, (if q = p then (c.queue p).filter (fun m => !pick m.src m.sent) else c.queue q).map
        (fun m => (m.src, m.sent)) = (if q = p then (c'.queue p).filter (fun m => !pick m.src m.sent)
          else c'.queue q).map fun m => (m.src, m.sent) := by
      intro q; split_ifs
      exacts [tags_filter (h.tags p) fun a b => !pick a b, h.tags q]
    cases p with
    | new i =>
      refine ⟨by simp [Cfg.apply, rule, stepNew, h.board, h.done], h.clock,
        by simp [Cfg.apply, rule, stepNew, idealSign, h.orc], fun q => ?_, fun q => ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hq : q = .new i
        · simp [Cfg.apply, rule, stepNew, hq]
        · simp [Cfg.apply, Function.update_of_ne hq, h.done]
      · simpa [Cfg.apply, rule, stepNew] using htags q
      · by_cases hz : z = i
        · subst hz; simp [Cfg.apply, rule, stepNew, h.host, h.queue, h.board]
        · simp [Cfg.apply, hz, h.host]
      · by_cases hz : z = i
        · subst hz; simp [Cfg.apply, rule, stepNew, h.queue]
        · simp [Cfg.apply, rule, stepNew, hz, h.queue]
      · by_cases hz : z = i
        · subst hz; simp [Cfg.apply, rule, stepNew, idealSign]
        · simp [Cfg.apply, hz, h.minted]
      · simpa [Cfg.apply] using h.part
    | old o =>
      have hz : ∀ y : K × K, ((((List.finRange 3).filter fun j => md = .links ∨ Said c'.board j).map
          fun j => ((Party.new j, some (j, share y j)) : (T K).P × (T K).Data)).filter fun e => e.1 = .new z) =
          if md = .links ∨ Said c'.board z then [(.new z, some (z, share y z))] else [] := by
        intro y
        rw [List.filter_map, List.filter_filter]
        fin_cases z <;> split_ifs with hs <;> simp [List.finRange, List.filter_cons] <;> simpa [or_iff_not_imp_left] using hs
      by_cases hg : (c'.host (.old ())).done = false ∧ need md ≤ (Finset.univ.filter (Said c'.board)).card
      · have hg' : (c.host (.old ())).done = false ∧ need md ≤ (Finset.univ.filter (Said c'.board)).card :=
          ⟨(h.done _).trans hg.1, hg.2⟩
        refine ⟨by simp [Cfg.apply, rule, stepOld, h.board, hg, hg', hmd], h.clock,
          by simp [Cfg.apply, rule, stepOld, h.board, hg, hg', idealSign, h.orc], fun q => ?_, fun q => ?_,
          by simpa [Cfg.apply] using h.host, ?_, by simpa [Cfg.apply] using h.minted,
          by simpa [Cfg.apply, rule, stepOld, h.board, hg, hg'] using h.part⟩
        · cases q with
          | new j => simpa [Cfg.apply] using h.done _
          | old o' => simp [Cfg.apply, rule, stepOld, h.board, hg, hg']
        · simp only [Cfg.apply, rule, stepOld, h.board, hg, hg', and_self, if_true, List.map_append, htags q, h.clock,
            List.filter_map, List.map_map]
          rfl
        · simp only [Cfg.apply, rule, stepOld, h.board, hg, hg', and_self, if_true, hz, h.clock, h.part, reduceCtorEq,
            if_false, h.queue]
      · have hg' : ¬ ((c.host (.old ())).done = false ∧ need md ≤ (Finset.univ.filter (Said c'.board)).card) :=
          fun h' => hg ⟨(h.done _).symm.trans h'.1, h'.2⟩
        refine ⟨by simp [Cfg.apply, rule, stepOld, h.board, hg, hg'], h.clock,
          by simp [Cfg.apply, rule, stepOld, h.board, hg, hg', idealSign, h.orc], fun q => ?_, fun q => ?_,
          by simpa [Cfg.apply] using h.host, by simpa [Cfg.apply, rule, stepOld, h.board, hg, hg'] using h.queue,
          by simpa [Cfg.apply] using h.minted, by simpa [Cfg.apply, rule, stepOld, h.board, hg, hg'] using h.part⟩
        · simpa [Cfg.apply, rule, stepOld, h.board, hg, hg'] using h.done q
        · simpa [Cfg.apply, rule, stepOld, h.board, hg, hg'] using htags q

theorem alike_runFor {md : Mode} (hmd : md ≠ .reveal) {z : Fin 3} (sch : Schedule (T K)) (hs : Unapproved () sch) :
    ∀ (d : ℕ) (ω : (T K).Coins) (c c' : Cfg (T K)), Alike z c c' →
      Alike z (runFor (rule md) () sign sch d ω c) (runFor (rule md) () sign sch d ω c')
  | 0, _, _, _, h => h
  | d + 1, ω, c, c', h => by
    have : sch.at c' = sch.at c := by simp only [Schedule.at, h.board, h.clock, h.tags]
    rw [runFor, runFor, this]
    exact alike_runFor hmd sch hs d _ _ _ (alike_apply hmd h _ _ (hs c))

/-- Before any approval, only the old party sends. -/
theorem only_old (md : Mode) (sch : Schedule (T K)) (hs : Unapproved () sch) (x : K × K) :
    ∀ q, ∀ m ∈ (runFor (rule md) () sign sch sch.D coins (world md x).start).queue q, m.src = .old () := by
  refine runFor_ind md sch (fun c => ∀ q, ∀ m ∈ c.queue q, m.src = .old ()) (fun c ce h => ?_) _ _ _ (by simp [world])
  have hu := hs c
  generalize sch.at c = e at hu
  cases e with
  | tick => exact h
  | act p pick oks =>
    obtain rfl := oks_nil (hu p pick oks rfl)
    intro q m hm
    rcases List.mem_append.1 hm with hm | hm
    · split_ifs at hm
      exacts [h _ m (List.mem_of_mem_filter hm), h q m hm]
    · cases p with
      | new i => simp [rule, stepNew] at hm
      | old o => obtain ⟨y, -, rfl⟩ := List.mem_map.1 hm; rfl

/-- The view of `z` depends on the world through the share of `z` alone. -/
theorem view_eq {md : Mode} (hmd : md ≠ .reveal) (z : Fin 3) (sch : Schedule (T K)) (hs : Unapproved () sch)
    (x y : K × K) (hxy : share x z = share y z) :
    (sys K md).view {z} sch (world md x) = (sys K md).view {z} sch (world md y) := by
  have h := alike_runFor hmd sch hs sch.D coins (world md x).start (world md y).start
    ⟨rfl, rfl, rfl, fun q => by cases q <;> rfl, fun _ => rfl, by simp [world, hxy], rfl, rfl, hxy⟩
  have none (x : K × K) (q) : ((runFor (rule md) () sign sch sch.D coins (world md x).start).queue q).filter
      (From (T := T K) {z}) = [] :=
    List.filter_eq_nil_iff.2 fun m hm => by simp [From, only_old md sch hs x q m hm]
  simp only [System.view, System.atD]
  congr 1
  exacts [h.orc, h.clock, h.board, funext fun ⟨i, hi⟩ => by cases Finset.mem_singleton.1 hi; exact h.host,
    funext fun ⟨i, hi⟩ => by cases Finset.mem_singleton.1 hi; exact h.queue,
    funext fun ⟨i, hi⟩ => by cases Finset.mem_singleton.1 hi; exact h.minted,
    funext fun q => (none x q).trans (none y q).symm]

/-- The chance of an event in the small system is its share of the pairs of key and slope. -/
theorem Pr_sys (md : Mode) (A : World (T K) → (T K).Coins → Prop) : (sys K md).Pr A =
    (Finset.univ.filter fun x : K × K => A (world md x) coins).card / Fintype.card (K × K) := by
  rw [← LowerBounds.Oracle.unif_event]
  simp only [System.Pr, sys, PMF.pure_map, PMF.bind_map, Function.comp_def]
  rw [show (PMF.bind (PMF.uniformOfFintype (K × K)) fun x => PMF.pure (world md x, coins)) =
    (PMF.uniformOfFintype (K × K)).map fun x => (world md x, coins) from rfl,
    PMF.toOuterMeasure_map_apply]
  rfl

/-- A guess that reads one share finds the key for at most one pair in `|K|`. -/
theorem guess_bound (z : Fin 3) (hz : (pt z : K) ≠ 0) (E : K × K → Prop) (G : K → Option K)
    (hE : ∀ x, E x → G (share x z) = some x.1) :
    ((Finset.univ.filter E).card : ℝ≥0∞) / Fintype.card (K × K) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have hcard : (Finset.univ.filter E).card ≤ Fintype.card K := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun x => share x z) (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    have hxy : share x z = share y z := hxy
    have h1 : x.1 = y.1 := Option.some.inj
      ((hE x (Finset.mem_filter.1 hx).2).symm.trans (hxy ▸ hE y (Finset.mem_filter.1 hy).2))
    refine Prod.ext h1 (mul_right_cancel₀ hz ?_)
    simp only [share, h1] at hxy
    exact add_left_cancel hxy
  have h0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by simp
  calc ((Finset.univ.filter E).card : ℝ≥0∞) / Fintype.card (K × K)
      ≤ (Fintype.card K : ℝ≥0∞) / Fintype.card (K × K) := by gcongr
    _ = (Fintype.card K : ℝ≥0∞)⁻¹ := by
      rw [Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv (.inl h0) (.inl (by simp)), ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (by simp), one_mul]

theorem safe (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {md : Mode} (hmd : md ≠ .reveal) : Safe K md := by
  intro z sch A hs
  rw [System.forges, Pr_sys]
  refine guess_bound z (by fin_cases z <;> norm_num [pt] <;> assumption) _
    (fun s => A ((sys K md).view {z} sch (world md (s, 0))) coins) ?_
  rintro x ⟨s, hs', hv⟩
  rw [← view_eq hmd z sch hs x (share x z, 0) (by simp [share]), hs']
  simpa [sys, world] using hv

end LowerBounds.Resharing.Toy
