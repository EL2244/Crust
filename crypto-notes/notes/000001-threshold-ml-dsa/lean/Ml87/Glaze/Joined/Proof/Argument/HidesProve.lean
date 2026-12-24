import Ml87.Glaze.Joined.Proof.Argument.HidesOpen
-- A copy of `Glaze.Joined.Proof.Argument.HidesProve` at the constants of ML-DSA-87.
/-! # Hidden values: the proof on a block -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Hiding
open Common hiding Vec
open Function Classical Matrix
open scoped ENNReal
open JointTest.Store (Fills split_after)
open Glaze.Game.Argument (each_unif)
variable {Γ : Setting} (g : (z : Ora₃ Γ) → z.Ans)
attribute [local irreducible] each lineOf through pointAt poly coeffs held puts grind leafValues solved HashTree.path trials logged

/-- What a kept trial shows with its proof. -/
abbrev Told := Trial × B32 × Sent × Proof .block
def spoken (s : Shown) (τ : Trial) (salt : B32) (a : Sent) : Spoken := ⟨s, a.1, salt, a.2.1, τ.2.1, τ.2.2, a.2.2.1, a.2.2.2⟩
variable (b : Name Γ) (d : Sketch) (s : Shown) (K : ℕ) (a : Fin 257 → ℤ) (w : Spot .block → Score)
def told : PMF (Option Told) := (realTest a).bind fun τ => τ.elim (.pure none) fun τ => (Common.unif B32).bind fun salt => (Common.unif Sent).bind fun x =>
  (fixed g (bare (κ := .block) d.1.front b (spoken s τ salt x))).map fun π => some (τ, salt, x, π)
def answer (y : Option Told) : Option (Trial × Opening) :=
  y.map fun y => (y.1, ⟨y.2.2.1.1, y.2.1, y.2.2.1.2.1, y.1.2.2, y.2.2.1.2.2.1, y.2.2.1.2.2.2, y.2.2.2, d.2.2.path (Nat.clog 2 K) (s.n % K)⟩)
def written (T : Table₃ Γ) : Option Told → Table₃ Γ
  | none => T
  | some (τ, salt, x, π) => puts (shownCells g d.1 b (spoken s τ salt x) π)
      (update (update T (.entries b s.n salt x.1) (some (d.2.1 (s.n % K)))) (trialAt b d.1.front s (x.1, salt) x.2.1) (some τ.2.1))
theorem elim_some {α : Type} {β : Type _} (x : α) (a : β) (f : α → β) : (some x).elim a f = f x := (rfl)
theorem faked_prove {m : Faked} {id i} (hd : m.page (s.n / m.K) = some d) (T) :
    run g (sample (realTest a) >>= fun τ => τ.elim (pure none) fun τ => Option.map (τ, ·) <$> m.prove id i s τ) T =
      (told g (id, i, s.n / m.K) d s a).map fun y => (answer d s m.K y, written g (id, i, s.n / m.K) d s m.K T y) := by
  obtain ⟨y, leaves, tree⟩ := d
  rw [run_draw, told, PMF.map_bind]
  refine congrArg _ (funext fun τ => ?_)
  rcases τ with _ | τ
  · simp only [Option.elim_none, run_pure, PMF.pure_map]; rfl
  refine ext_mean fun φ => ?_
  simp only [elim_some, Faked.prove, hd, run_map, run_seq, run_bind, run_writing, run_pure, blank_prove, mean_map, mean_bind, mean_pure, mean_unif_prod,
    answer, written, spoken, trialAt, Option.map_some]
variable {K}
/-- What the honest prover shows for given secrets and salts, beside the log of dropped trials. -/
def honest (k : Fin K) (x : Sealed .block × (Fin K → B32)) : PMF (Option Told × Sealed .block × (Fin K → B32) × Log) :=
  (logged a 4096 1 fun _ => none).bind fun l => l.1.elim (.pure (none, x.1, x.2, fun _ => none)) fun τ =>
    let u := sent w (τ.2.2 - τ.2.1 *ᵥ a) (held x.1.col)
    (fixed g (x.1.prove d.1.front b (spoken s τ (x.2 k) u))).map fun π => (some (τ, x.2 k, u, π), x.1, x.2, l.2)
theorem held_of (seals : Seals) {κ : Kind} {P : (Spot κ → Score) → Prop} (hP : ∃ w, P w) {f z} (h : z ∈ (sealedBy g P b f).support) : P (held z.col) := by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ((seals κ P hP).2.1 z hz).1
theorem honest_law (seals : Seals) (blind : Blind) (hg : ∀ z, g z ∈ z.law.support) {sheet : Sheet} {x r} (hw : Witnesses Γ sheet x s r w) (k : Fin K) :
    let l := (sealedBy g (Masked sheet.hat sheet.ν) b d.1.front).bind fun z => (Common.unif (Fin K → B32)).map (z, ·)
    ∃ Kz : Trial → B32 → Sent → Proof .block → PMF (Sealed .block), (l.bind (honest g b d s x.entry.a w k) = (told g b d s x.entry.a).bind fun y =>
      (y.elim (l.map fun x => (x.1, x.2, fun _ => none)) fun y => (Kz y.1 y.2.1 y.2.2.1 y.2.2.2).bind fun z => (Common.unif (Fin K → B32)).bind fun v =>
        (JointTest.Store.after (logged x.entry.a 4096 1 fun _ => none) (some y.1)).map fun L => (z, update v k y.2.1, L)).map (y, ·)) ∧
      ∀ z ∈ (sealedBy g (Masked sheet.hat sheet.ν) b d.1.front).support, ∀ τ salt, let u := sent w (τ.2.2 - τ.2.1 *ᵥ x.entry.a) (held z.col)
        ∀ π ∈ (fixed g (z.prove d.1.front b (spoken s τ salt u))).support, Opens g d.1 b (spoken s τ salt u) π z ∧ Closed π (Kz τ salt u π) := by
  choose ρ split back using fun τ : Trial => masked_split hw (τ.2.2 - τ.2.1 *ᵥ x.entry.a)
  choose Kz joint facts using fun τ salt u => blind_mix g d.1 b (spoken s τ salt u) blind hg (ρ τ u) fun v hv => by
    have := solves_sent hw (back τ u v hv).1 (τ.2.2 - τ.2.1 *ᵥ x.entry.a) salt τ.2.1
    rwa [(back τ u v hv).2, sub_add_cancel] at this
  have parts (τ) : sealedBy g (Masked sheet.hat sheet.ν) b d.1.front = (Common.unif Sent).bind fun u => (ρ τ u).bind fun v => sealedBy g (· = v) b d.1.front := by
    rw [sealedBy_split seals (masked_exists ..), split τ, PMF.bind_bind]
  have fits (τ u z) (h : z ∈ ((ρ τ u).bind fun v => sealedBy g (· = v) b d.1.front).support) : sent w (τ.2.2 - τ.2.1 *ᵥ x.entry.a) (held z.col) = u := by
    obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    rw [show held z.col = v from held_of g b seals (P := (· = v)) ⟨v, rfl⟩ h, (back τ u v hv).2]
  refine ⟨Kz, ext_mean fun φ => ?_, fun z hz τ salt π hπ => ?_⟩
  · conv_lhs => rw [funext fun y => honest.eq_1 g b d s x.entry.a w k y, ← split_after (logged ..), logged_fst]
    simp only [told, mean_bind, mean_map]
    rw [mean_congr _ fun z _ => mean_comm .., mean_comm]
    refine mean_congr _ fun τ _ => ?_
    rcases τ with _ | τ
    · simp only [Option.elim_none, mean_pure, mean_const, mean_bind, mean_map]
    simp only [elim_some, mean_bind, mean_map]
    rw [parts τ, mean_bind, mean_comm (Common.unif B32)]
    refine mean_congr _ fun u _ => ?_
    rw [mean_congr _ fun z hz => by rw [fits τ u z hz, ← each_unif, mean_each_update _ k, each_unif], mean_comm]
    refine mean_congr _ fun salt _ => ?_
    have := congrArg (mean · fun y => mean (Common.unif (Fin K → B32)) fun v => mean (JointTest.Store.after (logged x.entry.a 4096 1 fun _ => none) (some τ)) fun L =>
      φ (some (τ, salt, u, y.1), y.2, update v k salt, L)) (joint τ salt u)
    simp only [mean_bind (_ : PMF (Sealed .block)), mean_bind (fixed g _), mean_map] at this
    rw [← this]
    simp only [update_self]
    exact mean_congr _ fun z _ => (mean_congr _ fun v _ => mean_comm ..).trans (mean_comm ..)
  · rw [parts τ] at hz
    obtain ⟨u', -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    rw [fits τ u' z hz] at hπ ⊢
    exact facts τ salt u' z hz π hπ
/-- The hidden value after the proof. -/
def afterHidden (y : Sheet) (node : Seed) (k : Fin K) (t : Option Told) (x : Sealed .block × (Fin K → B32) × Log) : Hidden Γ where
  cells := ∅
  void := ∅
  loose := t.elim (blockHidden y K b d node x.1 x.2.1).shut fun t => {w | (∃ p, t.2.2.2.shown p = none ∧ .leaf .block b p (x.1.at p) = w) ∨
    (owner w = some (.block, b) ∧ ∃ j, j ≠ k ∧ saltOf w = some (b.2.2 * K + j, x.2.1 j)) ∨
    ∃ v, x.2.2 (fun j => v j + held x.1.col (spot (533 + j))) ≠ none ∧ w = trialAt b d.1.front s (t.2.2.1.1, t.2.1) v}
  page := (blockHidden y K b d node x.1 x.2.1).page
  key := ⟨0, 0, 0⟩
theorem loose_of {x : Hidden Γ} (c : x.cells = ∅) (v : x.void = ∅) {y} (h : y ∈ x.shut) : y ∈ x.loose := by
  obtain ⟨_, h, -⟩ | h | h := h
  exacts [(c ▸ h : _ ∈ (∅ : Set _)).elim, (v ▸ h : _ ∈ (∅ : Set _)).elim, h]

variable {g}
theorem goal_prove (seals : Seals) (blind : Blind) (spread : MaskSpread) (hg : ∀ z, g z ∈ z.law.support) {C cap μ f T id i c r} {n : Noted Γ}
    (a : n.Allows C cap (.prove id i c r)) (h : Spreads g (n, f) μ) :
    Goal g μ ((n, f), T) (fun t => (run g (reading (arguing n (.prove id i c r) t.1.2)) t.2).map fun y => (y.1.1, (n.after (.prove id i c r), y.1.2), y.2))
      ((run g (faking n (.prove id i c r) f) T).map fun y => (y.1.1, (n.after (.prove id i c r), y.1.2), y.2)) (owed ((n, f), T) + (2⁻¹ ^ 1000 + 0)) := by
  have next : Follows n (n.after (.prove id i c r)) := ⟨Set.subset_insert .., fun _ _ => size_after a⟩
  have still := goal_still (n' := n.after (.prove id i c r)) (T := T) (c := 2⁻¹ ^ 1000 + 0) h (none : Option (Trial × Opening)) rfl next
  simp only [arguing, faking, reading_map, run_map, PMF.map_comp]
  rcases hy : f (id, i) with _ | ⟨m, k, sh⟩
  · simp only [Option.elim_none, run_pure, PMF.pure_map]
    refine still.congr fun τ t ht => ?_
    have := ht.pools id i; simp only [hy] at this
    simp only [rel_none this, Option.elim_none, reading_pure, run_pure, PMF.pure_map]; rfl
  have kept {τ t} (ht : Hid τ t ((n, f), T)) : ∃ m₀, t.1.2 (id, i) = some m₀ ∧ Kin τ id i m₀ (m, k, sh) := by
    have := ht.pools id i; simp only [hy] at this; exact rel_some this
  simp only [elim_some, able]
  by_cases lt : c.n / m.K < m.listed.1.length
  swap
  · simp only [if_neg lt, Option.elim_none, run_pure, PMF.pure_map]
    refine still.congr fun τ t ht => ?_
    obtain ⟨m₀, e, p⟩ := kept ht
    simp only [e, elim_some, Made.prove, p.K, p.lacks _ lt, Option.elim_none, reading_pure, run_pure, PMF.pure_map]; rfl
  rw [if_pos lt]
  rcases hx : anyOf (Able Γ sh c r) with _ | ⟨x, w⟩
  · simp only [Option.elim_none, run_pure, PMF.pure_map]
    refine still.congr fun τ t ht => ?_
    obtain ⟨m₀, e, p⟩ := kept ht
    simp only [e, elim_some, Made.prove, p.sheet, hx, Option.elim_none]
    cases m₀.page _ <;> simp only [elim_some, Option.elim_none, reading_pure, run_pure, PMF.pure_map] <;> rfl
  have can : Able Γ sh c r (x, w) := by
    unfold anyOf at hx; split_ifs at hx with e; exact Option.some.inj hx ▸ e.choose_spec
  obtain ⟨st, fill, small, waits⟩ := h
  have wait := waits id i _ hy
  obtain ⟨d, node, hd, law⟩ := wait.block _ lt
  let b : Name Γ := (id, i, c.n / m.K)
  let j : Fin m.K := ⟨c.n % m.K, Nat.mod_lt _ wait.pos⟩
  have num : b.2.2 * m.K + j = c.n := Nat.div_add_mod' ..
  have name : ((.block, id, i, c.n / (n.size id).getD 0) : Label Γ) = (.block, b) := by rw [wait.size]; rfl
  obtain ⟨Kz, joint, facts⟩ := honest_law g b d c.shown w seals blind hg can.2 j
  have := step_label (c := (.block, b)) (T := T) (ε := 2⁻¹ ^ 1000 + 0) a.1 (name ▸ Set.mem_insert ..) next rfl fill small waits
    (hid := fun x => blockHidden sh m.K b d node x.1 x.2) ((law (name ▸ a.2.1)).trans (by simp only [blockLaw, PMF.map_bind, PMF.map_comp]; rfl))
    (afterHidden b d c.shown sh node j) (answer d c.shown m.K) (written g b d c.shown m.K T)
    (p := fun t => run g (reading ((t.1.2 (id, i)).elim (pure none) fun m => m.prove id i c r)) t.2) joint ?_
  · rw [elim_some, faked_prove g d c.shown _ hd, PMF.map_comp]
    exact this
  rintro ⟨z, v⟩ hz τ t ht
  replace hz : z ∈ (sealedBy g (Masked sh.hat sh.ν) b d.1.front).support := by
    obtain ⟨z', m, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 hz
    cases e; exact m
  obtain ⟨m₀, e, p⟩ := kept ht
  obtain ⟨_, hx', page⟩ := p.page _ lt
  rw [update_self] at hx'; cases hx'
  let o : Opened := fun c => w c - held z.col c
  have entries : entriesOf sh (b.2.2 * m.K + j) (held z.col) = o := funext fun c => by rw [entriesOf, num, can.1.1, elim_some, ← can.2.2.1]
  have leaf : (padWith 0 fun k : Fin m.K => (entriesOf sh (b.2.2 * m.K + k) (held z.col), v k)) (c.n % m.K) = (o, v j) := (dif_pos j.2).trans (congrArg (·, _) entries)
  have void (u) := ht.tabs.void _ _ (update_self ..) (trialAt b d.1.front c.shown (o, v j) u) ⟨_, j, rfl, rfl, num.symm, rfl⟩
  have cell := ht.tabs.cells _ _ (update_self ..)
  have named := ht.tabs.named _ _ (update_self ..)
  simp only [e, elim_some, Made.prove, p.K, p.sheet, hx, page, blockHidden, leaf, reading_seq, run_seq, honest]
  refine (Near.support (trials_coupled spread g ⟨z, d.1.front, _, d.2.2, node⟩ b c.shown (o, v j) x.entry.a t.2 fun u => (void u).1)).bind ?_
  rintro ⟨_, T₀⟩ ⟨τ', L⟩ ⟨⟨rfl, off, none', kept'⟩, hL⟩
  dsimp only at off none' kept'
  have own (u) : owner (trialAt b d.1.front c.shown (o, v j) u) = some (.block, b) := rfl
  rcases τ' with _ | τ'
  · refine Coupled.pure ⟨rfl, ht.tabs.reset _ (fun y ne => ⟨off y fun u e => ne (e ▸ own u), rfl⟩) (fun y h => named y (loose_of rfl rfl h)) (fun _ h => h.elim) (fun _ h => h.elim)
      fun y o out => (off y fun u e => out (.inr (.inr (.inr (.inl ⟨_, j, e, rfl, num.symm, rfl⟩))))).trans (ht.tabs.same o fun _ hx m => ?_), ⟨rfl, rfl⟩, fun y => ?_, fun _ _ => rfl⟩
    · rw [update_self] at hx; cases hx; exact out (.inr (.inr m))
    · refine le_trans ?_ (block_small g seals b sh m.K d node y)
      simp only [blockLaw, Option.elim_none, mean_map, mean_bind]
      exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono (loose_of rfl rfl)
  let u := sent w (τ'.2.2 - τ'.2.1 *ᵥ x.entry.a) (held z.col)
  simp only [Option.map_some, elim_some, reading_seq, run_seq, run_only g (calls_prove ..), reading_pure, run_pure, PMF.bind_map]
  refine Glaze.Game.Argument.Tied.bind (Near.support (Coupled.refl _)) ?_
  rintro π _ ⟨rfl, hπ⟩
  obtain ⟨opens, closed⟩ := facts z hz τ' (v j) π hπ
  have tab : written g b d c.shown m.K T (some (τ', v j, u, π)) = puts (shownCells g d.1 b (spoken c.shown τ' (v j) u) π)
      (update (update T (.entries b c.n (v j) o) (some (d.2.1 j))) (trialAt b d.1.front c.shown (o, v j) u.2.1) (some τ'.2.1)) := written.eq_2 ..
  have out (y) (ne : owner y ≠ some (.block, b)) : written g b d c.shown m.K T (some (τ', v j, u, π)) y = T y := by
    rw [tab, opens.off fun p _ e => ne (by rw [← e]; rfl), update_of_ne fun e => ne (by rw [e]; rfl), update_of_ne fun e => ne (by rw [e]; rfl)]
  refine Coupled.pure ⟨rfl, ht.tabs.reset _ (fun y ne => ⟨off y fun u e => ne (e ▸ own u), out y ne⟩) (fun y h => ?_) (fun _ h => h.elim) (fun _ h => h.elim) fun y mine free => ?_,
    ⟨rfl, rfl⟩, fun y => ?_, out⟩
  · obtain ⟨p, -, rfl⟩ | h | ⟨_, -, rfl⟩ := loose_of rfl rfl h
    exacts [rfl, h.1, rfl]
  · refine Eq.trans ?_ (congrFun tab y).symm
    by_cases a₁ : ∃ p, .leaf .block b p (z.at p) = y
    · obtain ⟨p, rfl⟩ := a₁
      exact (off _ fun _ => by simp [trialAt]).trans ((cell _ (.inl ⟨p, rfl⟩)).trans (opens.on (fun h => free (.inr (.inr (.inl ⟨p, h, rfl⟩)))) _).symm)
    refine Eq.trans ?_ (opens.off (fun p _ e => a₁ ⟨p, e⟩) _).symm
    by_cases a₂ : y = trialAt b d.1.front c.shown (o, v j) u.2.1
    · rw [a₂, update_self]; exact kept' τ' rfl
    rw [update_of_ne a₂]
    by_cases a₃ : y = .entries b c.n (v j) o
    · have := cell _ (.inr ⟨j, rfl⟩)
      dsimp only at this
      rw [entries, num] at this
      rw [a₃, update_self]
      exact (off _ fun _ => by simp [trialAt]).trans this
    rw [update_of_ne a₃]
    by_cases a₄ : ∃ u', y = trialAt b d.1.front c.shown (o, v j) u'
    · obtain ⟨u', rfl⟩ := a₄
      exact (none' u' (by_contra fun h => free (.inr (.inr (.inr (.inr ⟨u', h, rfl⟩))))) fun _ e e' => a₂ (by cases e; rw [e']; rfl)).trans (void u').2.symm
    refine (off y fun u' e => a₄ ⟨u', e⟩).trans ?_
    by_cases a₅ : y ∈ (blockHidden sh m.K b d node z v).void
    · exact (ht.tabs.void _ _ (update_self ..) y a₅).elim fun a b => a.trans b.symm
    refine ht.tabs.same mine fun _ hx => ?_
    rw [update_self] at hx; cases hx
    rintro (⟨_, ⟨p, rfl⟩ | ⟨k', rfl⟩, rfl⟩ | h | h)
    · exact a₁ ⟨p, rfl⟩
    · by_cases same : k' = j
      · subst same; exact a₃ (by dsimp only; rw [entries, num])
      · exact free (.inr (.inr (.inr (.inl ⟨rfl, k', same, rfl⟩))))
    exacts [a₅ h, h]
  · have seen : some τ' ∈ (realTest x.entry.a).support := logged_fst _ ▸ (PMF.mem_support_map_iff ..).2 ⟨_, hL, rfl⟩
    refine le_trans ?_ (three_le (leaf_rare closed b y) (salt_rare (K := m.K) (b.2.2 * m.K) y) (half_le (n := 1000) (by norm_num)))
    simp only [elim_some, mean_map, mean_bind, add_assoc, ← mean_add_const]
    refine mean_mono _ fun z' _ => ?_
    rw [add_comm, ← mean_add_const]
    refine mean_mono _ fun v' _ => ?_
    have log : mean (JointTest.Store.after (logged x.entry.a 4096 1 fun _ => none) (some τ')) (fun L => ind (∃ u', L (fun j => u' j + held z'.col (spot (533 + j))) ≠ none ∧
        y = trialAt b d.1.front c.shown (o, v j) u')) ≤ 2⁻¹ ^ 1000 := by
      by_cases a : ∃ u', y = trialAt b d.1.front c.shown (o, v j) u'
      · obtain ⟨u', rfl⟩ := a
        exact (mean_ind_mono _ fun _ _ ⟨_, h, e⟩ => trialAt_inj _ _ _ _ e ▸ h).trans (logged_after spread _ _ seen _)
      · exact (mean_le _ fun _ _ => (ind_neg fun ⟨u', _, e⟩ => a ⟨u', e⟩).le).trans zero_le
    refine le_trans (mean_mono _ fun L _ => ?_) ((mean_add_const ..).le.trans ((add_le_add_left log _).trans (le_of_eq (by rw [← add_assoc, add_comm (_ ^ _)]))))
    refine (ind_mono fun h => ?_).trans ((ind_or_le ..).trans (add_le_add_right (ind_or_le ..) _))
    obtain h | ⟨-, k', ne, h⟩ | h := loose_of rfl rfl h
    exacts [.inr (.inr h), .inr (.inl ⟨k', by dsimp only at h; rwa [update_of_ne ne] at h⟩), .inl h]

end Glaze.Game.Joined.Argument.Hiding
