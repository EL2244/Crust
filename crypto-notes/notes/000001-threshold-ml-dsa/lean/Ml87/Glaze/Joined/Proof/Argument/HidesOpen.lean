import Ml87.Glaze.Joined.Proof.Argument.HidesBlock
-- A copy of `Glaze.Joined.Proof.Argument.HidesOpen` at the constants of ML-DSA-87.
/-! # Hidden values: a proof, and the proof on a key block -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Hiding
open Common hiding Vec
open Function Classical Matrix
open scoped ENNReal
open Glaze.Game.Argument (fixed_seq fixed_map fixed_sample fixed_pure each_draws each_unif each_same given_holds)
open Glaze.Game.Argument.Salted (rel_mono)
open JointTest.Store (Fills)
variable {Γ : Setting} {α β : Type} {κ : Kind} (g : (z : Ora₃ Γ) → z.Ans)

theorem fixed_ora (z : Ora₃ Γ) (f : z.Ans → Code₃ Γ α) : fixed g (ora₃ z >>= f) = fixed g (f (g z)) := rfl
theorem fixed_draw (l : PMF β) (f : β → Code₃ Γ α) : fixed g (sample l >>= f) = l.bind fun a => fixed g (f a) := rfl
theorem calls_grind {o : Ora₃ Γ → Bool} {W : ℕ} {ask : ℕ → Code₃ Γ (Fin (W + 1) × β)} (h : ∀ n, (ask n).Calls o 0) (m n : ℕ) : (grind ask m n).Calls o 0 := by
  induction m generalizing n with
  | zero => exact (h n).map
  | succ m ih => exact (h n).bind (b := 0) fun _ => .ite (.pure _ _) (ih _)
theorem fixed_grind {W : ℕ} {ask : ℕ → Code₃ Γ (Fin (W + 1) × β)} {a : ℕ → Fin (W + 1) × β} (h : ∀ n, fixed g (ask n) = .pure (a n)) (m n : ℕ) :
    ∃ n', fixed g (grind ask m n) = .pure (n', (a n').2) := by
  induction m generalizing n with
  | zero => exact ⟨n, by rw [grind, fixed_map, h, PMF.pure_map]⟩
  | succ m ih =>
    rw [grind, fixed_seq, h, PMF.pure_bind]
    split_ifs
    exacts [⟨n, rfl⟩, ih _]
theorem run_writes {n : ℕ} {p : Fin n → Pen Γ α} {a : Fin n → α} {c : Fin n → Option (Cell Γ)}
    (hp : ∀ j T, run g (p j) T = .pure (a j, (c j).elim T fun e => update T e.1 (some e.2))) (T) : run g (each n p) T = .pure (a, puts c T) := by
  induction n generalizing T with
  | zero => exact congrArg (fun v => PMF.pure (v, T)) (Subsingleton.elim ..)
  | succ n ih =>
    rw [each_succ, run_seq, hp, PMF.pure_bind, run_seq, ih fun j => hp j.succ, PMF.pure_bind, run_pure]
    exact congrArg (fun v => PMF.pure (v, _)) (Fin.cons_self_tail a)
attribute [local irreducible] each HashTree.grow lineOf through pointAt poly coeffs held puts grind leafValues solved HashTree.path
theorem calls_prove (z : Sealed κ) (f : Front κ) (b : Name Γ) (s : κ.Says) : (z.prove f b s).Calls (fun y => decide ¬ IsChallenge y) 0 :=
  (Prog.Calls.call_zero (by simp [IsChallenge]) 0).bind (b := 0) fun _ => (calls_grind (fun _ => .call_zero (by simp [IsChallenge]) 0) ..).bind (b := 0) fun _ =>
    (calls_grind (fun _ => .call_zero (by simp [IsChallenge]) 0) ..).bind (b := 0) fun _ => .pure _ _
variable (y : Blank κ) (b : Name Γ) (s : κ.Says)
/-- The leaves that the simulator writes. -/
def shownCells (π : Proof κ) (p : Fin 16384) : Option (Cell Γ) := (π.shown p).map fun c => ⟨.leaf κ b p
  (leafValues (g (.degree κ b y.front.tree.top)) y.front.test (g (.points κ ⟨b, y.front.tree.top, y.front.test, s⟩ π.q π.n)).2 π.v p c.1), y.leaves p⟩
theorem blank_prove (T) : run g (y.prove b s) T = (fixed g (bare y.front b s)).map fun π => (π, puts (shownCells g y b s π) T) := by
  let t : Start Γ κ := ⟨b, y.front.tree.top, y.front.test, s⟩
  have only {W : ℕ} {β : Type} (ask : ℕ → Code₃ Γ (Fin (W + 1) × β)) (h : ∀ n, (ask n).Calls (fun y => decide ¬ IsChallenge y) 0) (T) :=
    run_only g (calls_grind h (2 ^ 24) 0) T
  rw [Blank.prove, run_challenge g _ (z := .mix κ t) trivial, run_draw, bare, fixed_ora g (.mix κ t), fixed_draw, PMF.map_bind]
  refine congrArg _ (funext fun q => ?_)
  obtain ⟨n, hn⟩ := fixed_grind g (ask := fun n => ora₃ (.points κ t q n)) (a := fun n => g (.points κ t q n)) (fun _ => rfl) (2 ^ 24) 0
  rw [run_seq, fixed_seq, only _ fun _ => .call_zero (by simp [IsChallenge]) 0, hn, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
  simp only [run_draw, fixed_seq, fixed_sample, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [run_seq, only _ fun _ => .call_zero (by simp [IsChallenge]) 0, PMF.bind_map]
  refine congrArg _ (funext fun w => ?_)
  simp only [Function.comp]
  rw [run_challenge g _ (z := .degree κ b y.front.tree.top) trivial]
  let f (p : Fin 16384) (top : Fin κ.layers → Fin 17 → Score) : Pen Γ (Option (Column κ)) := if p ∈ w.2 then writing (.leaf κ b p (leafValues (g (.degree κ b y.front.tree.top))
    y.front.test (g (.points κ t q n)).2 (fun i => solved Γ s (g (.mix κ t)) q ((g (.points κ t q n)).2 i) (u.1 i), u.2) p top)) (y.leaves p) >>= fun _ =>
      pure (some (top, y.front.tree.path 14 p)) else pure none
  rw [run_same g _ (((each_same fun p => ?_).trans (each_draws _ f)).left _), each_unif, bind_assoc, run_draw]
  · refine congrArg _ (funext fun tops => ?_)
    rw [run_seq, run_writes g (a := fun p => if p ∈ w.2 then some (tops p, y.front.tree.path 14 p) else none) fun p T => ?_, PMF.pure_bind, run_pure, fixed_pure, PMF.pure_map]
    simp only [f, shownCells]
    split_ifs
    exacts [run_write .., rfl]
  · simp only [f]
    split_ifs
    exacts [.refl _, (Prog.Same.sample_const _ _).symm]
/-- The leaves that the simulator writes are those of the secrets, and the other leaves stay closed. -/
def Opens (π : Proof κ) (z : Sealed κ) : Prop := ∀ p, shownCells g y b s π p = (π.shown p).map fun _ => ⟨.leaf κ b p (z.at p), y.leaves p⟩
def Closed (π : Proof κ) (K : PMF (Sealed κ)) : Prop := ∀ p, π.shown p = none → ∀ v, mean K (fun z => ind (z.at p = v)) ≤ 2⁻¹ ^ 700
theorem blind_mix (blind : Blind) (hg : ∀ z, g z ∈ z.law.support) (l : PMF (Spot κ → Score)) (h : ∀ w ∈ l.support, Solves Γ s (w + offset s)) :
    ∃ K : Proof κ → PMF (Sealed κ), (((l.bind fun w => sealedBy g (· = w) b y.front).bind fun z => (fixed g (z.prove y.front b s)).map (·, z)) =
      (fixed g (bare y.front b s)).bind fun π => (K π).map (π, ·)) ∧
      ∀ z ∈ (l.bind fun w => sealedBy g (· = w) b y.front).support, ∀ π ∈ (fixed g (z.prove y.front b s)).support, Opens g y b s π z ∧ Closed π (K π) := by
  have : Nonempty (PMF (Sealed κ)) := ⟨.pure ⟨0, 0, 0⟩⟩
  choose! post law facts using fun w => blind Γ κ g b y.front s w hg
  refine ⟨fun π => l.bind (post · π), ?_, fun z hz π hπ => ?_⟩
  · simp only [PMF.map_bind]
    rw [PMF.bind_bind, PMF.bind_comm (fixed g _)]
    exact ext_mean fun φ => by rw [mean_bind, mean_bind]; exact mean_congr _ fun w hw => by rw [law w (h w hw)]
  · obtain ⟨w, hw, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    have : (π, z) ∈ _ := law w (h w hw) ▸ (PMF.mem_support_bind_iff ..).2 ⟨z, hz, (PMF.mem_support_map_iff ..).2 ⟨π, hπ, rfl⟩⟩
    obtain ⟨π', m, this⟩ := (PMF.mem_support_bind_iff ..).1 this
    obtain ⟨z', m', e⟩ := (PMF.mem_support_map_iff ..).1 this
    cases e
    refine ⟨fun p => ?_, fun p hp v => (mean_bind ..).le.trans (mean_le _ fun w hw => (facts w (h w hw) π m).2 p hp v)⟩
    rcases e : π.shown p with _ | c
    · simp only [shownCells, e, Option.map_none]
    · simp only [shownCells, e, Option.map_some]; rw [(facts w (h w hw) π m).1 z m' p c e]
variable {g y b s} {π : Proof κ} {z : Sealed κ}
theorem Opens.off (h : Opens g y b s π z) {w} (ne : ∀ p, π.shown p ≠ none → .leaf κ b p (z.at p) ≠ w) (T) : puts (shownCells g y b s π) T w = T w :=
  puts_off (fun p e he => by
    rw [h] at he; obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 he; exact ne p (by simp [a])) T
theorem Opens.on (h : Opens g y b s π z) {p} (hp : π.shown p ≠ none) (T) : puts (shownCells g y b s π) T (.leaf κ b p (z.at p)) = some (y.leaves p) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hp
  refine puts_on (fun i j e a e' a' same => ?_) T p ⟨.leaf κ b p (z.at p), y.leaves p⟩ (by rw [h, hc]; rfl)
  rw [h] at a a'
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a'
  exact (Ora₃.leaf.inj same).2.2.1
theorem sealedBy_split (seals : Seals) {P : (Spot κ → Score) → Prop} (hP : ∃ w, P w) (f) :
    sealedBy g P b f = (given (Common.unif _) P).bind fun w => sealedBy g (· = w) b f := by
  rw [sealedBy, (seals κ P hP).1, PMF.map_bind]; rfl
theorem Near.support {Rel : α → β → Prop} {e} {p : PMF α} {p' : PMF β} (c : Near Rel e p p') : Near (fun a b => Rel a b ∧ b ∈ p'.support) e p p' := by
  simpa using c.avoid (Bad := (· ∉ p'.support)) (e' := 0) ((mean_ind_eq_zero ..).2 fun _ h c => c h).le

theorem Tabs.reset {τ : Vault Γ} {c x₀ T₀ T₂ T₀' T₂'} (t : Tabs (update τ c (some x₀)) T₀ T₂) (x : Hidden Γ) (off : ∀ y, owner y ≠ some c → T₀' y = T₀ y ∧ T₂' y = T₂ y)
    (named : ∀ y ∈ x.shut, owner y = some c) (cells : ∀ e ∈ x.cells, T₀' e.1 = some e.2) (void : ∀ y ∈ x.void, T₀' y = none ∧ T₂' y = none)
    (rest : ∀ y, owner y = some c → y ∉ x.shut → T₀' y = T₂' y) : Tabs (update τ c (some x)) T₀' T₂' := by
  simpa only [update_idem] using t.set c x off named cells void rest
/-- A step that proves the block with the label `c`. -/
theorem step_label {X ι Z : Type} {c : Label Γ} {n n' : Noted Γ} {f T μ st ε} (mem : c.pool ∈ n.committed) (now : c ∈ n'.proved) (next : Follows n n')
    (hc : n'.committed = n.committed) (fill : Fills st μ) (small : ∀ c p, st c = some p → Small p) (waits : ∀ id i, ∀ y ∈ f (id, i), Waits g n st id i y)
    {l : PMF X} {hid : X → Hidden Γ} (hst : st c = some (l.map hid)) {W : X → PMF (ι × Z)} {ρ : PMF ι} {K : ι → PMF Z} (hid' : ι → Z → Hidden Γ) (ans : ι → α)
    (tab : ι → Table₃ Γ) {p : St Γ (Mades Γ) → PMF (α × Table₃ Γ)} (joint : l.bind W = ρ.bind fun y => (K y).map (y, ·))
    (near : ∀ x ∈ l.support, ∀ τ t, Hid (update τ c (some (hid x))) t ((n, f), T) → Near (fun r w => r.1 = ans w.1 ∧ Tabs (update τ c (some (hid' w.1 w.2))) r.2 (tab w.1) ∧
      ((hid x).page = (hid' w.1 w.2).page ∧ (hid x).key = (hid' w.1 w.2).key) ∧ Small ((K w.1).map (hid' w.1)) ∧ ∀ y, owner y ≠ some c → tab w.1 y = T y) ε (p t) (W x)) :
    Goal g μ ((n, f), T) (fun t => (p t).map fun r => (r.1, (n', t.1.2), r.2)) (ρ.map fun y => (ans y, (n', f), tab y)) (owed ((n, f), T) + ε) := by
  obtain ⟨μ', fill', rfl⟩ := fill.pull hst
  rw [PMF.bind_map]
  refine step (put := fun x τ => update τ c (some (hid x))) (upd := fun y z τ => update τ c (some (hid' y z))) joint (mean_const ..).le le_add_self fun x hx τ t ht =>
    .left ((near x hx τ t ht).mono fun r w ⟨a, tabs, same, sm, off⟩ => ⟨a, ⟨rfl, tabs, fun c' h => hc ▸ ht.mine c' ?_, fun id i => rel_mono (ht.pools id i) fun m y k => ?_⟩,
      ⟨update (update st c none) c (some ((K w.1).map (hid' w.1))), ?_, fun c' p h => ?_, fun id i y hy => (waits id i y hy).follows next fun κ b ne => ?_⟩, ?_⟩)
  · by_cases e : c' = c
    · subst e; simp
    · rwa [update_of_ne e] at h ⊢
  · have keep {δ : Type} (j : Hidden Γ → δ) (e : j (hid x) = j (hid' w.1 w.2)) {c' v} : (∃ u, update τ c (some (hid x)) c' = some u ∧ v = j u) →
        ∃ u, update τ c (some (hid' w.1 w.2)) c' = some u ∧ v = j u := fun ⟨u, a, b⟩ => by
      by_cases e' : c' = c
      · subst e'; rw [update_self] at a; cases a; exact ⟨_, update_self .., b.trans e⟩
      · exact ⟨u, by rwa [update_of_ne e'] at a ⊢, b⟩
    exact ⟨k.K, k.key, k.sheet, k.front, k.lacks, fun b hb => keep _ same.1 (k.page b hb), keep _ same.2 k.sealed⟩
  · simpa only [PMF.bind_map, comp_def] using fill'.put c ((K w.1).map (hid' w.1))
  · by_cases e : c' = c
    · subst e; rw [update_self] at h; cases h; exact sm
    · rw [update_of_ne e, update_of_ne e] at h; exact small c' p h
  · have : (κ, id, i, b) ≠ c := fun e => ne (e ▸ now)
    rw [update_of_ne this, update_of_ne this]
  · unfold owed unused
    gcongr
    exact count_le (by rw [hc]) fun y c' m o => off y fun a => m (by cases o.symm.trans a; exact hc ▸ mem)

theorem rel_none {γ : Type} {r : β → γ → Prop} {a} (h : Option.Rel r a none) : a = none := by cases h; rfl
theorem rel_some {γ : Type} {r : β → γ → Prop} {a b} (h : Option.Rel r a (some b)) : ∃ x, a = some x ∧ r x b := by cases h; exact ⟨_, rfl, ‹_›⟩
theorem goal_key (seals : Seals) (blind : Blind) (lifts : KeyLifts) (hg : ∀ z, g z ∈ z.law.support) {C cap μ f T id i c} {n : Noted Γ}
    (a : n.Allows C cap (.proveKey id i c)) (h : Spreads g (n, f) μ) :
    Goal g μ ((n, f), T) (fun t => (run g (reading (arguing n (.proveKey id i c) t.1.2)) t.2).map fun r => (r.1.1, (n.after (.proveKey id i c), r.1.2), r.2))
      ((run g (faking n (.proveKey id i c) f) T).map fun r => (r.1.1, (n.after (.proveKey id i c), r.1.2), r.2)) (owed ((n, f), T) + 0) := by
  have next : Follows n (n.after (.proveKey id i c)) := ⟨Set.subset_insert .., fun _ _ => size_after a⟩
  have still := goal_still (n' := n.after (.proveKey id i c)) (T := T) (c := 0) h (none : Option (Proof .key)) rfl next
  simp only [arguing, faking, reading_map, run_map, PMF.map_comp]
  rcases hy : f (id, i) with _ | ⟨m, k, sh⟩
  · simp only [Option.elim_none, run_pure, PMF.pure_map]
    refine still.congr fun τ t ht => ?_
    have := ht.pools id i; simp only [hy] at this
    simp only [rel_none this, Option.elim_none, reading_pure, run_pure, PMF.pure_map]; rfl
  have kept {τ t} (ht : Hid τ t ((n, f), T)) : ∃ m₀, t.1.2 (id, i) = some m₀ ∧ Kin τ id i m₀ (m, k, sh) := by
    have := ht.pools id i; simp only [hy] at this; exact rel_some this
  by_cases holds : c.Holds k
  swap
  · simp only [Option.elim_some, if_neg holds, run_pure, PMF.pure_map]
    refine still.congr fun τ t ht => ?_
    obtain ⟨m₀, e, p⟩ := kept ht
    simp only [e, Option.elim_some, Made.proveKey, p.key, if_neg holds, reading_pure, run_pure, PMF.pure_map]; rfl
  obtain ⟨st, fill, small, waits⟩ := h
  obtain ⟨K, joint, facts⟩ := blind_mix g m.key (id, i, 0) c blind hg (given (Common.unif _) (Keyed k)) fun w hw => by
    simpa [show offset (κ := .key) c = 0 from rfl] using (lifts Γ c).2 k w holds (given_holds (keyed_exists k) hw)
  rw [← sealedBy_split seals (keyed_exists k)] at joint facts
  have := step_label (c := (.key, id, i, 0)) (T := T) (ε := 0) a.1 (Set.mem_insert ..) next rfl fill small waits ((waits id i _ hy).key a.2)
    (fun π z => ⟨∅, ∅, {w | ∃ p, π.shown p = none ∧ .leaf .key (id, i, 0) p (z.at p) = w}, none, z⟩) some (fun π => puts (shownCells g m.key (id, i, 0) c π) T)
    (p := fun t => run g (reading ((t.1.2 (id, i)).elim (pure none) fun m => m.proveKey id i c)) t.2) joint fun z hz τ t ht => ?_
  · simp only [Option.elim_some, if_pos holds, run_map, blank_prove, PMF.map_comp]
    exact this
  obtain ⟨m₀, e, p⟩ := kept ht
  obtain ⟨_, hx, sealed⟩ := p.sealed
  rw [update_self] at hx; cases hx
  simp only [e, Option.elim_some, Made.proveKey, p.key, if_pos holds, reading_map, run_map, run_only g (calls_prove ..), PMF.map_comp, sealed, p.front]
  refine Coupled.map (Near.mono (Near.support (Coupled.refl _)) ?_)
  rintro π _ ⟨rfl, hπ⟩
  obtain ⟨opens, closed⟩ := facts z hz π hπ
  have off (w) (o : owner w ≠ some (.key, id, i, 0)) := opens.off (w := w) (fun p _ e => o (e ▸ rfl)) T
  refine ⟨rfl, ?_, ⟨rfl, rfl⟩, fun w => ?_, off⟩
  · refine ht.tabs.reset _ (fun w o => ⟨rfl, off w o⟩) ?_ (fun _ h => h.elim) (fun _ h => h.elim) fun w o out => ?_
    · rintro _ (⟨_, h, -⟩ | h | ⟨p, -, rfl⟩)
      exacts [h.elim, h.elim, rfl]
    by_cases leaf : ∃ p, .leaf .key (id, i, 0) p (z.at p) = w
    · obtain ⟨p, rfl⟩ := leaf
      exact (ht.tabs.cells _ _ (update_self ..) _ ⟨p, rfl⟩).trans (opens.on (fun h => out (.inr (.inr ⟨p, h, rfl⟩))) T).symm
    · refine (ht.tabs.same o fun _ hx => ?_).trans (opens.off (fun p _ e => leaf ⟨p, e⟩) T).symm
      rw [update_self] at hx; cases hx
      rintro (⟨_, ⟨p, rfl⟩, e⟩ | h | h)
      exacts [leaf ⟨p, e⟩, h, h]
  · rw [mean_map]
    refine one_le (le_trans (mean_ind_mono _ fun z _ h => ?_) (leaf_rare closed (id, i, 0) w))
    obtain ⟨_, h, -⟩ | h | h := h
    exacts [h.elim, h.elim, h]

end Glaze.Game.Joined.Argument.Hiding
