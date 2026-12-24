import Ml87.Glaze.Joined.Proof.Argument.HidesTables
-- A copy of `Glaze.Joined.Proof.Argument.HidesRel` at the constants of ML-DSA-87.
/-! # Hidden values: the states of the argument and of the simulator -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Hiding
open Common hiding Vec
open Function Classical Matrix
open scoped ENNReal
open Glaze.Game.Argument (Tied Tied.mono)
open Glaze.Game.Argument.Salted (Gauge Costs rel_mono)
open JointTest.Store (Fills)
variable {Γ : Setting} {α : Type} {κ : Kind} (g : (z : Ora₃ Γ) → z.Ans)

/-! ## The two worlds on one table each -/
abbrev Mades (Γ : Setting) := Sid × Party Γ.ρ → Option Made
abbrev Fake := Faked × ((Fin 128 → ℤ) × Four) × Sheet
abbrev Fakes (Γ : Setting) := Sid × Party Γ.ρ → Option Fake
abbrev St (Γ : Setting) (σ : Type) := (Noted Γ × σ) × Table₃ Γ
def hosting {σ : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (act : Noted Γ → (x : Use Γ) → σ → Pen Γ (x.Ans × σ)) :
    (x : Ora₃ Γ ⊕ Use Γ) → St Γ σ → PMF (Uses Γ x × St Γ σ)
  | .inl z, s => (run g (reading (ora₃ z)) s.2).map fun r => (r.1, s.1, r.2)
  | .inr x, s => if s.1.1.Allows C cap x then (run g (act s.1.1 x s.1.2) s.2).map fun r => (r.1.1, (s.1.1.after x, r.1.2), r.2) else .pure (x.refuse, s)
/-- World two without the board. -/
def faking (n : Noted Γ) : (x : Use Γ) → Fakes Γ → Pen Γ (x.Ans × Fakes Γ)
  | .commit id i K B k e, f => do
    let x ← sample (Common.unif ((Fin B → Seed) × Seed))
    (fun m => (m.listed, update f (id, i) (some (m, k, sheetOf k e)))) <$> fakePool id i K (List.ofFn x.1, x.2)
  | .accept .., f => pure ((), f)
  | .prove id i c r, f => (·, f) <$> (f (id, i)).elim (pure none) fun y => (able y.1 y.2.2 c r).elim (pure none) fun x => do
      (← sample (realTest x.1.entry.a)).elim (pure none) fun τ => Option.map (τ, ·) <$> y.1.prove id i c.shown τ
  | .verify r c o, f => (fun ok => (decide ok, f)) <$> reading (o.check r ((n.size r.1).getD 0) c.shown)
  | .proveKey id i c, f => (·, f) <$> (f (id, i)).elim (pure none) fun y => if c.Holds y.2.1 then some <$> y.1.key.prove (id, i, 0) c else pure none
  | .verifyKey r c π, f => (fun ok => (decide ok, f)) <$> reading (π.checkKey r c)

/-! ## What is hidden of a block that is not proved -/
def leafCells (b : Name Γ) (z : Sealed κ) (ds : Fin 16384 → Seed) : Set (Cell Γ) := Set.range fun p => ⟨.leaf κ b p (z.at p), ds p⟩
def keyHidden (b : Name Γ) (y : Blank .key) (z : Sealed .key) : Hidden Γ := ⟨leafCells b z y.leaves, ∅, ∅, none, z⟩
def keyLaw (k : (Fin 128 → ℤ) × Four) (b : Name Γ) (y : Blank .key) : PMF (Hidden Γ) := (sealedBy g (Keyed k) b y.front).map (keyHidden b y)
/-- The entries of the leaf of attempt `n`. -/
def entriesOf (y : Sheet) (n : ℕ) (u : Spot .block → Score) : Opened := fun c => (y.leaf n).elim 0 (·.entries c) - u c
abbrev Sketch := Blank .block × (ℕ → Seed) × HashTree Seed
def blockHidden (y : Sheet) (K : ℕ) (b : Name Γ) (d : Sketch) (node : Seed) (z : Sealed .block) (salts : Fin K → B32) : Hidden Γ where
  cells := leafCells b z d.1.leaves ∪ Set.range fun k : Fin K => ⟨.entries b (b.2.2 * K + k) (salts k) (entriesOf y (b.2.2 * K + k) (held z.col)), d.2.1 k⟩
  void := {w | ∃ t k, w = .matrix t ∧ t.name = b ∧ t.said.shown.n = b.2.2 * K + k.val ∧ t.said.salt = salts k}
  loose := ∅
  page := some ⟨z, d.1.front, padWith 0 fun k : Fin K => (entriesOf y (b.2.2 * K + k) (held z.col), salts k), d.2.2, node⟩
  key := ⟨0, 0, 0⟩
def blockLaw (y : Sheet) (K : ℕ) (b : Name Γ) (d : Sketch) (node : Seed) : PMF (Hidden Γ) :=
  (sealedBy g (Masked y.hat y.ν) b d.1.front).bind fun z => (Common.unif (Fin K → B32)).map (blockHidden y K b d node z)

/-! ## The relation -/
structure Kin (τ : Vault Γ) (id : Sid) (i : Party Γ.ρ) (m : Made) (y : Fake) : Prop where
  K : m.K = y.1.K
  key : m.key = y.2.1
  sheet : m.sheet = y.2.2
  front : m.front = y.1.key.front
  lacks : ∀ b, ¬ b < y.1.listed.1.length → m.page b = none
  page : ∀ b < y.1.listed.1.length, ∃ x, τ (.block, id, i, b) = some x ∧ m.page b = x.page
  sealed : ∃ x, τ (.key, id, i, 0) = some x ∧ m.sealed = x.key
structure Hid (τ : Vault Γ) (s₀ : St Γ (Mades Γ)) (s₂ : St Γ (Fakes Γ)) : Prop where
  noted : s₀.1.1 = s₂.1.1
  tabs : Tabs τ s₀.2 s₂.2
  mine : ∀ c, τ c ≠ none → c.pool ∈ s₂.1.1.committed
  pools : ∀ id i, Option.Rel (Kin τ id i) (s₀.1.2 (id, i)) (s₂.1.2 (id, i))
/-- Each point is rarely shut. -/
def Small (p : PMF (Hidden Γ)) : Prop := ∀ y, mean p (fun x => ind (y ∈ x.shut)) ≤ eps
/-- The hidden values of a pool's blocks that are not proved have the distribution that their public parts give. -/
structure Waits (n : Noted Γ) (st : Label Γ → Option (PMF (Hidden Γ))) (id : Sid) (i : Party Γ.ρ) (y : Fake) : Prop where
  size : n.size id = some y.1.K
  pos : 0 < y.1.K
  block : ∀ b < y.1.listed.1.length, ∃ d node, y.1.page b = some d ∧
    ((.block, id, i, b) ∉ n.proved → st (.block, id, i, b) = some (blockLaw g y.2.2 y.1.K (id, i, b) d node))
  key : (.key, id, i, 0) ∉ n.proved → st (.key, id, i, 0) = some (keyLaw g y.2.1 (id, i, 0) y.1.key)
def Spreads (s : Noted Γ × Fakes Γ) (μ : PMF (Vault Γ)) : Prop :=
  ∃ st, Fills st μ ∧ (∀ c p, st c = some p → Small p) ∧ ∀ id i, ∀ y ∈ s.2 (id, i), Waits g s.1 st id i y
/-- The largest value of a test on the states of the argument that fit. -/
def most (τ : Vault Γ) (s : St Γ (Fakes Γ)) (G : St Γ (Mades Γ) → ℝ≥0∞) : ℝ≥0∞ := ⨆ s₀, ⨆ _ : Hid τ s₀ s, G s₀
theorem le_most {τ s₀} {s : St Γ (Fakes Γ)} (h : Hid τ s₀ s) (G) : G s₀ ≤ most τ s G := le_iSup₂ (f := fun s₀ (_ : Hid τ s₀ s) => G s₀) s₀ h
theorem most_le {τ G} {s : St Γ (Fakes Γ)} {e : ℝ≥0∞} (h : ∀ s₀, Hid τ s₀ s → G s₀ ≤ e) : most τ s G ≤ e := iSup₂_le h
/-- The labels of pools that are not committed. -/
def unused (n : Noted Γ) : Set (Label Γ) := {c | c.pool ∉ n.committed}
def owed (s : St Γ (Fakes Γ)) : ℝ≥0∞ := 4 * (count s.2 (unused s.1.1) * eps)
def gauge : Gauge (St Γ (Mades Γ)) (St Γ (Fakes Γ)) where
  best s G := ⨆ μ, ⨆ _ : Spreads g s.1 μ, mean μ fun τ => most τ s G
  paid := owed
  mixes l s f := iSup₂_le fun μ h => ((mean_mono _ fun τ _ => most_le fun s₀ h => mean_mono l fun b _ => le_most h (f b)).trans
    (mean_comm ..).le).trans (mean_mono _ fun b _ => le_iSup₂ (f := fun μ (_ : Spreads g s.1 μ) => mean μ fun τ => most τ s (f b)) μ h)

/-! ## One step -/
/-- One step from a state of the simulator, for a given distribution of the hidden values. -/
def Goal (μ : PMF (Vault Γ)) (s : St Γ (Fakes Γ)) (p : St Γ (Mades Γ) → PMF (α × St Γ (Mades Γ))) (q : PMF (α × St Γ (Fakes Γ))) (e : ℝ≥0∞) : Prop :=
  ∀ (G₀ : α × St Γ (Mades Γ) → ℝ≥0∞) (G₂ : α × St Γ (Fakes Γ) → ℝ≥0∞), (∀ r, G₀ r ≤ 1) →
    (∀ r : α × St Γ (Fakes Γ), True → (gauge g).best r.2 (fun t => G₀ (r.1, t)) ≤ G₂ r + owed r.2) →
    mean μ (fun τ => most τ s fun t => mean (p t) G₀) ≤ mean q G₂ + e
variable {g} {μ : PMF (Vault Γ)} {s : St Γ (Fakes Γ)} {p p' : St Γ (Mades Γ) → PMF (α × St Γ (Mades Γ))} {q : PMF (α × St Γ (Fakes Γ))} {e : ℝ≥0∞}
theorem Goal.congr (h : Goal g μ s p' q e) (same : ∀ τ t, Hid τ t s → p t = p' t) : Goal g μ s p q e := fun G₀ G₂ one le =>
  le_trans (mean_mono _ fun τ _ => most_le fun t ht => same τ t ht ▸ le_most ht fun t => mean (p' t) G₀) (h G₀ G₂ one le)
/-- The hidden part `x` is drawn before the step. After the step, a new hidden part is drawn given what the step shows. -/
theorem step {X ι Z : Type} {l : PMF X} {μ' : PMF (Vault Γ)} {put : X → Vault Γ → Vault Γ} {W : X → PMF (ι × Z)} {ρ : PMF ι} {K : ι → PMF Z}
    {upd : ι → Z → Vault Γ → Vault Γ} {out : ι → α × St Γ (Fakes Γ)} {ε : X → ℝ≥0∞} {ε₀ : ℝ≥0∞}
    (joint : l.bind W = ρ.bind fun y => (K y).map (y, ·)) (rare : mean l ε ≤ ε₀) (h : ε₀ ≤ e)
    (near : ∀ x ∈ l.support, ∀ τ t, Hid (put x τ) t s → Near (fun r w => r.1 = (out w.1).1 ∧ Hid (upd w.1 w.2 τ) r.2 (out w.1).2 ∧
      Spreads g (out w.1).2.1 ((K w.1).bind fun z => μ'.map (upd w.1 z)) ∧ owed (out w.1).2 + ε₀ ≤ e) (ε x) (p t) (W x)) :
    Goal g (l.bind fun x => μ'.map (put x)) s p (ρ.map out) e := fun G₀ G₂ one le => by
  let Fine (y) := Spreads g (out y).2.1 ((K y).bind fun z => μ'.map (upd y z)) ∧ owed (out y).2 + ε₀ ≤ e
  let L (y τ) := if Fine y then most τ (out y).2 fun t => G₀ ((out y).1, t) else 0
  calc _ ≤ mean l fun x => mean μ' fun τ => mean (W x) (fun w => L w.1 (upd w.1 w.2 τ)) + ε x := by
        simp only [mean_bind, mean_map]
        refine mean_mono _ fun x hx => mean_mono _ fun τ _ => most_le fun t ht => ?_
        simpa only [one_mul] using near x hx τ t ht G₀ _ one fun r w c => by
          simp only [L, if_pos (show Fine w.1 from c.2.2), ← c.1]; exact le_most c.2.1 fun t => G₀ (r.1, t)
    _ ≤ mean (l.bind W) (fun w => mean μ' fun τ => L w.1 (upd w.1 w.2 τ)) + ε₀ := by
        simp only [mean_add_const, mean_add, mean_bind, fun x => mean_comm μ' (W x)]; gcongr
    _ ≤ _ := by
        rw [joint]
        simp only [mean_bind, mean_map, ← mean_add_const]
        refine mean_mono _ fun y _ => ?_
        by_cases c : Fine y
        · simp only [L, if_pos c, mean_add_const]
          have := (le_iSup₂ (f := fun μ (_ : Spreads g (out y).2.1 μ) => mean μ fun τ => most τ (out y).2 fun t => G₀ ((out y).1, t)) _ c.1).trans (le (out y) trivial)
          simp only [mean_bind, mean_map] at this
          exact (add_le_add_left this _).trans (by rw [add_assoc]; exact add_le_add_right c.2 _)
        · simp only [L, if_neg c, mean_const, zero_add]; exact h.trans le_add_self
/-- A step that keeps the hidden values, off a rare event. -/
theorem step_same {ι : Type} {ρ : PMF ι} {out : ι → α × St Γ (Fakes Γ)} {Bad : Vault Γ → Prop} {ε₀ : ℝ≥0∞} (rare : mean μ (fun τ => ind (Bad τ)) ≤ ε₀) (h : ε₀ ≤ e)
    (tied : ∀ τ t, Hid τ t s → ¬ Bad τ → Tied (fun r y => r.1 = (out y).1 ∧ Hid τ r.2 (out y).2 ∧ Spreads g (out y).2.1 μ ∧ owed (out y).2 + ε₀ ≤ e) (p t) ρ) :
    Goal g μ s p (ρ.map out) e := by
  have back : (μ.bind fun x => (PMF.pure fun _ => none : PMF (Vault Γ)).map fun _ => x) = μ := by simp only [PMF.pure_map, PMF.bind_pure]
  rw [← back]
  refine step (W := fun τ => ρ.map (·, τ)) (K := fun _ => μ) (upd := fun _ z _ => z) (PMF.bind_comm ..) rare h fun x _ _ t ht => ?_
  by_cases b : Bad x
  · exact fun F _ one _ => (mean_le_one _ one).trans ((ind_pos b).ge.trans le_add_self)
  · exact .right (Near.mono (tied x t ht b) (fun _ _ c => by rwa [back]) zero_le)

/-! ## Reads, and steps that change nothing -/
/-- Proved blocks stay proved, and each pool keeps the length of its blocks. -/
def Follows (n n' : Noted Γ) : Prop := n.proved ⊆ n'.proved ∧ ∀ id K, n.size id = some K → n'.size id = some K
theorem Waits.follows {n n' : Noted Γ} {st st' id i y} (w : Waits g n st id i y) (h : Follows n n')
    (e : ∀ κ b, (κ, id, i, b) ∉ n'.proved → st' (κ, id, i, b) = st (κ, id, i, b)) : Waits g n' st' id i y :=
  ⟨h.2 _ _ w.size, w.pos, fun b hb => let ⟨d, node, a, c⟩ := w.block b hb; ⟨d, node, a, fun m => (e _ _ m).trans (c fun x => m (h.1 x))⟩,
    fun m => (e _ _ m).trans (w.key fun x => m (h.1 x))⟩
theorem Spreads.follows {n n' : Noted Γ} {f} (h : Spreads g (n, f) μ) (a : Follows n n') : Spreads g (n', f) μ :=
  let ⟨st, fill, small, w⟩ := h; ⟨st, fill, small, fun id i y hy => (w id i y hy).follows a fun _ _ _ => rfl⟩
theorem goal_still {n n' : Noted Γ} {f T c} (h : Spreads g (n, f) μ) (a : α) (hc : n'.committed = n.committed) (next : Follows n n') :
    Goal g μ ((n, f), T) (fun t => .pure (a, (n', t.1.2), t.2)) (.pure (a, (n', f), T)) (owed ((n, f), T) + c) := by
  have := step_same (g := g) (μ := μ) (s := ((n, f), T)) (p := fun t => .pure (a, (n', t.1.2), t.2)) (ρ := .pure ()) (out := fun _ => (a, (n', f), T))
    (Bad := fun _ => False) (ε₀ := 0) (e := owed ((n, f), T) + c) (by simp) zero_le fun τ t ht _ =>
      Coupled.pure ⟨rfl, ⟨rfl, ht.tabs, fun c a => hc ▸ ht.mine c a, ht.pools⟩, h.follows next, by simp [owed, unused, hc]⟩
  rwa [PMF.pure_map] at this
theorem keeps_of {p : St Γ (Mades Γ) → PMF (α × St Γ (Mades Γ))} {q : St Γ (Fakes Γ) → PMF (α × St Γ (Fakes Γ))} {c}
    (h : ∀ s μ, Spreads g s.1 μ → Goal g μ s p (q s) (owed s + c)) : (gauge g).Keeps (fun _ => True) c p q := fun s G₀ G₂ one le =>
  iSup₂_le fun μ hμ => (h s μ hμ G₀ G₂ one le).trans (add_assoc ..).ge
theorem keeps_read (z : Ora₃ Γ) : (gauge g).Keeps (fun _ => True) ((owner z).isSome.toNat * (5 * eps))
    (fun s => (run g (reading (ora₃ z)) s.2).map fun r => (r.1, s.1, r.2)) fun s => (run g (reading (ora₃ z)) s.2).map fun r => (r.1, s.1, r.2) := by
  refine keeps_of fun s μ hμ => step_same (Bad := fun τ => ∃ c x, owner z = some c ∧ τ c = some x ∧ z ∈ x.shut) (ε₀ := (owner z).isSome.toNat * eps) ?_
    (le_add_left (by gcongr; exact le_mul_of_one_le_left' (by norm_num))) fun τ t ht good => ?_
  · obtain ⟨st, fill, small, -⟩ := hμ
    rcases owner z with _ | c
    · simp
    rcases hc : st c with _ | l
    · exact (mean_le _ fun τ hτ => (ind_neg fun ⟨_, x, a, b, _⟩ => by cases a; rw [fill.empty hc τ hτ] at b; cases b).le).trans zero_le
    · obtain ⟨μ', -, rfl⟩ := fill.pull hc
      simp only [mean_bind, mean_map, Option.isSome_some, Bool.toNat_true, Nat.cast_one, one_mul]
      refine le_trans (mean_mono _ fun x _ => mean_le _ fun τ _ => ind_mono fun ⟨_, x', a, b, m⟩ => ?_) (small c l hc z)
      cases a; rw [update_self] at b; cases b; exact m
  · refine .left ((ht.tabs.read g (z := z) fun c x a m => good ⟨c, x, ht.tabs.named c x a z m, a, m⟩).mono fun r r' c =>
      ⟨c.1, ⟨ht.noted, c.2.1, ht.mine, ht.pools⟩, hμ, ?_⟩)
    refine (add_le_add_left (mul_le_mul_right (mul_le_mul_left (count_read _ c.2.2) _) _) _).trans (le_of_eq ?_)
    unfold owed; ring
theorem goal_reads {P : Code₃ Γ α} {a : ℕ} (hp : P.Calls (fun z => (owner z).isSome) a) (h : Spreads g s.1 μ) :
    Goal g μ s (fun t => (run g (reading P) t.2).map fun r => (r.1, t.1, r.2)) ((run g (reading P) s.2).map fun r => (r.1, s.1, r.2)) (owed s + a * (5 * eps)) :=
  fun G₀ G₂ one le => by
    have := (gauge g).run keeps_read (by simpa using Costs.of_calls (b := 0) (fun _ => le_self_add) hp.law (Prog.Calls.none P 0).law) s G₀ G₂ one le
    have abs {σ : Type} (t : St Γ σ) : (run g (reading P) t.2).map (fun r => (r.1, t.1, r.2)) =
        lawWith (fun z (s : St Γ σ) => (run g (reading (ora₃ z)) s.2).map fun r => (r.1, s.1, r.2)) P t := by
      rw [run_reading]; exact lawWith_abs (fun T => (t.1, T)) (fun _ _ => rfl) ..
    simp only [abs, ← add_assoc]
    exact (le_iSup₂ (f := fun μ (_ : Spreads g s.1 μ) => mean μ fun τ => most τ s _) μ h).trans this

end Glaze.Game.Joined.Argument.Hiding
