import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Routed
import Glaze.Game.Quantum.At228.Proof.Argument.SaltsSteps
import Glaze.Game.Quantum.Proof.Argument.SaltedLayer
/-! # Salts as hidden names: the argument over a box that keeps them -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Salted
export Glaze.Game.Argument.Salted (Costs)
end Glaze.Game.At228.Argument.Salted
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Short digestReads plain short)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Cells
export Glaze.Game.Quantum.Argument.Cells (Place brief long long_short short_long)
end Glaze.Game.At228.Quantum.Argument.Cells
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Cells
open Common hiding Vec under
open Polynomial Function Classical
open _root_.Quantum.Extract (Call)
open At228.Argument hiding runOne one zero Costs
open At228.Argument.Salted (resalt entryOf poolTree Raw halfOf halfRaw madeOf Pays)
open scoped ENNReal
variable {Γ : Setting} {α β : Type}

/-! ## Places, values and calls -/
abbrev Filled (Γ : Setting) := (Short Γ × Fin 8192 × (Rows × (Fin 22 → Score))) ⊕ (Short Γ × Fin Γ.ρ.K × Opened)
def place : Filled Γ → Place Γ | .inl x => (x.1, .inl x.2.1) | .inr x => (x.1, .inr x.2.1)
def cellAt : Filled Γ → Option B32 → Cell Γ
  | .inl x, s => .inl (x.1, x.2.1, x.2.2, s) | .inr x, s => .inr (.inl (x.1, x.2.1, x.2.2, s))
def lies (h : Place Γ) (x : Filled Γ) : Prop := place x = h
abbrev Key (Γ : Setting) := Hop.Keyed.Call B32 (lies (Γ := Γ))
abbrev Key.Ans : Key Γ → Type := Hop.Keyed.Call.Reply (fun _ => Dig) lies
/-- The private oracles and the cells that have no salt to hide. -/
abbrev Inner (Γ : Setting) := Apart Γ ⊕ (Dig × Dig) ⊕ (Short Γ × Dig × At228.Test) ⊕ (Dig × Dig)
abbrev Inner.Ans : Inner Γ → Type := Two Apart.Ans fun _ => Dig
def Inner.law : (y : Inner Γ) → PMF y.Ans := laws Apart.law fun _ => Common.unif Dig
def inner : (y : Inner Γ) → Deep Γ y.Ans | .inl a => apart a | .inr c => stored (.inr (.inr c))
abbrev Over (Γ : Setting) := Prog (Key Γ ⊕ Inner Γ) (Two Key.Ans Inner.Ans)
def key (x : Key Γ) : Over Γ x.Ans := call (R := Two Key.Ans Inner.Ans) (.inl x)
/-- A value of the oracle's distribution. -/
def clip (y : Inner Γ) (v : y.Ans) : y.Ans := if v ∈ y.law.support then v else y.law.support_nonempty.some
theorem clip_mem (y : Inner Γ) (v) : clip y v ∈ y.law.support := by
  unfold clip; split_ifs with c; exacts [c, y.law.support_nonempty.some_mem]
def near (y : Inner Γ) : Over Γ y.Ans := clip y <$> call (R := Two Key.Ans Inner.Ans) (.inr y)
def raised : (x : Call (Cell Γ) (Tag Γ) (Apart Γ)) → Over Γ (x.Reply Dig Apart.Ans)
  | .hash (.inl (a, p, v, some s)) => key (.ask s (.inl (a, p, v)))
  | .hash (.inr (.inl (a, k, v, some s))) => key (.ask s (.inr (a, k, v)))
  | .hash (.inr (.inr c)) => near (.inr c)
  | .hash _ => pure 0
  | .extract _ => pure none
  | .other a => near (.inl a)
theorem raised_inner (y : Inner Γ) : (inner y).via raised = near y := by cases y <;> exact via_call ..
/-- A call of an oracle of the argument. -/
def rd (z : Ora₃ Γ) : Over Γ z.Ans := (({} : Bench Γ).read z).via raised
def rds (p : Code₃ Γ α) : Over Γ α := p.via rd
/-- A call whose answer comes from one point with no salt to hide. -/
def Plainly (z : Ora₃ Γ) : Prop := ∃ y, ∃ m : Inner.Ans y → z.Ans,
  (∀ g : Bench Γ, (g.path = fun _ _ => none) → (g.toil = fun _ => none) → g.read z = m <$> inner y) ∧
    ∀ v ∈ y.law.support, IsChallenge z → m v ∈ z.law.support
theorem call_cases {P : Ora₃ Γ → Prop} (leaf : ∀ a p v s, P (.leaf (long a) p v s))
    (entries : ∀ a (k : Fin Γ.ρ.K) v s, P (.entries (long a) k v s)) (plain : ∀ z, Plainly z → P z) (z) : P z := by
  have far (z : Ora₃ Γ) (h : ∀ g : Bench Γ, (g.toil = fun _ => none) → g.read z = apart (.inl z)) : P z :=
    plain z ⟨.inl (.inl z), id, fun g _ t => h g t, fun _ hv _ => hv⟩
  cases z with
  | leaf b p x s =>
    rcases h : short b with _ | a
    · exact far _ fun g _ => by rw [Bench.read, h]; rfl
    · exact long_short h ▸ leaf ..
  | entries b k x s =>
    by_cases c : k < Γ.ρ.K
    · rcases h : short b with _ | a
      · exact far _ fun g _ => by rw [Bench.read, dif_pos c, h]; rfl
      · exact long_short h ▸ entries a ⟨k, c⟩ ..
    · exact far _ fun g _ => by rw [Bench.read, dif_neg c]
  | node l r => exact plain _ ⟨.inr (.inl (l, r)), narrow, fun _ _ _ => rfl, fun _ _ => False.elim⟩
  | block b root t =>
    rcases h : short b with _ | a
    · exact far _ fun g _ => by rw [Bench.read, h]; rfl
    · exact plain _ ⟨.inr (.inr (.inl (a, root, t))), narrow, fun g _ _ => by rw [Bench.read, h]; rfl, fun _ _ => False.elim⟩
  | tree l r => exact plain _ ⟨.inr (.inr (.inr (l, r))), id, fun g c _ => by rw [Bench.read, c]; rfl, fun _ _ => False.elim⟩
  | finish t q v n => exact far _ fun g c => by rw [Bench.read, c]; rfl
  | degree b root => exact far _ fun _ _ => rfl
  | mix t => exact far _ fun _ _ => rfl
  | points t q => exact far _ fun _ _ => rfl
theorem rd_leaf (a : Short Γ) (p v s) : rd (.leaf (long a) p v s) = narrow <$> key (.ask s (.inl (a, p, v))) := by
  rw [rd, Bench.read, short_long]; rfl
theorem rd_entries (a : Short Γ) (k : Fin Γ.ρ.K) (v s) : rd (.entries (long a) k v s) = narrow <$> key (.ask s (.inr (a, k, v))) := by
  rw [rd, Bench.read, dif_pos k.2, short_long]; rfl
theorem rd_plain {z : Ora₃ Γ} {y} {m : Inner.Ans y → z.Ans} (h : ({} : Bench Γ).read z = m <$> inner y) : rd z = m <$> near y := by
  rw [rd, h, via_map, raised_inner]

/-! ## The layer -/
/-- The digest of a value under the hidden salt of its place. -/
def hide (x : Filled Γ) : Over Γ Dig := narrow <$> key (.eval (place x) x rfl)
def valuesAt (x : Sealed) (p : Fin 8192) : Rows × (Fin 22 → Score) :=
  (fun k r => (x.row k r).eval (pointAt p), fun j => (poly (x.mask j)).eval (pointAt p))
def keyedRaw (id : B32) (i : Party Γ.ρ) (B : ℕ) (e : ℕ → Leaf) : Over Γ (Raw Γ B) := do
  let blocks ← each B fun b => do
    let x ← sample (sealing (e 0).1.κ); let ds ← each 8192 fun p => hide (.inl (brief id i b, p, valuesAt x p))
    (x, ds, ·) <$> rds (front (id, i, b) ds fun γ j => coeffs 91 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r))
  let leaves ← each (B * Γ.ρ.K) fun n =>
    hide (.inr (brief id i (n / Γ.ρ.K), n.modNat, entryOf (Γ := Γ) B e (Salted.lift B 0 blocks) n))
  (blocks, leaves, ·) <$> rds (poolTree B (fun b => (blocks b).2.2.digest) leaves)
def showAt (a : Short Γ) (π : Proof) (p : Fin 8192) : Over Γ (Option Column) :=
  (π.shown p).elim (pure none) fun y => (fun salt => some (y.1, salt, y.2.2)) <$> key (.show (a, .inl p))
def keyedOpen (a : Short Γ) (k : Fin Γ.ρ.K) (z : Sealed) (f : Front) (b : Name Γ) (s : Shown) (x : Opened) (w : Spot → Score) :
    Over Γ (Opened × B32 × Proof) := do
  let leaf : Opened := fun c => x c - held z.col c
  let salt ← key (.show (a, .inr k))
  let π ← rds (z.prove f b s leaf w)
  (fun shown => (leaf, salt, { π with shown })) <$> each 8192 (showAt a π)
def keyedProve (m : Half) (id : B32) (i : Party Γ.ρ) (s : FullClaim Γ) (r : ℤ) : Over Γ (Option Opening) :=
  let x := m.values s.n; let b := s.n / Γ.ρ.K
  if h : Able m.B x s r then (m.block b).elim (pure none) fun z =>
      (fun o => some ⟨o.1, o.2.1, m.tree.path (depth Γ m.B) (m.B + s.n), widen z.2.2.digest, m.tree.path (depth Γ m.B) b, o.2.2⟩) <$>
        keyedOpen (brief id i b) (Fin.modNat ⟨s.n, h.1⟩) z.1 z.2.2 (id, i, b) s.shown x.entries (x.witness h.2.2.choose)
  else pure none
abbrev Halves (Γ : Setting) := B32 × Party Γ.ρ → Option Half
def keyedUse (n : Noted Γ) : (x : Use Γ) → Halves Γ → Over Γ (x.Ans × Halves Γ)
  | .commit id i B e, s => (fun y => (y.2.2.top, update s (id, i) (some (halfOf B e y)))) <$> keyedRaw id i B e
  | .accept .., s => pure ((), s)
  | .prove id i c r, s => (·, s) <$> (s (id, i)).elim (pure none) fun m => keyedProve m id i c r
  | .verify r c o, s => (fun ok => (decide ok, s)) <$> rds (o.check r ((n.size r.1).getD 0) c.shown)
def keyedHost (C : Finset (Party Γ.ρ)) (cap : ℕ) := serving C cap (fun z (s : Halves Γ) => (·, s) <$> rd z) keyedUse
/-- The argument, with its salts kept below. -/
def saltLayer (C : Finset (Party Γ.ρ)) (cap : ℕ) : Layer Unit (Uses Γ) Prop Unit (Key.Ans (Γ := Γ)) Bool :=
  ⟨Noted Γ × Halves Γ, Inner Γ, Inner.Ans, Inner.law, fun _ => pure ((), {}, fun _ => none), keyedHost C cap, fun a _ => pure (decide a)⟩

/-! ## Counts -/
attribute [local irreducible] each HashTree.grow rowOf through pointAt poly coeffs held work HashTree.path front poolTree Sealed.prove
def asks : Key Γ → Bool := (· matches .ask ..)
theorem keyed_profile (C : Finset (Party Γ.ρ)) (cap : ℕ) : (saltLayer C cap).Profile Sum.isLeft asks (max · 1) := by
  rintro (z | x) s o
  · clear o
    refine ⟨rd z, Functor.map_map .., fun k => ?_⟩
    induction z using call_cases with
    | leaf a p v s => rw [rd_leaf]; exact Hop.weigh_map _ (Hop.weigh_below rfl (le_max_left ..))
    | entries a j v s => rw [rd_entries]; exact Hop.weigh_map _ (Hop.weigh_below rfl (le_max_left ..))
    | plain z h =>
      obtain ⟨y, m, e, -⟩ := h
      rw [rd_plain (e _ rfl rfl)]
      exact Hop.weigh_map _ (Hop.weigh_map _ (Hop.weigh_side _ (le_max_right ..)))
  · cases o
theorem spends_rd (z : Ora₃ Γ) :
    Law.Spends (onBelow asks) (rd z) (Salted.salted z).isSome.toNat fun v _ => IsChallenge z → v ∈ z.law.support := by
  induction z using call_cases with
  | leaf a p v s => rw [rd_leaf]; exact ⟨le_rfl, fun _ => False.elim⟩
  | entries a j v s => rw [rd_entries]; exact ⟨le_rfl, fun _ => False.elim⟩
  | plain z h =>
    obtain ⟨y, m, e, law⟩ := h
    rw [rd_plain (e _ rfl rfl)]
    exact ⟨Nat.zero_le _, fun v => law _ (clip_mem y v)⟩
theorem calls_rds {p : Code₃ Γ α} {n : ℕ} (h : Pays p n) : Law.Calls (onBelow asks) (rds p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih =>
    obtain ⟨e, le, h⟩ := h
    have fin : (2⁻¹ : ℝ≥0∞) ^ 256 ≠ ⊤ := by simp
    have lt : (Salted.salted z).isSome.toNat ≤ n := by
      exact_mod_cast (ENNReal.mul_le_mul_iff_left (by simp) fin).1 (le_self_add.trans le)
    refine Law.calls_bind.2 (Hop.Pass.spends_up (spends_rd z) lt fun v m m' ok l => Law.calls_mono (ih v ((h v ok).mono ?_)) (Nat.le.intro
      ((add_comm ..).trans l)))
    rw [← Nat.add_sub_cancel' lt, Nat.cast_add, add_mul] at le
    exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin)).1 le
theorem free_rds {p : Code₃ Γ α} (h : p.Calls (fun z => (Salted.salted z).isSome) 0) : Law.Calls (onBelow asks) (rds p) 0 :=
  calls_rds (.of_calls h)
theorem free_each {n : ℕ} {f : Fin n → Over Γ α} (h : ∀ j, Law.Calls (onBelow asks) (f j) 0) : Law.Calls (onBelow asks) (each n f) 0 :=
  Hop.calls_each h
theorem calls_use (n : Noted Γ) (x : Use Γ) (s) : Law.Calls (onBelow asks) (keyedUse n x s) 33 := by
  have quiet {x : Key Γ} (h : asks x = false) : Law.Calls (onBelow asks) (key x) 0 := ⟨by simp [h], fun _ => trivial⟩
  have hid (x : Filled Γ) : Law.Calls (onBelow asks) (hide x) 0 := Law.calls_map.2 (quiet rfl)
  cases x with
  | commit id i B e =>
    rw [keyedUse, Law.calls_map, keyedRaw]
    refine (Law.calls_mono (Hop.calls_add (n := 0) (m := 0) (free_each fun b => ?_) fun _ =>
      Hop.calls_add (n := 0) (m := 0) (free_each fun _ => hid _) fun _ => Law.calls_map.2 (free_rds (Salted.calls_tree ..))) (by norm_num))
    exact Hop.calls_add (n := 0) (m := 0) (Hop.calls_sample _) fun _ =>
      Hop.calls_add (n := 0) (m := 0) (free_each fun _ => hid _) fun _ => Law.calls_map.2 (free_rds (Salted.calls_front ..))
  | accept => trivial
  | prove id i c r =>
    refine Law.calls_map.2 ?_
    rcases s (id, i) with _ | m
    · trivial
    rw [Option.elim_some, keyedProve]
    split_ifs
    · rcases m.block _ with _ | z
      · trivial
      rw [Option.elim_some, Law.calls_map, keyedOpen]
      refine (Law.calls_mono (Hop.calls_add (n := 0) (m := 0) (quiet rfl) fun _ => Hop.calls_add (n := 0) (m := 0)
        (free_rds ((Salted.calls_prove ..).of_le fun z h => ?_)) fun π => Law.calls_map.2 (free_each fun p => ?_)) (by norm_num))
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
        exact decide_eq_true (Salted.not_challenge hy)
      · unfold showAt; cases π.shown p; exacts [trivial, Law.calls_map.2 (quiet rfl)]
    · trivial
  | verify r c o => exact Law.calls_map.2 (calls_rds (Salted.pays_check ..))
theorem keyed_bounds (C : Finset (Party Γ.ρ)) (cap m : ℕ) {v : Gains} {D : Plays Γ} (b : v.Bounds Sum.isLeft fun _ : Unit => D)
    (hm : Law.Calls (!·.isLeft) D m) : (v.under (max · 1) (digestReads 0 m cap)).Bounds asks ((saltLayer C cap).run fun _ => D) := by
  refine (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (keyed_profile C cap)).1 ⟨({}, fun _ => none)⟩ _ v _ ?_ b
  refine (Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ m fun _ => hm).2.1 (fun _ m => 33 * m) _
    ⟨fun _ => show 33 * m ≤ _ by unfold digestReads argumentCalls; omega, ?_, fun _ _ _ => trivial⟩
  rintro (z | x) s k h
  · exact absurd rfl h
  refine Law.spends_of_calls (k := 33) ?_ (by omega) fun _ _ l => by omega
  show Law.Calls _ (keyedHost C cap (.inr x) s) _
  obtain ⟨n, s⟩ := s
  simp only [keyedHost, serving]
  exact Hop.calls_ite (Law.calls_map.2 (calls_use ..)) trivial

end Glaze.Game.At228.Quantum.Argument.Cells
