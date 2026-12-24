import Glaze.Game.Quantum.Proof.Argument.PlantTree
import Glaze.Game.Proof.Argument.Counted
/-! # The simulator over the box of a pool's tree -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Plant
open Common hiding Vec box
open Common.Hop Function Classical Tables
open scoped ENNReal
open _root_.Quantum.Extract (Call)
open Game.Argument (Able)
variable {Γ : Setting} {α : Type}

/-! ## The code -/
abbrev Mid (Γ : Setting) := Prog (Ask ⊕ Both Γ) (Two Ask.Ans Both.Ans)
def cell (y : Pair) : Cell Γ := .inr (.inr (.inr (.inr y)))
def pairOf : Cell Γ → Option Pair | .inr (.inr (.inr (.inr y))) => some y | _ => none
def high (x : Ask) : Mid Γ x.Ans := call (R := Two Ask.Ans Both.Ans) (.inl x)
def side (z : Both Γ) : Mid Γ z.Ans := call (R := Two Ask.Ans Both.Ans) (.inr z)
/-- Nodes of a pool's tree are read from the box, and all else from private oracles. -/
def down : (x : Call (Cell Γ) (Tag Γ) (Apart Γ)) → Mid Γ (x.Reply Dig Apart.Ans)
  | .hash c => (pairOf c).elim (side (.inr c)) fun y => high (.node y)
  | .extract _ => pure none
  | .other z => side (.inl z)
def lists (T : Lists) (g : Bench Γ) : Bench Γ := { g with path := T }
def bare (g : Bench Γ) : Bench Γ := lists (fun _ _ => none) g
def blocks (g : Bench Γ) (id : B32) (i : Party Γ.ρ) (B : ℕ) : Deep Γ (Fin B → (Fin 8192 → Seed) × Front) := each B fun b => do
  let x ← sample (Common.unif (Fin 8192 → Seed)); let t ← sample (Common.unif Game.Test); (x, ·) <$> g.reads (front (id, i, b) x fun _ => t)
def settle (g : Bench Γ) (id : B32) (i : Party Γ.ρ) (B : ℕ) (bs : Fin B → (Fin 8192 → Seed) × Front) (leaves : Fin (B * Γ.ρ.K) → Seed)
    (tree : HashTree Dig) : Bench Γ := { g with faked := update g.faked (id, i) (some ⟨B, fun b => if h : b < B then some (bs ⟨b, h⟩) else none,
      fun n => if h : n < B * Γ.ρ.K then leaves ⟨n, h⟩ else 0, tree⟩) }
/-- The leaves with `u` at the first place. -/
def firstIs {n : ℕ} (leaves : Fin n → Seed) (u : Seed) (k : Fin n) : Seed := if k.val = 0 then u else leaves k
abbrev Given (Γ : Setting) := B32 × Party Γ.ρ → ℕ → Leaf
def midRun (n : Noted Γ) : (x : Use Γ) → Bench Γ × Given Γ → Mid Γ (x.Ans × Bench Γ × Given Γ)
  | .commit id i B e, s => do
    let bs ← (blocks (bare s.1) id i B).via down
    let leaves ← sample (Common.unif (Fin (B * Γ.ρ.K) → Seed))
    let b ← ((bare s.1).reads (sides (depth Γ B) (poolLeaves B _ (fun b => (bs b).2.digest) leaves) B)).via down
    let c ← high (.path (depth Γ B) (tops b))
    pure (c (depth Γ B), settle s.1 id i B bs (firstIs leaves (narrow (c 0))) (build b c (depth Γ B)), update s.2 (id, i) e)
  | .accept r B, s => (runFake false false n (.accept r B) (bare s.1, s.2)).via down
  | .prove id i c r, s => (runFake false false n (.prove id i c r) (bare s.1, s.2)).via down
  | .verify r c o, s => (runFake false false n (.verify r c o) (bare s.1, s.2)).via down
def midHost (C : Finset (Party Γ.ρ)) (cap : ℕ) := serving C cap (fun z (s : Bench Γ × Given Γ) => (·, s) <$> ((bare s.1).read z).via down) midRun
def mid (C : Finset (Party Γ.ρ)) (cap : ℕ) : Layer Unit (Uses Γ) Prop Unit Ask.Ans Bool :=
  layer Both.law ({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0)) (midHost C cap) fun a => decide a

/-! ## One read -/
def isTree : Ora₃ Γ → Bool | .tree .. => true | _ => false
def Off : Call (Cell Γ) (Tag Γ) (Apart Γ) → Prop | .hash c => pairOf c = none | .extract _ => False | .other _ => True
/-- A value, or one call away from the tree. -/
def One (p : Deep Γ α) : Prop := (∃ r, p = pure r) ∨ ∃ y m, Off y ∧ p = m <$> call (R := Call.Reply Dig Apart.Ans) y
theorem one_apart (z : Apart Γ) : One (apart z) := .inr ⟨.other z, id, trivial, rfl⟩
theorem one_stored {c : Cell Γ} (h : pairOf c = none) : One (narrow <$> stored c) := .inr ⟨.hash c, narrow, h, rfl⟩
theorem One.elim {β : Type} {o : Option β} {p : Deep Γ α} {f : β → Deep Γ α} (h : One p) (h' : ∀ b, One (f b)) : One (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem one_salted {X : Type} (o) (x : X) (salt) {c : Option B24 → Cell Γ} (h : ∀ s, pairOf (c s) = none) : One (salted o x salt c) :=
  .elim (one_stored (h _)) fun _ => by split_ifs; exacts [.inl ⟨_, rfl⟩, one_stored (h _)]
theorem one_read (g : Bench Γ) {z : Ora₃ Γ} (h : ¬ isTree z) : One (g.read z) := by
  cases z with
  | leaf => exact .elim (one_apart _) fun _ => one_salted _ _ _ fun _ => rfl
  | entries =>
    rw [Bench.read]; split_ifs; exacts [.elim (one_apart _) fun _ => one_salted _ _ _ fun _ => rfl, one_apart _]
  | node => exact one_stored rfl
  | block => exact .elim (one_apart _) fun _ => one_stored rfl
  | tree => exact (h rfl).elim
  | finish => exact .elim (one_apart _) fun _ => one_apart _
  | _ => exact one_apart _
theorem read_tree (g : Bench Γ) (l r) : g.read (.tree l r) = (find g.path (l, r)).elim (stored (cell (l, r))) pure := rfl
theorem bare_tree (g : Bench Γ) (l r) : (bare g).read (.tree l r) = stored (cell (l, r)) := by
  rw [read_tree, show find (bare g).path (l, r) = none by simp [find, bare, lists]]; rfl
theorem read_off (g : Bench Γ) (T) {z : Ora₃ Γ} (h : ¬ isTree z) : (lists T g).read z = (bare g).read z := by
  cases z <;> first | rfl | exact (h rfl).elim
theorem noDraw_read (g : Bench Γ) (z) : NoDraw ((bare g).read z) := by
  by_cases h : isTree z
  · cases z <;> cases h; rw [bare_tree]; exact fun _ => trivial
  · obtain ⟨_, e⟩ | ⟨_, _, _, e⟩ := one_read (bare g) h <;> rw [e]
    exacts [trivial, fun _ => trivial]

/-! ## Writes -/
def written : (Σ z : Ora₃ Γ, z.Ans) → Bench Γ → Bench Γ
  | ⟨.leaf b p x salt, d⟩, g => { g with leaf := update g.leaf (b, p) (some (salt, x, d)) }
  | ⟨.entries b k x salt, d⟩, g => { g with entries := update g.entries (b, k) (some (salt, x, d)) }
  | _, g => g
def penning : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → Bench Γ → Deep Γ (Two Ora₃.Ans (fun _ => Unit) y × Bench Γ)
  | .inl z, g => (·, g) <$> g.read z
  | .inr z, g => pure ((), written z g)
theorem pen_eq (g : Bench Γ) (p : Pen Γ α) : g.pen false p = p.serve penning g := by
  refine congrArg (p.serve · g) ?_
  funext y g
  obtain z | ⟨z, d⟩ := y <;> cases z <;> first | rfl | simp [penning]
theorem written_lists (z) (T) (g : Bench Γ) : written z (lists T g) = lists T (written z g) := by
  obtain ⟨z, d⟩ := z; cases z <;> rfl

/-! ## Counts -/
section Counts
open Prog (Calls)
attribute [local irreducible] each HashTree.grow HashTree.climb work
variable {Q δ : Type} {R : Q → Type} {o : Q → Bool} {node : δ → δ → Prog Q R δ} {w : ℕ}
theorem calls_elim {β : Type} {x : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : p.Calls o w) (h' : ∀ b, (f b).Calls o w) :
    (x.elim p f).Calls o w := by cases x; exacts [h, h' _]
theorem calls_grow (h : ∀ l r, (node l r).Calls o w) (d x) : (HashTree.grow node d x).Calls o ((2 ^ d - 1) * w) := by
  induction d generalizing x with
  | zero => rw [HashTree.grow]; trivial
  | succ d ih =>
    rw [HashTree.grow]
    refine (ih _).bind_le (fun _ => (ih _).bind fun _ => (h _ _).bind fun _ => .pure _ 0) (le_of_eq ?_)
    obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' (Nat.two_pow_pos d)
    rw [pow_succ, e, show (k + 1) * 2 - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel]; ring
theorem calls_climb (h : ∀ l r, (node l r).Calls o w) (d p x s) : (HashTree.climb node d p x s).Calls o (d * w) := by
  induction d generalizing p s with
  | zero => rw [HashTree.climb]; trivial
  | succ d ih =>
    obtain _ | ⟨y, s⟩ := s <;> rw [HashTree.climb]
    · trivial
    · exact (ih _ _).bind_le (fun _ => calls_elim (.pure _ _) fun _ => .map (.ite (h _ _) (h _ _))) (Nat.succ_mul ..).ge
theorem zero_bind {β : Type} {p : Prog Q R α} {f : α → Prog Q R β} (h : p.Calls o 0) (h' : ∀ a, (f a).Calls o w) : (p >>= f).Calls o w :=
  h.bind_le h' (Nat.zero_add _).le
theorem zero_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := Calls.each h
theorem off {z : Ora₃ Γ} (h : isTree z = false) : (ora₃ z).Calls isTree 0 := .call_zero h 0
theorem tree_one (l r) : (ora₃ (Γ := Γ) (.tree l r)).Calls isTree 1 := .call_one _
theorem calls_sides (d x p) : (sides (Γ := Γ) d x p).Calls isTree (2 ^ d) := by
  induction d generalizing x p with
  | zero => trivial
  | succ d ih =>
    have := Nat.two_pow_pos d
    exact .ite ((calls_grow tree_one d _).bind_le (fun _ => (ih ..).map) (by omega))
      ((calls_grow tree_one d _).bind_le (fun _ => (ih ..).map) (by omega))
theorem calls_front (b : Name Γ) (x t) : (front b x t).Calls isTree 0 :=
  zero_bind ((calls_grow (w := 0) (fun l r => off (z := .node l r) rfl) 13 _).mono (by omega)) fun _ => zero_bind (off rfl) fun _ => zero_bind (off rfl) fun _ => trivial
theorem calls_proof (π : Proof) (b : Name Γ) (s d x) : (π.check b s d x).Calls isTree 0 :=
  zero_bind (off rfl) fun _ => zero_bind (off rfl) fun _ => zero_bind (off rfl) fun _ => zero_bind (off rfl) fun _ => zero_bind (off rfl) fun _ =>
    zero_bind (zero_each fun _ => calls_elim trivial fun _ => zero_bind (off rfl) fun _ =>
      (calls_climb (w := 0) (fun l r => off (z := .node l r) rfl) 13 ..).mono (by omega)) fun _ => trivial
theorem calls_check (x : Opening) (r : Root Γ) (B s) : (x.check r B s).Calls isTree (2 * depth Γ B) :=
  zero_bind (off rfl) fun _ => (calls_climb tree_one ..).bind_le
    (fun _ => (calls_climb tree_one ..).bind fun _ => zero_bind (w := 0) (calls_proof ..) fun _ => trivial) (by omega)
theorem calls_work (t : Start Γ) (q v k n) : (work t q v k n).Calls isTree 0 := by
  induction k generalizing n with
  | zero => rw [work]; trivial
  | succ k ih => rw [work]; exact zero_bind (off rfl) fun _ => .ite trivial (ih _)
def readsTree : (Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → Bool := Sum.elim isTree fun _ => false
theorem calls_reading {p : Code₃ Γ α} (h : p.Calls isTree 0) : (reading p).Calls readsTree 0 :=
  Calls.via (k := 1) (m := 0) (o' := readsTree) (fun z => (Calls.call (R := Two Ora₃.Ans fun _ => Unit) (Sum.inl z)).mono (one_mul _).ge) h
theorem calls_writing (z : Ora₃ Γ) (v) : (writing z v).Calls readsTree 0 := .call_zero rfl 0
theorem calls_prove (m : Faked) (id) (i : Party Γ.ρ) (s) : (m.prove id i s).Calls readsTree 0 :=
  calls_elim trivial fun _ => .sample_bind fun _ => zero_bind (calls_writing ..) fun _ => .sample_bind fun _ =>
    zero_bind (calls_reading (off rfl)) fun _ => .sample_bind fun _ => zero_bind (calls_reading (off rfl)) fun _ => .sample_bind fun _ =>
    .sample_bind fun _ => .sample_bind fun _ => zero_bind (calls_reading (calls_work ..)) fun _ => zero_bind (calls_reading (off rfl)) fun _ =>
    zero_bind (zero_each fun _ => .ite (.sample_bind fun _ => zero_bind (calls_writing ..) fun _ => trivial) trivial) fun _ => trivial
/-- Calls of cells of the tree. -/
def atTree : Call (Cell Γ) (Tag Γ) (Apart Γ) → Bool | .hash c => (pairOf c).isSome | _ => false
theorem calls_read (g : Bench Γ) (z) : (g.read z).Calls atTree (1 * (isTree z).toNat) := by
  by_cases h : isTree z
  · cases z <;> cases h; rw [read_tree]; exact calls_elim (.call_one _) fun _ => trivial
  · obtain ⟨_, e⟩ | ⟨y, _, u, e⟩ := one_read g h <;> rw [e]
    · trivial
    · exact .map (.call_zero (by cases y <;> simp_all [atTree, Off]) _)
theorem calls_reads (g : Bench Γ) {p : Code₃ Γ α} (h : p.Calls isTree w) : (g.reads p).Calls atTree w :=
  (Calls.via (calls_read g) h).mono (one_mul _).le
theorem calls_pen (g : Bench Γ) {p : Pen Γ α} (h : p.Calls readsTree 0) : (g.pen false p).Calls atTree 0 := by
  rw [pen_eq]
  exact Calls.serve (k := 1) (fun | .inl z, g => (calls_read g z).map | .inr _, _ => trivial) h g
theorem calls_down {p : Deep Γ α} (h : p.Calls atTree w) : (p.via down).Calls (onBelow Ask.isNode) w := by
  refine (Calls.via (k := 1) (fun x => ?_) h).mono (one_mul _).le
  cases x with
  | hash c => simp only [down, atTree]; cases pairOf c; exacts [.call_zero rfl _, .call_one _]
  | extract => trivial
  | other => exact .call_zero rfl _
theorem quiet_down (p : Deep Γ α) : (p.via down).Calls (onBelow (!·.isNode)) 0 := by
  refine Calls.via (k := 0) (fun x => ?_) (.none p 0)
  cases x with
  | hash c => simp only [down]; cases pairOf c <;> exact .call_zero rfl _
  | extract => trivial
  | other => exact .call_zero rfl _
theorem depth_le (K : 8 ≤ Γ.ρ.K) {B : ℕ} (l : B * Γ.ρ.K < 2 ^ 16) : depth Γ B ≤ 17 :=
  Nat.clog_le_of_le_pow (by have := Nat.mul_le_mul_left B K; omega)
open Game.Argument (Sized)
variable {C : Finset (Party Γ.ρ)} {cap : ℕ} {n : Noted Γ}
theorem calls_use (K : 8 ≤ Γ.ρ.K) (small : Sized n) {x} (may : n.Allows C cap x) (s) : Sized (n.after x) ∧
    ∃ k, (midRun n x s).Calls (onBelow Ask.isNode) (34 + 4 * k) ∧ k + (cap - (n.after x).count) ≤ cap - n.count := by
  cases x with
  | commit id i B e =>
    refine ⟨small.update may.2.2.2.1, B * Γ.ρ.K, zero_bind (calls_down (zero_each fun _ => .sample_bind fun _ => .sample_bind fun _ =>
      (calls_reads _ (calls_front ..)).map)) fun _ => .sample_bind fun _ => (calls_down (calls_reads _ (calls_sides ..))).bind_le (b := 0)
        (fun _ => zero_bind (.call_zero rfl _) fun _ => trivial) ?_, by have := may.2.2.2.2.1; simp only [Noted.after]; omega⟩
    have := Nat.mul_le_mul_left B K; have := may.2.2.1
    have : 2 ^ (depth Γ B - 1) < B + B * Γ.ρ.K := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have : 2 ^ depth Γ B ≤ 2 ^ (depth Γ B - 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  | accept r B => exact ⟨small.update may.1, 0, trivial, (Nat.zero_add _).le⟩
  | prove id i c r =>
    refine ⟨small, 0, (calls_down (w := 0) ?_).mono (Nat.zero_le _), (Nat.zero_add _).le⟩
    exact calls_elim trivial fun _ => .ite (calls_pen _ (calls_prove ..)).map trivial
  | verify r c x =>
    refine ⟨small, 0, (calls_down (calls_reads _ (calls_check ..)).map).mono ?_, (Nat.zero_add _).le⟩
    have : depth Γ ((n.size r.1).getD 0) ≤ 17 := depth_le K (by
      cases e : n.size r.1
      · simp
      · exact small _ _ e)
    omega
theorem paths_use (x s) : (midRun n x s).Calls (onBelow (!·.isNode)) 1 := by
  cases x with
  | commit => exact zero_bind (quiet_down _) fun _ => .sample_bind fun _ => zero_bind (quiet_down _) fun _ =>
      (Calls.call_one _).bind (b := 0) fun _ => trivial
  | _ => exact (quiet_down _).mono (Nat.zero_le _)
theorem spends_nodes (K : 8 ≤ Γ.ρ.K) (x s k) (small : Sized s.1) : Law.Spends (onBelow Ask.isNode) (midHost C cap (.inr x) s)
    (34 * (k + 1) + 4 * (cap - s.1.count)) fun y r => Sized y.2.1 ∧ 34 * k + 4 * (cap - y.2.1.count) ≤ r := by
  simp only [midHost, serving]
  split_ifs with may
  · obtain ⟨small', j, cost, le⟩ := calls_use K small may s.2
    exact Law.spends_map.2 (Law.spends_of_calls cost.law (by omega) fun _ _ l => ⟨small', by dsimp only; omega⟩)
  · exact ⟨small, by dsimp only; omega⟩
theorem spends_paths (x s k) : Law.Spends (onBelow (!·.isNode)) (midHost C cap (.inr x) s) (k + 1) fun _ r => True ∧ k ≤ r := by
  simp only [midHost, serving]
  split_ifs
  · exact Law.spends_map.2 (Law.spends_of_calls (paths_use x s.2).law (by omega) fun _ _ l => ⟨trivial, by omega⟩)
  · exact ⟨trivial, k.le_succ⟩
theorem weigh_read (g : Bench Γ) (z k) : Weigh Ask.isNode k (((bare g).read z).via down) (max k 1) := by
  by_cases h : isTree z
  · cases z <;> cases h; rw [bare_tree]; exact ⟨rfl, le_max_left .., fun _ => trivial⟩
  · obtain ⟨_, e⟩ | ⟨y, _, u, e⟩ := one_read (bare g) h <;> rw [e]
    · trivial
    · rw [Common.via_map, Common.via_call]
      refine weigh_map _ ?_
      cases y with
      | hash c => rw [down, show pairOf c = none from u]; exact weigh_side _ (le_max_right ..)
      | extract => trivial
      | other => exact weigh_side _ (le_max_right ..)
/-- Gains and the number of paths behind the simulator. -/
theorem mid_passes (K : 8 ≤ Γ.ρ.K) {m n₀ : ℕ} {v : Gains} {D : Plays Γ} (gains : v.Bounds Sum.isLeft fun _ : Unit => D)
    (sends : Law.Calls (!·.isLeft) D m) (l : 34 * m + 4 * cap ≤ n₀) :
    (v.under (max · 1) n₀).Bounds Ask.isNode ((mid C cap).run fun _ => D) ∧ Sends Ask.isNode ((mid C cap).run fun _ => D) m := by
  have prof : (mid C cap).Profile Sum.isLeft Ask.isNode (max · 1) := by
    rintro (z | _) s hx
    swap; · cases hx
    refine ⟨((bare s.2.1).read z).via down, Functor.map_map .., fun k => ?_⟩
    exact weigh_read ..
  have pass := passes _ _ _ _ _ _ _ _ (mid C cap) _ _ _ prof
  refine ⟨pass.1 ⟨({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0))⟩ _ v _ (fun _ => Pass.mine_mono (mine_of_left (L := mid C cap) (fun s => Sized s.1)
    (fun s k => 34 * k + 4 * (cap - s.1.count)) ?_ (fun _ _ _ => trivial) sends fun _ _ h => by cases h) l) gains,
    pass.2.1 _ _ fun _ => mine_of_left (L := mid C cap) (fun _ => True) (fun _ k => k) ?_ (fun _ _ _ => trivial) sends trivial⟩
  all_goals
    rintro (z | x) s k hx small
    · exact (hx rfl).elim
  exacts [spends_nodes K x s k small, spends_paths x s k]
end Counts

end Glaze.Game.Quantum.Argument.Plant
