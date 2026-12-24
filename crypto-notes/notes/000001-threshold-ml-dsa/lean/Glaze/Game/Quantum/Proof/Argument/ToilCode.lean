import Glaze.Game.Quantum.Proof.Argument.Tables
import Common.Tools.Calls
/-! # The code of honest pools and openings, in parts -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Toil
open Common hiding Vec box map_bind
open Common.Hop Function Classical Tables
open _root_.Quantum.Extract (Call)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type}

/-! ## Programs that read and write -/
/-- The bench after a write. -/
def wrote (g : Bench Γ) : (Σ z : Ora₃ Γ, z.Ans) → Bench Γ
  | ⟨.leaf b p x salt, d⟩ => { g with leaf := update g.leaf (b, p) (some (salt, x, d)) }
  | ⟨.entries b k x salt, d⟩ => { g with entries := update g.entries (b, k) (some (salt, x, d)) }
  | _ => g
abbrev Starts (Γ : Setting) := Name Γ → Option (Start Γ × Quotients × Values × ℕ)
def isTry : Ora₃ Γ → Bool | .finish .. => true | _ => false
def penTry : Ora₃ Γ ⊕ (Σ z : Ora₃ Γ, z.Ans) → Bool := Sum.elim isTry fun _ => false
def deepTry : Call (Cell Γ) (Tag Γ) (Apart Γ) → Bool | .other (.inl z) => isTry z | _ => false
variable (g : Bench Γ) (w : Bool)
theorem wrote_toil (τ : Starts Γ) (x) : wrote { g with toil := τ } x = { wrote g x with toil := τ } := by
  obtain ⟨z, d⟩ := x; cases z <;> rfl
theorem pen_bind (p : Pen Γ α) (f : α → Pen Γ β) : g.pen w (p >>= f) = g.pen w p >>= fun r => r.2.pen w (f r.1) := serve_seq ..
theorem pen_sample (l : PMF α) (f : α → Pen Γ β) : g.pen w (sample l >>= f) = sample l >>= fun a => g.pen w (f a) := rfl
theorem pen_write (x) : g.pen w (call (R := Two Ora₃.Ans fun _ => Unit) (.inr x)) = pure ((), wrote g x) := by
  obtain ⟨z, d⟩ := x; cases z <;> rfl
theorem pen_read (z : Ora₃ Γ) (h : w → ∀ t q v n, z = .finish t q v n → g.toil t.1 ≠ none) :
    g.pen w (call (R := Two Ora₃.Ans fun _ => Unit) (.inl z)) = (·, g) <$> g.read z := by
  refine (serve_call ..).trans ?_
  cases z with
  | finish t q v n => dsimp only; rw [if_neg fun c => h c.1 t q v n rfl c.2]
  | _ => rfl
theorem pen_reading (p : Code₃ Γ α) : g.pen false (reading p) = (·, g) <$> g.reads p := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [reading, Bench.reads, Common.via_bind, via_sample, pen_sample, map_bind] at ih ⊢; simp only [ih]
  | hc z k ih =>
    simp only [reading, Bench.reads, Common.via_bind, Common.via_call, pen_bind, map_bind] at ih ⊢
    rw [pen_read g false z nofun, bind_map_left]; simp only [ih]
theorem pen_quiet {p : Pen Γ α} (h : p.Calls penTry 0) : g.pen true p = g.pen false p := by
  induction p using Prog.induction_do generalizing g with
  | hp a => rfl
  | hs β l k ih => simp only [pen_sample]; exact congrArg _ (funext fun b => ih b g (h b))
  | hc x k ih =>
    have e : g.pen true (call x) = g.pen false (call x) := by
      rcases x with z | x
      · rw [pen_read g false z nofun, pen_read g true z]; rintro - t q v n rfl; exact absurd h.1 (by simp [penTry, isTry])
      · rw [pen_write, pen_write]
    rw [pen_bind, pen_bind, e]
    exact congrArg _ (funext fun r => ih r.1 r.2 ((h.2 r.1).mono (Nat.sub_le ..)))
variable (t : Start Γ) (q : Quotients) (v : Values)
theorem pen_noted (h : g.toil t.1 ≠ none) (k n) : g.pen true (reading (work t q v k n)) = (·, g) <$> g.reads (work t q v k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [work, reading, Bench.reads, ora₃, Common.via_bind, Common.via_call, pen_bind, map_bind, via_ite] at ih ⊢
    rw [pen_read g true _ fun _ _ _ _ _ e => by cases e; exact h, bind_map_left]
    refine congrArg _ (funext fun y => ?_)
    split_ifs
    · rfl
    · exact ih _
/-- The bench that has noted the start of a work. -/
def started (n : ℕ) : Bench Γ := { g with toil := update g.toil t.1 (some (t, q, v, n)) }
theorem pen_start (h : g.toil t.1 = none) {k : ℕ} (pos : 0 < k) (n) : g.pen true (reading (work t q v k n)) =
    (·, started g t q v n) <$> (started g t q v n).reads (work t q v k n) := by
  rw [← pen_noted _ t q v (by simp [started])]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt pos
  simp only [work, reading, ora₃, Common.via_bind, Common.via_call, pen_bind]
  refine congrArg (· >>= _) ?_
  rw [pen_read (started g t q v n) true _ fun _ _ _ _ _ e => by cases e; simp [started]]
  refine (serve_call ..).trans ?_
  dsimp only; rw [if_pos ⟨rfl, h⟩]; rfl
theorem pen_toil (p : Pen Γ α) : Leaves (·.2.toil = g.toil) (g.pen false p) := by
  induction p using Prog.induction_do generalizing g with
  | hp a => rfl
  | hs β l k ih => exact fun b => ih b g
  | hc x k ih =>
    rw [pen_bind]
    rcases x with z | x
    · rw [pen_read g false z nofun, bind_map_left]; exact leaves_bind (leaves_true _) fun y _ => ih y g
    · rw [pen_write, pure_bind]
      have e : (wrote g x).toil = g.toil := by obtain ⟨z, d⟩ := x; cases z <;> rfl
      exact e ▸ ih () (wrote g x)

/-! ## The two uses that draw -/
/-- The reads and draws of an honest pool. -/
def making (r : Root Γ) (B : ℕ) : Code₃ Γ (List (ℕ × (Dig × Dig) × Dig) × Faked) := do
  let blocks ← each B fun b => do
    let x ← sample (Common.unif (Fin 8192 → Seed)); let t ← sample (Common.unif Game.Test); (x, ·) <$> front (r.1, r.2.1, b) x fun _ => t
  let leaves ← sample (Common.unif (Fin (B * Γ.ρ.K) → Seed))
  let y ← plant (depth Γ B) (poolLeaves B _ (fun b => (blocks b).2.digest) leaves) B r.2.2
  pure (y.2, ⟨B, fun b => if h : b < B then some (blocks ⟨b, h⟩) else none, fun n => if h : n < B * Γ.ρ.K then leaves ⟨n, h⟩ else 0, y.1⟩)
def keeping (r : Root Γ) (y : List (ℕ × (Dig × Dig) × Dig) × Faked) : Bench Γ := { g with
  path := y.1.foldl (fun T x => update T x.1 (update (T x.1) x.2.1 (some x.2.2))) g.path, faked := update g.faked (r.1, r.2.1) (some y.2) }
theorem made_eq (r : Root Γ) (B : ℕ) : g.made r B = keeping g r <$> g.reads (making r B) := by
  simp only [Bench.made, making, Bench.reads, Common.via_bind, via_each, via_sample, Common.via_map, Common.via_pure, map_bind, map_pure]
  rfl
abbrev More := Fin 6 → Fin 4 → Fin 27 → Score
abbrev Early (Γ : Setting) := B24 × Start Γ × Quotients × (Fin 6 → Score) × (Fin 6 → Fin 221 → Score)
variable (m : Faked) (b : Name Γ) (s : Shown)
/-- An honest opening before the last values are drawn, and after the work. -/
def early (f : Front) : Pen Γ (Early Γ) := do
  let x ← sample (Common.unif (Opened × B24)); writing (.entries b (s.1 % Γ.ρ.K) x.1 x.2) (m.leaf s.1)
  let later ← sample (Common.unif Later); let t : Start Γ := (b, s, f.digest, x.1, f.tree.top, f.test, later)
  let γ ← reading (ora₃ (.mix t)); let q ← sample (Common.unif Quotients); let e ← reading (ora₃ (.points t q))
  pure (x.2, t, q, e, ← sample (given (Common.unif _) (Identities t γ q e)))
def late (z : (Fin 8192 → Seed) × Front) (y : Early Γ) (more : More) (w : ℕ × Finset (Fin 8192)) : Pen Γ (Option Opening) := do
  let f := z.2; let v : Values := (y.2.2.2.2, more)
  let γ' ← reading (ora₃ (.degree b f.tree.top))
  let shown ← each 8192 fun p => if p ∈ w.2 then do
      let (top, salt) ← sample (Common.unif ((Fin 4 → Fin 16 → Score) × B24))
      writing (.leaf b p (leafValues γ' f.test y.2.2.2.1 v p top) salt) (z.1 p); pure (some (top, salt, f.tree.path 13 p))
    else pure none
  pure (some ⟨y.2.1.2.2.2.1, y.1, m.tree.path (depth Γ m.B) (m.B + s.1), widen f.digest, m.tree.path (depth Γ m.B) b.2.2,
    f.tree.top, f.test, y.2.1.2.2.2.2.2.2, y.2.2.1, v, w.1, shown⟩)
/-- The work and what follows it. -/
def rest (z : (Fin 8192 → Seed) × Front) (y : Early Γ) (d : More × Fin (2 ^ 63)) : Pen Γ (Option Opening) :=
  reading (work y.2.1 y.2.2.1 (y.2.2.2.2, d.1) (2 ^ 20) d.2) >>= late m b s z y d.1
attribute [local irreducible] work each HashTree.grow
theorem prove_eq (id : B32) (i : Party Γ.ρ) : m.prove id i s = (m.block (s.1 / Γ.ρ.K)).elim (pure none) fun z =>
    early m (id, i, s.1 / Γ.ρ.K) s z.2 >>= fun y => sample (Common.unif More) >>= fun more => sample (Common.unif (Fin (2 ^ 63))) >>= fun n =>
      rest m (id, i, s.1 / Γ.ρ.K) s z y (more, n) := by
  simp only [Faked.prove, early, rest, bind_assoc, pure_bind]
  rfl
theorem leaves_pen {E : α → Prop} {p : Pen Γ α} (h : Leaves E p) : Leaves (E ·.1) (g.pen w p) := by
  induction p using Prog.induction_do generalizing g with
  | hp a => exact h
  | hs β l k ih => exact fun b => ih b g (h b)
  | hc x k ih => rw [pen_bind]; exact leaves_bind (leaves_true _) fun r _ => ih r.1 r.2 (h r.1)
theorem early_name (f : Front) : Leaves (·.1.2.1.1 = b) (g.pen false (early m b s f)) :=
  have : Leaves (·.2.1.1 = b) (early m b s f) := fun _ _ _ _ _ _ _ => Eq.refl b
  leaves_pen g false this

/-! ## Counts of tries -/
open Prog
theorem calls_reading {p : Code₃ Γ α} {n} (h : p.Calls isTry n) : (reading p).Calls penTry n := by
  rw [← one_mul n]; exact Calls.via (fun z => (Calls.call (o := penTry) (.inl z)).mono (one_mul _).ge) h
/-- A step with no marked call. -/
theorem zero_bind {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n} (h : p.Calls o 0) (h' : ∀ a, (f a).Calls o n) :
    (p >>= f).Calls o n := h.bind_le h' (by omega)
theorem zero_each {Q : Type} {R : Q → Type} {o : Q → Bool} {n} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 :=
  Calls.each h
theorem zero_ora {z : Ora₃ Γ} (h : isTry z = false) : (ora₃ z).Calls isTry 0 := Calls.call_zero h 0
theorem calls_early (f : Front) : (early m b s f).Calls penTry 0 :=
  fun _ => ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩⟩⟩
theorem calls_late (z y more w) : (late m b s z y more w).Calls penTry 0 := by
  unfold late
  refine zero_bind (calls_reading (zero_ora rfl)) fun _ => zero_bind (zero_each fun p => ?_) fun _ => trivial
  split_ifs
  · exact fun _ => ⟨le_rfl, fun _ => trivial⟩
  · trivial
theorem calls_work (k n) : (work t q v k n).Calls isTry k := by
  induction k generalizing n with
  | zero => rw [work]; trivial
  | succ k ih => rw [work]; exact Calls.bind_le (b := k) (Calls.call_one _) (fun _ => Calls.ite trivial (ih _)) (by omega)
theorem calls_rest (z y d) : (rest m b s z y d).Calls penTry (2 ^ 20) :=
  Calls.bind_le (calls_reading (calls_work ..)) (fun _ => calls_late ..) le_rfl
section
variable {δ : Type} {node : δ → δ → Code₃ Γ δ} (hn : ∀ l r, (node l r).Calls isTry 0)
include hn
theorem calls_grow (d x) : (HashTree.grow node d x).Calls isTry 0 := by
  induction d generalizing x with
  | zero => rw [HashTree.grow]; trivial
  | succ d ih => rw [HashTree.grow]; exact zero_bind (ih _) fun _ => zero_bind (ih _) fun _ => zero_bind (hn _ _) fun _ => Calls.pure ..
theorem calls_climb (d p x l) : (HashTree.climb node d p x l).Calls isTry 0 := by
  induction d generalizing p l with
  | zero => trivial
  | succ d ih =>
    obtain _ | ⟨y, l⟩ := l
    · trivial
    · rw [HashTree.climb]; exact zero_bind (ih _ _) fun | none => trivial | some _ => Calls.map (Calls.ite (hn _ _) (hn _ _))
end
theorem calls_node (l r) : (ora₃ (Γ := Γ) (.node l r)).Calls isTry 0 := zero_ora rfl
theorem calls_tree (l r) : (ora₃ (Γ := Γ) (.tree l r)).Calls isTry 0 := zero_ora rfl
theorem calls_plant (d x p top) : (plant (Γ := Γ) d x p top).Calls isTry 0 := by
  induction d generalizing x p top with
  | zero => trivial
  | succ d ih =>
    rw [plant]
    refine Calls.sample_bind fun u => ?_
    dsimp only
    split_ifs
    · exact zero_bind (ih ..) fun _ => zero_bind (calls_grow calls_tree ..) fun _ => Calls.pure ..
    · exact zero_bind (ih ..) fun _ => zero_bind (calls_grow calls_tree ..) fun _ => Calls.pure ..
theorem calls_making (r : Root Γ) (B : ℕ) : (making r B).Calls isTry 0 := by
  unfold making front
  refine zero_bind (zero_each fun _ _ _ => Calls.map ?_) fun _ => Calls.sample_bind fun _ => zero_bind (calls_plant ..) fun _ => Calls.pure ..
  exact zero_bind (calls_grow calls_node ..) fun _ => zero_bind (zero_ora rfl) fun _ => zero_bind (zero_ora rfl) fun _ => Calls.pure ..
theorem calls_check (o : Opening) (r : Root Γ) (B : ℕ) : (o.check r B s).Calls isTry 1 := by
  unfold Opening.check Proof.check
  refine zero_bind (zero_ora rfl) fun _ => zero_bind (calls_climb calls_tree ..) fun _ => zero_bind (calls_climb calls_tree ..) fun _ =>
    Calls.bind_le (a := 1) (b := 0) ?_ (fun _ => Calls.pure ..) le_rfl
  refine zero_bind (zero_ora rfl) fun _ => zero_bind (zero_ora rfl) fun _ => zero_bind (zero_ora rfl) fun _ => zero_bind (zero_ora rfl) fun _ =>
    Calls.bind_le (b := 0) (Calls.call_one _) (fun w => zero_bind (zero_each fun p => ?_) fun _ => Calls.pure ..) le_rfl
  generalize (if p ∈ w.2 then o.proof.shown p else none) = y
  cases y
  · trivial
  · exact zero_bind (zero_ora rfl) fun _ => calls_climb calls_node ..

/-! ## The form of a read -/
/-- A call of a cell, or of a challenge other than a try. -/
def Quiet : Call (Cell Γ) (Tag Γ) (Apart Γ) → Prop | .hash _ => True | .other (.inl z) => ¬ isTry z | _ => False
/-- A value, or one quiet call. -/
def Once (f : Deep Γ α) : Prop := (∃ r, f = pure r) ∨ ∃ c m, Quiet c ∧ f = m <$> call (R := Call.Reply Dig Apart.Ans) c
theorem once_read {z : Ora₃ Γ} (h : ¬ isTry z) : Once (g.read z) := by
  have far : Once (apart (.inl z)) := .inr ⟨.other (.inl z), id, h, rfl⟩
  have cell (c : Cell Γ) : Once (narrow <$> stored c) := .inr ⟨.hash c, narrow, trivial, rfl⟩
  have salt {X : Type} (o x s) (c : Option B24 → Cell Γ) : Once (salted (X := X) o x s c) := by
    unfold salted
    cases o.filter _
    · exact cell _
    · dsimp only [Option.elim]; split_ifs; exacts [.inl ⟨_, rfl⟩, cell _]
  cases z with
  | leaf b p x s => rw [Bench.read]; cases short b <;> dsimp only [Option.elim]; exacts [far, salt ..]
  | entries b k x s => rw [Bench.read]; split_ifs; swap; exact far; cases short b <;> dsimp only [Option.elim]; exacts [far, salt ..]
  | node l r => exact cell _
  | block b root t => rw [Bench.read]; cases short b; exacts [far, cell _]
  | tree l r => rw [Bench.read]; cases List.findSome? _ _; exacts [.inr ⟨.hash _, id, trivial, rfl⟩, .inl ⟨_, rfl⟩]
  | finish t q v n => exact (h rfl).elim
  | _ => exact far
theorem read_toil (τ : Starts Γ) {z : Ora₃ Γ} (h : ¬ isTry z) : ({ g with toil := τ } : Bench Γ).read z = g.read z := by
  cases z <;> first | rfl | exact (h rfl).elim
theorem calls_read (z : Ora₃ Γ) : (g.read z).Calls deepTry (1 * (isTry z).toNat) := by
  by_cases h : isTry z
  · cases z <;> try cases h
    rw [Bench.read]; cases Option.filter _ _; exacts [Calls.call_one _, Calls.call_one _]
  · rcases once_read g h with ⟨r, e⟩ | ⟨c, m, u, e⟩ <;> rw [e]
    · trivial
    · refine Calls.map (Calls.call_zero ?_ _)
      rcases c with _ | _ | _ | _ <;> simp_all [Quiet, deepTry]
theorem calls_reads {p : Code₃ Γ α} {n} (h : p.Calls isTry n) : (g.reads p).Calls deepTry n := by
  rw [← one_mul n]; exact Calls.via (calls_read g) h
theorem calls_pen {p : Pen Γ α} {n} (h : p.Calls penTry n) : (g.pen false p).Calls deepTry n := by
  induction p using Prog.induction_do generalizing g n with
  | hp a => trivial
  | hs β l k ih => exact fun b => ih b g (h b)
  | hc x k ih =>
    rw [pen_bind]
    refine Calls.bind_le (a := (penTry x).toNat) ?_ (fun r => ih r.1 r.2 (h.2 r.1)) (by have := h.1; omega)
    rcases x with z | x
    · rw [pen_read g false z nofun]; exact Calls.map ((calls_read g z).mono (one_mul _).le)
    · rw [pen_write]; trivial

end Glaze.Game.Quantum.Argument.Toil
