import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Penned
import Glaze.Game.Quantum.Proof.Argument.Blinded
/-! # Part B: openings are simulated, at no cost -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able each_late elim_pair fills_all fixed_map fixed_pure fixed_sample fixed_seq lazy_le_of_support names_inj names_off setAll setAll_off setAll_on shown_fst)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum.Argument.Cells
export Glaze.Game.Quantum.Argument.Cells (Vals)
end Glaze.Game.At228.Quantum.Argument.Cells
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument
open Common hiding Vec
open Polynomial Function Classical JointTest.Store
open At228.Argument hiding runOne one
open scoped ENNReal
namespace Cells
variable {Γ : Setting} {α β : Type}

/-! ## An honest pool: the tests come first -/
section Pool
variable (T : (z : Ora₃ Γ) → z.Ans) (id : B32) (i : Party Γ.ρ) (B : ℕ) (e : ℕ → Leaf)
theorem law_fixed (p : Code₃ Γ α) (u : Unit) : lawWith (fun z (u : Unit) => PMF.pure (T z, u)) p u = (fixed T p).map (·, u) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
  | ask z k ih => exact (PMF.pure_bind ..).trans (ih _)
theorem fixed_front (b : Name Γ) (ds test) : fixed T (front b ds test) =
    (fixed T (HashTree.grow (fun l r => ora₃ (.node l r)) 13 fun p => ds (Fin.ofNat _ p))).map fun r =>
      ⟨r, test (T (.degree b r.top)), T (.block b r.top (test (T (.degree b r.top))))⟩ := by
  rw [front, fixed_seq]; rfl
def bareBlock (b : Name Γ) : Code₃ Γ ((Fin 8192 → Dig) × Front) := do
  let x ← sample (Common.unif (Fin 8192 → Dig)); let t ← sample (Common.unif At228.Test); (x, ·) <$> front b x fun _ => t
def halfBlock (κ : Fin 128 → ℤ) (b : Name Γ) : Code₃ Γ (Sealed × (Fin 8192 → Dig) × Front) := do
  let x ← sample (sealing κ); let ds ← sample (Common.unif (Fin 8192 → Dig))
  (x, ds, ·) <$> front b ds fun γ j => coeffs 91 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r)
theorem fixed_halfBlock (κ) (b : Name Γ) :
    fixed T (halfBlock κ b) = (fixed T (bareBlock b)).bind fun y => (sealedBy T κ b y.2).map (·, y) := ext_mean fun φ => by
  simp only [halfBlock, bareBlock, fixed_seq, fixed_sample, fixed_map, mean_bind, mean_map, fixed_front, sealedBy]
  rw [mean_comm]
  refine mean_congr _ fun ds _ => (mean_comm ..).trans (Eq.trans (mean_congr _ fun r _ => ?_) (mean_comm ..))
  exact test_first κ (T (.degree b r.top)) fun x t => φ (x, ds, ⟨r, t, T (.block b r.top t)⟩)
/-- The public part of a pool. -/
structure Shell (Γ : Setting) (B : ℕ) where
  (blocks : Fin B → (Fin 8192 → Dig) × Front) (leaves : Fin (B * Γ.ρ.K) → Dig) (tree : HashTree Dig)
def bareTop (blocks : Fin B → (Fin 8192 → Dig) × Front) : Code₃ Γ (Shell Γ B) := do
  let leaves ← sample (Common.unif (Fin (B * Γ.ρ.K) → Dig))
  let tree ← HashTree.grow (fun l r => ora₃ (.tree l r)) (depth Γ B) (poolLeaves B _ (fun b => (blocks b).2.digest) leaves)
  pure ⟨blocks, leaves, tree⟩
def barePool : Code₃ Γ (Shell Γ B) := (each B fun b => bareBlock (id, i, b)) >>= bareTop B
variable {B}
def Shell.faked (y : Shell Γ B) : Faked :=
  ⟨B, fun b => if h : b < B then some (y.blocks ⟨b, h⟩) else none, fun n => if h : n < B * Γ.ρ.K then y.leaves ⟨n, h⟩ else 0, y.tree⟩
def Shell.half (y : Shell Γ B) (zs : Fin B → Sealed) : Half :=
  ⟨B, e, fun b => if h : b < B then some (zs ⟨b, h⟩, y.blocks ⟨b, h⟩) else none, fun n => if h : n < B * Γ.ρ.K then y.leaves ⟨n, h⟩ else 0, y.tree⟩
variable (B)
theorem grown_eq (g : Bench Γ) : grown g id i B =
    (fun y => (y.tree.top, { g with faked := update g.faked (id, i) (some y.faked) })) <$> g.reads (barePool id i B) := by
  simp only [grown, barePool, bareTop, bareBlock, Bench.reads, via_bind, via_each, via_map, via_sample, via_pure, _root_.map_bind, map_pure]
  rfl
theorem halfPool_eq : halfPool id i B e = reading ((each B fun b => halfBlock (e 0).1.κ (id, i, b)) >>= fun x =>
    (fun y => y.half e fun b => (x b).1) <$> bareTop B fun b => (x b).2) := by
  simp only [halfPool, bareTop, halfBlock, reading, via_bind, via_each, via_map, via_sample, via_pure, _root_.map_bind, map_pure]
  rfl
theorem mean_halfCode (φ : Half → ℝ≥0∞) : mean (fixed T ((each B fun b => halfBlock (e 0).1.κ (id, i, b)) >>= fun x =>
      (fun y => y.half e fun b => (x b).1) <$> bareTop B fun b => (x b).2)) φ =
    mean (fixed T (barePool id i B)) fun y => mean (each B fun b => sealedBy T (e 0).1.κ (id, i, b) (y.blocks b).2) fun zs => φ (y.half e zs) := by
  have := congrArg (PMF.map Prod.fst) (each_late (fun z (u : Unit) => PMF.pure (T z, u)) (f := fun b : Fin B => halfBlock (e 0).1.κ (id, i, b))
    (f' := fun b => bareBlock (id, i, b)) (K := fun b y => sealedBy T (e 0).1.κ (id, i, b) y.2) (j := fun y z => (z, y))
    (fun b s => by simp only [law_fixed, fixed_halfBlock, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def]) ())
  simp only [law_fixed, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def] at this
  replace this := (PMF.map_id _).symm.trans this
  simp only [barePool, fixed_seq, this, fixed_map, mean_bind, mean_map]
  refine mean_congr _ fun r _ => ?_
  simp only [bareTop, fixed_seq, fixed_pure, mean_bind, mean_pure]
  exact (mean_comm ..).trans (mean_congr _ fun _ _ => mean_comm ..)
end Pool

/-! ## The secrets of unproved blocks stay hidden -/
variable {G : (z : All Γ) → z.Ans}
def unfaked (g : Bench Γ) : Bench Γ := { g with faked := fun _ => none }
theorem seen_unfaked (g : Bench Γ) : seen G (unfaked g) = seen G g := funext fun z => by cases z <;> rfl
theorem inked_unfaked (p : Pen Γ α) (g : Bench Γ) : inked G p (unfaked g) = (inked G p g).map fun r => (r.1, unfaked r.2) :=
  (lawWith_abs unfaked (fun y g => by
    rcases y with z | ⟨z, v⟩
    · simp only [penned, PMF.pure_map, seen_unfaked]
    · cases z <;> exact PMF.pure_map ..) p g).symm
theorem inked_faked (p : Pen Γ α) (g : Bench Γ) : ∀ r ∈ (inked G p g).support, r.2.faked = g.faked :=
  lawWith_inv (Inv := fun k : Bench Γ => k.faked = g.faked) (fun y k hk r hr => by
    rcases y with z | ⟨z, v⟩ <;> rw [(PMF.mem_support_pure_iff ..).1 hr]
    · exact hk
    · cases z <;> exact hk) p rfl
def fakes (f : B32 × Party Γ.ρ → Option Faked) (v : Vals Γ) : Fakes Γ := fun x => (f x).map (·, v x)
def met (s : Noted Γ × Bench Γ × Vals Γ) (τ : Name Γ → Option Sealed) : Noted Γ × Bench Γ × (B32 × Party Γ.ρ → Option Half) :=
  (s.1, unfaked s.2.1, glue (fakes s.2.1.faked s.2.2) τ)
variable (G) in
def Veils (s : Noted Γ × Bench Γ × Vals Γ) (μ : PMF (Name Γ → Option Sealed)) : Prop :=
  s.2.1.toil = (fun _ => none) ∧ ∃ st, Fills st μ ∧ Waits (chal G) s.1.proved (fakes s.2.1.faked s.2.2) st
abbrev Hence (G : (z : All Γ) → z.Ans) (F₁ : α × Noted Γ × Bench Γ × (B32 × Party Γ.ρ → Option Half) → ℝ≥0∞)
    (F₂ : α × Noted Γ × Bench Γ × Vals Γ → ℝ≥0∞) : Prop := Rest (Veils G) met (fun _ => False) (fun _ => False) F₁ F₂
variable {n n' : Noted Γ} {g : Bench Γ} {v : Vals Γ} {μ : PMF (Name Γ → Option Sealed)}
theorem veils_same {F₁ F₂} (rest : Hence (α := α) G F₁ F₂) (h : Veils G (n, g, v) μ) (a : α) {g' : Bench Γ} (sub : n.proved ⊆ n'.proved)
    (e : g'.faked = g.faked) (e' : g'.toil = g.toil) :
    mean μ (fun τ => F₁ (a, n', unfaked g', glue (fakes g.faked v) τ)) ≤ F₂ (a, n', g', v) := by
  obtain ⟨toil, st, fill, w⟩ := h
  rw [← e] at w ⊢
  exact rest.rel a (n', g', v) μ ⟨e'.trans toil, st, fill, fun id i y hy =>
    ⟨(w id i y hy).1, fun b d hd c => (w id i y hy).2 b d hd fun c' => c (sub c')⟩⟩
theorem fakes_update (f : B32 × Party Γ.ρ → Option Faked) (x m e) : fakes (update f x (some m)) (update v x e) = update (fakes f v) x (some (m, e)) := by
  funext y
  by_cases c : y = x
  · subst c; simp only [fakes, update_self, Option.map_some]
  · simp only [fakes, update_of_ne c]
theorem glue_bare (f : Fakes Γ) (τ id i) {B} (y : Shell Γ B) (e zs) :
    glue (update f (id, i) (some (y.faked, e))) (setAll (fun b : Fin B => (id, i, b)) (fun b => some (zs b)) τ) =
      update (glue f τ) (id, i) (some (y.half e zs)) := by
  funext ⟨id', i'⟩
  by_cases c : (id', i') = (id, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
    simp only [glue, update_self, Option.map_some, Shell.faked, Shell.half]
    congr 2
    funext b
    split_ifs with c
    · rw [Option.bind_some, setAll_on (names_inj id' i' B) _ τ ⟨b, c⟩]; rfl
    · rfl
  · simp only [glue, update_of_ne c, setAll_off _ τ (names_off c _)]
theorem waits_bare {T : (z : Ora₃ Γ) → z.Ans} {done f st} (w : Waits T done f st) (id i) {B} (y : Shell Γ B) {e : ℕ → Leaf}
    (key : ∀ m < B * Γ.ρ.K, (e m).1.κ = (e 0).1.κ) : Waits T done (update f (id, i) (some (y.faked, e)))
      (setAll (fun b : Fin B => (id, i, b)) (fun b => some (sealedBy T (e 0).1.κ (id, i, b) (y.blocks b).2)) st) := fun id' i' x hx => by
  by_cases c : (id', i') = (id, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
    rw [update_self, Option.mem_def, Option.some.injEq] at hx
    subst hx
    refine ⟨key, fun b d hd _ => ?_⟩
    by_cases c : b < B
    · rw [Shell.faked, Option.mem_def] at hd
      obtain rfl := Option.some.inj ((dif_pos c).symm.trans hd)
      exact setAll_on (names_inj id' i' B) _ st ⟨b, c⟩
    · cases (dif_neg c).symm.trans hd
  · rw [update_of_ne c] at hx
    exact ⟨(w _ _ x hx).1, fun b d hd fresh => (setAll_off _ st (names_off c _)).trans ((w _ _ x hx).2 b d hd fresh)⟩
theorem sunk_map (f : α → β) (p : Deep Γ α) : fixed G (sunk (f <$> p)) = (fixed G (sunk p)).map f := by rw [sunk, via_map, fixed_map]; rfl
theorem sunk_serve {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Deep Γ (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed G (sunk (p.serve h s)) = lawWith (fun x s => fixed G (sunk (h x s))) p s := by rw [sunk, via_serve, Common.fixed_serve]; rfl
theorem veils_commit {id i B e F₁ F₂} (rest : Hence G F₁ F₂) (h : Veils G (n, g, v) μ) (sub : n.proved ⊆ n'.proved)
    (key : ∀ m < B * Γ.ρ.K, (e m).1.κ = (e 0).1.κ) :
    mean μ (fun τ => mean (fixed G (sunk (runOne n (.commit id i B e) (unfaked g, glue (fakes g.faked v) τ)))) fun y => F₁ (y.1, n', y.2)) ≤
      mean (fixed G (sunk (runFake false false n (.commit id i B e) (g, v)))) fun y => F₂ (y.1, n', y.2) := by
  simp only [runOne, runFake, Bool.false_eq_true, if_false, grown_eq, halfPool_eq, pen_reading, sunk_map, fixed_reads, mean_map, seen_unfaked,
    mean_halfCode]
  rw [mean_comm]
  refine mean_mono _ fun y _ => ?_
  obtain ⟨toil, st, fill, w⟩ := h
  refine le_trans (le_of_eq ?_) (rest.rel y.tree.top (n', { g with faked := update g.faked (id, i) (some y.faked) }, update v (id, i) e) _
    ⟨toil, _, fills_all fill (fun b : Fin B => (id, i, b)) _, fakes_update g.faked .. ▸ waits_bare (fun id i y hy => ⟨(w id i y hy).1,
      fun b d hd c => (w id i y hy).2 b d hd fun c' => c (sub c')⟩) id i y key⟩)
  simp only [mean_bind, mean_map, met, fakes_update, glue_bare]
  exact mean_comm ..
theorem veils_prove (hg : ∀ z, chal G z ∈ z.law.support) {id i c r F₁ F₂} (rest : Hence G F₁ F₂) (h : Veils G (n, g, v) μ)
    (fresh : (id, i, c.n / Γ.ρ.K) ∉ n.proved) (sub : insert (id, i, c.n / Γ.ρ.K) n.proved ⊆ n'.proved) :
    mean μ (fun τ => mean (fixed G (sunk (runOne n (.prove id i c r) (unfaked g, glue (fakes g.faked v) τ)))) fun y => F₁ (y.1, n', y.2)) ≤
      mean (fixed G (sunk (runFake false false n (.prove id i c r) (g, v)))) fun y => F₂ (y.1, n', y.2) := by
  have sub' : n.proved ⊆ n'.proved := (Set.subset_insert ..).trans sub
  have still := veils_same (n' := n') rest h none sub' rfl rfl
  simp only [runOne, runFake, glue, fakes]
  rcases hu : g.faked (id, i) with _ | m
  · exact (le_of_eq (mean_congr _ fun _ _ => mean_pure ..)).trans (still.trans (Eq.ge (mean_pure ..)))
  simp only [Option.map_some, Option.elim_some, sunk_map, mean_map, Half.prove, fixed_pen G (unfaked g) h.1]
  by_cases able : Able m.B (v (id, i) c.n) c r
  swap
  · simp only [dif_neg able, if_neg able, inked_pure, mean_pure]
    exact still.trans (Eq.ge (mean_pure ..))
  simp only [dif_pos able, if_pos able, sunk_map, mean_map, fixed_pen G g h.1]
  rcases hb : m.block (c.n / Γ.ρ.K) with _ | d
  · simp only [faked_none (shown_fst c) hb, Option.bind_none, Option.elim_none, inked_pure, mean_pure]
    exact still
  obtain ⟨toil, st, fill, w⟩ := h
  have hu' : fakes g.faked v (id, i) = some (m, v (id, i)) := congrArg (Option.map _) hu
  obtain ⟨μ', fill', rfl⟩ := fill.pull ((w id i _ hu').2 _ d hb fresh)
  rw [faked_prove (shown_fst c) hb, inked_map, mean_map,
    inked_blind G g _ _ _ _ _ hg (by rw [shown_fst]) able.2.2.choose_spec.1 ((w id i _ hu').1 c.n able.1)]
  simp only [mean_bind, mean_map, update_self, elim_pair]
  refine mean_mono _ fun z _ => ?_
  simp only [inked_seq, inked_pure, inked_unfaked, mean_bind, mean_map, mean_pure]
  refine le_trans (le_of_eq_of_le (by rfl) (mean_comm μ' _ _).le) (mean_mono _ fun o ho => le_trans (le_of_eq ?_) (veils_same (n := n') (g := g) rest
    ⟨toil, _, fill'.put (id, i, c.n / Γ.ρ.K) (.pure z), fun id' i' y hy => ⟨(w id' i' y hy).1, fun b d hd c' => ?_⟩⟩ _ subset_rfl
    (inked_faked _ _ o ho) (inked_toil _ _ _ o ho)))
  · rw [PMF.pure_bind, mean_map]
  · have ne : (id', i', b) ≠ (id, i, c.n / Γ.ρ.K) := fun x => c' (sub (x ▸ Set.mem_insert ..))
    rw [@update_of_ne _ _ (_) _ _ ne, @update_of_ne _ _ (_) _ _ ne]
    exact (w id' i' y hy).2 b d hd fun x => c' (sub' x)
/-- The host of a world under fixed oracles. -/
def hosting (G : (z : All Γ) → z.Ans) {σ : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (run : Uses' Γ σ) (x : Ora₃ Γ ⊕ Use Γ)
    (s : Noted Γ × Bench Γ × σ) : PMF (Uses Γ x × Noted Γ × Bench Γ × σ) :=
  fixed G (sunk (serving C cap (fun z s => (·, s) <$> s.1.read z) run x s))
theorem mean_world {σ : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (run : Uses' Γ σ) (s : σ) (D : Plays Γ) (φ : Prop → ℝ≥0∞) :
    mean (fixed G (sunk ((world₄ C cap run s fun a _ => a).run D))) φ = mean (lawWith (hosting G C cap run) D ({}, {}, s)) fun r => φ r.1 := by
  rw [run_world, sunk_map, mean_map, sunk_serve]; rfl
theorem veils_step (hg : ∀ z, chal G z ∈ z.law.support) (C : Finset (Party Γ.ρ)) (cap x s μ F₁ F₂) (h : Veils G s μ) (rest : Hence G F₁ F₂) :
    mean μ (fun τ => mean (hosting G C cap runOne x (met s τ)) F₁) ≤ mean (hosting G C cap (runFake false false) x s) F₂ := by
  obtain ⟨n, g, v⟩ := s
  show mean μ (fun τ => mean (hosting G C cap runOne x (n, unfaked g, glue (fakes g.faked v) τ)) F₁) ≤ _
  unfold hosting
  rcases x with z | x
  · simp only [serving, sunk_map, fixed_read, mean_map, mean_pure, seen_unfaked]
    exact veils_same rest h _ subset_rfl rfl rfl
  simp only [serving]
  by_cases ok : n.Allows C cap x
  swap
  · simp only [if_neg ok]
    exact (le_of_eq (mean_congr _ fun _ _ => mean_pure ..)).trans ((veils_same rest h _ subset_rfl rfl rfl).trans (Eq.ge (mean_pure ..)))
  simp only [if_pos ok, sunk_map, mean_map]
  rcases x with ⟨id, i, B, e⟩ | ⟨r, B⟩ | ⟨id, i, c, r⟩ | ⟨r, c, o⟩
  · exact veils_commit (n' := n.after _) rest h subset_rfl ok.2.2.2.2.2.2
  · exact (le_of_eq (mean_congr _ fun _ _ => mean_pure ..)).trans
      ((veils_same (n' := n.after (.accept r B)) rest h _ subset_rfl rfl rfl).trans (Eq.ge (mean_pure ..)))
  · exact veils_prove (n' := n.after _) hg rest h ok.2.1 subset_rfl
  · simp only [runOne, runFake, checks, sunk_map, mean_map, fixed_reads, seen_unfaked]
    rw [mean_comm]
    exact mean_mono _ fun y _ => veils_same (n' := n.after (.verify r c o)) rest h _ subset_rfl rfl rfl
instance (z : All Γ) : Countable z.Ans := by
  rcases z with (z | z) | z <;> infer_instance
end Cells
open Cells

theorem blinded : Blinded := by
  intro Γ C cap D _
  rw [truly_eq, truly_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => ind_le_one _) (lazy_le_of_support _ _ _ _ _ fun G hG => ?_)
  have := hidden_run (h₁ := hosting G C cap runOne) (h₂ := hosting G C cap (runFake false false)) (Rel := Veils G) (abs := met)
    (φ₁ := fun a => ind a.1) (φ₂ := fun a => ind a.1) (fun _ _ => False.elim) (fun _ _ => False.elim)
    (veils_step (fun z => hG (.inl (.inl z))) C cap) ⟨fun _ => ind_le_one _, fun _ => False.elim, fun _ => False.elim,
      fun a s μ _ => mean_le _ fun _ _ => le_rfl⟩ D (s := ({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0))) (μ := .pure fun _ => none)
    ⟨rfl, _, .none, fun _ _ _ h => nomatch h⟩
  rw [mean_pure] at this
  exact (mean_world ..).le.trans (this.trans (mean_world ..).ge)

end Glaze.Game.At228.Quantum.Argument
