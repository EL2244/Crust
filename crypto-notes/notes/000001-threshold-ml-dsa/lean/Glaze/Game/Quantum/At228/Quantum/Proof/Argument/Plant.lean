import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.PlantMid
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.PlantStep
import Glaze.Game.Quantum.Proof.Argument.Plant
/-! # Part C: roots are written -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able eight_le)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (digestReads down)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Plant
export Glaze.Game.Quantum.Argument.Plant (Ask Given Lists Pair ask blank build build_full build_top depth_le find fold_entries listed place_lt risen risen_spec seen seen_blank sided sided_congr some_leaf tops)
end Glaze.Game.At228.Quantum.Argument.Plant
namespace Glaze.Game.At228.Quantum.Argument.Tables
export Glaze.Game.Quantum.Argument.Tables (below has_layer)
end Glaze.Game.At228.Quantum.Argument.Tables
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Plant
open Common hiding Vec box
open Common.Hop Function Classical Tables
open scoped ENNReal
open _root_.Quantum.Extract (Call)
open At228.Argument (Able eight_le)
variable {Γ : Setting} {α : Type}

/-! ## The two tables -/
def route : Both Γ → Both Γ ⊕ Pair | .inr (.inr (.inr (.inr (.inr y)))) => .inr y | z => .inl z
abbrev Joint (Γ : Setting) : Both Γ ⊕ Pair → Type := Two Both.Ans fun _ => Dig
def back : (z : Both Γ) → Joint Γ (route z) → z.Ans
  | .inl _, y | .inr (.inl _), y | .inr (.inr (.inl _)), y | .inr (.inr (.inr (.inl _))), y | .inr (.inr (.inr (.inr (.inl _)))), y
  | .inr (.inr (.inr (.inr (.inr _)))), y => y
theorem route_injective : Injective (route (Γ := Γ)) :=
  LeftInverse.injective (g := Sum.elim id fun y => .inr (cell y)) fun z => by rcases z with _ | _ | _ | _ | _ | _ <;> rfl
instance (z : Both Γ ⊕ Pair) : Countable (Joint Γ z) := by cases z <;> infer_instance
variable (G : (z : Both Γ ⊕ Pair) → Joint Γ z) (T : Lists) (g : Bench Γ)
/-- The answers to all calls, where nodes of a pool's tree are looked up in the lists first. -/
def told : (x : Call (Cell Γ) (Tag Γ) (Apart Γ)) → x.Reply Dig Apart.Ans
  | .hash c => (pairOf c).elim (G (.inl (.inr c))) (seen T fun y => G (.inr y))
  | .extract _ => none
  | .other z => G (.inl (.inl z))
theorem answers_route : Tables.answers (fun z => back z (G (route z))) = told G blank := by
  funext x
  rcases x with (_ | _ | _ | _ | y) | _ | _ <;> rfl
theorem law_down (j : ℕ) (p : Deep Γ α) : lawWith (Tables.below G (growing j)) (p.via down) T = (fixed (told G T) p).map (·, T) := by
  have one (x) : lawWith (Tables.below G (growing j)) (down x) T = .pure (told G T x, T) := by
    cases x with
    | hash c =>
      simp only [down, told]
      cases pairOf c
      · exact lawWith_call ..
      · exact (lawWith_call ..).trans (fixed_growing ..)
    | extract => rfl
    | other => exact lawWith_call ..
  induction p with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw q k ih => simp only [Prog.via, lawWith, fixed, PMF.map_bind, ih]
  | ask x k ih => rw [Prog.via, ← Prog.bind_eq, lawWith_seq, one, PMF.pure_bind, ih]; rfl
theorem law_high (j : ℕ) (x : Ask) : lawWith (Tables.below G (growing j)) (high x) T = grows j (fun y => G (.inr y)) x T :=
  (lawWith_call ..).trans (fixed_growing ..)
/-- The values of the oracles of the argument. -/
def worth (z : Ora₃ Γ) : z.Ans := eval (told G T) ((bare g).read z)
theorem fixed_bare (z) : fixed (told G T) ((bare g).read z) = .pure (worth G T g z) := fixed_eval _ (noDraw_read g z)
theorem nodes_worth : nodes (worth G T g) = seen T fun y => G (.inr y) := funext fun y => by rw [nodes, worth, bare_tree]; rfl
theorem fixed_lists (z) : fixed (told G blank) ((lists T g).read z) = .pure (worth G T g z) := by
  by_cases h : isTree z
  · cases z <;> cases h
    next l r =>
    rw [read_tree, show worth G T g (.tree l r) = _ from congrFun (nodes_worth G T g) (l, r), seen, Reprogram.atop, lists]
    cases find T (l, r)
    · exact congrArg PMF.pure (congrFun (seen_blank fun y => G (.inr y)) _)
    · rfl
  · rw [← fixed_bare, read_off g T h]
    obtain ⟨_, e⟩ | ⟨y, m, u, e⟩ := one_read (bare g) h <;> rw [e]
    · rfl
    · refine congrArg (fun a => PMF.pure (m a)) ?_
      cases y with
      | hash c => simp only [told, show pairOf c = none from u, Option.elim_none]
      | _ => rfl
theorem reads_bare (p : Code₃ Γ α) : fixed (told G T) ((bare g).reads p) = fixed (worth G T g) p :=
  KeyOnly.fixed_via _ _ _ (fixed_bare G T g) p
theorem reads_lists (p : Code₃ Γ α) : fixed (told G blank) ((lists T g).reads p) = fixed (worth G T g) p :=
  KeyOnly.fixed_via _ _ _ (fixed_lists G T g) p
theorem pen_lists (p : Pen Γ α) : fixed (told G blank) ((lists T g).pen false p) =
    (fixed (told G T) ((bare g).pen false p)).map fun r => (r.1, lists T r.2) := by
  simp only [pen_eq]
  induction p generalizing g with
  | ret a => exact (PMF.pure_map (fun r : α × Bench Γ => (r.1, lists T r.2)) (a, bare g)).symm
  | draw q k ih => simp only [Prog.serve, fixed, PMF.map_bind, ih]
  | ask y k ih =>
    obtain z | z := y
    · simp only [Prog.serve, penning, ← Prog.bind_eq, Hop.fixed_bind, Hop.fixed_map, fixed_lists, fixed_bare, PMF.pure_map, PMF.pure_bind, ih]
    · simp only [Prog.serve, penning, ← Prog.bind_eq, pure_bind, bare, written_lists]; exact ih ..
theorem blocks_lists (id i B) : fixed (told G blank) (blocks (lists T g) id i B) = fixed (told G T) (blocks (bare g) id i B) := by
  have each {n : ℕ} {β : Type} {f f' : Fin n → Deep Γ β} (e : ∀ i, fixed (told G blank) (f i) = fixed (told G T) (f' i)) :
      fixed (told G blank) (each n f) = fixed (told G T) (each n f') := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [each_succ, Hop.fixed_bind, e, ih fun i => e i.succ, Hop.fixed_pure]
  exact each fun b => by simp only [Hop.fixed_bind, Hop.fixed_map, KeyOnly.fixed_sample, reads_lists, reads_bare]

/-! ## An honest pool -/
section Pool
variable {B : ℕ} (pos : 0 < B) (K : 8 ≤ Γ.ρ.K)
theorem mean_first {n : ℕ} (l : 0 < n) (φ : (Fin n → Dig) → ℝ≥0∞) : mean (Common.unif (Fin n → Dig)) φ =
    mean (Common.unif (Fin n → Dig)) fun x => mean (Common.unif Dig) fun u => φ (firstIs x u) := by
  rw [unif_pi, mean_each_update _ ⟨0, l⟩, mean_comm]
  exact congrArg _ (funext fun x => congrArg _ (funext fun u => congrArg φ (funext fun k => by simp [firstIs, update_apply, Fin.ext_iff])))
theorem narrow_widen (u : Dig) : narrow (widen u) = u := funext fun i => by simp [narrow, widen]
theorem leaves_off {n : ℕ} (bs : Fin B → Dig) (x : Fin n → Dig) (u : Dig) (p : ℕ) (h : p ≠ B) :
    poolLeaves B n bs x p = poolLeaves B n bs (firstIs x u) p := by
  unfold poolLeaves; split_ifs <;> simp [firstIs, show ¬ p < B → p - B ≠ 0 by omega, *]
theorem leaves_at {n : ℕ} (l : 0 < n) (bs : Fin B → Dig) (x : Fin n → Dig) (u : Dig) : poolLeaves B n bs (firstIs x u) B = widen u := by
  simp [poolLeaves, firstIs, l]
include pos K
variable (small : B * Γ.ρ.K < 2 ^ 16) (n : Noted Γ) (id : B32) (i : Party Γ.ρ) (e : ℕ → Leaf) (w : Given Γ)
omit pos K in
/-- A pool over the box, with the leaf at the first place drawn apart. -/
theorem mean_commit (j : ℕ) (φ) : mean (lawWith (Tables.below G (growing j)) (midRun n (.commit id i B e) (g, w)) T) φ =
    mean (fixed (told G T) (blocks (bare g) id i B)) fun bs => mean (Common.unif (Fin (B * Γ.ρ.K) → Dig)) fun x =>
      mean (Common.unif Dig) fun u => mean drawn fun c =>
        let b := sided (nodes (worth G T g)) (depth Γ B) (poolLeaves B _ (fun b => (bs b).2.digest) (firstIs x u)) B
        let k := min j (min (depth Γ B) 17); let T' := listed (tops b) (update c 0 (widen u)) k T
        let c' := risen (tops b) (seen T' fun y => G (.inr y)) (min (depth Γ B) 17 - k) k (update c 0 (widen u))
        φ ((c' (depth Γ B), settle g id i B bs (firstIs x u) (build b c' (depth Γ B)), update w (id, i) e), T') := by
  simp only [midRun, mean_lawWith_seq, law_down, mean_map, mean_lawWith_sample, reads_bare, fixed_sides, mean_pure, mean_lawWith_pure]
  refine congrArg _ (funext fun bs => congrArg _ (funext fun x => ?_))
  refine (congrArg (mean · _) (law_high G T j _)).trans ?_
  rw [grows, mean_map, drawn_update (h := 0) (by omega), child, if_pos rfl, mean_map]
  dsimp only
  refine congrArg _ (funext fun u => congrArg _ (funext fun c => ?_))
  rw [(risen_spec ..).1 0 (Nat.zero_le _), update_self, narrow_widen, sided_congr (leaves_off _ x u)]
include small
theorem grown_eq (φ) : mean (fixed (told G blank) (runFake false false n (.commit id i B e) (lists T g, w))) φ =
    mean (lawWith (Tables.below G (growing 0)) (midRun n (.commit id i B e) (g, w)) T) fun r => φ (r.1.1, lists r.2 r.1.2.1, r.1.2.2) := by
  rw [mean_commit, ← blocks_lists]
  simp only [runFake, grown, Bool.false_eq_true, if_false, Hop.fixed_map, Hop.fixed_bind, mean_map, mean_bind, KeyOnly.fixed_sample, reads_lists,
    fixed_grow, mean_pure, Hop.fixed_pure]
  refine congrArg _ (funext fun bs => (mean_first (some_leaf pos K) _).trans (congrArg _ (funext fun x => congrArg _ (funext fun u => ?_))))
  refine ((congrArg _ (funext fun c => ?_)).trans (mean_const ..)).symm
  have same (s c) : listed s c 0 T = T := funext fun h => if_neg (by omega)
  simp only [Nat.zero_min, same, Nat.sub_zero, min_eq_left (depth_le K small), ← nodes_worth G T g]
  have built := build_full (f := nodes (worth G T g)) (x := poolLeaves B _ (fun b => (bs b).2.digest) (firstIs x u)) (place_lt pos K)
    (((risen_spec _ (depth Γ B) 0 (update c 0 (widen u))).1 0 le_rfl).trans ((update_self ..).trans (leaves_at (some_leaf pos K) ..).symm))
    fun h l => (risen_spec ..).2 h h.zero_le (by omega)
  rw [build_top.symm.trans (congrArg HashTree.top built), built]
  rfl
theorem made_eq (φ) : mean (fixed (told G blank) (runFake true false n (.commit id i B e) (lists T g, w))) φ =
    mean (lawWith (Tables.below G (growing 17)) (midRun n (.commit id i B e) (g, w)) T) fun r => φ (r.1.1, lists r.2 r.1.2.1, r.1.2.2) := by
  rw [mean_commit, ← blocks_lists]
  simp only [runFake, Bench.made, if_true, Hop.fixed_map, Hop.fixed_bind, mean_map, mean_bind, KeyOnly.fixed_sample, reads_lists,
    mean_pure, Hop.fixed_pure]
  rw [mean_comm]
  refine congrArg _ (funext fun bs => (mean_comm ..).trans
    ((mean_first (some_leaf pos K) _).trans (congrArg _ (funext fun x => congrArg _ (funext fun u => ?_)))))
  have l := depth_le K small; have lt := place_lt pos K
  obtain ⟨d, hd⟩ : ∃ d, depth Γ B = d + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by rw [z] at lt; omega
  rw [hd] at l lt ⊢
  refine (plant_step _ l (plant_law _ (by omega)) lt _).trans (congrArg _ (funext fun c => ?_))
  simp only [planting, leaves_at (some_leaf pos K), fold_entries, min_eq_left l, min_eq_right l, Nat.sub_self, risen,
    update_of_ne d.succ_ne_zero]
  rfl
end Pool

/-! ## The two ends -/
variable (C : Finset (Party Γ.ρ)) (cap : ℕ)
theorem val_ends (K : 8 ≤ Γ.ρ.K) (D : Plays Γ) {plants : Bool} {j : ℕ} (h : plants = false ∧ j = 0 ∨ plants = true ∧ j = 17) (fin : Prop → ℝ≥0∞) :
    val (fun x s => fixed (told G blank) (serving C cap (fun z s => (·, s) <$> s.1.read z) (runFake plants false) x s)) (fun a _ => fin a) D
      ({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0)) =
    val (Common.under (Tables.below G (growing j)) (midHost C cap)) (fun a _ => fin a) D (({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0)), blank) := by
  have := lawWith_abs (h := Common.under (Tables.below G (growing j)) (midHost C cap))
    (h' := fun x s => fixed (told G blank) (serving C cap (fun z s => (·, s) <$> s.1.read z) (runFake plants false) x s))
    (fun u => (u.1.1, lists u.2 u.1.2.1, u.1.2.2)) ?_ D (({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0)), blank)
  · exact (congrArg (mean · fun r => fin r.1) this).symm.trans (mean_map ..)
  rintro (z | x) ⟨⟨n, g, w⟩, T⟩ <;> refine ext_mean fun φ => ?_ <;> simp only [Common.under, midHost, serving, mean_map]
  · simp only [mean_lawWith_map, law_down, Hop.fixed_map, mean_map, fixed_bare, fixed_lists, mean_pure]
  split_ifs with may
  swap; · simp only [mean_lawWith_pure, Hop.fixed_pure, mean_pure]
  simp only [mean_lawWith_map, Hop.fixed_map, mean_map]
  cases x with
  | commit id i B e =>
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    · exact (grown_eq G T g may.2.2.1 K may.2.2.2.1 n id i e w fun a => φ (a.1, _, a.2)).symm
    · exact (made_eq G T g may.2.2.1 K may.2.2.2.1 n id i e w fun a => φ (a.1, _, a.2)).symm
  | accept r B => simp only [midRun, law_down, runFake, mean_map, Hop.fixed_pure, mean_pure]; rfl
  | prove id i c r =>
    simp only [midRun, law_down, runFake, mean_map, show (bare g).faked = g.faked from rfl, show (lists T g).faked = g.faked from rfl]
    cases g.faked (id, i)
    · simp only [Option.elim_none, Hop.fixed_pure, mean_pure]; rfl
    · simp only [Option.elim_some]
      split_ifs
      · simp only [Hop.fixed_map, pen_lists, mean_map]
      · simp only [Hop.fixed_pure, mean_pure]; rfl
  | verify r c o => simp only [midRun, law_down, runFake, checks, mean_map, Hop.fixed_map, reads_bare, reads_lists]; rfl
theorem ends (K : 8 ≤ Γ.ρ.K) (D : Plays Γ) {plants : Bool} {j : ℕ} (h : plants = false ∧ j = 0 ∨ plants = true ∧ j = 17) :
    truly (fake C cap plants false) D id = (grove j).chance ((mid C cap).run fun _ => D) := by
  have a := ((has_world C cap (runFake plants false) (fun _ _ => (⟨0, 0, 0, 0⟩, 0)) D).route
    (ν' := laws Both.law fun _ => Common.unif Dig) route back route_injective fun z => by
      rcases z with _ | _ | _ | _ | _ | _ <;> exact PMF.map_id _).congr fun G =>
      (by rw [answers_route] : _ = _).trans (val_ends G C cap K D h fun a => indB (decide a))
  have b := has_layer Both.law ({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0)) (midHost C cap) (fun a => decide a) (fun _ => Common.unif Dig) blank
    (growing j) fun _ => D
  exact le_antisymm (a.le b fun _ => le_rfl) (b.le a fun _ => le_rfl)

end Glaze.Game.At228.Quantum.Argument.Plant
namespace Glaze.Game.At228.Quantum.Argument
open Common Plant
theorem planted : Planted := fun _ C cap m v D row gains sends signs => by
  have K := At228.Argument.eight_le row
  have e : 17 * m + 1 * (digestReads 0 m cap - 17 * m) = digestReads 0 m cap := by unfold digestReads argumentCalls; omega
  obtain ⟨gains', sends'⟩ := mid_passes (C := C) (cap := cap) (n₀ := digestReads 0 m cap - 17 * m) K gains sends (by
    unfold digestReads argumentCalls; omega)
  have sign := signs 1 (digestReads 0 m cap) m (1 / 2 ^ 512) (by positivity)
  rw [ends C cap K D (.inl ⟨rfl, rfl⟩), ends C cap K D (.inr ⟨rfl, rfl⟩)]
  exact near_grove gains' sends' (by simp only [Gains.under, e, max_self]) (by simp only [Gains.under, e, max_self]) sign.2.2.2.2.1 sign.2.2.2.2.2.1
end Glaze.Game.At228.Quantum.Argument
