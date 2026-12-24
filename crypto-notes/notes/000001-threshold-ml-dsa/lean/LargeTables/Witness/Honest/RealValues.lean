import LargeTables.Witness.Honest.Plan
import LargeTables.Proof.Engine.Swap.Run

/-! # An honest batch has the values of the run on values -/
noncomputable section
namespace LargeTables.Setting.Fixed
open Finset Function Classical Common SeedEngine Program
variable {G : Setting} {F : G.Fixed} {ρ : G.Rg} {M : G.Moving} {sl : G.H → G.Pts}

/-- A sum of the units of the values of a wire. -/
def units (P : G.Program) (x : G.Wire ρ) (a : G.Value ρ → G.V ρ) : G.σ → G.P ρ :=
  ∑ v, ((P.value ρ v).map fun u => if u.wire = x then a v • u.unit else 0).getD 0
theorem units_add (P : G.Program) (x : G.Wire ρ) (a b) : units P x (a + b) = units P x a + units P x b := by
  simp only [units, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  cases P.value ρ v with
  | none => simp
  | some u => simp only [Option.map_some, Option.getD_some, Pi.add_apply]; split_ifs <;> simp [add_smul]
theorem units_congr {P : G.Program} {x : G.Wire ρ} {a b} (h : ∀ v u, P.value ρ v = some u → u.wire = x → a v = b v) : units P x a = units P x b :=
  sum_congr rfl fun v _ => by
    cases e : P.value ρ v with
    | none => rfl
    | some u => simp only [Option.map_some, Option.getD_some]; split_ifs with c; exacts [by rw [h v u e c], rfl]
theorem units_mem {P : G.Program} (g : P.Good) (x : G.Wire ρ) (a) : units P x a ∈ (P.shape ρ x).domain := by
  refine sum_mem fun v _ => ?_
  cases e : P.value ρ v with
  | none => exact zero_mem _
  | some u =>
    simp only [Option.map_some, Option.getD_some]; split_ifs with c
    exacts [Ring.Shape.smul_mem _ (c ▸ (g.values ρ v u e).2.2.1), zero_mem _]
theorem out_units {P : G.Program} (g : P.Good) {v u} (e : P.value ρ v = some u) (a) : (G.kind ρ).out (units P u.wire a u.pos.1) u.pos.2 = a v := by
  rw [units, Finset.sum_apply, map_sum, Finset.sum_apply, sum_eq_single v _ (by simp)]
  · have := (g.values ρ v u e).2.2.2.1 v u e rfl
    simp [e, this]
  · intro v' _ ne
    cases e' : P.value ρ v' with
    | none => simp
    | some u' =>
      simp only [Option.map_some, Option.getD_some]; split_ifs with c
      · have := (g.values ρ v' u' e').2.2.2.1 v u e c.symm
        simp [this, ne.symm]
      · simp
theorem units_zero {P : G.Program} (g : P.Good) {x : G.Wire ρ} (h : ∀ r, P.role ρ x ≠ .kept r) (a) : units P x a = 0 :=
  sum_eq_zero fun v _ => by
    cases e : P.value ρ v with
    | none => rfl
    | some u => exact if_neg fun c => h _ (c ▸ (g.values ρ v u e).1)

/-- The word of a wire. -/
def word (F : G.Fixed) (ρ : G.Rg) (x : G.Held ρ) (j : G.H) : G.P ρ := (F.drafts j - F.c j).1 ρ x
/-- New wires are words plus units, and roots vanish on B. -/
structure Made (F : G.Fixed) (r : ℕ) (sl : G.H → G.Pts) : Prop where
  kept : ∀ ρ x, F.P.slice (.prog x) ≠ 0 → F.P.slice (.prog x) ≤ r → ∃ a, ∀ j,
    F.pts sl j ρ (.prog x) = F.word ρ (.prog x) j + (G.kind ρ).fill (F.P.shape ρ x).used F.B (units F.P x a) 0 j
  root : ∀ ρ (l : G.Lift ρ), F.P.liftRound l ≠ 0 → F.P.liftRound l ≤ r → ∀ j ∈ F.B, F.pts sl j ρ (.root l) = 0
theorem made_zero : F.Made 0 sl := ⟨fun _ _ a b => absurd (Nat.le_zero.1 b) a, fun _ _ a b => absurd (Nat.le_zero.1 b) a⟩
theorem made_next (ok : F.Ok) (h : F.Made M.taken M.slices) : F.Made (M.taken + 1) (F.next M) := by
  refine ⟨fun ρ x a b => ?_, fun ρ l a b j hj => ?_⟩
  · by_cases c : F.P.slice (.prog x) ≤ M.taken
    · obtain ⟨w, hw⟩ := h.kept ρ x a c
      exact ⟨w, fun j => (pts_next ok j ρ _ (stands_of_slice a c)).trans (hw j)⟩
    · refine ⟨fun v => ((F.P.value ρ v).map (missing F.c (F.msgs M) ρ v)).getD 0, fun j => (next_prog (by omega) j).trans ?_⟩
      congr 2
      refine sum_congr rfl fun v _ => ?_
      cases e : F.P.value ρ v <;> simp [e]
  · by_cases c : F.P.liftRound l ≤ M.taken
    · exact (pts_next ok j ρ (.root l) ⟨a, c⟩).trans (h.root ρ l a c j hj)
    · rw [next_root (by omega), Ring.fill_mem _ _ _ hj]; rfl

/-- The start w agrees with the words and the given wires. -/
structure Match (F : G.Fixed) (w : G.Vals) : Prop where
  given : ∀ ρ x, (∃ l, F.P.role ρ x = .stored l) ∨ (∃ ρ' g x' m, F.P.role ρ x = .carried ρ' g x' m) → w.1 ρ x = (F.P.shape ρ x).values univ (F.given · ρ x)
  known : ∀ ρ x y, F.P.role ρ x = .known y → w.1 ρ x = y
  word : ∀ ρ x, F.P.slice (.prog x) ≠ 0 → ∃ b, (F.P.shape ρ x).values univ (F.word ρ (.prog x)) = w.1 ρ x + units F.P x b
  bits : ∀ ρ l, F.P.liftRound l ≠ 0 → ¬ F.P.Formed l → ∀ s, w.2 ρ l s = (G.kind G.bit).out ((G.down ρ l).red (slotsOf ρ (F.word ρ (.seed l)) s))
theorem seed_word (ok : F.Ok) (h : F.Alg F.P.depth sl) {l : G.Lift ρ} (hl : F.P.liftRound l ≠ 0) (j) : F.pts sl j ρ (.seed l) = F.word ρ (.seed l) j := by
  have s : F.P.slice (.seed l) ≠ 0 := by simp [Program.slice, isSome_of_liftRound hl]
  have d := ok.good.depth
  rw [pts_drafted ⟨s, nofun, nofun⟩, h.seeds ρ l j s (by omega)]; simp [word, sub_eq_add_neg]
theorem through_kept (ok : F.Ok) (m : F.Made F.P.depth sl) {w} (hw : F.Match w) {x : G.Wire ρ} (hx : F.P.slice (.prog x) ≠ 0) :
    ∃ a, ∀ s ∈ (F.P.shape ρ x).used, through univ (F.pts sl) s ρ (.prog x) = (w.1 ρ x + units F.P x a) s := by
  obtain ⟨a, ha⟩ := m.kept ρ x hx (ok.good.slice_le _)
  obtain ⟨b, hb⟩ := hw.word ρ x hx
  refine ⟨b + a, fun s hs => ?_⟩
  have f := congrFun (Ring.fill_shape (F.P.shape ρ x) ok.card (ok.deg _) 0 (units_mem ok.good x a).1).2 s
  have e := congrFun hb s
  rw [Ring.Shape.values_on _ _ _ hs] at f e
  simp only [through, ha, Ring.extend_add, units_add, Pi.add_apply] at e ⊢
  rw [e, f]; ring
theorem Alg.hold (ok : F.Ok) (h : F.Alg F.P.depth sl) : F.P.RowsHold (through univ (F.pts sl)) := fun ρ _ z => h.rows ρ z (rowRound_le ok z)
/-- The run on values gives the slots of the polynomials. -/
theorem run_eq (ok : F.Ok) (h : F.Alg F.P.depth sl) (m : F.Made F.P.depth sl) {w} (hw : F.Match w) {x : G.Wire ρ} (hx : F.P.role ρ x ≠ .idle) :
    ∀ s ∈ (F.P.shape ρ x).used, (F.P.run w F.P.depth).1 ρ x s = through univ (F.pts sl) s ρ (.prog x) := by
  have rows := h.hold ok
  refine (Engine.Swap.run_up ok.ok ok.good rows (fun ρ x ni nk np s hs => ?_) (fun ρ x r hr s hs => ?_) (fun ρ l hl nf => ?_) (fun x ρ' l hr s => ?_)
    F.P.depth).1 ρ x hx (ok.good.round_le x)
  · have src (c : F.P.slice (.prog x) ≠ 0) : w.1 ρ x s = through univ (F.pts sl) s ρ (.prog x) := by
      obtain ⟨a, ha⟩ := through_kept ok m hw c
      rw [ha s hs, units_zero ok.good nk, add_zero]
    cases e : F.P.role ρ x with
    | idle => exact absurd e ni
    | kept r => exact absurd e (nk r)
    | parity ρ' l h => exact absurd e (np _ _ _)
    | stored l => rw [hw.given ρ x (.inl ⟨l, e⟩), Ring.Shape.values_on _ _ _ hs]; simp only [through, pts, points, e]
    | carried ρ' g x' a => rw [hw.given ρ x (.inr ⟨_, _, _, _, e⟩), Ring.Shape.values_on _ _ _ hs]; simp only [through, pts, points, e]
    | known y =>
      rw [hw.known ρ x y e]; simp only [through, pts, points, e]
      exact ((Ring.has_known y univ).extend subset_rfl (by have := ok.low; unfold f' at this; omega) s).symm
    | drawn => exact src (by simp [Program.slice, e])
    | chosen feed => exact src (by simp [Program.slice, e])
  · have two := (ok.good.wires ρ x).2.2
    rw [hr] at two
    obtain ⟨a, ha⟩ := through_kept ok m hw (x := x) (by simp only [Program.slice, hr]; have := two.1; omega)
    rw [ha s hs]
    refine congrArg (fun t : G.σ → G.P ρ => (w.1 ρ x + t) s) (sum_congr rfl fun v _ => ?_)
    cases e : F.P.value ρ v with
    | none => rfl
    | some u =>
      simp only [Option.map_some, Option.getD_some]; split_ifs with c
      · subst c
        rw [ha _ (ok.good.values ρ v u e).2.1, Pi.add_apply, map_add, Pi.add_apply, out_units ok.good e, add_sub_cancel_left]
      · rfl
  · funext s b
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (isSome_of_liftRound hl)
    have f : u.form = none := by 
      cases e : u.form with
      | none => rfl
      | some φ => exact absurd (show F.P.Formed l by simp [Program.Formed, hu, e]) nf
    have z := (rowValue_bits F.P _ hu (s, b)).symm.trans (rows _ (ok.good.lifts ρ l u hu).2.1 _)
    simp only [f] at z
    rw [hw.bits ρ l hl nf, Engine.Swap.par, map_add, map_add, Pi.add_apply, z, add_zero]
    simp only [slotsOf, through, seed_word ok h hl]
  · simp only [through, pts_parity hr, ← Ring.extend_add, Ring.Down.extend]
/-- The outputs are the points that the values and the points of any f holders fix. -/
theorem outs_eq (ok : F.Ok) (h : F.Alg F.P.depth M.slices) (m : F.Made F.P.depth M.slices) {w} (hw : F.Match w) {C' : Finset G.H} (hC : #C' = G.f) (j : G.H) :
    (F.live M j).outs F.t j = F.P.outs C' (F.P.run w F.P.depth) (fun ρ x l => F.pts M.slices l ρ (.prog x)) j := by
  funext ρ x
  simp only [Live.outs, Program.outs, points_live]
  show (if F.P.output ρ x then some ((F.P.shape ρ x).used, _) else none) = _
  split_ifs with o
  swap
  · rfl
  have W := ok.good.wires ρ x
  have ni : F.P.role ρ x ≠ .idle := fun c => by have := W.2.2; rw [c] at this; exact this o
  have fit : (G.kind ρ).Fits univ ((F.P.shape ρ x).deg G.f) (F.pts M.slices · ρ (.prog x)) := by
    by_cases a : F.P.slice (.prog x) = 0
    swap
    · exact (h.shaped ρ (.prog x) a (ok.good.slice_le _)).1
    have c := W.2.2
    simp only [Program.slice] at a
    cases e : F.P.role ρ x with
    | parity ρ' l b =>
      rw [e] at c
      have := h.fits ρ (.prog x) (ok.good.round_le x)
      rwa [Ring.Shape.deg, c.1]
    | known y => rw [e] at c; exact absurd o c.2
    | kept n => rw [e] at c a; simp only at c a; omega
    | drawn => simp [e] at a
    | chosen _ => simp [e] at a
    | _ => rw [e] at c; exact absurd o c
  rw [(fit.has (ok.deg _)).eq_fill (U := (F.P.shape ρ x).used) (subset_univ C') W.1 (by rw [hC]; rfl) (mem_univ j)]
  exact congrArg (fun y => some (_, y)) (congrFun (Ring.fill_congr (fun s hs => (run_eq ok h m hw ni s hs).symm) fun _ _ => rfl) j)
/-- If the words vanish on B, so do the outputs. -/
theorem outs_zero (ok : F.Ok) (h : F.Alg F.P.depth M.slices) (m : F.Made F.P.depth M.slices) {w} (hw : F.Match w)
    (z : ∀ ρ x, F.P.Drafted x → ∀ j ∈ F.B, F.word ρ x j = 0) (j : G.H) : (F.live M j).outs F.t j = F.P.outs F.B (F.P.run w F.P.depth) 0 j := by
  rw [outs_eq ok h m hw ok.card]
  funext ρ x
  simp only [Program.outs]
  split_ifs with o
  swap
  · rfl
  refine congrArg (fun y => some (_, y)) (congrFun (Ring.fill_congr (fun _ _ => rfl) fun l hl => ?_) j)
  by_cases a : F.P.slice (.prog x) = 0
  swap
  · obtain ⟨b, hb⟩ := m.kept ρ x a (ok.good.slice_le _)
    rw [hb, z ρ _ ⟨a, nofun, nofun⟩ l hl, Ring.fill_mem _ _ _ hl]; simp
  have c := (ok.good.wires ρ x).2.2
  simp only [Program.slice] at a
  cases e : F.P.role ρ x with
  | parity ρ' k b =>
    cases b
    rw [e] at c
    rw [pts_parity e, seed_word ok h c.2, m.root ρ' k c.2 (ok.good.liftRound_le _) l hl,
      z ρ' (.seed k) ⟨by simp [Program.slice, isSome_of_liftRound c.2], nofun, nofun⟩ l hl]; simp
  | known y => rw [e] at c; exact absurd o c.2
  | kept n => rw [e] at c a; simp only at c a; omega
  | drawn => simp [e] at a
  | chosen _ => simp [e] at a
  | _ => rw [e] at c; exact absurd o c
end LargeTables.Setting.Fixed
