import ExactSeeds.SlotBatch.Proof.Prep.ComputedWires
import ExactSeeds.SlotBatch.Proof.Prep.ComputedDecode
import ExactSeeds.SlotBatch.Proof.Prep.ComputedDeals
import SeedEngine.Proof.HonestPromiseTop
/-! # The run of the program, place by place, against the batch on values -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Design
open Common hiding shown
open ExactSeeds.Proof ExactSeeds.SlotBatch.Proof.Batch
open SeedEngine.Setting (known)
open SeedEngine.Proof.Promise (run_later run_true)
open scoped BigOperators

variable {N : ℕ} {D : Design N}
/-- An order, a hand with private and named values and a stage, and the values from which the hidden stream is built. -/
structure Scene (D : Design N) where
  (y : D.Order) (h : D.setting.Hand) (x : D.setting.H → D.setting.Priv) (e : D.setting.Replies) (r : ℕ)
  (ε : D.Spare) (ξ : Residues) (κ : D.Rest) (δ : ℕ → Vec 6 Fq) (old : ℕ → Vec 5 ℤ)
namespace Scene
variable (c : Scene D)
abbrev P := flat c.y
def p : D.Pieces := pieces c.y (known c.h.t) c.ε
def names (F : Family) : Option (In D.n D.ι → Bit) :=
  if D.times.enter F ≤ c.r then some (named c.y (known c.h.t) c.e F) else none
def v : In D.n D.ι → Bit := entered c.y.r c.p c.κ c.ξ c.names c.δ
def X : Run D.batch := ⟨⟨D.A, 0, c.y.r, c.old, c.p.gates⟩, c.ξ, D.entries c.y.r c.v⟩
def run : D.setting.Replies := c.P.run c.h c.x c.e c.r
structure Ok : Prop where
  (design : D.Ok) (order : c.y.Ok) (nodes : ∀ n, D.keeps c.y.r n → 1 ≤ D.round n)
  late : ∀ p, D.when c.y.r p ≤ D.times.depth
  built : c.h.t D.base.plus = build c.y (known c.h.t) c.ε c.ξ c.κ
  car : ∀ a, Carries c.y a → (c.old a.1 a.2 : Fq) = D.toQ.symm (c.h.car .large a)
/-- The wire of the digit of a test slot. -/
def digit (u : Use) (l : ℕ) : Fp := (digitAt D.batch c.y.r c.X.shown u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)).elim 0
  fun x => c.ξ.digit x.1 x.2 + 3 - 2 ^ u.bits * (c.X.shown x.1 x.2).getD 0
/-- The reply `z` is the one that the batch on values gives. -/
def Right : (p : Place D.n D.ι D.Node) → (D.kind p.ring).V → Prop
  | .enter i, z => tot c.h (c.y.dealer i.1.2.2) (·.2 (.enter i)) + z = c.v i
  | .node n, z => tot c.h none (·.2 (.node n)) + z = D.through c.y.r c.X.opened c.v (D.round n) (.inr n)
  | .opens o, z => z = D.opened c.y.r c.X.opened o
  | .diff l, z => z = D.toQ (c.X.diff (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩)
  | .power u l k, z => tot c.h none (·.2 (.power u l k)) + z = D.toP (c.digit u l ^ k.val)
  | .sum _, _ => True
/-- All places of the rounds before `ρ` have these replies. -/
def Until (ρ : ℕ) : Prop := ∀ p, 1 ≤ D.when c.y.r p → D.when c.y.r p < ρ → c.Right p (c.run p)
variable {c} (k : c.Ok)
include k

theorem Ok.fits (s : Stock) : D.count c.X.r s ≤ D.n := (k.order.fits.1 s).1
theorem Ok.column_eq (a : Col D.n D.ι) : tot c.h (c.y.dealer a.2.2) (·.1.1 a) = c.p.value (c.p.hidden c.y.r c.ξ c.κ) a := by
  rw [tot_eq, k.built]
  unfold Pieces.value
  by_cases d : c.y.dealer a.2.2 ∈ D.base.plus.1
  · rw [if_neg (by simpa using d), if_pos (show c.p.inside _ from d)]; rfl
  · rw [if_pos (by simpa using d), if_neg (show ¬ c.p.inside _ from d)]; rfl
theorem Ok.row_eq {s : Stock} {l : Fin D.n} (hl : l < D.count c.y.r s) : row c.y c.h s l = D.residue c.ξ s l := by
  have lt : D.spot c.y.r s l / D.M < D.n := (Nat.div_le_self ..).trans_lt ((k.order.fits.1 s).2 l hl)
  simp only [row, at_lt _ lt, fun g d => k.column_eq (s, g, d)]
  exact rows_hidden (inverts k.design k.order _ _) _ _ hl rfl
omit k in
theorem before_at {ρ : ℕ} {p} (hp : D.when c.y.r p < ρ) : c.P.before ρ c.run p = c.run p := if_pos hp
omit k in
theorem seen_pub (e : D.setting.Replies) : seen c.y (c.P.pub e) = seen c.y e := decode_congr _ (fun o => if_ctx_congr Iff.rfl (fun a => by
    have : c.P.role (.opens o) = .opened _ _ _ := if_pos a
    simp only [SeedEngine.Setting.Program.pub, this]) fun _ => rfl) fun l => by
  refine if_ctx_congr Iff.rfl (fun a => ?_) fun _ => rfl
  have : c.P.role (.diff l) = .opened _ _ _ := if_pos a
  simp only [SeedEngine.Setting.Program.pub, this]
theorem Ok.opens_pos (o : Opening D.n) : 1 ≤ D.times.opens o := by
  obtain ⟨a, b, -, -, d, e, -⟩ := k.design.times
  cases o <;> simp only [Times.opens] <;> omega
theorem Ok.seen_eq {ρ : ℕ} (u : c.Until ρ) : seen c.y (c.P.before ρ c.run) = D.before c.y.r c.X.opened ρ := by
  refine decode_congr _ (fun o => ?_) fun l => ?_
  · by_cases a : D.InUse c.y.r o
    · have w : D.when c.y.r (.opens o) = D.times.opens o := if_pos a
      exact (if_pos a).trans (if_ctx_congr (w ▸ Iff.rfl) (fun b => u (.opens o) (w ▸ k.opens_pos o) (w ▸ b)) fun _ => rfl)
    · exact (if_neg a).trans ((if_congr Iff.rfl (opened_idle c.X a) rfl).trans (ite_self _)).symm
  by_cases a : l < D.count c.y.r .round
  · have w : D.when c.y.r (.diff l) = D.times.diff := if_pos a
    refine (if_pos a).trans (if_ctx_congr Iff.rfl (fun b => u (.diff l) ?_ b) fun _ => rfl)
    have := k.design.times.2.2.1
    omega
  · refine (if_neg a).trans ?_
    have : c.X.diff (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩ = 0 := diff_far c.X _ (by rwa [Nat.div_add_mod])
    dsimp only
    split_ifs
    exacts [(this ▸ map_zero D.toQ :).symm, rfl]
omit k in
theorem role_enter {i : In D.n D.ι} {b : ℕ} (a : D.since c.y.r (.inl i) = some b) : role c.y (.enter i) =
    .input (c.y.dealer i.1.2.2) fun o e => bit (sign i.1.1 * own o (·.1 i.1) + shift c.y.r (seen c.y e) i.1).val i.2 :=
  if_neg (by rw [a]; nofun)
theorem Ok.since_pos {i : In D.n D.ι} {b : ℕ} (a : D.since c.y.r (.inl i) = some b) :
    b = D.times.enter i.1.1.family ∧ 1 ≤ b ∧ D.when c.y.r (.enter i) = b := by
  have w : D.when c.y.r (.enter i) = b := by rw [when, a]; rfl
  simp only [since] at a
  split_ifs at a
  obtain rfl := Option.some.inj a
  exact ⟨rfl, (k.design.times.1 _).1, w⟩
theorem Ok.val_enter {ρ : ℕ} (u : c.Until ρ) {i : In D.n D.ι} {b : ℕ} (a : D.since c.y.r (.inl i) = some b) (lt : b < ρ) :
    val c.y c.h (c.P.before ρ c.run) (Design.kept (.enter i) (some (c.y.dealer i.1.2.2))) = up D (c.v i) := by
  obtain ⟨-, pos, w⟩ := k.since_pos a
  rw [val_input _ _ _ (role_enter a), masked_input _ _ (role_enter a), before_at (w ▸ lt), ← u (.enter i) (w ▸ pos) (w ▸ lt),
    map_add, map_tot]
theorem Ok.val_sum {ρ : ℕ} (u : c.Until ρ) (x : Lin (In D.n D.ι ⊕ D.Node)) : val c.y c.h (c.P.before ρ c.run) (bitWire c.y ρ x) =
    up D (D.eval c.y.r c.X.opened ρ (D.through c.y.r c.X.opened c.v (ρ - 1)) x) := by
  rw [val_bits _ _ _ ρ x (D.through c.y.r c.X.opened c.v (ρ - 1)), k.seen_eq u]; · rfl
  · rintro i ⟨b, a, lt⟩
    rw [k.val_enter u a lt, through_in]
  · intro n a lt
    have w : D.when c.y.r (.node n) = D.round n := if_pos a
    rw [val_kept _ _ _ (p := .node n) (if_pos a), masked_kept _ _ (p := .node n) (if_pos a), before_at (w ▸ lt),
      through_node _ _ _ (Nat.le_sub_one_of_lt lt), ← u (.node n) (w ▸ k.nodes n a) (w ▸ lt), map_add, map_tot]
theorem Ok.val_partWire {ρ : ℕ} (u : c.Until ρ) (lt : D.times.top + 2 < ρ) (P i t) :
    val c.y c.h (c.P.before ρ c.run) (partWire c.y P i t) = D.toQ (c.X.part c.X.wire P i t) := by
  rw [val_part _ _ _ (k.fits .nonce), k.seen_eq u, show (D.before c.y.r c.X.opened ρ).top = _ from before_top c.X k.fits lt]
  unfold Run.part
  cases a : lineAt D.batch c.X.r c.X.top P i t with
  | none => rw [show lineAt D.batch c.y.r _ _ _ _ = _ from a]; exact (map_zero _).symm
  | some l =>
    have hl := (lineAt_some a).2.2.1
    rw [show lineAt D.batch c.y.r _ _ _ _ = _ from a, Option.elim_some, Option.elim_some, at_lt _ (hl.trans_le (k.fits .nonce)),
      k.row_eq hl]
    refine (map_add D.toQ ..).symm.trans (congrArg _ ?_)
    simp only [Run.wire, X]
    push_cast; ring
theorem Ok.val_nonceWire {ρ : ℕ} (u : c.Until ρ) (lt : D.times.top + 2 < ρ) {a : Fin D.n} (ha : a < c.y.r.attempts.length) (t) :
    D.toQ.symm (val c.y c.h (c.P.before ρ c.run) (nonceWire c.y (a, t))) = c.X.wires a t := by
  unfold nonceWire Run.wires Run.whole
  by_cases d : Carries c.y (a, t)
  · rw [if_pos d, val_carry, ← k.car _ d]
    have := d.2
    dsimp only at this ⊢
    split_ifs at this ⊢ with b₁ b₂ b₃
    exacts [(this b₂).elim, rfl, (this b₃).elim, rfl]
  · rw [if_neg d]
    have : (if t.val < 768 then (c.y.r.attempts.getD a default).1.1 else (c.y.r.attempts.getD a default).2.1) = 0 :=
      not_not.1 fun b => d ⟨ha, b⟩
    dsimp only
    split_ifs at this ⊢ with b₁ b₂ b₃
    exacts [by rw [k.val_partWire u lt, RingEquiv.symm_apply_apply]; rfl, (b₂ this).elim,
      by rw [k.val_partWire u lt, RingEquiv.symm_apply_apply]; rfl, (b₃ this).elim]
theorem Ok.val_power {ρ : ℕ} (u : c.Until ρ) {s : Use} {l : Fin D.n} (hl : l < D.count c.y.r (.mask s.1)) (e : Fin 64)
    (he : e.val < 2 ^ s.bits) (lt : D.times.high + 1 < ρ) (lt' : D.times.high + e < ρ) :
    val c.y c.h (c.P.before ρ c.run) (powerWire c.y s l e) = D.toP (c.digit s l ^ e.val) := by
  unfold powerWire
  split_ifs with a b
  · rw [val_public, a, pow_zero, map_one]; rfl
  · rw [val_digit _ _ _ fun v => k.fits (.digit v), k.seen_eq u,
      show (D.before c.y.r c.X.opened ρ).digit = _ from before_digit c.X k.fits lt, b, pow_one, digit]
    cases z : digitAt D.batch c.y.r c.X.shown s (l / (D.lay s.1).slots) (l % (D.lay s.1).slots) with
    | none => exact (map_zero _).symm
    | some x =>
      have hx : x.2 < D.count c.y.r (.digit x.1) := (digitAt_some z).2.2.1
      rw [Option.elim_some, Option.elim_some, at_lt _ (hx.trans_le (k.fits _)), k.row_eq hx]
      exact (map_add D.toP ..).symm.trans (congrArg _ (add_sub_assoc ..).symm)
  · have use : l < D.count c.y.r (.mask s.1) ∧ 2 ≤ e.val ∧ e.val < 2 ^ s.bits := ⟨hl, by omega, he⟩
    have r : role c.y (.power s l e) = .kept _ _ := if_pos use
    have w : D.when c.y.r (.power s l e) = D.times.high + e := if_pos use
    rw [val_kept _ _ _ r, masked_kept _ _ r, before_at (w ▸ lt'), ← u (.power s l e) (by omega) (w ▸ lt')]; rfl
end Scene
end ExactSeeds.SlotBatch.Prep.Proof
