import MoulinHelped.Model.Correct
import MoulinHelped.Proof.Invariants.All
import MoulinHelped.Proof.Packed.RedrawDelta
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Programs.All
import MoulinHelped.Proof.Simulation.FrontOuts
import MoulinHelped.Proof.Simulation.LinkPlan
import MoulinHelped.Proof.Simulation.TruthAlg
open Moulin MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Correct
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {w : World G} {a : PrepRun G} {κ : PrepResult G} {c τ : ℕ}

theorem gives_bind' {S α β : Type} {P : α → Prop} {Q : β → Prop} {p : Program S α} {f : α → Program S β} (h : p.Gives P)
    (u : ∀ a, P a → (f a).Gives Q) : (p >>= f).Gives Q := by
  induction h with
  | done h => exact u _ h
  | fail => exact .fail
  | step _ ih => exact .step ih
theorem gives_par {S α β : Type} {P : α → Prop} {p : Program S α} (h : p.Gives P) : ∀ q : Program S β, (p.par q).Gives fun z => P z.1 := by
  induction h with
  | done h => intro q; rw [Program.par]; exact gives_bind q fun _ => .done h
  | fail => intro q; cases q <;> exact .fail
  | @step c k hk ih =>
    intro q
    cases q with
    | done b => rw [Program.par]; exact gives_bind' (.step hk) fun _ h => .done h
    | fail => exact .fail
    | step c' k' => exact .step fun r => ih _ _
theorem batching_nx (r : Row) (e : ℕ → Affine) (K : ℕ) (live : ℕ → ℕ) : (batchProgram r (cell true) e K live).Gives fun out =>
    ∀ τ x, out.revealed τ = some x → ∀ g < 2816, ∀ v : Dealt, out.shared (.nonce τ) g v = v true (2816 * live τ + g) + x g := by
  unfold batchProgram
  refine gives_bind' (gives_par (P := fun z : (ℕ → ℕ → Fp) × (ℕ → ℕ → Affine) × (ℕ → ℕ → Affine) => z.2.1 = fun i => below 2816 fun g =>
    after (2816 * live i) (cell true) g + z.1 i g • (1 : Affine)) (gives_bind _ fun y => gives_bind _ fun u => .done rfl) _) ?_
  rintro ⟨⟨shown, nx, u⟩, coin⟩ h
  refine .done fun τ x hx g hg v => ?_
  dsimp only at h hx ⊢
  cases e : coin τ with
  | none => rw [e] at hx; cases hx
  | some y =>
    rw [e] at hx; cases hx
    simp only [Option.elim, h, below, if_pos hg, after, cell]
    show v true _ + shown τ g * 1 = _
    rw [mul_one]
theorem nx_given {t : Task G} (hS : Sized t) (r : Broadcast G) (hτ : τ < t.attempts) {g : ℕ} (hg : g < 2816) : let c := polysPerUnit t
    let e := place t true 6 + (t.slots * (c * (11 * τ + g / 256) + g % 256 % c) + g % 256 / c)
    (∀ v : Dealt, nonceCoeffs t r τ g v = v true (Redraw.cxAt t (2816 * candidateOf t r τ + g)) + v true e) ∧
      (count t true).1 ≤ e ∧ e < place t true 11 := by
  intro c e
  have hc : 0 < c := Redraw.c_pos hS
  have a : c * (g / 256 + 1) ≤ c * 11 := Nat.mul_le_mul_left _ (by omega)
  have := Nat.mod_lt (g % 256) hc
  have p : c * (11 * τ + g / 256) + g % 256 % c = 11 * c * τ + (c * (g / 256) + g % 256 % c) := by ring
  have q : c * (g / 256) + g % 256 % c < 11 * c := by rw [mul_add] at a; omega
  have d := Redraw.div_mod_of (a := τ) q
  refine ⟨fun v => ?_, (Redraw.count_le_place true (by omega)).trans (Nat.le_add_right _ _), ?_⟩
  · have e : tiedOf t r 6 (c * (11 * τ + g / 256) + g % 256 % c) = c * ((2816 * candidateOf t r τ + g) / 256) + (2816 * candidateOf t r τ + g) % 256 % c := by
      rw [tiedOf, if_pos rfl, p, d.1, d.2, show (2816 * candidateOf t r τ + g) / 256 = 11 * candidateOf t r τ + g / 256 by omega,
        show (2816 * candidateOf t r τ + g) % 256 = g % 256 by omega]; ring
    rw [nonceCoeffs, below, if_pos hg, nonceSlot, e, Redraw.cxAt, show (2816 * candidateOf t r τ + g) % 256 = g % 256 by omega]; rfl
  · have s := (Redraw.cx_parts hS g).1
    have b : c * (11 * τ + g / 256) + g % 256 % c + 1 ≤ polysPerVector t := by
      have h1 : 11 * c * (τ + 1) ≤ 11 * c * t.attempts := Nat.mul_le_mul_left _ hτ
      rw [p, show polysPerVector t = 11 * c * t.attempts from rfl]; rw [mul_add, mul_one] at h1; omega
    have m := Nat.mul_le_mul_left t.slots b
    have pl : place t true 11 = place t true 6 + t.slots * polysPerVector t := by simp [place, gives, sum_range_succ]
    change g % 256 / c < t.slots at s
    rw [mul_add, mul_one] at m
    rw [pl]; simp only [e]; omega
variable (hG : G.Ok) (hw : w.Sane Task.plan) (hc : w.runs[c]? = some a) (hκ : a.result = some κ) {S key K} (ht : a.transcript.task = .batch S key K)
include hG hw hc hκ ht
theorem plain_form (h0 : a.transcript.task.slots = 0) : ∃ y ∈ (Task.plan a.transcript.task).trace a.transcript, κ = (Task.plan a.transcript.task).ended a.transcript.task y.1 (a.transcript.reply 3) ∧
    ∀ τ x, y.1.revealed τ = some x → ∀ g < 2816, ∀ v : Dealt, y.1.shared (.nonce τ) g v = v true (2816 * roundingPair a.transcript τ + g) + x g := by
  obtain ⟨y, hy, e⟩ := (stage_kept ((member_done h0).1 (((hw.runs c a hc).kept κ).1 hκ))).1 (by rw [ht]; rfl)
  refine ⟨y, hy, e, ?_⟩
  have hy' := hy
  rw [Option.mem_def, Plan.trace] at hy'
  split_ifs at hy'
  refine walk_gives (P := fun out : Outputs Affine => ∀ τ x, out.revealed τ = some x → ∀ g < 2816, ∀ v : Dealt,
    out.shared (.nonce τ) g v = v true (2816 * roundingPair a.transcript τ + g) + x g) _ _ _ _ y hy' ?_
  obtain ⟨K, k, u, T⟩ := K
  simp only [roundingPair, ht, Task.plan]
  exact batching_nx ..
theorem nx_form {x} (hx : κ.revealed τ = some x) {k : ℕ} (hk : k < 2816) : ∃ δ : Party G → PartyState G → Fp,
    (∀ j o, κ.out j o (.nonce τ) k = a.transcript.task.plan.nonceMask a.transcript.task j o (2816 * roundingPair a.transcript τ + k) + (δ j o, 0)) ∧ (a.transcript.task.slots = 0 → ∀ j o, δ j o = x k) ∧
    (a.transcript.task.slots ≠ 0 → let t := a.transcript.task; let c := polysPerUnit t; ∀ j ∈ t.afterCommit.parties, ∀ o, δ j o =
      (o.received true j (place t true 6 + (t.slots * (c * (11 * τ + k / 256) + k % 256 % c) + k % 256 / c))).1) := by
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨y, -, rfl, h⟩ := plain_form hG hw hc hκ ht h0
    refine ⟨fun _ _ => x k, fun j o => ?_, fun _ _ _ => rfl, fun h => (h h0).elim⟩
    have hx' : y.1.revealed τ = some x := hx
    simp only [Plan.ended, Plan.eval, h τ x hx' k hk, hx', Option.isSome_some, hk, and_self, if_true, Plan.cx_plain h0, roundingPair]
    exact Prod.ext rfl (add_zero _).symm
  · have ok := (hw.runs c a hc).task.1
    obtain ⟨-, -, -, rfl⟩ := (done_iff hG ok h0).1 (((hw.runs c a hc).kept κ).1 hκ)
    have co : (Packed.coinOf a.transcript.task a.transcript.reply τ).isSome := by
      cases e : Packed.coinOf a.transcript.task a.transcript.reply τ with
      | none => simp [ended, outs, e] at hx
      | some _ => rfl
    have hS := sizes G _ ⟨hG, ok, h0⟩
    have lt : τ < a.transcript.task.attempts := by_contra fun n => by simp [Packed.coinOf, n] at co
    obtain ⟨he, l1, l2⟩ := nx_given hS (a.transcript.reply 3) lt hk
    refine ⟨fun j o => (Packed.points a.transcript.task j o true (place a.transcript.task true 6 + (a.transcript.task.slots * (polysPerUnit a.transcript.task * (11 * τ + k / 256) +
      k % 256 % polysPerUnit a.transcript.task) + k % 256 / polysPerUnit a.transcript.task))).1, fun j o => ?_, fun h => (h0 h).elim, fun _ j hj o => ?_⟩
    · simp only [ended, outs, eval, co, if_true, he, hk, and_self, Plan.cx_packed h0, nonceMask, roundingPair, Redraw.cxAt]
      exact Prod.ext rfl (add_zero _).symm
    · rw [Task.after_old] at hj
      simp only [Packed.points, dealtTo, if_true, mem_sort, hj, cut, if_pos l2, Pi.add_apply, Prod.fst_add, if_neg (not_lt.2 l1), add_zero]

omit hw hc hκ ht in
theorem total_fst {t : Task G} (ok : t.Ok) (hn : t.receivers = ∅) (v : Party G → OutputShares) (y : Output) (k : ℕ) :
    (secretOf t.parties t.f v y k).1 = ∑ j ∈ t.core true, (MoulinMajority.weight G.point (t.core true) j 0).1 * (v j y k).1 ∧
    ∑ j ∈ t.core true, (MoulinMajority.weight G.point (t.core true) j 0).1 = 1 ∧ t.core true ⊆ t.parties \ G.corrupt := by
  have e := core_total hn ok
  have sub : t.core true ⊆ t.parties \ G.corrupt := e ▸ coreOf_subset t.parties t.f
  refine ⟨?_, ?_, sub⟩
  · simp only [secretOf, ← e, through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]
  · have card : #(t.core true) = t.f + 1 := e ▸ coreOf_card (honest_more hG ok hn)
    rw [← Prod.fst_sum, weights_sum (card_pos.1 (by omega)) ((old_injOn hG ok).mono fun j hj => (mem_sdiff.1 (sub hj)).1)
      (fun a _ => (point_le hG a).2) 0]
    rfl
theorem totals_fst (k : ℕ) : (w.secrets a κ (.nonce τ) k).1 =
    ∑ j ∈ a.transcript.task.afterCommit.core true, (MoulinMajority.weight G.point (a.transcript.task.afterCommit.core true) j 0).1 * (κ.out j (w.holds a.transcript j) (.nonce τ) k).1 := by
  have ok := (hw.runs c a hc).task.1
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  obtain ⟨h1, -, sub⟩ := total_fst hG (ok.after hG) (by rw [Task.after_new, hn]) (fun j => (w.peerRun a.transcript j).elim 0 fun b => κ.out j (w.own b)) (.nonce τ) k
  rw [Task.after_old, Task.after_f] at h1; rw [Task.after_old] at sub
  rw [World.secrets, if_neg (by simp), h1]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨b, hb, -⟩ := passed G _ w hG (planned G hG) hw a (List.mem_of_getElem? hc) κ hκ j (sdiff_subset_sdiff ((Task.holders_subset _).trans subset_union_left) (Subset.refl _) (sub hj))
  rw [World.holds, Option.mem_def.1 hb]; rfl
theorem totals_support (sound : w.Sound Task.plan a.transcript) {x} (hx : κ.revealed τ = some x) :
    ∃ aim ∈ (w.redraw Task.plan a κ).support, ∀ k < 2816, (aim (.nonce τ) k).1 = (w.secrets a κ (.nonce τ) k).1 := by
  have ok := (hw.runs c a hc).task.1
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  obtain ⟨h, hmin⟩ := Prog.lead_some hG a.transcript.task ok
  obtain ⟨δ, hδ⟩ := (each 32 fun _ => a.transcript.task.summed).support_nonempty
  have inn {E : Fresh → Prop} {x : Fresh} (hx : E x) : x ∈ (Common.given (unif Fresh) E).support := by
    rw [Common.given, dif_pos ⟨x, hx, PMF.mem_support_uniformOfFintype _⟩]
    exact (PMF.mem_support_filter_iff _).2 ⟨hx, PMF.mem_support_uniformOfFintype _⟩
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨⟨out, seen, γ⟩, hy, e, form⟩ := plain_form hG hw hc hκ ht h0
    have F := planned G hG a.transcript.task ok h0
    have m : w.merge Task.plan a.transcript (fun b i => (w.dealt Task.plan a.transcript b i).1) = fun b n => (w.dealt Task.plan a.transcript b n).1 := by
      funext b n
      unfold World.merge
      split_ifs with hf
      · have c := F.counts
        have hn : n < 2 ^ 22 := by
          rw [ht] at c
          cases b <;> simp only [Plan.Free, ht, Plan.count, Bool.false_eq_true, if_false, if_true] at hf c <;> omega
        simp only [nth, dif_pos hn]
      · rfl
    rw [World.redraw, if_neg (not_not.2 h0), if_neg (not_not.2 hn), Option.mem_def.1 hy, hmin]
    refine ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨fun b i => (w.dealt Task.plan a.transcript b i).1, inn (by rw [m]; exact (sound.1 h0 hn).2 _ hy),
      (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2
        ⟨δ, hδ, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩, fun k hk => ?_⟩
    have hx' : out.revealed τ = some x := by rw [e] at hx; exact hx
    obtain ⟨-, one, -⟩ := total_fst hG ok hn 0 .keyMask 0
    rw [totals_fst hG hw hc hκ ht, e, Task.after_plain h0]
    dsimp only
    rw [m]
    simp only [form τ x hx' k hk, Plan.ended, Plan.eval, mul_add, sum_add_distrib, ← sum_mul, one, one_mul, World.dealt, through,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul, World.points]
  · have pk : Ok a.transcript.task := ⟨hG, ok, h0⟩
    have hS := sizes G _ pk
    obtain ⟨-, go, -, e⟩ := (done_iff hG ok h0).1 (((hw.runs c a hc).kept κ).1 hκ)
    have co : (Packed.coinOf a.transcript.task a.transcript.reply τ).isSome := by
      cases e' : Packed.coinOf a.transcript.task a.transcript.reply τ with
      | none => simp [e, ended, outs, e'] at hx
      | some _ => rfl
    have m : merge a.transcript (values a.transcript.task (w.pointsK a.transcript)) (fun b i => values a.transcript.task (w.pointsK a.transcript) b i) =
        values a.transcript.task (w.pointsK a.transcript) := by
      funext b n
      unfold merge
      split_ifs with hf
      · simp only [nth, dif_pos (Redraw.free_lt hS (go 3 (by decide)) hf)]
      · rfl
    rw [World.redraw, if_pos h0, World.redrawK, hmin]
    refine ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨fun b i => values a.transcript.task (w.pointsK a.transcript) b i, inn (by rw [m]; exact (sound.2 h0).2),
      (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨δ, hδ, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩, fun k hk => ?_⟩
    obtain ⟨n, -, he⟩ := Redraw.nx_cx hS (a.transcript.reply 3) τ hk
    rw [totals_fst hG hw hc hκ ht, e]
    dsimp only
    rw [m]
    simp only [ended, outs, eval, co, if_true, he, values, (core_true pk).1, through, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul, World.pointsK, mul_add, sum_add_distrib]
theorem totals_nonce (sound : w.Sound Task.plan a.transcript) (hx : (κ.revealed τ).isSome) : ∃ (β : Block) (i : Fin 4),
    ∀ k < 2816, (w.secrets a κ (.nonce τ) k).1 = flat (modP (Proof.slice β.nonce i)) k := by
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨aim, ha, e⟩ := totals_support hG hw hc hκ ht sound hx'
  obtain ⟨h, hmin⟩ := Prog.lead_some hG a.transcript.task (hw.runs c a hc).task.1
  rw [programs G w hG hw.seen c a κ hc (hw.runs c a hc) hκ sound, World.ideal, World.idealOn] at ha
  simp only [hmin] at ha
  rw [ht] at ha
  simp only [bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at ha
  obtain ⟨m, -, z, -, δ, -, u, -, rfl⟩ := ha
  exact ⟨(z (.ofNat 8 (τ / 4))).1, .ofNat 4 τ, fun k hk => by rw [← e k hk]; simp only [hx, if_true]⟩
end MoulinHelped.Correct
