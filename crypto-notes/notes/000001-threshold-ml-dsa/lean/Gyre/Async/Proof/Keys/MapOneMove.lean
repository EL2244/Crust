import Gyre.Async.Proof.Keys.MapOneAt
import Gyre.Async.Proof.Keys.MapOneTurn
import Gyre.Async.Proof.Signing.AgreeDealCore
open Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ : One L} {E : Env L} {ω : Ω I} {σ : State ℕ (V L)}
variable {a : Foe L} {ms : List (Sd L × ℕ × ℕ)} {s : Sd L} {D : Stmts ℕ (V L)} {pub pub' : Pub ℕ (V L)} {k j : ℕ}

structure Moves (E : Env L) (ω : Ω I) (Θ : One L) (s : Sd L) (D : Stmts ℕ (V L)) (x' : Wire → V L) : Prop where
  own : ∀ u < E.p.counts.own s (E.p.counts.tau s ((E.c ω).shape .none s 1 D)),
    ownAt E.p ((E.c ω).shape .none s 1 D) x' u = E.val ω s D u + Θ.own s D u
  key : ∀ k, x' (.key k) = E.now ω s D (.key k) + E.first ω Θ s D (.key k)
theorem HeldAt.lag (h : HeldAt E ω σ s D) : E.p.lag s 0 = 1 :=
  lag_at_zero (c := E.c ω) (c_nodes E ω) (c_cor E ω) h.committee
omit [Algebra Fq L] in
theorem first_at {η : Shape} (x : Wire → V L) (u : ℕ) : onFirst x (ownWire η u) = x (ownWire η u) := by
  simp [ownWire, Plan.wireAt, Plan.placeIn, onFirst]
theorem moves_of (h : HeldAt E ω σ s D) {x' y : Wire → V L} (hy : OnAttempts E s ((E.c ω).shape .none s 1 D) y (E.first ω Θ s D))
    (hx : OnAttempts E s ((E.c ω).shape .none s 1 D) x' (E.now ω s D + y)) : Moves E ω Θ s D x' :=
  ⟨fun u hu => by
    rw [ownAt, hx.1 u hu, Pi.add_apply, hy.1 u hu, first_own h.eta hu, Pi.add_apply, map_add, Pi.algebraMap_apply,
      sc_alg]
    rfl, fun k => by rw [hx.2, Pi.add_apply, hy.2]⟩
theorem moves_sim (h : HeldAt E ω σ s D) : Moves E ω Θ s D (E.sim ω Θ s D 0) :=
  moves_of h ⟨fun _ _ => rfl, fun _ => rfl⟩ (by
    rw [Env.sim, h.lag, one_smul]
    exact ⟨fun u _ => congrArg (· + E.first ω Θ s D _) (first_at _ u), fun _ => rfl⟩)
theorem moves_new (h : HeldAt E ω σ s D) : Moves E ω Θ s D (E.new ω (E.shift ω Θ σ) s D) :=
  moves_of h (eff_attempts h) (by
    have e : E.new ω (E.shift ω Θ σ) s D = E.now ω s D + E.p.lag s 0 •
        (E.c ω).wires .none s (pub0 D) fun i H v => (E.shift ω Θ σ).val s H.b i v := by
      unfold Env.new Env.now Ctx.wires pub0
      rw [← wire_smul, ← wire_add]
      rfl
    rw [e, h.lag, one_smul]
    exact ⟨fun u _ => congrArg (E.now ω s D _ + ·) (first_at _ u).symm, fun _ => rfl⟩)

section Regions
variable (hs : s.hd.kind ≠ .sign)
theorem digits_unique {W a a' r r' : ℕ} (h : r < W) (h' : r' < W) (e : a * W + r = a' * W + r') : a = a' ∧ r = r' := by
  have e1 := congrArg (· % W) e
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at e1
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt h) (by omega), e1⟩
theorem h0_eq : E.p.counts.h0 s = if s.hd.kind = .keygen then 11292 else 0 := by
  simp [Plan.Sizes.h0, Setup.counts, Plan.mldsa]
theorem clen_eq : E.p.counts.clen = fun k => if k < 2 then 1280 else 268 := rfl
theorem width_eq : E.p.counts.width s = if s.hd.kind = .keygen then 2828 else 1280 := by
  unfold Plan.Sizes.width Sid.chunks'
  rw [clen_eq]
  split_ifs <;> simp [Plan.before, List.range_succ]
theorem coef_start {g : ℕ} (hk : k < s.chunks') : E.p.counts.start1 s 0 false (.coef k g) =
    E.p.counts.h0 s + (g - 1) * E.p.counts.width s + 1280 * k ∧ 1280 * k + E.p.counts.clen k ≤ E.p.counts.width s := by
  have e : E.p.counts.start1 s 0 false (.coef k g) =
    E.p.counts.h0 s + (g - 1) * E.p.counts.width s + Plan.before E.p.counts.clen k := rfl
  rw [e, width_eq, clen_eq]
  unfold Sid.chunks' at hk
  split_ifs at hk ⊢ with hg
  · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals simp [Plan.before, List.range_succ]
  · obtain rfl : k = 0 := by omega
    simp [Plan.before]
theorem bit0_eq : bit0 E.p s = E.p.counts.h0 s + s.d' * E.p.counts.width s := rfl
theorem coef_lt {g i : ℕ} (hk : k < s.chunks') (h1 : 1 ≤ g) (h2 : g ≤ s.d') (hi : i < E.p.counts.clen k) :
    E.p.counts.h0 s ≤ E.p.counts.start1 s 0 false (.coef k g) + i ∧ E.p.counts.start1 s 0 false (.coef k g) + i < bit0 E.p s := by
  obtain ⟨e, h⟩ := coef_start (E := E) (g := g) hk
  have : (g - 1 + 1) * E.p.counts.width s ≤ s.d' * E.p.counts.width s := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at this
  rw [e, bit0_eq]
  omega
include hs
theorem one_own_eq (τ : ℕ) : E.p.counts.own s τ = bit0 E.p s + E.p.counts.nbits s := if_neg hs
theorem own_head {u : ℕ} (hu : u < E.p.counts.h0 s) : (E.one ω σ ms).own s D u = E.slot ω σ s u :=
  (if_neg hs).trans (if_pos hu)
theorem own_coef {g : ℕ} {i : Fin 1280} (hk : k < s.chunks') (h1 : 1 ≤ g) (h2 : g ≤ s.d') (hi : i.1 < E.p.counts.clen k) :
    (E.one ω σ ms).own s D (E.p.counts.start1 s 0 false (.coef k g) + i) = E.coefs ω σ s k g i := by
  have he : ∃ y : ℕ × ℕ × Fin 1280, y.1 < s.chunks' ∧ 1 ≤ y.2.1 ∧ y.2.1 ≤ s.d' ∧ y.2.2.val < E.p.counts.clen y.1 ∧
      E.p.counts.start1 s 0 false (.coef k g) + i = E.p.counts.start1 s 0 false (.coef y.1 y.2.1) + y.2.2 :=
    ⟨(k, g, i), hk, h1, h2, hi, rfl⟩
  refine ((if_neg hs).trans (if_neg (Nat.not_lt.2 (coef_lt hk h1 h2 hi).1))).trans ((dif_pos he).trans ?_)
  obtain ⟨k1, k2, -, k4, e⟩ := he.choose_spec
  generalize he.choose = y at k1 k2 k4 e
  obtain ⟨k', g', i'⟩ := y
  dsimp only at k1 k2 k4 e ⊢
  obtain ⟨e1, b1⟩ := coef_start (E := E) (g := g) hk
  obtain ⟨e2, b2⟩ := coef_start (E := E) (g := g') k1
  have c1 := i.2
  have c2 := i'.2
  rw [e1, e2] at e
  obtain ⟨e3, e4⟩ := digits_unique (W := E.p.counts.width s) (a := g - 1) (a' := g' - 1) (r := 1280 * k + i)
    (r' := 1280 * k' + i') (by omega) (by omega) (by omega)
  obtain ⟨rfl, rfl, e5⟩ : k = k' ∧ g = g' ∧ i.1 = i'.1 := by omega
  rw [show i = i' from Fin.ext e5]
theorem own_bit (w : ℕ) : (E.one ω σ ms).own s D (bit0 E.p s + w) = (E.sign ω σ ms s w - 1) * E.val ω s D (bit0 E.p s + w) := by
  refine ((if_neg hs).trans (if_neg (by rw [bit0_eq]; omega))).trans ((dif_neg ?_).trans ?_)
  · rintro ⟨y, k1, k2, k3, k4, e⟩
    have := (coef_lt (E := E) k1 k2 k3 k4).2
    omega
  · rw [Nat.add_sub_cancel_left]
end Regions

theorem root_cube (s : Sd L) (pub : Pub ℕ (V L)) (i : ℕ) : ∃ k : Fin 3, E.root ω s pub i = Key.ω ^ k.val := by
  unfold Env.root
  split_ifs with h
  exacts [⟨h.choose.1, rfl⟩, ⟨0, by simp⟩]
section
variable {x' : Wire → V L} (hm : Moves E ω (E.one ω σ ms) s D x') (hs : s.hd.kind ≠ .sign)
include hm hs
theorem Moves.bit {w : ℕ} (hw : w < E.p.counts.nbits s) : ownAt E.p ((E.c ω).shape .none s 1 D) x' (bit0 E.p s + w) =
    E.sign ω σ ms s w * E.val ω s D (bit0 E.p s + w) := by
  rw [hm.own _ (by rw [one_own_eq hs]; omega), own_bit hs]
  ring
theorem Moves.head (hg : s.hd.kind = .keygen) {u : ℕ} (hu : u < 11292) :
    ownAt E.p ((E.c ω).shape .none s 1 D) x' u = E.val ω s D u + E.slot ω σ s u := by
  have e : E.p.counts.h0 s = 11292 := (h0_eq (E := E)).trans (if_pos hg)
  rw [hm.own _ (by rw [one_own_eq hs, bit0_eq]; omega), own_head hs (by omega)]
theorem Moves.slot (hg : s.hd.kind = .keygen) (hc : comsOf σ s = some pub) (hD : pub.deal = D) {i : ℕ} (hi : i < 5640) :
    ownAt E.p ((E.c ω).shape .none s 1 D) x' (2 * i) = E.root ω s pub i * E.val ω s D (2 * i) ∧
      ownAt E.p ((E.c ω).shape .none s 1 D) x' (2 * i + 1) =
        E.val ω s D (2 * i + 1) + (E.root ω s pub i ^ 2 - 1) * E.val ω s D (2 * i) ^ 2 := by
  rw [hm.head hs hg (by omega), hm.head hs hg (by omega), Env.slot, Env.slot, hc, Option.elim_some, Option.elim_some]
  dsimp only
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), hD, Nat.mul_div_cancel_left _ two_pos,
    show (2 * i + 1) / 2 = i by omega, Nat.add_sub_cancel]
  exact ⟨by ring, rfl⟩
theorem Moves.turned (hc : ∀ pub, comsOf σ s = some pub → pub.deal = D) :
    Turned E.p s (ownAt E.p ((E.c ω).shape .none s 1 D) (E.now ω s D)) (ownAt E.p ((E.c ω).shape .none s 1 D) x') := by
  refine ⟨fun hg i hi => ?_, fun w hw => ?_⟩
  · cases e : comsOf σ s with
    | none =>
      refine ⟨0, ?_⟩
      rw [hm.head hs hg (by omega), hm.head hs hg (by omega), Env.slot, Env.slot, e]
      exact ⟨by simp; rfl, by simp; rfl⟩
    | some pub =>
      obtain ⟨r, hr⟩ := root_cube (E := E) (ω := ω) s pub i
      exact ⟨r, hr ▸ hm.slot hs hg e (hc pub e) hi⟩
  · rw [hm.bit hs hw]
    show _ = E.val ω s D _ * E.val ω s D _
    unfold Env.sign
    split_ifs <;> ring
end
theorem keeps (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) {run} (hu : σ.Had (.used s (.pre k) run pub)) :
    Keeps E ω (E.one ω σ ms) s pub k := fun hs => by
  have hG := (Env.good (ω := ω) hE).1
  obtain ⟨pub₁, p1, e1, e2, e3⟩ : ∃ pub₁, (E.c ω).Prescribed .none σ s (.pre k) pub₁ ∧ pub₁.deal = pub.deal ∧
      pub₁.vals = pub.vals ∧ (E.c ω).shapeOn .none s pub = (E.c ω).shape .none s 1 pub.deal := by
    rcases Top.usedPrescribed _ hG σ h.reach hn s _ run pub hu with ⟨-, k1⟩ | ⟨-, k1⟩
    · exact ⟨pub, k1, rfl, rfl, Output.presc_shape k1⟩
    · have hl := k1.1.1.1
      obtain ⟨ds, ms, acks, vals⟩ := pub
      cases ds with
      | nil => cases hl
      | cons D ds => exact ⟨_, k1.1.1, rfl, rfl, rfl⟩
  have hD := heldAt hE h (e1 ▸ Output.presc_held p1)
  have hk : k < E.p.counts.nsteps s := by
    have := p1.2.2.2.2.1
    rw [Ctx.hasStep_none, decide_eq_true_eq] at this
    rcases this with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨i, hi, e⟩ := List.mem_map.1 hm
        cases e
        have e : (E.c ω).circ.npre s ((E.c ω).shapeOn .none s pub₁) = _ := npre_eq E.p E.u ω.H s _
        rw [e, if_neg hs] at hi
        exact List.mem_range.1 hi
      · revert hm
        cases s.hd.kind <;> simp
        split_ifs <;> simp
    · cases hm.1
  have hr := Output.presc_reads p1 (by simp [Step.needs])
  rw [e1, e2] at hr
  have ht := (moves_sim (Θ := E.one ω σ ms) hD).turned hs fun pub' e =>
    (Output.presc_deal (Top.oneDecision _ hG σ h.reach) (presc_used hE h hn (comsOf_had e)) p1).trans e1
  rw [Env.list, e3, preVals_turn (c_circ E ω) hs ht hk hr fun y hy => ?_, preVals_key (c_circ E ω) hs,
    preVals_key (c_circ E ω) hs]
  · exact congrArg (fun a => (prodVals _ _ _ _ a).map _) (funext fun _ => (ownAt_first _).symm)
  · have hm := List.mem_map_of_mem (f := (·.1)) hy
    rw [hr, reads_pre (c_circ E ω) hs hk] at hm
    obtain ⟨i, -, hi⟩ := List.mem_map.1 hm
    exact e1 ▸ Output.preOn_of_trueOpen hG (p1.2.2.2.1 y (e2 ▸ hy)) ⟨i, hi.symm⟩
end Gyre.Async.Coupling
