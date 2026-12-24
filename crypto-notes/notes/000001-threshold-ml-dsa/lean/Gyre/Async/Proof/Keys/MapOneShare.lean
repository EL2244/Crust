import Gyre.Async.Proof.Keygen.Give
import Gyre.Async.Proof.Keys.MapOneBlank
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω : Ω I} {σ : State ℕ (V L)}
variable {n : ℕ} {ms : List (Sd L × ℕ × ℕ)} {s : Sd L} {pub pub' : Pub ℕ (V L)} {k j : ℕ}

theorem coefs_spec (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (hr : (E.c ω).committeeOk s.hd.target = true) :
    (∀ x, ∀ i : Fin 1280, E.p.counts.clen k ≤ i → E.coefs ω σ s k x i = 0) ∧ ∀ j : ℕ,
      E.dval ω σ (Game.origin s) k + ((List.range' 1 s.d').map fun x => (j : V L) ^ x * vec (E.coefs ω σ s k x)).sum =
        lag nodes (E.outZeros σ s) j • E.dval ω σ (Game.origin s) k := by
  have he : ∃ e : ℕ → Fin 1280 → Fq, (∀ x, ∀ i : Fin 1280, E.p.counts.clen k ≤ i → e x i = 0) ∧ ∀ j : ℕ,
      E.dval ω σ (Game.origin s) k + ((List.range' 1 s.d').map fun x => (j : V L) ^ x * vec (e x)).sum =
        lag nodes (E.outZeros σ s) j • E.dval ω σ (Game.origin s) k := by
    let M : Submodule Fq (V L) :=
      { carrier := {y | ∃ w : Fin 1280 → Fq, (∀ i : Fin 1280, E.p.counts.clen k ≤ i → w i = 0) ∧ y = vec w}
        add_mem' := by
          rintro _ _ ⟨w, h1, rfl⟩ ⟨w', h2, rfl⟩
          refine ⟨w - -w', fun i hi => by simp [h1 i hi, h2 i hi], ?_⟩
          rw [← vec_sub, ← neg_one_smul Fq w', ← vec_smul, neg_one_smul, sub_neg_eq_add]
        zero_mem' := ⟨0, fun _ _ => rfl, vec_zero.symm⟩
        smul_mem' := by
          rintro r _ ⟨w, h1, rfl⟩
          exact ⟨r • w, fun i hi => by simp [h1 i hi], vec_smul _ _⟩ }
    obtain ⟨e, h1, h2⟩ := shares_lag nodes (outZeros_positions hE h hr).1 (outZeros_positions hE h hr).2 M
      (dval_short hE h hn (Game.origin s) k)
    choose w hw he using h1
    exact ⟨w, hw, fun j => by simpa only [he] using h2 j⟩
  rw [Env.coefs, dif_pos he]
  exact he.choose_spec
theorem vec_add {m : ℕ} (w w' : Fin m → Fq) : (vec w + vec w' : V L) = vec (w + w') := by
  rw [eq_comm, ← sub_eq_iff_eq_add, vec_sub, add_sub_cancel_right]
theorem half_half : (2⁻¹ : Fq) + 2⁻¹ = 1 := by
  rw [← two_mul, mul_inv_cancel₀ (by decide +kernel)]
namespace OutAt
variable (ho : OutAt E ω σ s pub)
include ho
theorem target (hE : E.Fit) (h : Inside E ω σ) : (E.c ω).committeeOk s.hd.target = true :=
  (Top.joinedOk _ (Env.good hE).1 σ h.reach s ho.held.joined).2.1 ho.kind
theorem reads' : pub.vals.map (·.1) = (E.c ω).circ.reads s ((E.c ω).shape .none s 1 pub.deal) .give := by
  rw [ho.reads, c_circ, reads_eq, if_neg ho.kind]
theorem kept (hk : k < s.chunks') (hj : j ∈ s.positions') (y : Fin 3584) :
    ∃ w, (E.p.counts.kept s pub.vals)[E.p.counts.bitNo s k j y]? = some w := by
  have hm := (Plan.allowed_of_runs (c_fits E ω) ho.runs).2.1
  simp only [Plan.mayRun, if_neg ho.kind, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_or, Plan.bitsPass,
    Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨_, List.getElem?_eq_getElem (by
    have := Plan.bitNo_lt (z := E.p.counts) hk hj y.2
    unfold Plan.Sizes.nbits at this
    omega)⟩
theorem bit (hE : E.Fit) (hk : k < s.chunks') (hj : j ∈ s.positions') (y : Fin 3584) :
    bitAt E.p s pub.vals k j (E.val ω s pub.deal) y = 0 ∨ bitAt E.p s pub.vals k j (E.val ω s pub.deal) y = 1 := by
  have hb := (Env.good (ω := ω) hE).2 s _ _ _ ho.reads' ho.right ho.runs j hj
  simp only [binaryOpenings, Ctx.newShare, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq] at hb
  have e := congrFun (hb _ ⟨k, hk, rfl⟩) y
  rw [opening_eq (c_circ E ω), Pi.mul_apply, vec, ← map_mul, nth, dif_pos y.2] at e
  have e2 := (algebraMap Fq L).injective e
  change bitAt E.p s pub.vals k j (E.val ω s pub.deal) y * bitAt E.p s pub.vals k j (E.val ω s pub.deal) y =
    bitAt E.p s pub.vals k j (E.val ω s pub.deal) y at e2
  generalize bitAt E.p s pub.vals k j (E.val ω s pub.deal) y = b at e2 ⊢
  exact (mul_eq_zero.1 (show b * (b - 1) = 0 by linear_combination e2)).imp id sub_eq_zero.1
end OutAt
variable (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (ho : OutAt E ω σ s pub)
include hE h hn ho
theorem chunk_of (hc : comsOf σ s = some pub') (y : Fin 3584) :
    E.p.sc ((E.chunk ω s pub' k j).2 y) = bitAt E.p s pub.vals k j (E.val ω s pub.deal) y := by
  obtain ⟨e1, e2⟩ := ho.coms _ hc
  rw [Env.chunk, (outAt hE h hn (.inr rfl) (comsOf_had hc)).shape, e1, e2, opening_eq (c_circ E ω), vec, sc_alg, nth,
    dif_pos y.2]
  rfl
variable {x' : Wire → V L} (hm : Moves E ω (E.one ω σ ms) s pub.deal x')
  (hms : ∀ j k, (s, j, k) ∈ ms → j ∈ s.positions' ∧ k < s.chunks' ∧ (s.party' j).any (!E.p.cor ·))
  (hk : k < s.chunks') (hj : j ∈ s.positions')
include hm hms hk hj
theorem bit_move (y : Fin 3584) : bitAt E.p s pub.vals k j (ownAt E.p ((E.c ω).shape .none s 1 pub.deal) x') y =
    match ms.idxOf? (s, j, k), comsOf σ s with
    | some n, some _ => bits (ω.ρ n) y
    | _, _ => bitAt E.p s pub.vals k j (E.val ω s pub.deal) y := by
  obtain ⟨w, hw⟩ := ho.kept hk hj y
  have hb := ho.bit hE hk hj y
  have key : E.sign ω σ ms s w.2 = if ∃ n, ms.idxOf? (s, j, k) = some n ∧ (comsOf σ s).isSome ∧
      bitAt E.p s pub.vals k j (E.val ω s pub.deal) y ≠ bits (ω.ρ n) y then -1 else 1 := by
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨pub', j', k', n, y', h1, h2, h3, h4⟩
      obtain ⟨w', h5, h6⟩ := Option.map_eq_some_iff.1 h3
      obtain ⟨m1, m2, -⟩ := hms j' k' (List.isSome_idxOf?.1 (by rw [h2]; rfl))
      rw [(ho.coms _ h1).2] at h5
      obtain ⟨rfl, rfl, e⟩ := Plan.bits_once hk m2 hj m1 y.2 y'.2 hw h5 h6.symm
      obtain rfl : y = y' := Fin.ext e
      exact ⟨n, h2, by rw [h1]; rfl, by rwa [chunk_of hE h hn ho h1] at h4⟩
    · rintro ⟨n, h1, h2, h3⟩
      obtain ⟨pub', hc⟩ := Option.isSome_iff_exists.1 h2
      exact ⟨pub', j, k, n, y, hc, h1, by rw [(ho.coms _ hc).2, hw]; rfl, by rwa [chunk_of hE h hn ho hc]⟩
  have e : bitAt E.p s pub.vals k j (ownAt E.p ((E.c ω).shape .none s 1 pub.deal) x') y =
      E.sign ω σ ms s w.2 * (bitAt E.p s pub.vals k j (E.val ω s pub.deal) y - 2⁻¹) + 2⁻¹ := by
    simp only [bitAt, hw, Option.map_some, Option.getD_some, hm.bit ho.kind (Plan.kept_lt hw)]
    ring
  rw [e, key]
  generalize bitAt E.p s pub.vals k j (E.val ω s pub.deal) y = b at hb ⊢
  have h2 := half_half
  cases ms.idxOf? (s, j, k) with
  | none => simp
  | some n =>
    cases comsOf σ s with
    | none => simp
    | some pub' =>
      simp only [Option.some.injEq, Option.isSome_some, true_and, exists_eq_left', bits]
      rcases hb with rfl | rfl <;> cases ω.ρ n y <;> simp <;> linear_combination h2
theorem opening_move : ((E.c ω).newChunk s ((E.c ω).shape .none s 1 pub.deal) pub.vals x' k j).2 =
    ((E.c ω).newChunk s ((E.c ω).shape .none s 1 pub.deal) pub.vals (E.now ω s pub.deal) k j).2 + (E.out ω σ ms s j k).2 := by
  rw [opening_eq (c_circ E ω), opening_eq (c_circ E ω)]
  simp only [bit_move hE h hn ho hm hms hk hj]
  unfold Env.out
  cases hi : ms.idxOf? (s, j, k) with
  | none => split_ifs <;> exact (add_zero _).symm
  | some n =>
    cases hc : comsOf σ s with
    | none => split_ifs <;> exact (add_zero _).symm
    | some pub' =>
      rw [if_pos ⟨ho.kind, (hms j k (List.isSome_idxOf?.1 (by rw [hi]; rfl))).2.2⟩]
      simp only [chunk_of hE h hn ho hc, vec_add]
      exact congrArg vec (funext fun y => (add_sub_cancel (bitAt E.p s pub.vals k j (E.val ω s pub.deal) y) _).symm)
omit hms in
theorem share_move {pt} (hx : x' = (E.c ω).wires .none s ⟨[pub.deal], [], none, []⟩ pt) :
    ((E.c ω).newChunk s ((E.c ω).shape .none s 1 pub.deal) pub.vals x' k j).1 =
      ((E.c ω).newChunk s ((E.c ω).shape .none s 1 pub.deal) pub.vals (E.now ω s pub.deal) k j).1 + (E.out ω σ ms s j k).1 := by
  obtain ⟨h1, h2⟩ := coefs_spec (k := k) hE h hn (ho.target hE h)
  have hc (g : ℕ) (hg : g ∈ List.range' 1 s.d') : x' ((E.c ω).coefWire s ((E.c ω).shape .none s 1 pub.deal) k g) =
      E.now ω s pub.deal ((E.c ω).coefWire s ((E.c ω).shape .none s 1 pub.deal) k g) + vec (E.coefs ω σ s k g) := by
    have hg := List.mem_range'_1.1 hg
    rw [hx, coef_eq (c_circ E ω), ← hx, Env.now, coef_eq (c_circ E ω), coefAt, coefAt, vec_add]
    refine congrArg vec (funext fun i => ?_)
    rw [Pi.add_apply]
    split_ifs with hi
    · rw [hm.own _ (by have := (coef_lt (E := E) hk hg.1 (by omega) hi).2; rw [one_own_eq ho.kind]; omega),
        own_coef ho.kind hk hg.1 (by omega) hi]
      rfl
    · rw [h1 g i (by omega), add_zero]
  rw [out_share hE h (ho.target hE h) ho.kind hj, ← h2 j]
  simp only [Ctx.newChunk]
  rw [newVal_move hE h hn ho hm hk, List.map_congr_left fun g hg => congrArg (_ * ·) (hc g hg)]
  simp only [mul_add, List.sum_map_add]
  abel
end Gyre.Async.Coupling
