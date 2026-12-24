import NistP.Models.P521Ifma512.Mul
import NistP.Models.Link.Undecided
/-!
# P-521, IFMA on 512-bit registers: `[a]G + [b]P` for public data

The windows and the ladder of `[k]P` run on `k = b / 256 mod n`.  Their result starts Horner's rule over the eight lanes of
the comb for `[a]G`.  The last addition of the ladder and the steps of Horner's rule may be exceptional; then `Z = 0`.
`P521Ifma512Net` has an example with `Z ≠ 0`.
-/
namespace NistP.Models.Vartime.P521Ifma512
open NistP.Link NistP.Sched NistP.Arith.Net NistP.Models.P521Ifma512

variable {C : Curve} {I : Interp C.Point C.F} {x : Nat}

/-- The last addition of the ladder, which is right if its denominator is not zero. -/
def lastSum : Link.Spec :=
  { Specs.madd_ready_last_frame.spec with
    forbid := []
    post := [{ rep := condId Id.jacN, pt := [(1, 0), (1, 1)]
               args := [.mul (.smul 3 (.var 11)) (.var 7), .smul 12 (.var 9), .smul 144 (.var 10),
                 .mul (.smul 3 (.var 11)) (.var 7)] }] }

theorem apart {U n B G z x₂ y₂ F t X Y c : C.F} {R T : C.Point} (ht : 3 * t = 1) (hR : Rep.readySq R U n B G (z * F))
    (hT : Rep.jacN T (x₂ * t) (2 * y₂ * t) F)
    (e : Formulas.madd_ready_last_frame.prog.eval [U, n, B, G, z, x₂, y₂] = [X, Y, c]) (hc : c ≠ 0) :
    R - T ≠ 0 ∧ R + T ≠ 0 := by
  have h : x₂ * z ^ 2 - 4 * (B - U) ≠ 0 := by
    refine Formulas.madd_ready_last_frame.lines e ?_
    intro _ _ _ _ _ _ _ _ _ _ e1 e2 e3 _ _ _ _ _ _ _ e4
    rw [e4, e3, e2, e1] at hc
    exact right_ne_zero_of_mul hc
  obtain ⟨u, w, p, hz, -, e1, -⟩ := hR
  obtain ⟨u', w', q, -, e2, -⟩ := hT
  have : u ≠ u' := by
    rintro rfl
    exact h (by linear_combination 3 * z ^ 2 * e2 - e1 - x₂ * z ^ 2 * ht)
  exact ⟨fun h => this (IsAff.unique p (sub_eq_zero.1 h ▸ q)).1, fun h => this (IsAff.unique p (eq_neg_of_add_eq_zero_left h ▸ IsAff.neg q)).1⟩

theorem lastSum_sound (he : Has I (E.eq C) := by rfl) (hr : Has I (E.readySq C) := by rfl)
    (hj : Has I (E.jacN C) := by rfl) (hc : Has I (E.cond (E.jacN C)) := by rfl) :
    lastSum.Sound I x fun a b => Formulas.madd_ready_last_frame.prog.eval a = b := by
  intro a g b P y ha hg hb hP hy hR hpre _
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 (hc.intro rfl rfl fun hz => ?_)⟩
  obtain ⟨h, hh, q⟩ := Specs.madd_ready_last_frame.sound C I x he hr hj a g b P y ha hg hb hP hy hR hpre (by
    obtain ⟨R, T, rfl⟩ := List.length_eq_two.1 hP
    obtain ⟨F, t, rfl⟩ := List.length_eq_two.1 hg
    obtain ⟨X, Y, c, eb⟩ := List.length_eq_three.1 hb
    obtain ⟨U, n, B, G, z, x₂, y₂, _, ea⟩ := list_eight (l := a ++ [0]) (by rw [List.length_append, ha]; rfl)
    obtain ⟨ea, -⟩ := List.append_inj' (t₂ := [_]) (s₂ := [U, n, B, G, z, x₂, y₂]) ea rfl
    rw [ea, eb] at hR hz
    rw [ea] at hpre
    obtain ⟨p0, p1, p2⟩ := List.forall_iff_forall_mem.2 hpre
    have q0 : ((3 : ℤ) : C.F) * t = ((1 : ℤ) : C.F) := he.elim p0 rfl rfl
    have q1 : Rep.readySq ((1 : ℤ) • R + 0) U n B G (z * F) := hr.elim p1 rfl rfl
    have q2 : Rep.jacN ((1 : ℤ) • T + 0) (x₂ * t) (((2 : ℤ) : C.F) * y₂ * t) F := hj.elim p2 rfl rfl
    have hz : ((3 : ℤ) : C.F) * c * F ≠ 0 := hz
    simp only [one_smul, add_zero, Int.cast_ofNat, Int.cast_one] at q0 q1 q2
    have := apart q0 q1 q2 hR (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
    exact List.forall_iff_forall_mem.1 ⟨by simpa [Sched.Lin.eval, sub_eq_add_neg] using this.1,
      by simpa [Sched.Lin.eval] using this.2⟩)
  obtain rfl := List.length_eq_zero_iff.1 hh
  exact hj.elim (q _ (List.mem_singleton_self _)) rfl rfl

/-- A stage that turns the number `i` into the number `j`. -/
def renumber (i j : Nat) : Link.Spec :=
  { nArg := 1, nOut := 1, pre := [{ rep := i, args := [.var 0] }], post := [{ rep := j, args := [.var 1] }] }

theorem renumber_sound {i j b k : Nat} {R : List C.F → List C.F → Prop} (hR : ∀ o, R [(b : C.F)] [o] → o = (k : C.F))
    (hb : Has I (E.number C i b) := by rfl) (hk : Has I (E.number C j k) := by rfl) : (renumber i j).Sound I x R := by
  intro a g o P y ha hg ho _ _ hab hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain ⟨o, rfl⟩ := List.length_eq_one_iff.1 ho
  obtain rfl : u = b := hb.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  obtain rfl := hR o hab
  exact ⟨[], rfl, List.forall_iff_forall_mem.1 (hk.intro rfl rfl rfl)⟩

/-- The lanes, four elements each, from the highest on. -/
def downward {α : Type} (f : Nat → α) : List α :=
  (List.range 8).reverse.flatMap fun j => [f (4 * j), f (4 * j + 1), f (4 * j + 2), f (4 * j + 3)]

def combSpec (id : Nat) : Link.Spec :=
  { nArg := 1, nOut := 32, pre := [{ rep := 28, args := [.var 0] }]
    post := [{ rep := id, args := downward fun i => .var (i + 1) }] }

/-- The eight lanes hold points whose sum with the weights `2 ^ j` is `B`, as far as their denominators are not zero. -/
def Lanes (B : C.Point) (b : List C.F) : Prop := ∀ H, Horner (downward (b.getD · 0)) H (2 ^ 8 • H + B)

theorem Lanes.of {B : C.Point} {b : List C.F} {A : Nat → C.Point}
    (h : ∀ j < 8, Rep.xyzz (A j) (b.getD (4 * j) 0) (b.getD (4 * j + 1) 0) (b.getD (4 * j + 2) 0) (b.getD (4 * j + 3) 0))
    (e : ∑ j ∈ Finset.range 8, 2 ^ j • A j = B) : Lanes B b := fun H => e ▸ horner_of_sum A (b.getD · 0) 8 h H

theorem combSpec_sound {id a : Nat} {B : C.Point} {R : List C.F → List C.F → Prop} (hR : ∀ o, R [(a : C.F)] o → Lanes B o)
    (ha : Has I (E.number C 28 a) := by rfl) (hl : Has I { E.lanes 8 B with id := id } := by rfl) :
    (combSpec id).Sound I x R := by
  intro u g o P y hu hg _ _ _ hab hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain rfl : u = a := ha.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 (hl.intro (Q' := 0) (l' := downward (o.getD · 0)) rfl ?_ fun H => ?_)⟩
  · simp [downward, List.map_flatMap, Expr.eval]
  · rw [add_zero]; exact hR o hab H

/-- The numbers of the stages that `[k]P` does not have. -/
structure Ids where
  div : Nat
  comb : Nat
  join : Nat

/-- Rules 51 to 65, after those of `[k]P`. -/
def mul2Rules (s : Ids) (τ : Bool) : List Rule :=
  mulRules τ ++ .real s.div (renumber 27 22) :: .real s.comb (combSpec 70) ::
    .virt Formulas.madd_ready_last_frame.prog lastSum :: lem (condXyzz false) :: lem (joinStart 8) :: lem joinEnd ::
    lem (condXyzz true) ::
    (List.range 8).map fun k => .virt Formulas.dadd_parabola_xyzz_18m3s.prog (joinStep k)

def mul2Entries (a b k K : Nat) : List (Entry P521) :=
  mulEntries k K ++ [E.number _ 27 b, E.number _ 28 a, E.cond (E.jacN _), E.cond (E.xyzz _), E.lanes 8 (a • P521.G),
    E.join (a • P521.G), E.result (a • P521.G)]

def mul2Script (s : Ids) (code : Code) : Script := fun i f =>
  let step := Act.try ((List.range 8).map fun k => { rule := 58 + k, max := 0, vars := at' (List.range 8) })
  if f.id = s.div then [[.use { rule := 51 }]] else if f.id = s.comb then [[.use { rule := 52 }]]
  else if f.id = s.join then
    [[.inline, step], [.inline, .try ([54, 57].map fun r => { rule := r, vars := [none, none, none] ++ at' (List.range 4) }),
      .use { rule := 55, vars := at' (List.range 4) }, step]]
  else if f.id = 14 then [[.inline, .use { rule := 48, vars := at' [0, 2, 4, 5] }, entryAct,
    .use { rule := 53, max := 0, vars := at' [0, 2, 4, 5, 1, 6, 7] }]]
  else if f.id = 15 then [[.inline]] else mulScript code i f

def linE (l : Arith.Net.Lin) : Expr := l.terms.foldr (fun e r => .add (.smul e.2 (.var e.1)) r) (.const l.c)

/-- The inputs are `a, b, x, y`. -/
def mul2Job (code : Code) : Job where
  nIn := 4
  init := [{ rep := 28, args := [.var 0] }, { rep := 27, args := [.var 1] },
    { rep := Id.jac, pt := [(1, 0)], args := [.var 2, .var 3, .const 1] }]
  first := mulJob.first
  last := [.use { rule := 56, glob := true, vars := List.replicate 4 none ++ code.res.map fun l => some (linE l) }]
  rep := 72

def mul2Cfg (s : Ids) (code : Code) (τ : Bool) : Cfg := { mulCfg code τ with rules := common ++ mul2Rules s τ ++ code.extra }

def mul2Case (s : Ids) (code : Code) (τ : Bool) : Bool :=
  (mul2Job code).accepts (mul2Cfg s code τ) (mul2Script s code) code.steps code.res 0 top [⟨0, top, 520⟩]
    (256 * sgn τ * 2) (256 * sgn τ) []

def mul2Check (s : Ids) (code : Code) : Bool := arities code && mul2Case s code false && mul2Case s code true

/-- The relations of the stages. -/
structure Mul2Stages (s : Ids) (code : Code) (R : Nat → List P521.F → List P521.F → Prop) : Prop
    extends MulStages code R where
  div : ∀ u k, u.val < P521.n → R s.div [u] [k] → k.val < P521.n ∧ 256 * k.val ≡ u.val [MOD P521.n]
  comb : ∀ u b, u.val < P521.n → R s.comb [u] b → Lanes (u.val • P521.G) b

theorem choose_spec' {k : Nat} (hk : k < params521.n) :
    (choose k).1 % 2 = 1 ∧ (choose k).1 ≤ params521.n + 18 ∧ (params521.n : ℤ) ∣ sgn (choose k).2 * (choose k).1 - k := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · decide +kernel
  · obtain ⟨h1, h2, -, -, h3⟩ := choose_spec h0 hk
    exact ⟨h1, h2, h3⟩

/-- STATUS: P-521, IFMA-512 design, variable time: if the stages meet their relations and the steps pass `mul2Check`, then for
`a, b < n` and a finite point `P` the result has `Z = 0` or is `a G + b P` in Jacobian coordinates. -/
theorem mul2_sound {s : Ids} {code : Code} {R} (h : mul2Check s code = true) (he : code.extra = [])
    (hS : Mul2Stages s code R) {a b : List P521.F} (ha : a.length = 4) (hab : Rel R code.steps code.res a b)
    (h0 : (a.getD 0 0).val < P521.n) (h1 : (a.getD 1 0).val < P521.n) {P : P521.Point}
    (hP : IsAff P (a.getD 2 0) (a.getD 3 0)) (hz : b.getD 2 0 ≠ 0) :
    Rep.jac ((a.getD 0 0).val • P521.G + (a.getD 1 0).val • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := hab
  rw [ha] at hv
  subst hv
  change (v 0).val < params521.n at h0
  change (v 1).val < params521.n at h1
  change IsAff P (v 2) (v 3) at hP
  change Rep.jac ((v 0).val • P521.G + (v 1).val • P) _ _ _
  obtain ⟨t, ht⟩ : ∃ t, 256 * t ≡ 1 [MOD params521.n] := ⟨inv params521.n 256, by decide +kernel⟩
  have hn0 : 0 < params521.n := by decide +kernel
  obtain ⟨k, hk0⟩ : ∃ k, k = (v 1).val * t % params521.n := ⟨_, rfl⟩
  have hk : k < params521.n := hk0 ▸ Nat.mod_lt _ hn0
  have hk1 : ∀ j, 256 * j ≡ (v 1).val [MOD params521.n] → j ≡ k [MOD params521.n] := fun j hj => by
    have e1 := hj.mul_right t
    have e2 := ht.mul_right j
    rw [mul_right_comm] at e1
    rw [one_mul] at e2
    exact (e2.symm.trans e1).trans (hk0 ▸ (Nat.mod_modEq ..).symm)
  have hk2 : 256 * k ≡ (v 1).val [MOD params521.n] := by
    have e1 := (Nat.mod_modEq ((v 1).val * t) params521.n).mul_left 256
    have e2 := ht.mul_left (v 1).val
    rw [mul_left_comm, ← hk0] at e1
    rw [mul_one] at e2
    exact e1.trans e2
  simp only [mul2Check, arities, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨hl, c1⟩, c2⟩ := h
  obtain ⟨k1, k2, hd⟩ := choose_spec' hk
  have hp : params521.n + 18 < P521.p := by decide +kernel
  let R' := fun id a b => R id a b ∧ ∀ e ∈ code.progs, e.1 = id → a.length = e.2.nIn
  have hS' : MulStages code R' := ⟨fun e he a b l r => hS.progs e he a b l r.1, fun u b r => hS.odd u b r.1,
    fun u b r => hS.digits u b r.1, fun a b r => hS.pick16 a b r.1, fun a b r => hS.pick2 a b r.1⟩
  have hc : mul2Case s code (choose k).2 = true := by
    cases (choose k).2
    exacts [c1, c2]
  have hr : ∀ r ∈ mul2Rules s (choose k).2, r.Sound (interp (commonEntries P521 P ++
      mul2Entries (v 0).val (v 1).val k (choose k).1)) ((choose k).1 / 2) R' := by
    refine List.forall_mem_append.2 ⟨mulRules_sound hS' (by omega) (by omega) P _, List.forall_mem_cons.2 ⟨?_,
      List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨lastSum_sound, List.forall_mem_cons.2 ⟨condXyzz_sound,
      List.forall_mem_cons.2 ⟨joinStart_sound (B := (v 0).val • P521.G), List.forall_mem_cons.2
        ⟨joinEnd_sound (B := (v 0).val • P521.G), List.forall_mem_cons.2 ⟨condXyzz_sound, fun r hr => ?_⟩⟩⟩⟩⟩⟩⟩⟩
    · refine renumber_sound (b := (v 1).val) (k := k) fun o r => ?_
      rw [ZMod.natCast_zmod_val] at r
      obtain ⟨j1, j2⟩ := hS.div _ o h1 r.1
      rw [← Nat.ModEq.eq_of_lt_of_lt (hk1 _ j2) j1 hk, ZMod.natCast_zmod_val]
    · refine combSpec_sound (id := 70) (a := (v 0).val) fun o r => ?_
      rw [ZMod.natCast_zmod_val] at r
      exact hS.comb _ o h0 r.1
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
      exact joinStep_sound (B := (v 0).val • P521.G)
  have := Job.accepts_sound (x := (choose k).1 / 2) (R := R') hc (laws _ rfl rfl rfl)
    (Code.Sound.cfg ⟨fun e he a b r => hS.progs e he a b (r.2 e he rfl) r.1, by simp [he]⟩ hr _ _)
    (fun f hf => ⟨hs f hf, fun e he hi => by simpa using (hl f hf e he).resolve_left (not_not.2 hi)⟩)
    (P521.addOrderOf_eq hP.ne_zero) hP.ne_zero
    (List.forall_iff_forall_mem.1 ⟨(ZMod.natCast_zmod_val (v 0)).symm, (ZMod.natCast_zmod_val (v 1)).symm,
      ⟨_, _, by simpa [Sched.Lin.eval] using hP, by simp [Expr.eval], by simp [Expr.eval, mul2Job],
        by simp [Expr.eval, mul2Job]⟩⟩)
    (Nat.zero_le _) (by unfold top; omega) List.not_mem_nil hz
  have e : (256 * sgn (choose k).2 * 2 * (((choose k).1 / 2 : ℕ) : ℤ) + 256 * sgn (choose k).2) • P = (v 1).val • P := by
    rw [← natCast_zsmul, P521.zsmul_eq_zsmul_iff hP.ne_zero]
    have e1 : ((choose k).1 : ℤ) = 2 * (((choose k).1 / 2 : ℕ) : ℤ) + 1 := by omega
    have e2 := (Nat.modEq_iff_dvd.1 hk2.symm).add (hd.mul_left 256)
    refine (Int.modEq_iff_dvd.2 ?_).symm
    rwa [show 256 * sgn (choose k).2 * 2 * (((choose k).1 / 2 : ℕ) : ℤ) + 256 * sgn (choose k).2 - (v 1).val =
      ((256 * k : ℕ) : ℤ) - (v 1).val + 256 * (sgn (choose k).2 * (choose k).1 - k) by
        push_cast; push_cast at e1; linear_combination -256 * sgn (choose k).2 * e1]
  rwa [e] at this

end NistP.Models.Vartime.P521Ifma512
