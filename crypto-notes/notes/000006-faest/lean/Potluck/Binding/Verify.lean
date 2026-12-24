import Potluck.Spec.Binding
import Potluck.Binding.Lists
import Potluck.Single.Count
import Potluck.Single.ForgeDefs
import Faest.Proof.VoleTables
/-! Two verifications of one signature leave a collision or a pair of polynomials that meet. -/
namespace Faest.Binding
open Prog hiding pure bind
variable {C : Ctx} {α β : Type} {R : Tag → Bool} {H : Query → C.Ans}

abbrev Quad (C : Ctx) := C.K × C.K × C.K
def quadAt (φ : Quad C) (x : C.K) : C.K := φ.1 + φ.2.1 * x + φ.2.2 * (x * x)

/-- `a₀ + a₁ X + a₂ X²`, read from an input of the last hash. -/
def quad (C : Ctx) (x : Query) : Quad C :=
  let l := x.inp.drop (3 * C.P.lam + 64)
  (⟨ofBits _ l⟩, ⟨ofBits _ (l.drop C.P.lam)⟩, ⟨ofBits _ ((l.drop C.P.lam).drop C.P.lam)⟩)

def meets (φ ψ : Quad C) (v : C.Key) : Bool :=
  φ ≠ ψ ∧ C.grindOk v = true ∧ quadAt φ (C.delta (v.setWidth _)) = quadAt ψ (C.delta (v.setWidth _))

theorem quad_z3 (t ch2 a0 mu a ctr) :
    quad C ⟨t, C.z3' ch2 (a0 :: (C.addMu mu a).toList) mu ctr⟩ = (a0, a[0] + C.mu0 mu, a[1] + C.mu1 mu) := by
  rw [show (C.addMu mu a).toList = [a[0] + C.mu0 mu, a[1] + C.mu1 mu, a[2], a[3], a[4], a[5]] from rfl]
  simp only [quad, Ctx.z3', bitsK_cons, List.append_assoc, drop_toBits_append, ofBits_toBits_append]

theorem three_points [GF.IsField C.P.lam] {φ ψ : Quad C} {x y z : C.K} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : quadAt φ x = quadAt ψ x) (hy : quadAt φ y = quadAt ψ y) (hz : quadAt φ z = quadAt ψ z) : φ = ψ := by
  obtain ⟨a, b, c⟩ := φ; obtain ⟨a', b', c'⟩ := ψ
  simp only [quadAt] at hx hy hz
  have ne {u v : C.K} (h : u ≠ v) : u + v ≠ 0 := fun e => h (GF.add_eq_zero_iff.1 e)
  have h1 : b + c * (x + y) = b' + c' * (x + y) := GF.mul_left_cancel (ne xy) (by clear ne xy xz yz hz; grind)
  have h2 : b + c * (x + z) = b' + c' * (x + z) := GF.mul_left_cancel (ne xz) (by clear ne xy xz yz hy h1; grind)
  obtain rfl : c = c' := GF.mul_left_cancel (ne yz) (by clear ne xy xz yz hx hy hz; grind)
  clear ne xy xz yz hy hz h2
  obtain rfl : b = b' := by clear hx; grind
  obtain rfl : a = a' := by grind
  rfl

theorem meets_two (hC : C.OK) (φ ψ : Quad C) : ∃ u v, ∀ w, meets φ ψ w = true → w ∈ [u, v] := by
  have := hC.field
  apply Classical.byContradiction; intro h
  have pick (u v) : ∃ w, meets φ ψ w = true ∧ w ≠ u ∧ w ≠ v :=
    Classical.byContradiction fun n => h ⟨u, v, fun w hw => Classical.byContradiction fun e => n ⟨w, hw, by simpa using e⟩⟩
  obtain ⟨x, hx, -⟩ := pick 0 0
  obtain ⟨y, hy, yx, -⟩ := pick x x
  obtain ⟨z, hz, zx, zy⟩ := pick x y
  replace hx := of_decide_eq_true hx; replace hy := of_decide_eq_true hy; replace hz := of_decide_eq_true hz
  have ne {u v} (hu : C.grindOk u = true) (hv : C.grindOk v = true) (e : u ≠ v) : C.delta (u.setWidth _) ≠ C.delta (v.setWidth _) :=
    fun d => e (Ctx.grindOk_inj hC.params hu hv (Ctx.delta_inj hC.params hC.tables d))
  exact hx.1 (three_points (ne hz.2.1 hy.2.1 zy) (ne hz.2.1 hx.2.1 zx) (ne hy.2.1 hx.2.1 yx) hz.2.2 hy.2.2 hx.2.2)

theorem halves {a b : C.Mu} (h0 : C.mu0 a = C.mu0 b) (h1 : C.mu1 a = C.mu1 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < C.P.lam
  · have := congrArg (fun x : C.K => x.val.getLsbD i) h0
    simpa only [Ctx.mu0, BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and, Nat.zero_add] using this
  · have := congrArg (fun x : C.K => x.val.getLsbD (i - C.P.lam)) h1
    simpa only [Ctx.mu1, BitVec.getLsbD_extractLsb', show i - C.P.lam < C.P.lam by omega, decide_true, Bool.true_and,
      show C.P.lam + (i - C.P.lam) = i by omega] using this

/-- The verifier's equation for `a₀` fixes the value at `Δ`, whatever the message. -/
theorem value_fixed [GF.IsField C.P.lam] (pk d Q qbar ch2 Δ) (a : Vector C.K 6) : ∃ v, ∀ mu,
    quadAt (C.owfVerify pk d Q qbar ch2 Δ (C.addMu mu a), a[0] + C.mu0 mu, a[1] + C.mu1 mu) Δ = v := by
  unfold Ctx.owfVerify; dsimp only
  generalize C.zkHash _ _ _ = z
  refine ⟨z + a[2] * Δ ^ 3 + a[3] * Δ ^ 4 + a[4] * Δ ^ 5 + a[5] * Δ ^ 6, fun mu => ?_⟩
  show z + (a[0] + C.mu0 mu) * Δ ^ 1 + (a[1] + C.mu1 mu) * Δ ^ 2 + a[2] * Δ ^ 3 + a[3] * Δ ^ 4 + a[4] * Δ ^ 5 + a[5] * Δ ^ 6
    + (a[0] + C.mu0 mu) * Δ + (a[1] + C.mu1 mu) * (Δ * Δ) = _
  grind

theorem partly_bind (p : Prog C.O α) (f : α → Prog C.O β) :
    partly R H (p.bind f) = (partly R H p).bind fun a => partly R H (f a) := lift_bind ..
theorem partly_pure (a : α) : partly R H (.pure a : Prog C.O α) = .pure a := rfl

theorem noCoin_partly {p : Prog C.O α} (h : NoCoin p) : NoCoin (partly R H p) := by
  induction p with
  | pure a => trivial
  | unif n k => exact h.elim
  | query q k ih => exact NoCoin.bind (by dsimp only; split; exact noCoin_ask _; trivial) fun a => ih a (h a)

theorem atMost_partly {P n} {p : Prog C.O α} (h : p.AtMost P n) : (partly R H p).AtMost P n :=
  AtMost.lift (fun q => by cases R q.tag; exact atMost_pure _ _; exact atMost_ask (S := C.O) q) h

variable {c : Cache C.P.M}

theorem read_hash {t x n v} (hR : R t = true) (h : evalIn c (partly R H (C.hash t x n)) = some v) :
    ∃ a, (⟨t, x⟩, a) ∈ table t c ∧ a.setWidth n = v := by
  rw [Ctx.hash, partly_bind, partly, lift_ask, ite_eq_left hR] at h
  obtain ⟨a, l, e⟩ := Ctx.evalIn_hash_eq_some.1 h
  exact ⟨a, List.mem_filter.2 ⟨mem_of_lookup l, by simp⟩, e⟩

theorem next {p : Prog C.O α} {f : α → Prog C.O β} {b} (h : evalIn c (partly R H (p.bind f)) = some b) :
    ∃ a, evalIn c (partly R H p) = some a ∧ evalIn c (partly R H (f a)) = some b :=
  evalIn_bind_eq_some.1 (partly_bind p f ▸ h)

def Both (R : Tag → Bool) (H : Query → C.Ans) (c : Cache C.P.M) (p p' : Prog C.O Bool) : Prop :=
  evalIn c (partly R H p) = some true ∧ evalIn c (partly R H p') = some true

theorem Both.step {p : Prog C.O α} {f g} (h : Both R H c (p.bind f) (p.bind g)) : ∃ a, Both R H c (f a) (g a) := by
  obtain ⟨a, e, h1⟩ := next h.1
  obtain ⟨b, e', h2⟩ := next h.2
  cases e.symm.trans e'; exact ⟨a, h1, h2⟩

theorem Both.test {b : Bool} {p p'} (h : Both R H c (if (!b) = true then .pure false else p) (if (!b) = true then .pure false else p')) :
    b = true ∧ Both R H c p p' := by
  cases b
  · cases h.1
  · exact ⟨rfl, h⟩

def related (C : Ctx) (x y : Query) : C.Key → Bool := meets (quad C x) (quad C y)

theorem trace (hC : C.OK) (h0 : R .H20 = true) (h3 : R .H23 = true) {pk msg msg' s} (hne : msg ≠ msg')
    (h : Both R H c (C.verifyBits' pk msg s) (C.verifyBits' pk msg' s)) :
    Collides (2 * C.P.lam) (table .H20 c) ∨ Paired (related C) (table .H23 c) := by
  have := hC.field
  unfold Ctx.verifyBits' at h
  cases hs : Signature.parse C.P s with
  | none => rw [hs] at h; cases h.1
  | some σ =>
  simp only [hs, Ctx.verify', bind_eq, pure_eq] at h
  obtain ⟨mu, d, l⟩ := next h.1
  obtain ⟨mu', d', r⟩ := next h.2
  by_cases e : mu = mu'
  · obtain ⟨a, ha, ea⟩ := read_hash h0 d
    obtain ⟨b, hb, eb⟩ := read_hash h0 d'
    exact .inl ⟨_, ha, _, hb, fun x => hne (Ctx.z0_inj (congrArg Query.inp x)).2, by rw [ea, eb, e]⟩
  obtain ⟨lbl, k⟩ := Both.step ⟨l, r⟩
  obtain ⟨iv, k⟩ := k.step
  obtain ⟨ok, k⟩ := k.test
  obtain ⟨uh, k⟩ := k.step
  obtain ⟨-, k⟩ := k.test
  obtain ⟨rc, k⟩ := k.step
  obtain ⟨ch1, k⟩ := k.step
  obtain ⟨ch2, k⟩ := k.step
  obtain ⟨v, hv, ev⟩ := next k.1
  obtain ⟨w, hw, ew⟩ := next k.2
  obtain rfl : v = σ.ch3 := eq_of_beq (Option.some.inj ev)
  obtain rfl : w = σ.ch3 := eq_of_beq (Option.some.inj ew)
  obtain ⟨a, ha, ea⟩ := read_hash h3 hv
  obtain ⟨b, hb, eb⟩ := read_hash h3 hw
  refine .inr ⟨_, ha, _, hb, ?_, ea.trans eb.symm⟩
  obtain ⟨z, hz⟩ := value_fixed pk σ.d rc.Q rc.qbar ch2 (C.delta (σ.ch3.setWidth _)) σ.a
  have cancel {x y u : C.K} (h : u + x = u + y) : y = x := by
    have := congrArg (u + ·) h
    simpa only [← GF.add_assoc, GF.add_self, GF.zero_add] using this.symm
  simp only [related, ea, quad_z3]
  exact decide_eq_true ⟨fun x => e (halves (cancel (congrArg (·.2.1) x)) (cancel (congrArg (·.2.2) x))), ok,
    (hz mu').trans (hz mu).symm⟩

theorem game_eq (A : Adversary C) : game C A = A.bind fun o => (C.verifyBits' o.1 o.2.1 o.2.2.2).bind fun a =>
    (C.verifyBits' o.1 o.2.2.1 o.2.2.2).bind fun b => .pure (o.2.1 != o.2.2.1 && a && b) := rfl

theorem game_atMost {A : Adversary C} {t q} (ht : t = .H20 ∨ t = .H23) (h : A.AtMost (fun x : Query => x.tag = t) q) :
    (game C A).AtMost (fun x : Query => x.tag = t) (q + 2) := by
  have one (pk msg s) : (C.verifyBits' pk msg s).AtMost (fun x : Query => x.tag = t) 1 := by
    unfold Ctx.verifyBits'; split
    · trivial
    · exact (Single.Count.verify (t := t) _ _ _).mono (by
        rcases ht with rfl | rfl <;> simp [Single.Count.costVerify, Ctx.costRec, Ctx.tg])
  rw [game_eq]
  exact AtMost.bind (m := 1 + 1) h fun o => AtMost.bind (one ..) fun _ => AtMost.map (one ..) _

theorem game_le (hC : C.OK) (h0 : R .H20 = true) (h3 : R .H23 = true) (A : Adversary C) :
    probROM (partly R H (game C A)) ≤ wp (partly R H (game C A)) [] fun r =>
      ind (Collides (2 * C.P.lam) (table .H20 r.2) ∨ Paired (related C) (table .H23 r.2)) := by
  have nc (pk msg s) : NoCoin (partly R H (C.verifyBits' pk msg s)) := noCoin_partly (by
    unfold Ctx.verifyBits'; split; trivial; exact Single.Forge.noCoin_verifyPrime _ _ _)
  rw [probROM_eq]
  simp only [game_eq, partly_bind, partly_pure, wp_bind, wp_pure]
  refine wp_mono (partly R H A) [] fun r => ?_
  refine wp_mono_on (run_evalIn (nc r.1.1 r.1.2.1 r.1.2.2.2) r.2) fun a ha => ?_
  refine wp_mono_on (All.and (run_evalIn (nc r.1.1 r.1.2.2.1 r.1.2.2.2) a.2) (run_suffix _ a.2)) fun b hb => ?_
  refine ind_mono fun h => ?_
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact trace hC h0 h3 h.1.1 ⟨(evalIn_ext hb.2.2 ha).1.trans (congrArg some h.1.2), hb.1.trans (congrArg some h.2)⟩

end Faest.Binding
