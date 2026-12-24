import Adaptive.ManyTSim
import Adaptive.ManyTDef
import Adaptive.ManyTop
import Adaptive.TTop
/-! From refinement to the strong form with a clock. -/
namespace Threshold.Moulin.Adaptive
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG E2E.PM E2E.Fig Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size} {ν : Nat} {γ : Rat} {C : Clock}

noncomputable def endMT (code : Entry → Lang.Proc) (C : Clock) (y : Bytes → Bytes → Bytes → Orc (Option Bool))
    (ok : Many → State Lang.Store Reqs → Prop) (o : Many) (s : State Lang.Store (Time × Reqs)) : Orc Bool :=
  wonG (codeMachine code) y (Calm s.1 C s.2.2.1 ∨ ¬ s.2.1.NoGood s.1) (ok o (s.1, s.2.1, s.2.2.2)) o s
theorem wonMT_eq (ok) : wonMT (codeMachine code) C Fips.verify ok = endMT code C Fips.verify ok := by
  funext o s; unfold wonMT endMT wonG; congr
theorem endMT_le {E pad Ω w T x c h0 z b gs fs u v} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (r : RelA code Rep E pad Ω w x h0 z b gs fs u v) (y : SyncA x T c) {q : Reqs} {G l ok} (hG : Meets G l ok) (o : Many)
    (hc : ¬ Coll b.1.ro → ∀ c k M, Count c (RLaunched z.U z.s k M) → Covers (x.W, w, q) k.pk M c) :
    (under Ω (onto (askE E pad) (endMT code C Orc.strict ok o (x.W, w, T, q)))).E ind ≤
      (under Ω ((AX.up (calmOrA C.model (rforgedN G) E (forgery (pack o) x.s, c) z.U z.s)).via (boxPA codec Z.k Z.r) b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  rw [calmOrA, apply_ite AX.up]
  exact many_leG hE hp r hG o hc (T, q) (pre := Calm x.W C T ∨ ¬ w.NoGood x.W) fun a n =>
    a.imp (calm_late r y.sync) fun k => borneA (r.borne n k)
attribute [local irreducible] wonG calmOrA timedA rplayA gamePA chance envLaw Orc.goodPads AX.up Orc.under in
theorem joinMT (hR : Refines code room Rep) (hB : Blind Rep) {A : AdvA (Timed XQ) Many} (h : Within Timed.cmd W A Z ν γ) {G l ok}
    (hG : Meets G l ok) (hl : l ≤ Z.n + 2) :
    chance (adaptive Timed.cmd (stepMT (codeMachine code) C)) (W, start _, {}, []) (wonMT (codeMachine code) C Fips.verify ok) A ≤
      21 / 20 * (rplayA (setupOf W) Z.cap Z.n false (fun _ _ => True) (timedA C.model (advLT code room C W A fun o x => forgery (pack o) x.s))
        (calmOrA C.model (rforgedN G)) (boxRA K codec Z.k Z.r) + ((Z.q + 2 ^ 32 * Z.n + 2 ^ 15 * (2 * Z.n) : Nat) : Rat) ^ 2 / 2 ^ 512) +
        1 / 2 ^ 278 + ((Z.q + 2 ^ 31 * Z.n + 905 * l + 57 : Nat) : Rat) / 2 ^ 528 := by
  obtain ⟨I, hI⟩ := axiomOfChoice fun y : Env × Orc.Pad × (Pt → Big) => (show ∃ I, envLaw.Supp y.1 → Orc.goodPads.Supp y.2.1 → _ from
    if c : envLaw.Supp y.1 ∧ Orc.goodPads.Supp y.2.1 then (listed (Ω := y.2.2) (L := Z.lim) hR c.1 c.2).imp fun _ a _ _ => a
    else ⟨fun _ _ _ _ _ => True, fun a b => absurd ⟨a, b⟩ c⟩)
  have k := to_timed (C := C) hR hB (hopsU K).count clocked_overMT (s₀ := ({}, [])) rfl (I := fun E pad Ω => I (E, pad, Ω))
    (fun E pad Ω a b => ⟨(hI (E, pad, Ω) a b).1, (hI (E, pad, Ω) a b).2.1 W⟩) h (endMT code C Orc.strict ok) (fun o x => forgery (pack o) x.s)
    (onlyH_calm C.model (onlyH_forgedN G)) fun E pad Ω o _ _ _ _ _ _ _ _ _ _ _ hE hp r y i =>
      endMT_le hE hp r y hG o ((hI (E, pad, Ω) hE hp).2.2 r i)
  obtain ⟨hW, -, hq, hn, h0, h1, -⟩ := h
  have m : Z.q + 2 ^ 31 * Z.n + 905 * l ≤ 2 ^ 256 := by omega
  obtain ⟨s1, s2⟩ := strict_leG (codeMachine code) _ (W, start _, ({} : Time), ([] : Reqs)) A (fun s => Calm s.1 C s.2.2.1 ∨ ¬ s.2.1.NoGood s.1)
    (fun o s => ok o (s.1, s.2.1, s.2.2.2)) (fun o s a => (hG o _ a).1) (late_budget (overMT C) code _ A hR.cost_le h0 h1 _)
  rw [wonMT_eq, stepMT_eq]
  exact arT s1 (to_ptA (overMT C) code W ({}, []) A (fun d => (hW d).1) (endMT code C Orc.strict ok) s2) (times_le m k)

attribute [local irreducible] callers koAllM sisOne succ3 envLaw in
/-- The three claims, from the terms of the store for each end. -/
theorem three_of {x} {B : RAdvA K (Key × Bytes × Bytes)} (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (hq : Z.q ≤ 2 ^ 252) (hn : Z.n ≤ 2 ^ 59)
    (J : Z.Holds 0 B) (h : ∀ G l ok, Meets G l ok → l ≤ Z.n + 2 → ∀ y, typed W Z B (rforgedN G) (boxLE K) ≤ y → Below (x ok) y (kemOf W Z B) Z 0 γ) :
    Three x (threeOf W Z B) Z ν γ := by
  refine ⟨?_, bounds_gen hq hn (parts_of (hopsA K) hW hn J End.one_ok) (by unfold Size.all; omega) (le_of_eq' (Rat.add_zero _).symm)
    (h _ _ _ meets_one (by omega)), ?_⟩
  · obtain ⟨b, ε, s, t⟩ := parts_of (hopsA K) hW hn J (ends.1 (Z.n + 1))
    have u := stTail a1025 holds1025 _ _ _ tier62 (Z.n + 1) Z.cap.blk Z.cap.kg _ _ (by simp only [Size.cap]; omega) (by omega) _ b _ ε s t
    rw [show Z.cap.blk / 8 = Z.n by simp only [Size.cap]; omega, Rat.div_def (Z.n : Rat)] at u
    refine ⟨h _ _ _ (meets_many (Z.n + 1)) (by omega) _ ?_, fun sb M v => (asksM a1025 _ _ _ _ _ b sb M v).1.mono (by unfold Size.all; omega)⟩
    rw [Rat.div_def (Z.n : Rat), show ((2 : Rat) ^ 242)⁻¹ = 2 * ((2 : Rat) ^ 243)⁻¹ by decide +kernel]
    exact arMany Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)) u
      (seeds3_le (by unfold Size.all; omega))
  · obtain ⟨b, ε, s, t⟩ := parts_of (hopsA K) hW hn J ends.2
    have v := lsum_le (u := List.range Z.cap.kg) fun j _ => t j
    rw [Skel.lsum_add, Skel.lsum_const, List.length_range] at v
    exact h _ _ _ meets_single (by omega) _ (arTwin Rat.natCast_nonneg s v (singleTail _ _ _ _ _ b)
      (sq_le (by unfold Size.all; omega)) (rest_nonneg ..) (Rat.le_trans (E2E.δ2_le ..) (seeds3_le (by unfold Size.all; omega))))
theorem strongT_of (hR : Refines code room Rep) (hB : Blind Rep) (hS : StmtStoreT K) : StrongTA code (reduceMT code room) := fun W C A z ν γ hC h =>
  have b := advLT_within (room := room) (C := C) hR.cost h fun o x => forgery (pack o) x.s
  have J : z.Holds 0 (clockedA C.model (advLT code room C W A fun o x => forgery (pack o) x.s)) := (hopTimed K C.model _ _ _ _ _ _ b).2
  have hn := h.2.2.2.1
  three_of h.1 h.2.2.1 hn J fun G l ok hG hl _ k =>
    below_gen (hopsA K).store h.2.1 J (arJ (joinMT hR hB h hG hl) (Rat.add_nonneg (by decide +kernel)
        (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) (byteLoss_le (by unfold Size.all; omega) (by unfold Size.all; omega)))
      (fun δ g => hS codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false C.model _ _ _ _ _ _ δ γ _ hC b g (by dsimp only; omega) (onlyH_forgedN G)) k
end Threshold.Moulin.Adaptive
