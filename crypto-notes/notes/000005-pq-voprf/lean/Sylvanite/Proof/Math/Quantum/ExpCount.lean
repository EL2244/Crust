import Sylvanite.Proof.Math.Quantum.ExpCost
import Sylvanite.Proof.Math.Quantum.SeekClaims
import Sylvanite.Spec.Final.QClaimsRedPrf
/-! The resources of the two searches for the named adversaries. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Seeding
open Quantum hiding hon
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}
  {E : (C.suite N).cl.Thin} {u : ℕ} {M : Reg Bytes} {α : Type} {d : (C.suite N).ServerKey}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}

namespace QPrf
/-- Prices under which reads through `ρ` and of the tables are free. -/
theorem Prices.free {v : EX T E u M → ℕ} {st b s} (h₁ : ∀ x, v (.inr (.inl (.inl x))) = st x)
    (h₂ : ∀ x, v (.inr (.inl (.inr x))) = 0) (h₃ : ∀ x, v (.inl (.ap x)) = 0)
    (h₄ : ∀ x, v (.inl (.peek x)) = 0) (h₅ : ∀ g, v (.inl (.meas g)) = b)
    (h₆ : ∀ y, v (.inr (.inr y)) = s)
    (h : ∀ q, (ρ q).Cost st 0) : Prices ρ v st (fun _ => 0) 0 b s 0 0 :=
  ⟨h₁, h₂, h₃, h₄, h₅, h₆, h, fun _ _ _ => Cost.zero _, fun _ _ _ => .inl (Cost.zero _)⟩

theorem exp_counts {J : Maker C N} {y} (hJ : J.Calls u y) {sz iH cv ca m} (z : SizesR E ρ sz iH cv ca) (hs : ∀ q, sz q ≤ m) (h1 : 1 ≤ m)
    {A : RestS T M α} {qH qU qE qV} (hA : ∀ l, SlimBound (A l) qH qU qE qV) (two n) [NeZero n] (k) :
    CountsM T (expG (u := u) T E ρ d J A two n k) qH (y * m +
      ((m + 4) * qH + (m + (cv + ca) + 7) * qE + 2 * qV + 3)) (qE + 1) (qE * P.nMain + (P.nChk + 1)) := by
  have e := fun l => (hA l).eval
  refine ⟨(cost_expS hJ (Prices.free (st := fun _ => 0) (b := 0) (s := 0) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => Cost.zero _)
      (o := fun | .query _ => 1 | _ => 0) (fun _ => le_rfl) (fun _ _ => le_rfl) (m := 0) (fun _ => le_rfl)
      (fun l => (hA l).hash.mono_weight ?_) e two n k).mono (by simp),
    (cost_expS hJ (st := fun _ => 1) (a := 1) (b := 1) (s := 0) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, z.read,
      fun x K π => (z.verify x K π).mono_weight fun q => max_le (z.pos _) le_rfl, z.aux⟩
      (o := fun | .query _ => 1 | _ => 0) (fun _ => le_rfl) (fun _ _ => le_rfl) hs
      (fun l => (Cost.add (Cost.add (Cost.smul (m + 4) (hA l).hash)
        (Cost.smul (m + (cv + ca) + 7) (hA l).eval)) (Cost.smul 2 (hA l).value)).mono_weight ?_)
      e two n k).mono (by simp),
    (cost_expS hJ (Prices.free (st := fun _ => 0) (b := 1) (s := 0) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => Cost.zero _)
      (o := fun _ => 0) (fun _ => le_rfl) (fun _ _ => le_rfl) (m := 0) (fun _ => le_rfl)
      (fun l => Cost.mono_weight (h := e l) ?_) e two n k).mono (by simp),
    (cost_expS hJ (Prices.free (st := fun _ => 0) (b := 0) (s := 1) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => Cost.zero _)
      (o := fun _ => 0) (fun _ => le_rfl) (fun _ _ => le_rfl) (m := 0) (fun _ => le_rfl) (l := 0)
      (fun l => (Cost.zero _).mono_weight ?_) e two n k).mono (by simp [mul_comm])⟩
  · rintro (((_ | _) | _ | _) | q)
    iterate 2 exact le_rfl
    iterate 2 exact Nat.zero_le _
    cases q <;> exact Nat.zero_le _
  · rintro (((_ | _) | _ | q) | q)
    · exact Nat.zero_le _
    · show 1 ≤ (m + 4) * 1 + _ + _; omega
    · show 1 + 4 * 1 ≤ (m + 4) * 1 + _ + _; omega
    · have := hs q; show sz q + 4 * 1 ≤ (m + 4) * 1 + _ + _; omega
    · cases q
      case eval => show m + 4 * 1 + (cv + ca + 1) + 1 * 2 ≤ _ * 0 + _ * 1 + _ * 0; omega
      case value => show 1 * 2 ≤ _ * 0 + _ * 0 + 2 * 1; omega
      all_goals exact Nat.zero_le _
  · rintro ((_ | _ | _) | q)
    iterate 3 exact Nat.zero_le _
    cases q <;> first | exact le_rfl | exact Nat.zero_le _
  · rintro ((_ | _ | _) | q)
    iterate 3 exact le_rfl
    cases q <;> exact le_rfl

/-- If `ρ` asks no string of weight `v`, the searches ask those of the adversary only. -/
theorem expS_strings {J : Maker C N} {y} (hJ : J.Calls u y) {v : Bytes → ℕ} (hρ : ∀ q, (ρ q).Cost v 0) {A : RestS T M α} {l qE}
    {p : Instr M.W → ℕ} {a : ℕ} (hA : ∀ k, Cost (fun
      | .inl (.inl (.act I)) => p I | .inl (.inl (.query _)) => a | .inl (.inr (.inl b)) => v b
      | _ => 0) (A k) l)
    (hE : ∀ k, Calls (A k) Srv.wEval qE) (two n) [NeZero n] (k) :
    (expG (u := u) T E ρ d J A two n k).Cost
      (fun | .inl (.act I) => p I | .inl (.query _) => a | .inr (.inl (.inl b)) => v b | _ => 0)
      (l + p (Instr.readOut M.W)) := by
  refine (cost_expS hJ (Prices.free (b := 0) (s := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hρ) (o := fun | .act I => p I | _ => a) (fun _ => le_rfl)
    (fun _ _ => le_rfl) (m := 0) (fun _ => le_rfl) (fun k => (hA k).mono_weight ?_) hE two n k).mono (by simp)
  rintro (((_ | _) | _ | _) | q)
  iterate 4 exact le_rfl
  cases q <;> exact le_rfl
end QPrf

theorem Thin.FrugalM.ops {U : Thin C N} {π J G RG β} {B : RestS T M α} {A : (Qrom M).Adv G RG β} {V o e o'}
    (h : U.FrugalM T π J u B A V o e) (h' : ∀ two (m : ℕ+) k {s t},
      CountsM T (expG (u := u) T U.E U.read (standIn π) J B two m k) V o s t →
      CountsM T (expG (u := u) T U.E U.read (standIn π) J B two m k) V o' s t) : U.FrugalM T π J u B A V o' e :=
  { h with counts := fun two m k => h' two m k (h.counts two m k) }

namespace Setting.PrfKit
variable {κ : T.PrfKit} {Y c pub} {K b : ℕ} [Nonempty (Fin (C.suite N).P.m)]
  (h : κ.Ready ρ E Y c pub K b)
include h

theorem Ready.frugalM {G RG β} {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} {A : (Qrom M).Adv G RG β}
    {qH qU qE qF qV qS qN V} (hB : SrvBound B qH (u + 1) qU qE qF qV qS qN)
    (w : qH + 2 ^ 43 * u + 2 ^ 11 * qE + 2 ^ 4 * (qF + qV) + 2 ^ 39 * qS + 2 ^ 5 * qN + 1 ≤ V)
    (ho : ∀ p v n, Owns p v A n → Owns (M := T.qmodel M) p (onStr v) B n) :
    (T.thin ρ E Y c pub).FrugalM T κ.π (.plain T) u (T.restS B) A V (2 ^ 33 * V) qE := by
  obtain ⟨_, cr, z, z₁, z₂⟩ := h.sizes
  have s := h.outer.slimBoundS hB
  refine ⟨h.key.starts, fun two m k => ?_, fun p v a n hn two m k => (expS_strings (Maker.calls_plain T u) (fun q => (h.plain q).odd v) (p := p) (a := a)
    (fun l => (owns_restS (ho (fun | .act I => p I | _ => a)
      (fun b => if Used b then 0 else v b) n (hn.mono_weight ?_)) l).mono_weight ?_) (fun l => (s l).eval) two m k).mono_weight ?_⟩
  · have m' := Nat.mul_le_mul_right qS h.outer.cores.main.2
    have k' := Nat.mul_le_mul_left u h.make
    have r := Nat.mul_le_mul_right qE z₂
    obtain ⟨a₁, a₂, a₃, a₄⟩ := exp_counts (u := u) (d := standIn κ.π) (Maker.calls_plain T u) z z₁ (by norm_num) s two m k
    refine ⟨a₁.mono (by omega), a₂.mono ?_, a₃, a₄⟩
    simp only [Nat.add_mul _ _ qE]
    omega
  · rintro (((_ | _) | _) | _) <;> exact le_rfl
  · rintro (((_ | _) | _ | _) | _) <;> exact le_rfl
  · rintro ((_ | _ | _ | _ | _) | (_ | _) | _) <;> exact le_rfl

variable {Leak : Type} (f : ℕ → Leak) {n : Count} {V : ℕ}

theorem Ready.frugalM_prf {A : (Qrom M).Adv Srv (Srv.Ans Leak) α} (a : AtServers A n)
    (hu : n.key = u + 1) (w : n.work + 2 ^ 11 * n.session ≤ V) : (T.thin ρ E Y c pub).FrugalM T κ.π
      (.plain T) u (T.restS (upA T.β.lower askStr (seeing (Srv.relabel f) A))) A V (2 ^ 33 * V) n.eval :=
  h.frugalM (hu ▸ AtServers.qbound (a.seeing (Srv.relabel f)) _) (by simp only [Count.work] at w; omega)
    fun _ _ _ o => (o.seeing _).upA

theorem Ready.frugalM_pw {A : (Qrom M).Adv Pw (Pw.Ans Leak) Bytes} {g p}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (hu : n.key = u + 1) (hl : Calls A (Pw.wLoose g p) 0)
    (w : n.work + 2 ^ 11 * n.session ≤ V) : (T.thin ρ E Y c pub).FrugalM T κ.π
      (.plain T) u (T.restS (pwPlain T.sim g (upA T.β.lower askStr (seeing (Pw.relabel f) A)))) A V (2 ^ 33 * V) n.eval := by
  obtain ⟨cF, hF, hC⟩ := h.outer.cores.costs
  have n4 := Nat.mul_le_mul_right n.finish hF
  rw [pwPlain_eq (M := T.qmodel M) (p := p) _ (.upA (hl.seeing _))]
  exact h.frugalM (hu ▸ pwPrf_bound hC (Setting.Outer.pwBound (T := T) (a.seeing (Pw.relabel f))) g p)
    (by simp only [Count.work] at w; omega) fun _ _ _ o => owns_pwPrf (o.seeing _).upA g p
end Setting.PrfKit
end Sylvanite.Final
