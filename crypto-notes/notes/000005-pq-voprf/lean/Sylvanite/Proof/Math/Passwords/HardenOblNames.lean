import Sylvanite.Spec.Passwords.HardenNames
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Passwords.HardenOblSplit
/-! The decoy secret matters only for the names of unknown accounts. -/
open ENNReal
namespace Sylvanite.Pw.Obl
open Final Final.Model Sylvanite.Comp Harden Back Privacy

theorem sim_congr_zero {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ}
    {h h' : ∀ q, σ → Comp Q' R' (R q × σ)} (e : ∀ q s, w q = 0 → h q s = h' q s) {c : Comp Q R β}
    (hc : c.Cost w 0) (s : σ) : c.sim h s = c.sim h' s := by
  induction c generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (hc.of_sample b) s)
  | query q k ih =>
    obtain ⟨h0, hk⟩ := hc.of_query
    change (h q s).bind _ = (h' q s).bind _
    rw [e q s (by omega)]
    exact congrArg _ (funext fun o => ih o.1 ((hk o.1).mono (by omega)) o.2)

theorem unveiled_linear (shape d b) : (unveiled shape d b).Linear := fun K St SK => by
  obtain ⟨R, i, s, t, j⟩ := oblivious_linear shape b K St SK
  refine ⟨R, ?_, s, t, j⟩
  cases i with
  | rand _ h => exact h d

def unveiled_costed (shape d b) (a : Price) :
    (unveiled shape d b).Costed a a.rand (Blind.cost a) (fun _ => 0) 0 where
  I _ s := s.shop.Small
  init := ⟨by simp, by simp⟩
  step q _ _ h := Back.step_cost shape b q h
  tick _ _ _ h := h

section
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {ob : O → Bytes} {Leak : Type}
  (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H} (S : Scheme Bytes H Leak)
  {X : Uc.Simulator M (ef.world ob blank) Leak} (ver : Bool) (shape : Bytes → Option Shape)
  (A : Adv M Leak Blind Blind.Ans Bool) {a c qH q qD : ℕ}
  (hX : ∀ r s, (X.step r s).Cost (Sum.elim (Sum.elim (ef.world ob blank).M.cost fun _ => 1) fun _ => 1)
    (Sum.elim (fun r => a * Sum.elim M.cost (fun _ => 1) r) (fun _ => c) r))
  (hH : Model.Hashes A qH) (hq : Calls A (Sum.elim (fun _ => 1) fun _ => 0) q)

theorem sym_same (h0 : Calls A (Sum.elim Blind.renames fun _ => 0) 0) (d) :
    sym hard S X ver shape (fun c => c) (handle (W := ef.world ob blank) false d) A =
      sym hard S X ver shape (fun c => c) (handle (W := ef.world ob blank) true d) A := by
  refine congrArg _ (sim_congr_zero ?_ h0 _)
  rintro (r | r | r) s e
  · rfl
  · simp only [symStep]
    cases n : s.1.need r with
    | none => rfl
    | some x =>
      have : x.1 = x.2 := by
        rcases r with _ | _ | ⟨_, _ | y, _⟩ | _ | _ <;> simp only [Sym.need, reduceCtorEq] at n
        split_ifs at n
        cases n
        simpa [Blind.renames] using e
      obtain ⟨x, y⟩ := x
      cases this; rfl
  · rfl

theorem hybrid_unveiled (d b) : hybrid hard S X ver (unveiled shape d b) A =
    (ef.model blank).run (from' hard S X ver shape b d A) := by
  have : hybStep hard S X ver (unveiled shape d b) = hybStep hard S X ver (oblivious shape b) := by
    funext q s; rcases q with _ | _ | _ <;> rfl
  have e : hybProg hard S X ver (unveiled shape d b) A =
      A.sim (hybStep hard S X ver (unveiled shape d b)) ({ decoy := d }, [], X.init, {}) := rfl
  rw [hybrid, e, this]; rfl

variable {L : Loss} (hL : Laws (ef.model blank) L) {lossP} (hP : CollP (ef.model blank) ob lossP)
include hX hH hq hL hP

theorem from_close (h0 : Calls A (Sum.elim Blind.renames fun _ => 0) 0) {d : Bytes} (hd : d.length = 32) :
    let T := a * qH + (2 * c + 6) * q
    Close (2 * (L.coll T + lossP T + L.search T (1 / 2 ^ num(digestBits))))
      ((ef.model blank).run (from' hard S X ver shape false d A))
      ((ef.model blank).run (from' hard S X ver shape true d A)) := by
  intro T
  have k b := (close_of_pr fun ω => pr_top hard S ver shape A ω b hd).mono
    (bad_le hL hP (from_cost hard S ver shape A hX hH hq b d))
  exact (((k false).trans (.of_eq (ε := 0) (congrArg _ (sym_same hard S ver shape A h0 d)))).trans (k true).symm).mono
    (by rw [add_zero]; exact (two_mul _).ge)

theorem unveiled_hybrid (h0 : Calls A (Sum.elim Blind.renames fun _ => 0) 0) {d : Bytes} (hd : d.length = 32) :
    let T := a * qH + (2 * c + 6) * q
    adv (hybrid hard S X ver (unveiled shape d false) A) (hybrid hard S X ver (unveiled shape d true) A) ≤
      2 * (L.coll T + lossP T + L.search T (1 / 2 ^ num(digestBits))) := by
  intro T
  rw [hybrid_unveiled, hybrid_unveiled]
  exact adv_le_of_close (from_close hard S ver shape A hX hH hq hL hP h0 hd)

variable {k₁} (hK : OneSecret (ef.model blank) k₁) (hD : Calls A (Sum.elim Blind.renames fun _ => 0) qD)
include hK hD

theorem names_hybrid : let T := a * qH + (2 * c + 6) * q
    adv (hybrid hard S X ver (oblivious shape false) A) (hybrid hard S X ver (oblivious shape true) A) ≤
      2 * (L.coll T + lossP T + L.search T (1 / 2 ^ num(digestBits)) + decoy qD (k₁ T (1 / 2 ^ 256))) := by
  intro T
  by_cases e : qD = 0
  · subst e
    rw [hybrid_from, hybrid_from, decoy, if_pos rfl, add_zero]
    exact adv_le_of_close (Close.bind_left fun d m =>
      from_close hard S ver shape A hX hH hq hL hP hD (length_bytes m))
  · have hU : Calls A (Sum.elim unknown fun _ => 0) (q + 1) := Cost.mono (Cost.mono_weight (by
      rintro (r | r | r)
      · simp
      · rcases r with _ | _ | ⟨_, _ | _, _⟩ | _ | _ <;> simp [unknown]
      · simp) hq) (Nat.le_succ q)
    have h₀ := side_split hard S ver shape A hX hH hq hU hL hP hK false
    rw [cells_eq] at h₀
    have := adv_le_of_close
      ((h₀.trans (side_split hard S ver shape A hX hH hq hU hL hP hK true).symm).mono (two_mul _).ge)
    simpa only [decoy, if_neg e, if_neg (Nat.succ_ne_zero q)] using this

end

end Sylvanite.Pw.Obl
