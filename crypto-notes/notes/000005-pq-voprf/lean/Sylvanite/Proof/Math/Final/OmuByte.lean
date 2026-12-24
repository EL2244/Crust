import Sylvanite.Proof.Math.Final.OmuOne
import Sylvanite.Proof.Math.Final.Guess
import Sylvanite.Proof.Math.Final.Setting
import Sylvanite.Proof.Math.Protocol.HeadlinePrf
/-! The one-key game in the classical random-oracle model. -/
open ENNReal
namespace Sylvanite
open Function Final Final.Model Suite Seeding
open Sylvanite.Comp hiding pure

/-- The factor on the assumptions. -/
abbrev Suite.OmuNums.loss {S : Suite} {r c : ℚ} {K cv : ℕ} (_ : S.OmuNums r c K cv) : ℕ := K

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
  (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)

/-- The typed forger in the terms of Spec/Bytes.lean. -/
noncomputable def byteForger (B : TypedForger (romT β)) : ByteOmuAdv (C.seeding N) Bytes Block :=
  fun pk π => Comp.subst (Q := (Empty ⊕ TQ C N) ⊕ (C.suite N).OQ)
    (R := SumR (SumR Empty.elim (TR C N)) (C.suite N).OR) toByte (B pk π)

theorem serve_byte (sk) {α} (B : (romT β).Adv (C.suite N).OQ (C.suite N).OR α) (n) :
    (flat β (serve (fun q n => liftR ((C.seeding N).omuOracle sk (.inl q) n)) B n)).subst β.lower =
      (Comp.subst (Q := (Empty ⊕ TQ C N) ⊕ (C.suite N).OQ)
        (R := SumR (SumR Empty.elim (TR C N)) (C.suite N).OR) toByte B).sim
        (onStrings β ((C.seeding N).omuOracle sk)) n := by
  induction B generalizing n with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b n)
  | query q k ih =>
    refine ((congrArg (Comp.subst _) ((congrArg _ (sim_query ..)).trans (flat_bind ..))).trans
      (subst_bind ..)).trans (Eq.trans ?_ ((congrArg (Comp.sim _ · _) (subst_query ..)).trans
        (sim_bind ..)).symm)
    refine congr (congrArg _ ?_) (funext fun o => ih o.1 o.2)
    rcases q with (e | b | q | x) | q
    · exact e.elim
    · rfl
    · exact (bind_pure' _).symm
    · exact (bind_pure' _).symm
    · exact ((congrArg _ (flat_hon ..)).trans (liftR_lower ..)).trans (bind_pure' _).symm

theorem typedOmu_byte (B : TypedForger (romT β)) :
    (romT β).run (typedOmu B) true = byteOmuAdv β (byteForger β B) := by
  have : (flat β (typedOmu B)).subst β.lower = byteOmuGame β (byteForger β B) := by
    unfold typedOmu byteOmuGame
    simp only [flat_bind, flat_hon, subst_bind, liftR_lower]
    congr 1; funext seed; congr 1; funext k
    rcases k with _ | ⟨a, sk⟩
    · rfl
    simp only [flat_bind, subst_bind, serve_byte]
    congr 1; funext o
    split_ifs
    · rw [flat_hon, liftR_lower]
    · rfl
  rw [romT_run, this, byteOmuAdv, ← pr_true_eq, Privacy.Pr_map]

/-- At most `qH` hash queries, `qE` blind evaluations and `qV` tests. -/
def Scheme.OneAdv.Bounded {Q R Leak} {M : Model Q R} (A : Scheme.OneAdv M Leak) (qH qE qV : ℕ) :
    Prop := ∀ k, Model.Hashes (A k) qH ∧ Calls (A k) Scheme.One.wEval qE ∧
      Calls (A k) Scheme.One.wCheck qV

def TypedForger.Bounded {M : Model (TQ C N) (TR C N)} (B : TypedForger M) (qH qE qV : ℕ) : Prop :=
  ∀ pk π, (B pk π).Cost (Sum.elim (Sum.elim M.cost fun _ => 1) OQ.wH) qH ∧
    Calls (B pk π) OQ.wE qE ∧ Calls (B pk π) OQ.wV qV

theorem byteForger_bounded {B : TypedForger (romT β)} {qH qE qV} (h : B.Bounded qH qE qV) :
    (byteForger β B).Bounded qH qE qV := fun pk π => by
  refine ⟨Cost.subst ?_ (h pk π).1, Cost.subst ?_ (h pk π).2.1, Cost.subst ?_ (h pk π).2.2⟩ <;>
    rintro ((e | b | q | x) | q) <;> first | exact e.elim | exact Cost.ask _

variable {M : Model (TQ C N) (TR C N)} {W : (C.suite N).Codec}

theorem qb_up {α} {c : (C.suite N).M α} {n m} (h : c.QBound n) (h' : c.Cost wKid m) :
    (liftR ((C.seeding N).lift c) : Comp (TQ C N) (TR C N) α).QBound (n + 2 * m) := by
  refine Cost.liftR (Cost.subst ?_ (h.add (h'.smul 2)))
  rintro ((_ | _ | _ | _ | _ | _) | _)
  case inl.kid => exact .query _ _ 2 fun _ => .query _ _ 1 fun _ => .query _ _ 0 fun _ => .pure ..
  all_goals exact Cost.ask _

theorem qb_recheck {cp cv} (hc : (C.suite N).cl.Costs cp cv) (k t r) :
    (liftR ((C.seeding N).lift (recheck k t r)) : Comp (TQ C N) (TR C N) Bool).QBound (cv + 1) := by
  refine (qb_up (n := 1 + cv) (m := 0) ?_ ?_).mono (by omega)
  · refine .query _ _ cv fun x => ?_
    simp only [Comp.bind]
    split
    · exact Cost.subst (fun _ => Cost.ask _) (hc.verify ..)
    · exact .pure ..
  · refine .query _ _ 0 fun x => ?_
    simp only [Comp.bind]
    split
    · exact (quiet_cl _).mono_weight wKid_le
    · exact .pure ..

theorem cached_cost {w : (M.E ⊕ TQ C N) ⊕ (C.suite N).OQ → ℕ} {v : Scheme.One → ℕ} (k pk)
    (h1 : ∀ t r i b, (alone (hon (liftR ((C.seeding N).lift (recheck k t r)))) :
      M.Adv _ (C.suite N).OR _).Cost w (v (.eval i b)))
    (h2 : ∀ t r i b, w (.inr (.eval t r)) ≤ v (.eval i b))
    (h3 : ∀ t x d i a b, w (.inr (.check t x d)) ≤ v (.check i a b)) (q c) :
    (cached W k pk q c).Cost w (v q) := by
  rcases q with ⟨i, b⟩ | ⟨i, a, b⟩ | _
  · simp only [cached]
    split
    · split
      · exact (h1 ..).map _
      · exact ((Cost.ask (w := w) _).mono (h2 ..)).map _
    · exact .pure ..
  · simp only [cached]
    split
    · exact ((Cost.ask (w := w) _).mono (h3 ..)).map _
    · exact .pure ..
  · exact .pure ..

theorem cache_bounded {cp cv} (hc : (C.suite N).cl.Costs cp cv) (t₀) {A : Scheme.OneAdv M ℕ}
    {qH qE qV} (h : A.Bounded qH qE qV) :
    (cache W t₀ A).Bounded (qH + (cv + 1) * qE + 4) qE qV := fun pk π => by
  have up {α} {c : Comp (TQ C N) (TR C N) α} {n} (h : c.QBound n) :
      (alone (hon c) : M.Adv _ (C.suite N).OR α).Cost
        (Sum.elim (Sum.elim M.cost fun _ => 1) OQ.wH) n :=
    Cost.subst (fun _ => Cost.ask ..) (cost_hon h)
  refine ⟨Cost.bind' (n := 4) (m := qH + (cv + 1) * qE) (up (qb_up (n := 2) (m := 1)
    (.query _ _ 1 fun _ => .query _ _ 0 fun _ => .pure ..)
    (.query _ _ 1 fun _ => .query _ _ 0 fun _ => .pure ..))) (fun k => Cost.map ?_ _) (by omega),
    ((Calls.alone _ _).bind fun k => (Calls.wrap (cached_cost (v := Scheme.One.wEval) k _ (fun _ _ _ _ =>
      (Calls.alone _ _).mono (Nat.zero_le _)) (fun _ _ _ _ => le_rfl) fun _ _ _ _ _ _ => le_rfl)
      (h _).2.1 _).map _).mono (by omega),
    ((Calls.alone _ _).bind fun k => (Calls.wrap (cached_cost (v := Scheme.One.wCheck) k _ (fun _ _ _ _ =>
      Calls.alone _ _) (fun _ _ _ _ => le_rfl) fun _ _ _ _ _ _ => le_rfl)
      (h _).2.2 _).map _).mono (by omega)⟩
  rw [wrap_eq]
  refine Cost.sim ?_ (Cost.add (h _).1 ((h _).2.1.smul (cv + 1))) _
  rintro (q | q) s
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.mono (cached_cost (v := fun q => (cv + 1) * q.wEval) k _
      (fun _ _ _ _ => (up (qb_recheck hc ..)).mono (by simp [Scheme.One.wEval]))
      (fun _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ => Nat.zero_le _) q s) (by simp)

namespace Setting
variable (T : Setting C N)

theorem ctFirst : CtFirst T.W := fun r => List.take_left' (Params.Ct.length_enc r.ct)

/-- The forger against the typed protocol with ideal coins. -/
noncomputable def forger (t₀ : (C.suite N).H.Tag) (A : Scheme.OneAdv T.model ℕ) : (C.suite N).OmuAdv :=
  (C.seeding N).typedOmu (raiseOmu T.β (byteForger T.β (cache T.W t₀ A)))

/-- **The link to the typed game.** -/
theorem one_le (t₀) {A : Scheme.OneAdv T.model ℕ} {qH qE qV} (h : A.Bounded qH qE qV) :
    (typed T.W (attempts T.W) T.Good).fresh.omuAdv (Scheme.one A) ≤
      (C.suite N).omuAdv (T.forger t₀ A) + (C.seeding N).keyErr T.ε (qH + (T.cv + 1) * qE + 4) ∧
    (T.forger t₀ A).Bounded (qH + (T.cv + 1) * qE + 4) qE qV :=
  have b := byteForger_bounded T.β (cache_bounded (W := T.W) T.costCl t₀ h)
  ⟨((one_le_typed T.W_ok T.ctFirst T.pointwise t₀ A).trans_eq (typedOmu_byte ..)).trans
    (byte_omu_le _ T.faithful b), typed_bounded _ b⟩

end Setting
end Final
end Sylvanite
