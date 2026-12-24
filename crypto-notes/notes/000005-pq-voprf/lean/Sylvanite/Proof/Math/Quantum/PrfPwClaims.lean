import Sylvanite.Spec.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Quantum.PrfPwNum
import Sylvanite.Proof.Math.Quantum.PrfClaims
import Sylvanite.Proof.Math.Final.Focus
import Sylvanite.Proof.Math.Final.FocusOmu
import Sylvanite.Proof.Math.Final.Secure
/-!
Lemmas for forging with all oracles and password guessing in the QROM by the search route: equalities of the password
advantages, the opening adversary `Opened` and its focus, hardness of the rest after new keys, and the slim bound on
the rest.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf
open Quantum hiding hon
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000

theorem Scheme.pwAdv_eq_only {Q R Leak} {S : Scheme Q R Leak} {M : Model Q R}
    {B : M.Adv Pw (Pw.Ans Leak) Bytes} {i} (h : Calls B (Pw.wOther i) 0) (g p) :
    S.pwAdv g p B = S.pwAdv₁ g p B := by
  have e : ∀ v : S.Victim, (∀ k ∈ v.stolen, k.1 = i) →
      (wrap S.victim B v).Ends fun o => ∀ k ∈ o.2.stolen, k.1 = i := by
    replace h : B.Cost (Sum.elim (fun _ => Nat.zero) (Pw.wOther i)) 0 := h
    generalize hn : 0 = n at h
    induction h with
    | pure => exact fun _ hv => .pure _ hv
    | sample p k n _ ih => exact fun v hv => .sample _ _ fun b => ih b hn v hv
    | query x k n _ ih =>
      intro v hv
      refine Ends.bind (P := fun o => ∀ k ∈ o.2.stolen, k.1 = i) ?_ fun o ho => ih _ (by omega) _ ho
      have a : ∀ {α β} (c : M.Adv Srv (Srv.Ans Leak) α) (f : α → β) {P : β → Prop}, (∀ a, P (f a)) →
        (f <$> c).Ends P := fun c f P h => Ends.bind' _ fun a => .pure _ (h a)
      rcases x with x | q
      · exact a _ _ fun _ => hv
      obtain ⟨pw, b, sl, cl⟩ := v
      cases q <;> cases pw <;> simp only [victim, Option.elim, Option.isSome, Bool.false_eq_true,
        if_true, if_false] <;> first | exact a _ _ fun _ => hv | exact .pure _ hv | skip
      have z : ∀ j t, Sum.elim (fun _ : M.E ⊕ Q => Nat.zero) (Pw.wOther i) (.inr (.steal j t)) = 0 → j = i :=
        fun j t e => by simpa [Pw.wOther] using e
      refine a _ _ fun _ k hk => ?_
      rcases List.mem_insert_iff.1 hk with rfl | hk
      exacts [z _ _ (Nat.eq_zero_of_add_eq_zero_right hn.symm), hv k hk]
  unfold pwAdv pwAdv₁
  congr 2
  refine bind_congr_ends (e {} (by simp)) fun o ho => ?_
  have : OneKey o.2.book o.2.stolen := fun k hk k' hk' _ _ => (ho k hk).trans (ho k' hk').symm
  refine congrArg Comp.pure (?_ : S.named g p o = S.named₁ g p o)
  simp only [named₁, this, decide_true, Bool.and_true]

theorem Scheme.pwPlain_eq {Q R Leak} {S : Scheme Q R Leak} {M : Model Q R} (X : S.ClientSim) {g p}
    {B : M.Adv Pw (Pw.Ans Leak) Bytes} (h : Calls B (Pw.wLoose g p) 0) :
    pwPlain X g B = pwPrf X g p B := by
  have e : ∀ v : X.mute.Victim, (∀ x, v.pw = some x → Guessable x.2 (g + 1) p) →
      (wrap (blankVictim X) B v).Ends fun o => ∀ x, o.2.pw = some x → Guessable x.2 (g + 1) p := by
    replace h : B.Cost (Sum.elim (fun _ => Nat.zero) (Pw.wLoose g p)) 0 := h
    generalize hn : 0 = n at h
    induction h with
    | pure => exact fun _ hv => .pure _ hv
    | sample p k n _ ih => exact fun v hv => .sample _ _ fun b => ih b hn v hv
    | query x k n _ ih =>
      intro v hv
      refine Ends.bind (P := fun o => ∀ x, o.2.pw = some x → Guessable x.2 (g + 1) p) ?_
        fun o ho => ih _ (by omega) _ ho
      have a : ∀ {α β} (c : M.Adv Srv (Srv.Ans Leak) α) (f : α → β) {P : β → Prop}, (∀ a, P (f a)) →
        (f <$> c).Ends P := fun c f P h => Ends.bind' _ fun a => .pure _ (h a)
      rcases x with x | q
      · exact a _ _ fun _ => hv
      obtain ⟨pw, b, sl, cl⟩ := v
      cases q <;> cases pw <;> simp only [blankVictim, victim, Option.elim, Option.isSome,
        Bool.false_eq_true, if_true, if_false] <;>
        first | exact a _ _ fun _ => hv | exact .pure _ hv | skip
      have z : ∀ D, Sum.elim (fun _ : M.E ⊕ Q => Nat.zero) (Pw.wLoose g p) (.inr (.enrol D)) = 0 →
        Guessable D (g + 1) p := fun D e => by simpa [Pw.wLoose] using e
      refine a _ _ ?_
      rintro _ _ ⟨⟩
      exact z _ (Nat.eq_zero_of_add_eq_zero_right hn.symm)
  refine bind_congr_ends (e {} (by simp)) fun o ho => congrArg Comp.pure (decide_eq_decide.2
    (and_congr_left' ⟨fun h => ?_, fun ⟨D, h, _⟩ => by simp [h]⟩))
  obtain ⟨⟨x, D⟩, h, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨D, h, ho _ h⟩

theorem Scheme.sim_opening {Q R Q' R' Leak σ β} {M : Model Q R} {M' : Model Q' R'}
    {h : ∀ x : (M.E ⊕ Q) ⊕ Srv, σ → M'.Adv Srv (Srv.Ans Leak) (SumR (SumR M.RE R) (Srv.Ans Leak) x × σ)}
    {s : σ} (e : ∀ g, h (.inr g) s = (·, s) <$> srv g) (u n)
    (k : _ → _ → M.Adv Srv (Srv.Ans Leak) β) :
    (opening srv u n k).sim h s = opening srv u n fun m c => (k m c).sim h s := by
  have c : ∀ g, (srv g : M.Adv Srv (Srv.Ans Leak) _).sim h s = (·, s) <$> srv g := fun g =>
    (sim_ask ..).trans (e g)
  have a : ∀ v, (keysBy (M := M) srv v).sim h s = (·, s) <$> keysBy srv v := fun v => by
    induction v with
    | zero => rfl
    | succ v ih => simp only [keysBy, sim_bind, ih, bind_map_left, sim_map, c, map_bind, Functor.map_map]
  have b : ∀ l : List ℕ, (l.mapM fun j => srv (M := M) (.corrupt j)).sim h s =
      (·, s) <$> l.mapM fun j => srv (.corrupt j) := fun l => by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.mapM_cons, sim_bind, ih, bind_map_left, c, map_bind]; rfl
  simp only [opening, sim_bind, a, b, bind_map_left]

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {α : Type}

namespace Setting

/-- The adversary makes `u` keys, corrupts all but number `n`, and corrupts no more. -/
def Opened (u n : ℕ) (D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) : Prop :=
  ∃ k, D = opening srv u n k ∧ ∀ m s, Calls (k m s) Srv.wCorrupt 0

theorem Opened.focused {u n} {D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (h : Opened u n D) :
    Focused u n (rest D) := by
  obtain ⟨k, rfl, hk⟩ := h
  have e : T.hat (opening srv u n k) = opening srv u n fun m s => T.hat (k m s) := by
    refine (congrArg (Prod.fst <$> ·) (sim_opening (M := T.qmodel M)
      (M' := qrom (TR C N) (T.regI M)) (h := viaStep (Final.apart T.β)) (fun _ => rfl) u n k)).trans ?_
    simp only [opening, map_bind]
    rfl
  intro m hm
  refine ⟨_, (congrArg (T.sch.slimRest _ _ _ · m) e).trans (slim_opening _ _ _ hm _), fun s => ?_⟩
  exact (Calls.wrap (calls_slimCall _ Srv.wCorrupt (a := 0) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    (by simp) m) (viaAdv_calls _ _ (hk _ _)) _).map _

theorem hard_rest {u} {D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (hu : Calls D Srv.wKey u) {E p}
    (h : T.sch.Hard D E p) : (tsch T).Hard (newKeys u >>= rest D) E p := by
  intro _ _ _ _ _ M' Y
  have := h M' (qviaSim _ T.β.lower (T.sch.fronting T.lst T.sim (echo T.W T.Good) u Y))
  rwa [ideal_qviaSim, ideal_fronting _ _ _ _ _ (viaAdv_calls _ _ hu)] at this

end Setting

namespace Setting.PrfKit
variable (κ : T.PrfKit)

variable [Nonempty (Fin (C.suite N).P.m)] {K b b' cc cv : ℕ} (ho : T.Outer b)
  (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv)
  (hX : ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  (eta : (C.suite N).η = Consts.cbdElt (C.suite N).P)
  {D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans ℕ) Bool} {qH u qU qE qF qV qS qN U : ℕ} {p : ℝ≥0∞}
  (hB : ∀ i, SrvBound (D i) qH (u + 1) qU qE qF qV qS qN) (hO : ∀ i, Opened (u + 1) i (D i))
  (hH : ∀ i, T.sch.Hard (D i) (· = true) p)
  (w : qH + 2 ^ 43 * (u + 1 + qU) + 2 ^ 11 * qE + 2 ^ 4 * (qF + qV) + (2 ^ 40 + 2 ^ 11) * qS
      + 2 ^ 8 * qN + 2 ^ 9 ≤ U) (hn : U ≤ 2 ^ num(digestBits))
include ho hB

omit [Nonempty (Fin (C.suite N).P.m)] in
theorem slimmed (i) : Slimmed (rest (D i)) (qH + 2 ^ 10 * qE + 3 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN)
    qE (qF + qV + P.nMain * qS) :=
  have s := Setting.Outer.slimBound (k := ⟨0, b, 0⟩) ho (hB i)
  ⟨fun m => (s m).slim, fun m => (s m).hash, fun m => (s m).eval, fun m => (s m).value⟩

end Setting.PrfKit
end Sylvanite.Final
