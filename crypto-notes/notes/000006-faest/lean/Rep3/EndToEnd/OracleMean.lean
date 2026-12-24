import Rep3.Spec.FromOrdinary
import Rep3.EndToEnd.Defs
import Potluck.BlackBox.Compose
import Faest.Proof.OwPrp
/-! A program that samples the four oracles, against the same program under each fixed hash function. -/
namespace Faest.Rep3.E2E.Oracle
open Prog hiding pure bind
open BlackBox
variable {S S' : Sig} {m : Nat} {α β σ : Type}

theorem fixing_bind (H : Hash m) (p : Prog (AndHash S m) α) (f : α → Prog (AndHash S m) β) :
    fixing H (p.bind f) = (fixing H p).bind fun a => fixing H (f a) := lift_bind ..

theorem fixing_calling (H : Hash m) (p : Prog S α) : fixing H (calling p) = p := by
  unfold fixing calling
  rw [lift_lift]
  exact (congrArg p.lift (funext fun q => bind_pure' _)).trans (lift_id p)

theorem fixing_hashing (H : Hash m) {p : Prog (RO m) α} (h : NoCoin p) : fixing (S := S) H (hashing p) = .pure (withHash H p) := by
  induction p with
  | pure a => rfl
  | unif n k => exact h.elim
  | query q k ih => exact ih _ (h _)

theorem sampling_calling (H : Hash m) (p : Prog S α) (c) : (calling p).simulate (sampling H) c = p.bind fun a => .pure (a, c) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih => exact congrArg (Prog.query q) (funext ih)

theorem simulate_noOracle (p : Prog Sig.empty α) (h : Handler S S' σ) (s) :
    (p.noOracle (S := S)).simulate h s = p.noOracle.bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

def passing (h : Handler S S' σ) : Handler (AndHash S m) (AndHash S' m) σ
  | .inl q, s => calling (h q s)
  | .inr q, s => .query (.inr q) fun a => .pure (a, s)

theorem fixing_passing (H : Hash m) (h : Handler S S' σ) (P : Prog (AndHash S m) α) (s) :
    fixing H (P.simulate (passing h) s) = (fixing H P).simulate h s := by
  induction P generalizing s with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i s)
  | query q k ih =>
    cases q with
    | inl q => simp only [simulate_query, fixing_bind, passing, fixing_calling, ih]; rfl
    | inr q => exact ih _ s

theorem sampling_passing (H : Hash m) (h : Handler S S' σ) (P : Prog (AndHash S m) α) (c s) :
    (P.simulate (sampling H) c).simulate h s =
      ((P.simulate (passing h) s).simulate (sampling H) c).bind fun r => .pure ((r.1.1, r.2), r.1.2) := by
  induction P generalizing c s with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i c s)
  | query q k ih =>
    cases q with
    | inl q =>
      simp only [simulate_query, simulate_bind, passing, sampling_calling, bind_assoc', pure_bind', ← ih]
      simp only [sampling, simulate_query, pure_eq, simulate_pure, bind_assoc', pure_bind']
    | inr q =>
      simp only [simulate_query, simulate_bind, passing, bind_assoc', pure_bind', simulate_pure, ← ih]
      simp only [sampling]
      split
      · simp only [simulate_noOracle, bind_assoc', pure_bind']
      · rfl

/-- `p` samples the oracles of a program, which is `F H` if they are fixed to `H`. -/
def Samples (H₀ : Hash m) (F : Hash m → Prog S α) (p : Prog S α) : Prop :=
  ∃ P : Prog (AndHash S m) α, (∀ H, F H = fixing (merge H₀ H) P) ∧ p = (P.simulate (sampling H₀) []).bind (.pure ·.1)

variable {H₀ : Hash m} {F : Hash m → Prog S α} {p : Prog S α}

theorem Samples.run (a : Samples H₀ F p) (h : Handler S S' σ) (s) :
    Samples H₀ (fun H => ((F H).simulate h s).bind (.pure ·.1)) ((p.simulate h s).bind (.pure ·.1)) := by
  obtain ⟨P, e, rfl⟩ := a
  refine ⟨(P.simulate (passing h) s).bind (.pure ·.1), fun H => ?_, ?_⟩
  · dsimp only; rw [e, fixing_bind, fixing_passing]; rfl
  · simp only [simulate_bind, sampling_passing, bind_assoc', pure_bind', simulate_pure]

theorem Samples.lift (a : Samples H₀ F p) (g : (q : S.Q) → Prog S' (S.R q)) : Samples H₀ (fun H => (F H).lift g) (p.lift g) := by
  simpa only [simulate_forward, bind_assoc', pure_bind', bind_pure'] using a.run (fun q (s : Unit) => (g q).bind fun r => .pure (r, s)) ()

theorem Samples.mean {F : Hash m → Prog Sig.empty Bool} {p} (a : Samples H₀ F p) : Mean (fun H => (F H).prob) p.prob := by
  obtain ⟨P, e, rfl⟩ := a
  let g : (q : (AndHash Sig.empty m).Q) → Prog (RO m) ((AndHash Sig.empty m).R q) := fun | .inl q => nomatch q | .inr q => ask (S := RO m) q
  have := mean_probMixed H₀ (P.lift g)
  simp only [probWith, probMixed, probROM, mixed, lift_lift, simulate_lift] at this
  have a (H : Hash m) : (P.lift fun q => (g q).lift (S := RO m) (S' := Sig.empty) fun q => .pure (H q)) = fixing H P :=
    congrArg P.lift (funext fun | .inl q => nomatch q | .inr q => rfl)
  have b : (fun q c => (g q).simulate (S := RO m)
      (fun q c => (if isRandom q.tag then ask (S := RO m) q else .pure (H₀ q)).simulate lazyRO c) c) = sampling H₀ := by
    funext q c
    cases q with
    | inl q => exact nomatch q
    | inr q =>
      refine (simulate_ask (S := RO m) ..).trans ?_
      simp only [sampling]
      split
      · exact (simulate_ask (S := RO m) ..).trans ((OwPrp.noOracle_lift _ ask).symm.trans (lift_id _))
      · rfl
  simpa only [a, b, e] using this

theorem Samples.atMost (a : Samples H₀ F p) {c n} (h : ∀ H, (F H).AtMost c n) : p.AtMost c n := by
  obtain ⟨P, e, rfl⟩ := a
  refine AtMost.map ?_ _
  simp only [e] at h
  suffices ∀ t : Cache m, (∀ H : Hash m, (fixing (merge H₀ fun q => (t.lookup q).getD (H q)) P).AtMost c n) →
      (P.simulate (sampling H₀) t).AtMost c n from this [] h
  clear h e
  induction P generalizing n with
  | pure a => exact fun _ _ => trivial
  | unif j k ih => exact fun t h i => ih i t fun H => h H i
  | query q k ih =>
    intro t h
    cases q with
    | inl q =>
      exact atMost_query.2 ⟨(atMost_query.1 (h fun _ => 0)).1, fun r => ih r t fun H => (atMost_query.1 (h H)).2 r⟩
    | inr q =>
      have h' (H : Hash m) : (fixing (merge H₀ fun q => (t.lookup q).getD (H q)) (k (merge H₀ (fun q => (t.lookup q).getD (H q)) q))).AtMost c n := h H
      simp only [simulate_query, sampling]
      split
      next r =>
        unfold lazyRO
        split
        next a l => exact ih a t fun H => by simpa only [merge, r, l, ite_true, Option.getD_some] using h' H
        next l =>
          refine fun i => ih _ _ fun H => ?_
          generalize BitVec.ofNat m i.val = a
          have := h' fun x => if x = q then a else H x
          have e : (fun x => (t.lookup x).getD (if x = q then a else H x)) = fun x => (List.lookup x ((q, a) :: t)).getD (H x) := by
            funext x
            by_cases e : x = q
            · simp [e, l]
            · rw [lookup_cons_ne e, ite_eq_right e]
          rw [e] at this
          simpa [merge, r] using this
      next r => exact ih _ t fun H => by simpa only [merge, r, Bool.false_eq_true, ite_false] using h' H

end Faest.Rep3.E2E.Oracle
