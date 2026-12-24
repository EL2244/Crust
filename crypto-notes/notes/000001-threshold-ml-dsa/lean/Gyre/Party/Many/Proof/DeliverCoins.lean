import Gyre.Party.Many.Proof.DeliverLaws
import Gyre.Party.Many.Proof.Eval
import Gyre.Party.Bridge.Proof.DeliverCoins
/-! # The coins of signatures: a function of the digest against fresh draws -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book)
open Gyre.Records.Typed (In Code)
export Gyre.Party.Bridge (coinKey coinKey_inj nodup_coinKey unif_redraw coupled_self)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α : Type} (gt : (x : In p (primitives p κ K)) → x.Out) (z : Ring p (primitives p κ K))

/-- A call is a signature of an honest party, or it reads no coins and leaves the log. -/
theorem call_cases (x : Service p.N (primitives p κ K) ⊕ In p (primitives p κ K)) : (∃ i m, i ∉ p.C ∧ x = .inl (.sign i m)) ∨
    ∀ b, (∀ R, fixedN gt (detSvc z R) x b = fixedN gt (tabSvc z) x b) ∧ ∀ r ∈ (fixedN gt (tabSvc z) x b).support, r.2.signed = b.signed := by
  rcases x with (⟨i, vk⟩ | ⟨i, m⟩ | _ | _ | _ | _ | ⟨l, c⟩) | x
  · refine .inr fun b => ⟨fun _ => rfl, fun r hr => ?_⟩
    cases (PMF.mem_support_pure_iff _ _).1 hr
    dsimp only; split_ifs <;> rfl
  · by_cases hi : i ∈ p.C
    · have e (b) : tabSvc z (.sign i m) b = .pure (none, b) := by
        simp only [tabSvc, realSvc, Records.service, Records.serveWith, hi, if_true]; rfl
      refine .inr fun b => ⟨fun R => ?_, fun r hr => ?_⟩
      · exact (congrArg PMF.pure (if_pos hi)).trans (e b).symm
      · have hr : r ∈ (tabSvc z (.sign i m) b).support := hr
        rw [e] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
    · exact .inl ⟨i, m, hi, rfl⟩
  iterate 4 exact .inr fun b => ⟨fun _ => rfl, fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; rfl⟩
  · refine .inr fun b => ⟨fun _ => rfl, fun r hr => ?_⟩
    change r ∈ (realSvc z.toSeeds (.decaps l c) b).support at hr
    simp only [realSvc, Records.service, Records.serveWith] at hr
    rw [KeyOnly.fixed_map] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
  · refine .inr fun b => ⟨fun _ => by cases x <;> rfl, fun r hr => ?_⟩
    cases x
    case nonce => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
    all_goals cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
theorem det_sign {i} (hi : i ∉ p.C) (R m b) : fixedN gt (detSvc z R) (.inl (.sign i m)) b =
    .pure (some (κ.sign (z.id i).2 m (R b m)), { b with signed := (i, m) :: b.signed }) := congrArg PMF.pure (if_neg hi)
theorem real_sign' {i} (hi : i ∉ p.C) (m b) : fixedN gt (tabSvc z) (.inl (.sign i m)) b = (unif Seed32).map fun r =>
    (some (κ.sign (z.id i).2 m (List.ofFn r)), { b with signed := (i, m) :: b.signed }) := real_sign hi m
theorem real_bind {β : Type} {i} (hi : i ∉ p.C) (m b) (K : _ → PMF β) : (fixedN gt (tabSvc z) (.inl (.sign i m)) b).bind K =
    (unif Seed32).bind fun r => K (some (κ.sign (z.id i).2 m (List.ofFn r)), { b with signed := (i, m) :: b.signed }) := by
  rw [real_sign' gt z hi]; exact PMF.bind_map _ _ _
/-- The log of the real service only grows. -/
theorem real_grows (c : Code p (primitives p κ K) α) (b) : ∀ r ∈ (lawWith (fixedN gt (tabSvc z)) c b).support, ∃ l, r.2.signed = l ++ b.signed :=
  lawWith_inv (Inv := fun b' : Book p.N (primitives p κ K) => ∃ l, b'.signed = l ++ b.signed) (fun x s ⟨l, hl⟩ r hr => by
    rcases call_cases gt z x with ⟨i, m, hi, rfl⟩ | h
    · rw [real_sign' gt z hi] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨(i, m) :: l, congrArg _ hl⟩
    · exact ⟨l, ((h s).2 r hr).trans hl⟩) c ⟨[], rfl⟩
theorem coins_from (b₀ : Book p.N (primitives p κ K)) (c : Code p (primitives p κ K) α) (b) (l₀) (hb : b.signed = l₀ ++ b₀.signed) (T : Seed → Option Seed32)
    (hT : ∀ k, (T k).isSome → k ∈ l₀.map fun e => coinKey e.2) :
    Coupled (fun r r' => r = r' ∨ ∃ l, r'.2.signed = l ++ b₀.signed ∧ ¬ (l.map fun e => coinKey e.2).Nodup) 1 0
      ((unif (Seed → Seed32)).bind fun F => lawWith (fixedN gt (detSvc z fun _ => coinsOf fun k => (T k).getD (F k))) c b)
      (lawWith (fixedN gt (tabSvc z)) c b) := by
  induction c generalizing b l₀ T with
  | ret a => exact (Coupled.of_eq (PMF.bind_const _ _)).mono (fun _ _ => .inl) le_rfl le_rfl
  | draw q k ih =>
    simp only [lawWith]
    rw [PMF.bind_comm]
    exact ((Coupled.refl q).bind fun a _ e => e ▸ ih a b l₀ hb T hT).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  | ask x k ih =>
    simp only [lawWith]
    rcases call_cases gt z x with ⟨i, m, hi, rfl⟩ | h
    · simp only [det_sign gt z hi, real_bind gt z hi, PMF.pure_bind]
      rcases e : T (coinKey m) with _ | v
      · rw [unif_redraw (coinKey m), PMF.bind_bind]
        refine ((Coupled.refl (unif Seed32)).bind (k₂ := 1) (ε₂ := 0) fun r _ er => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
        subst er
        have := ih (some (κ.sign (z.id i).2 m (List.ofFn r))) { b with signed := (i, m) :: b.signed } ((i, m) :: l₀) (congrArg _ hb)
          (update T (coinKey m) (some r)) fun k hk => by
            by_cases ek : k = coinKey m
            · exact ek ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hT k (by rwa [update_of_ne ek] at hk))
        rw [PMF.bind_map]
        convert this using 3 with F
        have : (fun k => (T k).getD (update F (coinKey m) r k)) = fun k => (update T (coinKey m) (some r) k).getD (F k) := funext fun k => by
          by_cases ek : k = coinKey m
          · subst ek; simp [e]
          · simp [update_of_ne ek]
        have h₂ : (coinsOf (fun k => (update T (coinKey m) (some r) k).getD (F k)) m) = List.ofFn r := by
          show List.ofFn ((update T (coinKey m) (some r) (coinKey m)).getD _) = _; simp
        simp only [comp_def, this, h₂]
      · refine Coupled.of_forall _ fun r hr _ => .inr ?_
        obtain ⟨u, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        obtain ⟨l, hl⟩ := real_grows gt z _ _ r hu
        refine ⟨l ++ (i, m) :: l₀, by rw [hl, hb]; simp, fun nd => ?_⟩
        rw [List.map_append, List.map_cons] at nd
        exact (List.nodup_cons.1 nd.of_append_right).1 (hT _ (by simp [e]))
    · simp only [(h b).1]
      rw [PMF.bind_comm]
      exact ((coupled_self _).bind fun a _ e => e.1 ▸ ih a.1 a.2 l₀ (((h b).2 a e.2).trans hb) T hT).mono (fun _ _ r => r)
        (one_mul 1).le (add_zero 0).le
/-- Coins by the digest agree with the fresh draws of the real service until a signature repeats a digest. -/
theorem coins_couple (c : Code p (primitives p κ K) α) (b) :
    Coupled (fun r r' => r = r' ∨ ∃ l, r'.2.signed = l ++ b.signed ∧ ¬ (l.map fun e => coinKey e.2).Nodup) 1 0
      ((unif (Seed → Seed32)).bind fun sign => lawWith (fixedN gt (detSvc z fun _ => coinsOf sign)) c b)
      (lawWith (fixedN gt (tabSvc z)) c b) := coins_from gt z b c b [] rfl (fun _ => none) (by simp)
theorem support_from (c : Code p (primitives p κ K) α) (b) : ∀ r ∈ (lawWith (fixedN gt (tabSvc z)) c b).support, ∃ C : ℕ → Bytes,
    ∀ C' : ℕ → Bytes, (∀ n, b.signed.length ≤ n → C' n = C n) →
      r ∈ (lawWith (fixedN gt (detSvc z fun b' _ => C' b'.signed.length)) c b).support := by
  induction c generalizing b with
  | ret a => exact fun r hr => ⟨fun _ => [], fun _ _ => hr⟩
  | draw q k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih a b r hr).imp fun C h C' e => (PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, h C' e⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨C, hC⟩ := ih a.1 a.2 r hr
    rcases call_cases gt z x with ⟨i, m, hi, rfl⟩ | h
    · rw [real_sign' gt z hi] at ha
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
      refine ⟨update C b.signed.length (List.ofFn u), fun C' e => (PMF.mem_support_bind_iff _ _ _).2 ⟨_, ?_, hC C' fun n hn => ?_⟩⟩
      · rw [det_sign gt z hi, e _ le_rfl, update_self]; exact (PMF.mem_support_pure_iff _ _).2 rfl
      · have : b.signed.length < n := hn
        rw [e n this.le, update_of_ne this.ne']
    · exact ⟨C, fun C' e => (PMF.mem_support_bind_iff _ _ _).2 ⟨a, ((h b).1 _).symm ▸ ha, hC C' fun n hn => e n ((h b).2 a ha ▸ hn)⟩⟩
/-- Each run on the real service is a run on coins that the log fixes. -/
theorem real_support (c : Code p (primitives p κ K) α) (b) : ∀ r ∈ (lawWith (fixedN gt (tabSvc z)) c b).support,
    ∃ R : Book p.N (primitives p κ K) → Bytes → Bytes, r ∈ (lawWith (fixedN gt (detSvc z R)) c b).support := fun r hr =>
  (support_from gt z c b r hr).elim fun C h => ⟨_, h C fun _ _ => rfl⟩
end Gyre.Party.Many
