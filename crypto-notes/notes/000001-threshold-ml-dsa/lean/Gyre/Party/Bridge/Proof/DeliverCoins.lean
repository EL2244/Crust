import Gyre.Party.Bridge.Proof.DeliverLaws
import Gyre.Party.Bridge.Proof.Eval
/-! # The coins of signatures: a function of the digest against fresh draws -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Code)
variable {p : Setup} {κ : Fixed} {α : Type} (gt : (x : In p (prims κ)) → x.Out) (z : Seeds p.N (prims κ))

/-- The place in the table of coins that a signed message reads. -/
def coinKey (m : Bytes) : Seed := fun k => (m.drop (m.length - 64)).getD k.val 0
theorem coinKey_inj {m m' : Bytes} (h : 64 ≤ m.length) (h' : 64 ≤ m'.length) (e : coinKey m = coinKey m') :
    m.drop (m.length - 64) = m'.drop (m'.length - 64) := by
  refine List.ext_getElem (by simp; omega) fun k a a' => ?_
  have := congrFun e ⟨k, by simp at a; omega⟩
  simpa only [coinKey, List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ a'] using this
theorem nodup_coinKey {l : List (Party p × Bytes)} (long : ∀ e ∈ l, 64 ≤ e.2.length)
    (h : (l.map fun e => e.2.drop (e.2.length - 64)).Nodup) : (l.map fun e => coinKey e.2).Nodup := by
  rw [List.Nodup, List.pairwise_map] at h ⊢
  exact h.imp_of_mem fun ha hb ne e => ne (coinKey_inj (long _ ha) (long _ hb) e)
/-- One place of a uniform table may be drawn first. -/
theorem unif_redraw {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] (k : K) :
    unif (K → V) = (unif V).bind fun r => (unif (K → V)).map (update · k r) := ext_mean fun g => by
  let e : V × (K → V) ≃ V × (K → V) := Involutive.toPerm (fun y => (y.2 k, update y.2 k y.1)) fun y => by simp
  have := mean_unif_equiv e fun y => g y.2
  simp only [mean_unif_prod, mean_const] at this
  simp only [mean_bind, mean_map]
  exact this.symm
theorem coupled_self {β : Type} (q : PMF β) : Coupled (fun a a' => a = a' ∧ a ∈ q.support) 1 0 q q := fun F F' _ h => by
  rw [one_mul, add_zero]; exact mean_mono _ fun a ha => h a a ⟨rfl, ha⟩
/-- A call is a signature of an honest party, or it reads no coins and leaves the log. -/
theorem call_cases (x : Service p.N (prims κ) ⊕ In p (prims κ)) : (∃ i m, i ∉ p.C ∧ x = .inl (.sign i m)) ∨
    ∀ b, (∀ R, fixedN gt (detSvc z R) x b = fixedN gt (realSvc z) x b) ∧ ∀ r ∈ (fixedN gt (realSvc z) x b).support, r.2.signed = b.signed := by
  rcases x with (⟨i, vk, ek⟩ | ⟨i, m⟩ | _ | ⟨i, l⟩ | ⟨l, c⟩) | x
  · refine .inr fun b => ⟨fun _ => rfl, fun r hr => ?_⟩
    change r ∈ (realSvc z (.enrol i vk ek) b).support at hr
    simp only [realSvc, Gyre.Keyed.service, Gyre.Keyed.serveWith] at hr
    split_ifs at hr
    · rw [KeyOnly.fixed_map] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
    · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  · by_cases hi : i ∈ p.C
    · have e (b) : realSvc z (.sign i m) b = .pure (none, b) := by
        simp only [realSvc, Gyre.Keyed.service, Gyre.Keyed.serveWith, hi, if_true]; rfl
      refine .inr fun b => ⟨fun R => ?_, fun r hr => ?_⟩
      · exact (congrArg PMF.pure (if_pos hi)).trans (e b).symm
      · have hr : r ∈ (realSvc z (.sign i m) b).support := hr
        rw [e] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
    · exact .inl ⟨i, m, hi, rfl⟩
  · exact .inr fun b => ⟨fun _ => rfl, fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; rfl⟩
  · refine .inr fun b => ⟨fun _ => rfl, fun r hr => ?_⟩
    change r ∈ (realSvc z (.link i l) b).support at hr
    simp only [realSvc, Gyre.Keyed.service, Gyre.Keyed.serveWith] at hr
    split_ifs at hr <;> (cases (PMF.mem_support_pure_iff _ _).1 hr; rfl)
  · refine .inr fun b => ⟨fun _ => rfl, fun r hr => ?_⟩
    change r ∈ (realSvc z (.decaps l c) b).support at hr
    simp only [realSvc, Gyre.Keyed.service, Gyre.Keyed.serveWith] at hr
    split_ifs at hr
    · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
    · rw [KeyOnly.fixed_map] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
  · refine .inr fun b => ⟨fun _ => by cases x <;> rfl, fun r hr => ?_⟩
    cases x
    case nonce => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
    all_goals cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
theorem det_sign {i} (hi : i ∉ p.C) (R m b) : fixedN gt (detSvc z R) (.inl (.sign i m)) b =
    .pure (some (κ.sign (z.id i).2 m (R b m)), { b with signed := (i, m) :: b.signed }) := congrArg PMF.pure (if_neg hi)
theorem real_sign' {i} (hi : i ∉ p.C) (m b) : fixedN gt (realSvc z) (.inl (.sign i m)) b = (unif Seed32).map fun r =>
    (some (κ.sign (z.id i).2 m (List.ofFn r)), { b with signed := (i, m) :: b.signed }) := real_sign hi m
theorem real_bind {β : Type} {i} (hi : i ∉ p.C) (m b) (K : _ → PMF β) : (fixedN gt (realSvc z) (.inl (.sign i m)) b).bind K =
    (unif Seed32).bind fun r => K (some (κ.sign (z.id i).2 m (List.ofFn r)), { b with signed := (i, m) :: b.signed }) := by
  rw [real_sign' gt z hi]; exact PMF.bind_map _ _ _
/-- The log of the real service only grows. -/
theorem real_grows (c : Code p (prims κ) α) (b) : ∀ r ∈ (lawWith (fixedN gt (realSvc z)) c b).support, ∃ l, r.2.signed = l ++ b.signed :=
  lawWith_inv (Inv := fun b' : Book p.N (prims κ) => ∃ l, b'.signed = l ++ b.signed) (fun x s ⟨l, hl⟩ r hr => by
    rcases call_cases gt z x with ⟨i, m, hi, rfl⟩ | h
    · rw [real_sign' gt z hi] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨(i, m) :: l, congrArg _ hl⟩
    · exact ⟨l, ((h s).2 r hr).trans hl⟩) c ⟨[], rfl⟩
theorem coins_from (b₀ : Book p.N (prims κ)) (c : Code p (prims κ) α) (b) (l₀) (hb : b.signed = l₀ ++ b₀.signed) (T : Seed → Option Seed32)
    (hT : ∀ k, (T k).isSome → k ∈ l₀.map fun e => coinKey e.2) :
    Coupled (fun r r' => r = r' ∨ ∃ l, r'.2.signed = l ++ b₀.signed ∧ ¬ (l.map fun e => coinKey e.2).Nodup) 1 0
      ((unif (Seed → Seed32)).bind fun F => lawWith (fixedN gt (detSvc z fun _ => coinsOf fun k => (T k).getD (F k))) c b)
      (lawWith (fixedN gt (realSvc z)) c b) := by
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
theorem coins_couple (c : Code p (prims κ) α) (b) :
    Coupled (fun r r' => r = r' ∨ ∃ l, r'.2.signed = l ++ b.signed ∧ ¬ (l.map fun e => coinKey e.2).Nodup) 1 0
      ((unif (Seed → Seed32)).bind fun sign => lawWith (fixedN gt (detSvc z fun _ => coinsOf sign)) c b)
      (lawWith (fixedN gt (realSvc z)) c b) := coins_from gt z b c b [] rfl (fun _ => none) (by simp)
theorem support_from (c : Code p (prims κ) α) (b) : ∀ r ∈ (lawWith (fixedN gt (realSvc z)) c b).support, ∃ C : ℕ → Bytes,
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
theorem real_support (c : Code p (prims κ) α) (b) : ∀ r ∈ (lawWith (fixedN gt (realSvc z)) c b).support,
    ∃ R : Book p.N (prims κ) → Bytes → Bytes, r ∈ (lawWith (fixedN gt (detSvc z R)) c b).support := fun r hr =>
  (support_from gt z c b r hr).elim fun C h => ⟨_, h C fun _ _ => rfl⟩
end Gyre.Party.Bridge
