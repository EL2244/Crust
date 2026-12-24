import Gyre.Records.Proof.TypedRouteCall
/-! # One random oracle is two, joined by routes

First the record is kept beside the one oracle, where its extra calls change nothing. Then the two runs are coupled step by
step: the one table equals the two tables read along routes, until a new digest meets a name that was read before. -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {σ α : Type} (h : (x : Service p.N π) → σ → PMF (x.Reply × σ)) [Inhabited π.kem.CT] [Inhabited π.kem.EK]
  (pub : Public p.N π) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- The two runs with `n` small steps and `w` names left, of at most `B` names in all. -/
structure Tied (B n w : ℕ) (u : Rec p π × σ × TabOne p π) (v : Rec p π × (σ × TabBelow p π) × TabOne p π) : Prop where
  record : v.1 = u.1
  host : v.2.1.1 = u.2.1
  wf : Wf pub mat Γ H E u.1.1 u.1.2
  good : ¬ u.1.2.bad
  sync : Sync u.1.1 u.2.2 v.2.1.2 v.2.2
  few : u.1.1.entries.length + n < 2 ^ 300
  seen : ∀ y, u.2.2 y ≠ none → y.loud → y ∈ u.1.1.seen
  names : ∃ S, u.1.2.named ⊆ S ∧ #S + w ≤ B ∧ ∀ y, u.2.2 y ≠ none → y.names ⊆ S
variable {pub mat Γ H E}
theorem Tied.mono {B n w n' w' u v} (t : Tied (p := p) (π := π) (σ := σ) pub mat Γ H E B n w u v) (hn : n' ≤ n) (hw : w' ≤ w) :
    Tied pub mat Γ H E B n' w' u v :=
  ⟨t.record, t.host, t.wf, t.good, t.sync, lt_of_le_of_lt (Nat.add_le_add_left hn _) t.few, t.seen,
    t.names.imp fun _ k => ⟨k.1, (Nat.add_le_add_left hw _).trans k.2.1, k.2.2⟩⟩

/-- One small step keeps the runs tied, apart from a new digest that meets a name. -/
theorem coupled_small (hK : Keeps) (hO : OneToOne) (hc : Countable π.sig.PK) {B n w : ℕ}
    (y : In p π × (ℕ → Ext Fq))
    {r : Rec p π} {b : σ} {T T₁ T₂} (t : Tied pub mat Γ H E B n w (r, b, T) (r, (b, T₁), T₂)) (hn : 1 ≤ n) (hw : #y.1.names + 1 ≤ w)
    (ready : Ready r.1 y.1) :
    Coupled (fun a a' => a.1.1 = a'.1.1 ∧ Tied pub mat Γ H E B (n - 1) (w - (#y.1.names + 1)) (a.1.2, a.2) (a'.1.2, a'.2) ∧
        Grown r.1 a.1.2.1 ∧ (y.1.loud → y.1 ∈ a.1.2.1.seen)) 1 (B / 2 ^ 512)
      (lawWith (lazily In.law h) ((fun v => (v, r.after pub mat Γ H E y.1 y.2 v)) <$> ask y.1) (b, T))
      (lawWith (lazily In.law (lazily Records.In.law h)) ((fun v => (v, r.after pub mat Γ H E y.1 y.2 v)) <$> routing r.1 y.1) ((b, T₁), T₂)) := by
  obtain ⟨x, γ⟩ := y
  obtain ⟨-, -, wf, good, sync, few, seen, S, named, card, held⟩ := t
  dsimp only at *
  have union := card_union_le S x.names
  have rare : mean x.law (fun v => ind (∃ d ∈ x.digest v, d ∈ S ∪ x.names)) ≤ B / 2 ^ 512 :=
    (digest_falls x _).trans (ENNReal.div_le_div_right (Nat.cast_le.2 (by omega)) _)
  rw [lawWith_map, lawWith_map]
  refine Coupled.map ((coupled_call h (hO p π pub mat Γ H E _ _ wf).1 x _ rare b sync).mono
    (fun a a' ⟨e₁, e₂, sync', dom, new⟩ => ?_) le_rfl le_rfl)
  obtain ⟨v, b₁, T'⟩ := a
  obtain ⟨v', ⟨b₂, T₁'⟩, T₂'⟩ := a'
  dsimp only at e₁ e₂ sync' dom new ⊢
  subst e₁ e₂
  have fresh : ∀ d ∈ x.digest v, x ∉ r.1.seen → d ∉ S ∪ x.names := fun d hd hx m =>
    new (by_contra fun k => hx (seen x k (by rw [← digest_isSome x v, Option.mem_def.1 hd]; rfl))) ⟨d, hd, m⟩
  have names (y) (hy : T' y ≠ none) : y.names ⊆ S ∪ x.names :=
    (dom y hy).elim (fun e => e ▸ subset_union_right) fun k => (held y k).trans subset_union_left
  obtain ⟨s₁, s₂⟩ := before_size r.1 x
  have K := hK p π pub mat Γ H E r x γ v
  have loud := digest_isSome x v
  have facts : ¬ (r.after pub mat Γ H E x γ v).2.bad ∧ (r.after pub mat Γ H E x γ v).1.entries = (r.1.before x).entries ∧
      (∀ y ∈ r.1.seen, y ∈ (r.after pub mat Γ H E x γ v).1.seen) ∧ (x.loud → x ∈ (r.after pub mat Γ H E x γ v).1.seen) ∧
      (r.after pub mat Γ H E x γ v).2.named ⊆ (x.digest v).toFinset ∪ (S ∪ x.names) := by
    simp only [Rec.after, Core.after, Ghost.step, s₂]
    rcases hd : x.digest v with _ | d
    · rw [hd] at loud
      exact ⟨good, rfl, fun y k => s₂ ▸ k, fun k => by simp [k] at loud, named.trans (subset_union_left.trans subset_union_right)⟩
    dsimp only
    split_ifs with hx
    · exact ⟨good, rfl, fun y k => s₂ ▸ k, fun _ => s₂ ▸ hx, named.trans (subset_union_left.trans subset_union_right)⟩
    · exact ⟨not_or.2 ⟨good, not_or.2 ⟨by omega, fun m => fresh d hd hx (union_subset_union_left named m)⟩⟩, rfl,
        fun y k => List.mem_cons_of_mem _ k, fun _ => List.mem_cons_self,
        insert_subset (by simp) ((union_subset_union_left named).trans subset_union_right)⟩
  obtain ⟨nb, f₁, f₂, f₃, f₄⟩ := facts
  refine ⟨rfl, ⟨rfl, rfl, K.2.1 hc wf ready nb, nb, sync'.reroute fun y hy => K.2.2 y fun d hd hx m => fresh d hd hx (names y hy m),
    by dsimp only; rw [f₁]; omega, fun y hy k => (dom y hy).elim (fun e => e ▸ f₃ (e ▸ k)) fun j => f₂ y (seen y j k),
    _, f₄, ?_, fun y hy => (names y hy).trans subset_union_right⟩, ⟨K.1.1, f₂⟩, f₃⟩
  have := card_union_le (x.digest v).toFinset (S ∪ x.names)
  have := card_option (x.digest v)
  omega
/-- Small steps in order keep the runs tied. -/
theorem coupled_steps (hK : Keeps) (hO : OneToOne) (hc : Countable π.sig.PK) {B n₀ w₀ : ℕ} (c : Small p π α) {I n w}
    (o : Orderly c I n w fun _ a b => n₀ ≤ a ∧ w₀ ≤ b) {r : Rec p π} {b : σ} {T T₁ T₂}
    (t : Tied pub mat Γ H E B n w (r, b, T) (r, (b, T₁), T₂)) (hI : I r.1) :
    n₀ ≤ n ∧ Coupled (fun a a' => a.1.1 = a'.1.1 ∧ Tied pub mat Γ H E B n₀ w₀ (a.1.2, a.2) (a'.1.2, a'.2)) 1 ((n - n₀ : ℕ) * (B / 2 ^ 512))
      (lawWith (lazily In.law h) (c.serve (fun (y : In p π × (ℕ → Ext Fq)) (r : Rec p π) =>
        (fun v => (v, r.after pub mat Γ H E y.1 y.2 v)) <$> ask y.1) r) (b, T))
      (lawWith (lazily In.law (lazily Records.In.law h)) (c.serve (fun (y : In p π × (ℕ → Ext Fq)) (r : Rec p π) =>
        (fun v => (v, r.after pub mat Γ H E y.1 y.2 v)) <$> routing r.1 y.1) r) ((b, T₁), T₂)) := by
  have low {c : Small p π α} {I n w} (o : Orderly c I n w fun _ a b => n₀ ≤ a ∧ w₀ ≤ b) : n₀ ≤ n := by
    induction c generalizing I n w with
    | ret a => exact o.1
    | draw => exact o.elim
    | ask y k ih => exact (ih y.1.law.support_nonempty.some (o.2.2.2 _)).trans (Nat.sub_le _ _)
  refine ⟨low o, ?_⟩
  induction c generalizing I n w r b T T₁ T₂ with
  | ret a => exact (Coupled.pure ⟨rfl, t.mono o.1 o.2⟩).mono (fun _ _ k => k) le_rfl zero_le
  | draw => exact o.elim
  | ask y k ih =>
    have l := low (o.2.2.2 y.1.law.support_nonempty.some)
    have one := o.1
    refine (coupled_seq (ε₂ := (n - 1 - n₀ : ℕ) * (B / 2 ^ 512)) (coupled_small h hK hO hc y t o.1 o.2.1 (o.2.2.1 _ hI)) ?_).mono
      (fun _ _ k => k) le_rfl (le_of_eq ?_)
    · rintro ⟨⟨v, r₁⟩, b₁, T'⟩ ⟨⟨v', r₂⟩, ⟨b₂, T₁'⟩, T₂'⟩ ⟨e, t', d'⟩
      obtain rfl : v = v' := e
      obtain rfl : r₂ = r₁ := t'.record
      obtain rfl : b₂ = b₁ := t'.host
      exact ih v (o.2.2.2 v) t' ⟨⟨_, hI, d'.1⟩, d'.2⟩
    · rw [show n - n₀ = n - 1 - n₀ + 1 by omega, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- A call of the service leaves records and tables as they are. -/
theorem coupled_service {B n w : ℕ} (x : Service p.N π) {u v} (t : Tied (p := p) (π := π) (σ := σ) pub mat Γ H E B n w u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tied pub mat Γ H E B n w r.2 r'.2) 1 0 (under (lazily In.law h) (plainly pub mat Γ H E) (.inl x) u)
      (under (lazily In.law (lazily Records.In.law h)) (router pub mat Γ H E) (.inl x) v) := by
  obtain ⟨r, b, T⟩ := u
  obtain ⟨r', ⟨b', T₁⟩, T₂⟩ := v
  obtain ⟨rfl, rfl, wf, good, sync, few, seen, names⟩ := t
  have e1 : under (lazily In.law h) (plainly pub mat Γ H E) (.inl x) (r', b', T) = (h x b').map fun a => (a.1, r', a.2, T) := by
    simp only [under, plainly, use]
    rw [lawWith_map, lawWith_call]
    show (((h x b').map _).map _).map _ = _
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have e2 : under (lazily In.law (lazily Records.In.law h)) (router pub mat Γ H E) (.inl x) (r', (b', T₁), T₂) =
      (h x b').map fun a => (a.1, r', (a.2, T₁), T₂) := by
    simp only [under, router]
    rw [lawWith_map, lawWith_call]
    show ((((h x b').map _).map _).map _).map _ = _
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  rw [e1, e2]
  exact coupled_maps _ _ (mean_never _) _ _ fun _ _ => ⟨rfl, rfl, rfl, wf, good, sync, few, seen, names⟩

set_option exponentiation.threshold 600 in
/-- With very large committees and many calls the bound is at least 1. -/
theorem one_le_clashes {Q : ℕ} (big : 2 ^ 300 ≤ (2 * p.T + 1) * Q) : 1 ≤ ENNReal.ofReal (clashes p Q) := by
  have a : (2 * p.T + 1) * Q ≤ (p.T + 4) ^ 2 * (Q + 1) := Nat.mul_le_mul (by nlinarith) (Nat.le_succ Q)
  have b : 2 ^ 512 ≤ (p.T + 4) ^ 4 * (Q + 1) ^ 2 :=
    calc 2 ^ 512 ≤ (2 ^ 300) ^ 2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by norm_num)
      _ ≤ ((p.T + 4) ^ 2 * (Q + 1)) ^ 2 := Nat.pow_le_pow_left (big.trans a) 2
      _ = _ := by ring
  rw [← ENNReal.ofReal_one, clashes]
  refine ENNReal.ofReal_le_ofReal ((one_le_div (by positivity)).2 ?_)
  exact_mod_cast b

set_option exponentiation.threshold 300 in
theorem reroutes_of (hK : Keeps) (hO : OneToOne) : Reroutes := by
  intro p π _ _ pub mat Γ H E α z P Q φ hc calls _
  rcases le_or_gt (2 ^ 300) ((2 * p.T + 1) * Q) with big | big
  · exact (mean_ind_le_one _ _).trans ((one_le_clashes big).trans le_add_self)
  refine (noted_le (svc z) pub mat Γ H E P .empty φ).trans ?_
  rw [mean_lawWith_serve, mean_lawWith_serve]
  have run := Coupled.run (h := under (lazily In.law (svc z)) (plainly pub mat Γ H E))
    (h' := under (lazily In.law (lazily Records.In.law (svc z))) (router pub mat Γ H E))
    (Inv := fun m => Tied pub mat Γ H E (1 + load p * Q) ((2 * p.T + 1) * m) (load p * m)) (c := fun x => x.isRight.toNat)
    (κ := 1) (δ := (2 * p.T + 1 : ℕ) * ((1 + load p * Q : ℕ) / 2 ^ 512)) le_rfl (fun x s t n hn tied => ?_) (Prog.Spent.of_calls calls)
    (s := (Rec.empty, .empty, fun _ => none)) (t := (Rec.empty, (.empty, fun _ => none), fun _ => none))
    ⟨rfl, rfl, wf_empty, id, ⟨nofun, fun _ e => absurd rfl e, fun _ e => e⟩, by simpa [Rec.empty] using big,
      fun _ e => absurd rfl e, {0}, Subset.rfl, by simp, fun _ e => absurd rfl e⟩
  · refine (run (fun r => ind (φ r.1)) (fun r => ind (φ r.1 ∧ ¬ r.2.1.2.bad)) (fun _ => ind_le_one _)
      fun r r' ⟨e, _, t⟩ => ind_mono fun a => ⟨e ▸ a, t.record ▸ t.good⟩).trans ?_
    rw [one_pow, one_mul]
    refine add_le_add le_rfl ?_
    rw [clashes, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat, ← mul_div_assoc,
      ← mul_div_assoc, ← Nat.cast_mul, ← Nat.cast_mul, show ((p.T + 4) ^ 4 * (Q + 1) ^ 2 : ℝ) = ((p.T + 4) ^ 4 * (Q + 1) ^ 2 : ℕ) by
        push_cast; rfl, ENNReal.ofReal_natCast]
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    have a : (2 * p.T + 1) * load p ≤ (p.T + 4) ^ 4 := by unfold load; ring_nf; omega
    have b : 2 * p.T + 1 ≤ (p.T + 4) ^ 4 := le_trans (Nat.le_mul_of_pos_right _ (by unfold load; omega)) a
    calc Q * ((2 * p.T + 1) * (1 + load p * Q)) = (2 * p.T + 1) * Q + (2 * p.T + 1) * load p * Q ^ 2 := by ring
      _ ≤ (p.T + 4) ^ 4 * Q + (p.T + 4) ^ 4 * Q ^ 2 := by gcongr
      _ ≤ (p.T + 4) ^ 4 * (Q + 1) ^ 2 := by rw [← mul_add]; gcongr; nlinarith
  · rw [one_pow]
    rcases x with x | x
    · simpa using coupled_service (svc z) x tied
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      obtain ⟨r, b, T⟩ := s
      obtain ⟨r', ⟨b', T₁⟩, T₂⟩ := t
      obtain rfl : r' = r := tied.record
      obtain rfl : b' = b := tied.host
      rw [mul_add_one, mul_add_one] at tied
      have := (coupled_steps (svc z) hK hO hc _ (orderly_expand r'.1 x _ _) tied rfl).2
      rw [Nat.add_sub_cancel_left] at this
      simp only [Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, one_mul, Nat.add_sub_cancel]
      exact Coupled.map this
end Gyre.Records.Typed
