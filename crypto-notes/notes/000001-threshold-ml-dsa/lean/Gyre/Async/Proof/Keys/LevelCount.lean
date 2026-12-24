import Gyre.Async.Proof.Keys.Bridge
import Gyre.Async.Statement.Game.Binding
open Gyre.Async.Arith Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game.Level
open Gyre.Async.Arith Gyre.Async.Base Classical
open Gyre.Async.Arith.Top (opHash Within)
variable {α β : Type} {n : ℕ}
attribute [local irreducible] prepare

theorem Within.weaken {m : ℕ} {I J : α → Prop} {p : Coin.P α} (hp : Top.Within m I p) (h : ∀ a, I a → J a) : Top.Within m J p :=
  ⟨hp.1, fun a ha => h a (hp.2 a ha)⟩

theorem within_next (H : Bytes → Coin.P Common.Out) (hH : ∀ x, Top.Within 1 (fun _ => True) (H x)) :
    ∀ (c : Arith.Circ Fq α) (m : ℕ), c.Calls opHash m → Top.Within m (fun r => r.2.Calls opHash m) (next H c) := by
  intro c
  induction c with
  | ret a => exact fun m _ => Within.pure trivial
  | coin n k ih =>
    intro m hc
    refine ⟨fun i => (ih i m (hc i)).1, fun r hr => ?_⟩
    cases hr with
    | coin i hi => exact (ih i m (hc i)).2 r hi
  | ask x k ih =>
    intro m hc
    cases x with
    | fresh n =>
      have := (Within.of_noAsk (NoAsk.unif (Fin n → Fq))).bind (m' := m) fun v _ =>
        ih v m (by simpa [opHash] using hc.2 v)
      rw [Nat.zero_add] at this
      exact this
    | reveal n v => exact Within.pure (by simpa [opHash] using hc.2 v)
    | multiply n x y l => exact Within.pure (by simpa [opHash] using hc.2 (x * y - l))
    | hash x =>
      have h1 : 1 ≤ m := by simpa [opHash] using hc.1
      refine ((hH x).bind (m' := m - 1) fun o _ => ?_).mono (by omega)
      exact Within.weaken (ih o (m - 1) (by simpa [opHash] using hc.2 o)) fun r h => Calls.mono h (by omega)

theorem finish_calls (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (mu : Bytes) :
    (finish A t s1 r mu).Calls opHash 2 := by
  unfold finish
  refine ⟨by simp [opHash], fun e => ⟨by simp [opHash], fun o1 => ⟨by simp [opHash], fun o2 => ⟨by simp [opHash],
    fun psi => ⟨by simp [opHash], fun psi' => ?_⟩⟩⟩⟩⟩
  dsimp only [Coin.Prog.bind]
  split
  · exact ⟨by simp [opHash], fun _ => trivial⟩
  · trivial

theorem lift_ret (a : α) : lift (Coin.call : (x : Arith.Call) → Sim x.Reply) (.ret a : Coin.P α) = .ret a := rfl
theorem lift_coin (k : Fin (n + 1) → Coin.P α) : lift (Coin.call : (x : Arith.Call) → Sim x.Reply) (.coin n k) =
    .coin n fun i => lift Coin.call (k i) := rfl
theorem lift_ask (x : Bytes) (k : Common.Out → Coin.P α) : lift (Coin.call : (x : Arith.Call) → Sim x.Reply) (.ask x k) =
    .ask (.hash x) fun o => lift Coin.call (k o) := rfl

section Answer
variable (c : Arith.Call → Bool) (bH : ℕ) (hH : ∀ x, (c (.hash x)).toNat ≤ bH)
include hH

theorem lift_calls (p : Coin.P α) (m : ℕ) (hp : p.Calls (fun _ => true) m) :
    (lift Coin.call p).Calls c (bH * m) ∧ ∀ a, Arith.Leaf (lift Coin.call p) a → Arith.Leaf p a := by
  induction p generalizing m with
  | ret a => exact ⟨trivial, fun b hb => by rw [lift_ret] at hb; exact (leaf_pure.1 hb) ▸ .ret a⟩
  | coin n k ih =>
    rw [lift_coin]
    exact ⟨fun i => (ih i m (hp i)).1, fun b hb => by
      cases hb with
      | coin i hi => exact .coin i ((ih i m (hp i)).2 b hi)⟩
  | ask x k ih =>
    rw [lift_ask]
    have h1 : 1 ≤ m := by simpa using hp.1
    refine ⟨⟨(hH x).trans (Nat.le_mul_of_pos_right _ h1), fun o => Calls.mono (ih o (m - 1) (by simpa using hp.2 o)).1 ?_⟩,
      fun b hb => ?_⟩
    · rw [Nat.mul_sub, Nat.mul_one]
      have := hH x
      omega
    · cases hb with
      | ask o ho => exact .ask o ((ih o (m - 1) (by simpa using hp.2 o)).2 b ho)
end Answer

def Few (g : Many) : Prop := ∀ κ i, ((g.st κ).attempts i).Calls opHash 2

theorem few_init : Few .init := fun _ _ => trivial

theorem next_finish (H : Bytes → Coin.P Common.Out) (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (mu : Bytes) :
    Top.Within 0 (fun r => r.2.Calls opHash 2) (next H (finish A t s1 r mu)) := by
  have h := (finish_calls A t s1 r mu).2
  unfold finish at h ⊢
  exact Within.pure (by simpa [opHash] using h _)

theorem few_update {g : Many} (hg : Few g) (κ : ℕ) (s : St) (hs : ∀ i, (s.attempts i).Calls opHash 2) :
    Few { g with st := Function.update g.st κ s } := fun κ' i => by
  by_cases h : κ' = κ
  · subst h; simpa using hs i
  · simpa [Function.update_of_ne h] using hg κ' i

theorem attempts_update {s : St} (hs : ∀ i, (s.attempts i).Calls opHash 2) (i : ℕ) {c : Attempt} (hc : c.Calls opHash 2) (j : ℕ) :
    (Function.update s.attempts i c j).Calls opHash 2 := by
  by_cases h : j = i
  · subst h; simpa using hc
  · simpa [Function.update_of_ne h] using hs j

theorem within_message (tr : Bytes) (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (s : St) (i : ℕ) (m : Bytes)
    (hs : ∀ j, (s.attempts j).Calls opHash 2) : Top.Within 1 (fun r => ∀ j, (r.2.attempts j).Calls opHash 2)
      (Arith.respond tr (fun s r mu => pure (finish A t s1 r mu, s)) (.message i m) s) := by
  have step (c : Attempt) (hc : Top.Within 0 (fun r => r.2.Calls opHash 2) (next s.hash c)) (hc2 : c.Calls opHash 2) :
      Top.Within 0 (fun r => ∀ j, (r.2.attempts j).Calls opHash 2)
        (St.step ⟨Function.update s.attempts i c, m :: s.msgs, s.set⟩ i) := by
    unfold St.step
    rw [show (⟨Function.update s.attempts i c, m :: s.msgs, s.set⟩ : St).attempts i = c from Function.update_self ..]
    exact hc.map fun y hy => attempts_update (s := ⟨Function.update s.attempts i c, [], s.set⟩) (attempts_update hs i hc2) i hy
  have fin (F : Ready Fq → Bytes → Attempt) (h1 : ∀ r mu, Top.Within 0 (fun r => r.2.Calls opHash 2) (next s.hash (F r mu)))
      (h2 : ∀ r mu, (F r mu).Calls opHash 2) : Top.Within 1 (fun r => ∀ j, (r.2.attempts j).Calls opHash 2)
        (Arith.respond tr (fun s r mu => pure (F r mu, s)) (.message i m) s) := by
    rw [Arith.respond]
    split
    · exact (Within.hash s _).bind (m' := 0) fun o _ => step _ (h1 ..) (h2 ..)
    · exact (Within.pure (a := (([] : List Fq), s)) hs).mono (Nat.zero_le _)
  exact fin _ (next_finish _ A t s1) (finish_calls A t s1)

attribute [local irreducible] finish Arith.respond

section Serve
variable (u : Public) (outer : Option (ℕ × Omega × Vec 6 Fq)) (c : Arith.Call → Bool) (bH bS bM : ℕ)
  (hH : ∀ x, (c (.hash x)).toNat ≤ bH) (hS : ∀ i, (c (.step i)).toNat ≤ bS) (hM : ∀ i m, (c (.message i m)).toNat ≤ bM)

def cost : Ask → ℕ
  | .hash _ => bH | .step .. => bS + 2 * bH | .message .. => bM + 2 * bH | _ => 0

include hH in
theorem lift_few {p : Coin.P (β × Many)} {m K : ℕ} (hp : Top.Within m (fun r => Few r.2) p) (hm : bH * m ≤ K) :
    (lift Coin.call p).Calls c K ∧ ∀ r, Arith.Leaf (lift Coin.call p) r → Few r.2 :=
  ⟨Calls.mono (lift_calls c bH hH p m hp.1).1 hm, fun r hr => hp.2 r ((lift_calls c bH hH p m hp.1).2 r hr)⟩

include hH hS hM in
theorem many_calls (x : Ask) (g : Many) (hg : Few g) :
    (many Coin.call u (fun _ => none) outer x g).Calls c (cost bH bS bM x) ∧
      ∀ r, Arith.Leaf (many Coin.call u (fun _ => none) outer x g) r → Few r.2 := by
  have get_few (κ : ℕ) (g : Many) (hg : Few g) : Top.Within 0 (fun r => Few r.2) (g.get κ) := by
    unfold Many.get
    split
    · exact Within.pure hg
    · refine ⟨(NoAsk.box _ _ _).bind fun _ => (NoAsk.box _ _ _).bind fun _ => (NoAsk.unif _).bind fun _ => NoAsk.pure _,
        fun r hr => ?_⟩
      obtain ⟨s1, -, hr⟩ := leaf_bind.1 hr
      obtain ⟨s2, -, hr⟩ := leaf_bind.1 hr
      obtain ⟨ω, -, hr⟩ := leaf_bind.1 hr
      rw [leaf_pure.1 hr]
      exact hg
  cases x with
  | hash x =>
    refine ⟨⟨hH x, fun _ => trivial⟩, fun r hr => ?_⟩
    obtain ⟨o, -, ho⟩ := leaf_bind.1 hr
    rw [leaf_pure.1 ho]
    exact hg
  | commit κ c' l v =>
    refine ⟨fun _ => trivial, fun r hr => ?_⟩
    simp only [many] at hr
    obtain ⟨o, -, ho⟩ := leaf_bind.1 hr
    rw [leaf_pure.1 ho]
    exact hg
  | omega κ =>
    have hg' : Few (if κ ∉ g.order then { g with order := g.order ++ [κ] } else g) := by
      by_cases h : κ ∉ g.order
      · rw [if_pos h]; exact hg
      · rw [if_neg h]; exact hg
    simp only [many]
    generalize (if κ ∉ g.order then { g with order := g.order ++ [κ] } else g) = g' at hg' ⊢
    split
    · exact ⟨trivial, fun r hr => by rw [leaf_pure.1 hr]; exact hg'⟩
    · refine lift_few c bH hH ((get_few κ g' hg').bind (m' := 0) fun r hr => Within.pure ?_) (Nat.zero_le _)
      by_cases h : κ ∉ g.order
      · rw [if_pos h]; exact few_update hr κ _ fun _ => Calls.mono (noHash_prepare _) (Nat.zero_le _)
      · rw [if_neg h]; exact hr
  | tee κ => exact ⟨trivial, fun r hr => by rw [leaf_pure.1 hr]; exact hg⟩
  | step κ i =>
    simp only [many]
    split
    · refine ⟨⟨(hS i).trans (Nat.le_add_right _ _), fun _ => trivial⟩, fun r hr => ?_⟩
      obtain ⟨o, -, ho⟩ := leaf_bind.1 hr
      rw [leaf_pure.1 ho]
      exact hg
    · refine lift_few c bH hH (m := 2) ?_ (by simp only [cost]; omega)
      refine (((within_next _ (Within.hash _) _ 2 (hg κ i)).map (J := fun r : List Fq × St => ∀ j, (r.2.attempts j).Calls opHash 2)
        fun ⟨v, c⟩ hr => attempts_update (hg κ) i hr).bind (m' := 0) fun r hr => Within.pure ?_)
      exact few_update hg κ _ hr
  | message κ i m =>
    simp only [many]
    split
    · refine ⟨⟨(hM i m).trans (Nat.le_add_right _ _), fun _ => trivial⟩, fun r hr => ?_⟩
      obtain ⟨o, -, ho⟩ := leaf_bind.1 hr
      rw [leaf_pure.1 ho]
      exact hg
    · cases hk : g.known κ with
      | none => exact ⟨trivial, fun r hr => by rw [leaf_pure.1 hr]; exact hg⟩
      | some b =>
        refine lift_few c bH hH (m := 2) ?_ (by simp only [cost]; omega)
        exact (Within.hash ⟨fun _ => pure none, [], fun _ => none⟩ _).bind (m' := 1) fun tr _ =>
          (within_message _ _ _ _ _ i m (hg κ)).bind (m' := 0) fun r hr => Within.pure (few_update hg κ _ hr)

include hH hS hM in
theorem serve_calls (p : Coin.Prog Ask Ask.Reply α) : ∀ (q n a : ℕ) (g : Many), Few g → p.Calls (· matches .hash _) q →
    p.Calls (· matches .message ..) n → p.Calls (· matches .step ..) a →
    (p.serve (many Coin.call u (fun _ => none) outer) g).Calls c (bH * q + (bM + 2 * bH) * n + (bS + 2 * bH) * a) := by
  induction p with
  | ret _ => intros; trivial
  | coin m k ih => exact fun q n a g hg hq hn ha i => ih i q n a g hg (hq i) (hn i) (ha i)
  | ask x k ih =>
    intro q n a g hg hq hn ha
    have hx := many_calls u outer c bH bS bM hH hS hM x g hg
    refine Calls.mono (Calls.bind hx.1 fun r hr => ih r.1 _ _ _ r.2 (hx.2 r hr) (hq.2 r.1) (hn.2 r.1) (ha.2 r.1)) ?_
    have h1 := hq.1
    have h2 := hn.1
    have h3 := ha.1
    have e (w m : ℕ) (h : 1 ≤ m) : w + w * (m - 1) = w * m := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_comm]
    cases x with
    | hash x => have := e bH q h1; simp only [cost, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero]; omega
    | step κ i => have := e (bS + 2 * bH) a h3; simp only [cost, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero]; omega
    | message κ i m =>
      have := e (bM + 2 * bH) n h2; simp only [cost, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero]; omega
    | _ => simp only [cost, Bool.toNat_false, Nat.sub_zero]; omega
end Serve

theorem routed_within (Ex : Rho → Arith.Mat) (𝒮 : User) (q n a i : ℕ) (hq : ∀ u, (𝒮 u).Calls (· matches .hash _) q)
    (hn : ∀ u, (𝒮 u).Calls (· matches .message ..) n) (ha : ∀ u, (𝒮 u).Calls (· matches .step ..) a) (rho A t ws)
    (c : Arith.Call → Bool) (bH bS bM : ℕ) (hH : ∀ x, (c (.hash x)).toNat ≤ bH) (hS : ∀ i, (c (.step i)).toNat ≤ bS)
    (hM : ∀ i m, (c (.message i m)).toNat ≤ bM) :
    (routed Ex 𝒮 i rho A t ws).Calls c (bH * q + (bM + 2 * bH) * n + (bS + 2 * bH) * a) := by
  have draw {β γ : Type} [Fintype β] [Nonempty β] {f : β → Sim γ} {k : ℕ} (h : ∀ b, (f b).Calls c k) :
      (Coin.unif β >>= f).Calls c k := fun _ => h _
  unfold routed
  exact draw fun B => draw fun h => draw fun ω => Calls.bind (m' := 0) (serve_calls _ _ c bH bS bM hH hS hM _ q n a _ few_init (hq _) (hn _) (ha _)) fun _ _ => trivial

theorem routed_calls (Ex : Rho → Arith.Mat) (𝒮 : User) (q n a i : ℕ) (hq : ∀ u, (𝒮 u).Calls (· matches .hash _) q)
    (hn : ∀ u, (𝒮 u).Calls (· matches .message ..) n) (ha : ∀ u, (𝒮 u).Calls (· matches .step ..) a) (rho A t ws) :
    (routed Ex 𝒮 i rho A t ws).Calls (· matches .hash _) (q + 2 * n + 2 * a) ∧
      (routed Ex 𝒮 i rho A t ws).Calls (· matches .message ..) n ∧ (routed Ex 𝒮 i rho A t ws).Calls (· matches .step _) a :=
  ⟨by simpa using routed_within Ex 𝒮 q n a i hq hn ha rho A t ws (· matches .hash _) 1 0 0 (by simp) (by simp) (by simp),
    by simpa using routed_within Ex 𝒮 q n a i hq hn ha rho A t ws (· matches .message ..) 0 0 1 (by simp) (by simp) (by simp),
    by simpa using routed_within Ex 𝒮 q n a i hq hn ha rho A t ws (· matches .step _) 0 1 0 (by simp) (by simp) (by simp)⟩
end Gyre.Async.Game.Level
