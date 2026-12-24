import Flurry.Model.BridgeCosts
import Flurry.Model.Proof.Setup.Counts
import Flurry.Proof.SetupCalls
/-! # How often the reductions ask for a signature or a decapsulation

The list is fixed once and each party joins once, so the calls at these two moves are paid from a stock that the desk shows. -/
noncomputable section
namespace Flurry.Setup
open Common Classical Finset Function
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ}
  {Z σ α β : Type} {V : Z → Type} {o : Z → Bool} {H : (x : Call G ⊕ Ext G K) → σ → Prog Z V (Below G I K x × σ)}

variable (o H) in
/-- The act makes at most n marked calls and keeps the list's name and the parties that joined. If firm, it does not fail. -/
def Calm (firm : Prop) (n : ℕ) (p : Act (Desk G I K) (Below G I K) α) : Prop := ∀ d s k, n ≤ k →
  Law.Spends o ((p.run d).serve H s) k fun r m => k - n ≤ m ∧ r.1.2.h = d.h ∧ r.1.2.joined = d.joined ∧ (firm → r.1.1.isSome)
variable {firm : Prop} {n : ℕ} {p : Act (Desk G I K) (Below G I K) α} {f : α → Act (Desk G I K) (Below G I K) β}
theorem Calm.step (hp : Calm o H firm n p) {d s k} (l : n ≤ k) {P : ((Option β × Desk G I K) × σ) → ℕ → Prop}
    (go : ∀ x d' s' m, k - n ≤ m → d'.h = d.h → d'.joined = d.joined → Law.Spends o (((f x).run d').serve H s') m P)
    (stop : ¬ firm → ∀ d' s' m, k - n ≤ m → d'.h = d.h → d'.joined = d.joined → P ((none, d'), s') m) :
    Law.Spends o (((p >>= f).run d).serve H s) k P := by
  rw [act_run_bind, serve_seq]
  refine Law.spends_bind.2 ((hp d s k l).imp ?_)
  rintro ⟨⟨_ | x, d'⟩, s'⟩ m ⟨h1, h2, h3, h4⟩
  exacts [stop (fun c => nomatch h4 c) d' s' m h1 h2 h3, go x d' s' m h1 h2 h3]
theorem Calm.mono {n'} (h : Calm o H firm n p) (l : n ≤ n') : Calm o H firm n' p := fun d s k l' =>
  (h d s k (l.trans l')).imp fun _ _ c => ⟨by have := c.1; omega, c.2⟩
theorem Calm.weak (h : Calm o H True n p) : Calm o H firm n p := fun d s k l =>
  (h d s k l).imp fun _ _ c => ⟨c.1, c.2.1, c.2.2.1, fun _ => c.2.2.2 trivial⟩
theorem Calm.bind {n'} (hp : Calm o H firm n p) (hf : ∀ x, Calm o H firm n' (f x)) : Calm o H firm (n + n') (p >>= f) :=
  fun d s k l => hp.step (by omega) (fun x d' s' m h1 h2 h3 => (hf x d' s' m (by omega)).imp fun _ _ c =>
    ⟨by have := c.1; omega, c.2.1.trans h2, c.2.2.1.trans h3, c.2.2.2⟩) fun c _ _ _ h1 h2 h3 => ⟨by omega, h2, h3, fun e => absurd e c⟩
theorem Calm.front (hp : Calm o H firm 0 p) (hf : ∀ x, Calm o H firm n (f x)) : Calm o H firm n (p >>= f) :=
  (hp.bind hf).mono (by omega)
theorem calm_pure (x : α) : Calm o H firm n (pure x) := fun _ _ _ _ => ⟨Nat.sub_le .., rfl, rfl, fun _ => rfl⟩
theorem calm_need (x : Option α) : Calm o H False 0 (need x) := fun _ _ _ _ => ⟨le_rfl, rfl, rfl, nofun⟩
theorem calm_get : Calm o H firm 0 get := fun _ _ _ _ => ⟨le_rfl, rfl, rfl, fun _ => rfl⟩
theorem calm_modify {g : Desk G I K → Desk G I K} (h : ∀ d, (g d).h = d.h ∧ (g d).joined = d.joined) : Calm o H firm 0 (modify g) :=
  fun d _ _ _ => ⟨le_rfl, (h d).1, (h d).2, fun _ => rfl⟩
theorem calm_up {q : Prog _ (Below G I K) α} (h : ∀ s, Law.Calls o (q.serve H s) n) : Calm o H firm n (up q) := fun _ s _ l => by
  rw [up_run, serve_map]
  exact Law.spends_map.2 (Law.spends_of_calls (h s) l fun _ _ e => ⟨e, rfl, rfl, fun _ => rfl⟩)
theorem calm_ite (c : Prop) [Decidable c] {p' : Act (Desk G I K) (Below G I K) α} (h : Calm o H firm n p) (h' : Calm o H firm n p') :
    Calm o H firm n (if c then p else p') := by split_ifs <;> assumption
theorem calm_each {m : ℕ} {k : Fin m → ℕ} {g : Fin m → Act (Desk G I K) (Below G I K) α} (h : ∀ i, Calm o H firm (k i) (g i)) :
    Calm o H firm (∑ i, k i) (each m g) := by
  induction m with
  | zero => exact calm_pure _
  | succ m ih => exact ((h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => calm_pure (n := 0) _).mono (by
      rw [Fin.sum_univ_succ]; omega)

/-- The marked calls that a step with lasting keys makes: a i for a signature of i, and e j for a decapsulation at j. -/
def price (a e : Party G → ℕ) : Ext G K → ℕ | .sign i _ => a i | .encaps .. => 0 | .decaps _ _ j _ => e j
/-- What the list and the Joins to come may still cost. -/
def stock (a e : Party G → ℕ) (d : Desk G I K) : ℕ :=
  (if d.h = none then G.N * ∑ i, a i else 0) + ∑ j, if j ∈ d.joined then 0 else G.N * e j
/-- The moves at which an honest party signs one string. -/
def Move.signsOne : Move G I K → Bool | .vouch _ | .other .. => true | _ => false
variable {a e : Party G → ℕ} (h1 : ∀ x s, Law.Calls o (H (.inl x) s) 0) (h2 : ∀ x s, Law.Calls o (H (.inr x) s) (price a e x))
  (h3 : ∀ i p s, ∃ s', H (.inl (.name i p)) s = pure (some (), s'))
include h1 in
theorem calm_below (x : Call G) : Calm o H False 0 (below x) :=
  (calm_up fun s => by rw [serve_call]; exact h1 x s).front fun _ => calm_need _
include h3 in
theorem calm_name (i p) : Calm o H True 0 (below (I := I) (K := K) (.name i p)) := fun d s k _ => by
  obtain ⟨s', e⟩ := h3 i p s
  rw [below, act_run_bind, up_run, serve_seq, serve_map, serve_call, e]
  exact ⟨le_rfl, rfl, rfl, fun _ => rfl⟩
include h2 in
theorem calm_ext (x : Ext G K) : Calm o H firm (price a e x) (ext (I := I) x) := calm_up fun s => by rw [serve_call]; exact h2 x s
include h2 in
theorem calm_signs (i m) : Calm o H firm (a i) (signs i m) :=
  Calm.front (calm_modify fun _ => by exact ⟨rfl, rfl⟩) fun _ => calm_ext h2 (.sign i m)
include h1 in
theorem calm_passes (i m u) : Calm o H False 0 (passes i m u) :=
  calm_get.front fun d => (calm_up fun s => by
    rw [Common.serve_via]
    refine serve_free (m := fun _ => true) (b := 0) (n := 0) (fun y s => ?_) (Prog.Calls.none _ 0) s
    rw [Strong.askH, Common.via_map, Common.via_call, serve_map, serve_call]
    exact Law.calls_map.2 (h1 (.h y) s)).front fun _ => (calm_need _).front fun _ => calm_modify fun _ => by exact ⟨rfl, rfl⟩
theorem stock_same {d d' : Desk G I K} (e1 : d'.h = d.h) (e2 : d'.joined = d.joined) : stock a e d' = stock a e d := by
  rw [stock, stock, e1, e2]
variable (S : Strings G K) (strict : Prop) (ek own)
include h1 h2 h3
theorem host_spends (x : Move G I K) (d s b) :
    Law.Spends o (((host S strict ek own x).run d).serve H s) (b + (∑ i, a i) * x.signsOne.toNat + stock a e d)
      fun r m => b + stock a e r.1.2 ≤ m := by
  have one (i) : a i ≤ ∑ i, a i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have calm {n} (h : Calm o H False n (host S strict ek own x)) (l : n ≤ (∑ i, a i) * x.signsOne.toNat) :
      Law.Spends o (((host S strict ek own x).run d).serve H s) (b + (∑ i, a i) * x.signsOne.toNat + stock a e d)
        fun r m => b + stock a e r.1.2 ≤ m :=
    (h d s _ (by omega)).imp fun r m c => by rw [stock_same c.2.1 c.2.2.1]; have := c.1; omega
  cases x with
  | core x => exact calm (calm_get.front fun _ => (calm_need _).front fun _ => calm_below h1 x) (Nat.zero_le _)
  | vouch κ =>
    exact calm (n := ∑ i, a i) (calm_get.front fun _ => (calm_need _).front fun _ => (calm_below h1 _).front fun _ =>
      (calm_below h1 _).front fun _ => (calm_need _).front fun _ => (calm_signs h2 _ _).mono (one _)) (by simp [Move.signsOne])
  | other i m =>
    exact calm (n := ∑ i, a i) (calm_get.front fun _ => (calm_need _).front fun _ => (calm_signs h2 _ _).mono (one _))
      (by simp [Move.signsOne])
  | list h vk' ek' =>
    simp only [host, Move.signsOne, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    rw [act_run_bind, get_run, pure_bind]; dsimp only
    rw [act_run_bind, test_run, pure_bind]
    split_ifs with c
    swap
    · exact le_rfl
    have st : G.N * ∑ i, a i ≤ stock a e d := by rw [stock, if_pos c.1]; omega
    refine Calm.step (firm := True) (n := G.N * ∑ i, a i) ((calm_each (k := fun i => G.N * a i) fun i =>
      (calm_each (k := fun _ => a i) fun j => calm_ite _ ((calm_ext h2 (.encaps ..)).front fun _ =>
        ((calm_signs h2 _ _).bind fun _ => calm_pure (n := 0) _).mono le_rfl) (calm_pure _)).mono (by simp)).mono
      (by rw [mul_sum])) (by omega) (fun out d' s' m l e1 e2 => ?_) fun c => absurd trivial c
    show b + stock a e _ ≤ m
    rw [stock, if_pos c.1] at l
    dsimp only at e2
    rw [stock, if_neg (by simp), e2]; omega
  | join j c =>
    simp only [host, Move.signsOne, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    rw [act_run_bind, get_run, pure_bind]; dsimp only
    have stop {k} (l : b + stock a e d ≤ k) (_ : ¬ False) (d' : Desk G I K) (s' : σ) (m) (l' : k - 0 ≤ m) (e1 : d'.h = d.h)
        (e2 : d'.joined = d.joined) : b + stock a e d' ≤ m := by rw [stock_same e1 e2]; omega
    refine (calm_need _).step (Nat.zero_le _) (fun h d₁ s₁ m₁ l₁ a₁ b₁ => ?_) (stop le_rfl)
    rw [act_run_bind, test_run, pure_bind]
    split_ifs with c
    swap
    · show b + stock a e d₁ ≤ m₁
      rw [stock_same a₁ b₁]; omega
    refine ((calm_each (k := fun _ => 0) fun i => calm_ite _ (calm_passes h1 _ _ _) (calm_pure _)).mono (n' := 0) (by simp)).step
      (Nat.zero_le _) (fun _ d₂ s₂ m₂ l₂ a₂ b₂ => ?_) fun n d' s' m l e1 e2 =>
        stop (k := m₁) (by omega) n d' s' m l (e1.trans a₁) (e2.trans b₁)
    refine (calm_need _).step (Nat.zero_le _) (fun _ d₃ s₃ m₃ l₃ a₃ b₃ => ?_) fun n d' s' m l e1 e2 =>
      stop (k := m₂) (by omega) n d' s' m l (e1.trans (a₂.trans a₁)) (e2.trans (b₂.trans b₁))
    have cut : (∑ i, if i ∈ insert j d.joined then 0 else G.N * e i) + G.N * e j = ∑ i, if i ∈ d.joined then 0 else G.N * e i := by
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun i => if i ∈ d.joined then 0 else G.N * e i) (mem_univ j),
        if_pos (mem_insert_self ..), if_neg c.2.1, sum_congr rfl fun i hi => by
          rw [if_congr (mem_insert.trans (or_iff_right (ne_of_mem_erase hi))) rfl rfl]]
      omega
    rw [stock] at l₁
    have dec (i u) : Calm o H True (e j) (ext (I := I) (.decaps h i j u)) := calm_ext h2 (.decaps h i j u)
    refine Calm.step (firm := True) (n := ∑ _i : Party G, e j) ?_ ?_ (fun row d₄ s₄ m₄ l₄ a₄ b₄ => ?_) fun c => absurd trivial c
    · refine calm_each fun i => ?_
      split_ifs
      exacts [calm_pure _, calm_pure _, calm_pure _, dec _ _]
    · rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at l₄
    refine (calm_name h3 _ _).step (Nat.zero_le _) (fun _ d₅ s₅ m₅ l₅ a₅ b₅ => ?_) fun c => absurd trivial c
    show b + stock a e { d₅ with joined := insert j d₅.joined } ≤ m₅
    rw [stock_same (d := { d with joined := insert j d.joined }) (d' := { d₅ with joined := insert j d₅.joined })
      (a₅.trans (a₄.trans (a₃.trans (a₂.trans a₁))))
      (congrArg (insert j) (b₅.trans (b₄.trans (b₃.trans (b₂.trans b₁)))))]
    have : stock a e { d with joined := insert j d.joined } = (if d.h = none then G.N * ∑ i, a i else 0) +
      ∑ i, if i ∈ insert j d.joined then 0 else G.N * e i := rfl
    omega
theorem serve_stock {q : Prog (Move G I K) Move.Reply α} {n : ℕ} (hn : q.Calls Move.signsOne n) (d s) :
    Law.Calls o ((q.serve (fun x => (host S strict ek own x).run) d).serve H s) ((∑ i, a i) * n + stock a e d) := by
  induction q generalizing n d s with
  | ret _ => trivial
  | draw _ k ih => exact fun y _ => ih y (hn y) d s
  | ask x k ih =>
    show Law.Calls o (((host S strict ek own x).run d >>= fun r => (k r.1).serve _ r.2).serve H s) _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
    rw [serve_seq, Nat.mul_add]
    refine Law.calls_bind.2 ((host_spends h1 h2 h3 S strict ek own x d s _).imp fun r m l => Law.calls_mono (ih r.1.1 ?_ _ _) l)
    simpa using hn.2 r.1.1
theorem front_stock {𝒜 : Adversary G I K w} {n : ℕ} (hn : ∀ i, (𝒜 i).Calls Move.signsOne n) (vk x s) :
    Law.Calls o ((front S strict ek own vk 𝒜 x).serve H s) ((∑ i, a i) * (n + G.N) + G.N * ∑ j, e j) := by
  have c (y : Output G I w) : Calm o H False 0 (certified S y) :=
    calm_get.front fun _ => (calm_need _).front fun _ => (calm_need _).front fun _ =>
      ((calm_each (k := fun _ => 0) fun _ => calm_ite _ (calm_passes h1 _ _ _) (calm_pure _)).mono (by simp)).front
        fun _ => calm_pure _
  rw [front, serve_seq]
  refine Law.calls_mono (calls_add (b := 0) (serve_stock h1 h2 h3 S strict ek own (hn _) _ _) fun r => ?_) ?_
  · rw [serve_seq]; exact calls_add (b := 0) (Law.calls_iff.2 ((c _ _ _ 0 le_rfl).imp fun _ _ _ => trivial)) fun _ => trivial
  · simp only [stock, if_true, notMem_empty, if_false, ← mul_sum]; nlinarith
omit h1 h2 h3
theorem run_stock {hash : Bytes → Prog Z V Out} (hh : ∀ y, Law.Calls o (hash y) 0) {x : (x : Ext G K) → Prog Z V (x.Ans I)}
    (hx : ∀ y, Law.Calls o (x y) (price a e y)) {𝒜 : Adversary G I K w} {n : ℕ} (hn : ∀ i, (𝒜 i).Calls Move.signsOne n) (vk)
    (out : Strong.Many G w × Prop × Desk G I K → Prop → Mem G → α) :
    Law.Calls o (run hash x (front S strict ek own vk 𝒜) out) ((∑ i, a i) * (n + G.N) + G.N * ∑ j, e j) := by
  have low {β} {p : Prog (Bytes ⊕ GIn G) (Low G) β} {l : (x : Bytes ⊕ GIn G) → Prog (Z ⊕ GIn G) (Two V GIn.Ans) (Low G x)}
      (l1 : ∀ y, l (.inl y) = (hash y).via fun z => call (Sum.inl z)) (l2 : ∀ x, l (.inr x) = call (Sum.inr x)) :
      Law.Calls (Sum.elim o fun _ => false) (p.via l) 0 :=
    Flurry.calls_via (o := fun _ => false) l (fun | .inl y => l1 y ▸ calls_left (hh y) | .inr x => l2 x ▸ And.intro le_rfl fun _ => trivial)
      (Prog.Calls.none p 0).law
  refine Count.aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun a => calls_add (b := 0)
    (front_stock (fun _ _ => low (fun _ => rfl) fun _ => rfl) (fun y s => Law.calls_map.2 (calls_add (b := 0) (calls_left (hx y))
      (calls_hashed (fun _ _ _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) y)))
      (fun _ _ _ => ⟨_, rfl⟩) S strict ek own hn vk a _) fun _ =>
    calls_add (b := 0) (low (fun _ => rfl) fun _ => rfl) fun _ => trivial) (by omega))
theorem own_calls [Inhabited I.Sig] {𝒜 : Adversary G I K w} {n : ℕ} (hn : ∀ i, (𝒜 i).Calls Move.signsOne n) :
    (∀ p pk, Law.Calls Sum.isRight (toEuf S 𝒜 p pk) (G.N + n)) ∧ ∀ x ch, Law.Calls Sum.isRight (toKem S 𝒜 x ch) G.N := by
  have one {X : Type} {Y : X → Type} (o : Bytes ⊕ X → Bool) (z) (k) (h : (o z).toNat ≤ k) :
      Law.Calls (R := Two (fun _ => Out) Y) o (call z) k := ⟨h, fun _ => trivial⟩
  refine ⟨fun p pk => ?_, fun x ch => ?_⟩
  · refine Law.calls_mono (calls_add (on_right _ 0) fun _ => calls_add (on_right _ 0) fun _ => calls_add (calls_sample _) fun _ =>
      run_stock (a := fun i => if i = p then 1 else 0) (e := 0) S _ _ _ (fun _ => one _ _ _ le_rfl) (fun y => ?_) hn _ _)
      (by simp; omega)
    cases y with
    | sign i u => dsimp only [price]; split_ifs; exacts [one _ _ _ le_rfl, on_right _ _]
    | _ => exact on_right _ _
  · refine Law.calls_mono (calls_add (on_right _ 0) fun _ => calls_add (on_right _ 0) fun _ => calls_add (calls_sample _) fun _ =>
      run_stock (a := 0) (e := fun j => if j = x.2 then 1 else 0) S _ _ _ (fun _ => one _ _ _ le_rfl) (fun y => ?_) hn _ _) (by simp)
    cases y with
    | sign i u => exact on_right _ _
    | encaps n i j k => dsimp only; split_ifs; exacts [trivial, Law.calls_map.2 (on_right _ _), Law.calls_map.2 (on_right _ _)]
    | decaps n i j c => dsimp only [price]; split_ifs; exacts [Law.calls_map.2 (one _ _ _ le_rfl), on_right _ _]
end Flurry.Setup

namespace Flurry.Model.Bridge
open Common
theorem ownFull (W : Scene) : OwnFull W := by
  intro Λ w 𝒪 qS qD v h S 𝒜
  let M : Marks := ⟨false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false⟩
  refine Setup.own_calls S fun i => ?_
  rw [← Nat.one_mul qS]
  refine (calls_liftFull Λ 𝒪 i M (fun x => ?_) (h i).1).of_le fun x => ?_
  · cases x with
    | core x => cases x <;> simp [costFull, Full.mark, cost, M, Move.isHash]
    | _ => simp [costFull, Full.mark, M]
  · cases x <;> simp [Setup.Move.signsOne, moveMark, M]
end Flurry.Model.Bridge
