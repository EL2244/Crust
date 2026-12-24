import Graupel.Adaptive.Quantum.Proof.Plan
/-! # Two codes under the rules with steady oracle calls: simulations, profiles and own calls -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open scoped ENNReal
variable {Q Q' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}

/-! ## A layer's own calls -/
theorem Spent.spends {w : Q → ℕ} {c : Q → Bool} (le : ∀ y, (c y).toNat ≤ w y) {p : Prog Q R α} {n n' : ℕ} {A B : α → ℕ → Prop}
    (h : Spent w p n A) (l : n ≤ n') (up : ∀ a m m', A a m → m ≤ m' → B a m') : Law.Spends c p n' B := by
  induction p generalizing n n' with
  | ret a => exact up a n n' h l
  | draw d f ih => exact fun b hb => ih b (h b hb) l
  | ask x f ih => exact ⟨(le x).trans (h.1.trans l), fun r => ih r (h.2 r) (by have := le x; omega)⟩
/-- A layer whose steps keep a graded invariant: Inv k s n says that n pays for k more of the weight of the caller's
messages. The weights w' lie on the calls below and on the private calls. -/
theorem own_run {I I' α' : Type} (L : Layer I R α I' R' α') (o : Q → Bool) {w : Q → ℕ} {w' : Q' ⊕ L.Z → ℕ} {c : Q' ⊕ L.Z → Bool}
    (le : ∀ y, (c y).toNat ≤ w' y) (Inv : ℕ → L.σ → ℕ → Prop) {A : I → Prog Q R α} {K b N : ℕ}
    (less : ∀ k k' s n, k ≤ k' → Inv k' s n → Inv k s n)
    (host : ∀ x k s n, ¬ o x → Inv (k + w x) s n → Spent w' (L.host x s) n fun r m => Inv k r.2 m)
    (last : ∀ a s n, Inv b s n → Whole.Costs w' (L.last a s) n)
    (hA : ∀ i, Whole.Costs (fun x => if o x then 0 else w x) (A i) K)
    (first : ∀ i, Spent w' (L.first i) N fun y m => Inv (b + K) y.2 m) : L.Own o c A N := by
  have mine (p : Prog Q R α) : ∀ K s n, Whole.Costs (fun x => if o x then 0 else w x) p K → Inv (b + K) s n → L.Mine o c p s n := by
    induction p with
    | ret a => exact fun K s n _ v => (last a s n (less _ _ _ _ (Nat.le_add_right ..) v)).calls le
    | draw d f ih => exact fun K s n u v y hy => ih y K s n (u y hy) v
    | ask x f ih =>
      intro K s n u v
      unfold Layer.Mine
      obtain ⟨u1, u2⟩ := u
      split_ifs with hx
      · exact fun r => ih r _ s n (u2 r) (less _ _ _ _ (by omega) v)
      · simp only [hx, Bool.false_eq_true, if_false] at u1 u2
        exact (host x (b + (K - w x)) s n hx (less _ _ _ _ (by omega) v)).spends le le_rfl
          fun r m m' e l => Pass.mine_mono (ih r.1 _ r.2 m (u2 r.1) e) l
  exact fun i => (first i).spends le le_rfl fun y m m' e l => Pass.mine_mono (mine _ K _ m (hA y.1) e) l
/-- A count of messages as a weight. -/
theorem costs_sends {o : Q → Bool} {p : Prog Q R α} {m : ℕ} (h : Law.Calls (!o ·) p m) (a : ℕ) {w : Q → ℕ} (l : ∀ x, ¬ o x → w x ≤ a) :
    Whole.Costs (fun x => if o x then 0 else w x) p (a * m) :=
  Whole.costs_of_calls h fun x => by
    split_ifs with e
    · exact Nat.zero_le _
    · simpa [e] using l x e

namespace Wide.Steady
/-! ## Oracle calls -/
section
variable {j : Judge R R'} {T : ℕ → j.W → Prop} {c : ℕ} {r : Reads R} {r' : Reads R'} (P : Setting E) (m : Memory E)
variable (j T c r r') in
/-- The routines give equal values, for the price c. -/
structure Agree (keys : Party × Party → Option Key) : Prop where
  up : ∀ z, j.Still T c (r.up z) (r'.up z)
  commit : ∀ st o, j.Still T c (r.commit st o) (r'.commit st o)
  coin : ∀ p, j.Still T c (r.coin p) (r'.coin p)
  gate : ∀ d i κ a, j.Still T c (r.gate d i κ a) (r'.gate d i κ a)
  other : ∀ k x, keys (pair x) ≠ some k → j.Still T c (r.other k x) (r'.other k x)
  shown : ∀ k x, keys (pair x) = some k → j.Still T c (r.shown k x) (r'.shown k x)
theorem Agree.oracle (h : Agree j T c r r' m.keys) (less : ∀ k k' w, k ≤ k' → T k' w → T k w) (z : Query) :
    j.Still T c (r.oracle P m z) (r'.oracle P m z) := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
  any_goals first | exact h.up _ | exact h.gate _ _ _ _ | exact h.coin _ | exact (h.commit _ _).map _
  simp only [Reads.oracle]
  split_ifs with e
  swap; · exact h.other _ _ e
  rcases x with _ | _ | ⟨i, t, u, x⟩
  · exact h.shown _ _ e
  · exact h.shown _ _ e
  · cases u <;> first | exact h.shown _ _ e | exact (h.shown _ _ e).elim fun _ => .pure less _
end
section
variable {Z : Type} {V : Z → Type} {o' : Q → Bool} {k n : ℕ} {r : Reads (Two R V)}
theorem weigh_map {p : Prog (Q ⊕ Z) (Two R V) α} (f : α → β) (h : Weigh o' k p n) : Weigh o' k (f <$> p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d g ih => exact h.elim
  | ask y g ih => rcases y with x | z; exacts [⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem weigh_elim {x : Option β} {p : Prog (Q ⊕ Z) (Two R V) α} {f : β → Prog (Q ⊕ Z) (Two R V) α} (h : Weigh o' k p n)
    (h' : ∀ b, Weigh o' k (f b) n) : Weigh o' k (x.elim p f) n := by cases x; exacts [h, h' _]
theorem weigh_ite {b : Prop} [Decidable b] {p p' : Prog (Q ⊕ Z) (Two R V) α} (h : Weigh o' k p n) (h' : Weigh o' k p' n) :
    Weigh o' k (if b then p else p') n := by split_ifs <;> assumption
theorem weigh_below {x : Q} (h : o' x) (l : k ≤ n) : Weigh o' k (call (Sum.inl x) : Prog (Q ⊕ Z) (Two R V) _) n := ⟨h, l, fun _ => trivial⟩
theorem weigh_cell {z : Z} (l : 1 ≤ n) : Weigh o' k (call (Sum.inr z) : Prog (Q ⊕ Z) (Two R V) _) n := ⟨l, fun _ => trivial⟩
/-- The weight of an oracle call is that of its routine. -/
theorem weigh_oracle (P : Setting E) (m : Memory E) (up : ∀ z, Weigh o' k (r.up z) n) (commit : ∀ st o, Weigh o' k (r.commit st o) n)
    (coin : ∀ p, Weigh o' k (r.coin p) n) (gate : ∀ d i κ a, Weigh o' k (r.gate d i κ a) n) (other : ∀ κ x, Weigh o' k (r.other κ x) n)
    (shown : ∀ κ x, Weigh o' k (r.shown κ x) n) (z : Query) : Weigh o' k (r.oracle P m z) n := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
  any_goals first | exact up _ | exact gate _ _ _ _ | exact coin _ | exact weigh_map _ (commit _ _)
  simp only [Reads.oracle]
  refine weigh_ite ?_ (other _ _)
  rcases x with _ | _ | ⟨i, t, u, x⟩
  · exact shown _ _
  · exact shown _ _
  · cases u <;> first | exact shown _ _ | exact weigh_elim (shown _ _) fun _ => trivial
end

/-! ## Other requests -/
section
variable {j : Judge R R'} {P : Setting E} {c : Code R E σ} {c' : Code R' E σ'} {q : Extra R E σ} {q' : Extra R' E σ'}
  {Rel : ℕ → View → σ → σ' → j.W → Prop} {ρ : Rates}
theorem gather_follows (value : ∀ v e, Moves j Rel v 0 (c.value e) (c'.value e)) (m : Memory E) (k : ℕ) :
    ∀ (l : List Gate.Edge) s s' v w, Rel k m.view s s' w →
      j.J w (gather c m l (s, v)) (gather c' m l (s', v)) fun a b w' => a.2 = b.2 ∧ Rel k m.view a.1 b.1 w'
  | [], _, _, _, _, r => j.ret ⟨rfl, r⟩
  | e :: l, s, s', v, w, r => by
    refine j.bind (mid := fun a b w' => a.2 = b.2 ∧ Rel k m.view a.1 b.1 w') ?_ ?_
    · split_ifs
      · exact j.map (value _ e k s s' w r) fun _ _ _ u => ⟨by rw [u.1], u.2⟩
      · exact j.ret ⟨rfl, r⟩
    · rintro ⟨a, u⟩ ⟨b, _⟩ w ⟨rfl, r⟩
      exact gather_follows value m k l a b u w r
/-- The results of a request under both codes. -/
def Next (Rel : ℕ → View → σ → σ' → j.W → Prop) (k : ℕ) (a : α × Memory E × σ × Cache) (b : α × Memory E × σ' × Cache) (w : j.W) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.2 = b.2.2.2 ∧ Rel k a.2.1.view a.2.2.1 b.2.2.1 w
/-- A request that is no oracle call, where the steps before and after it cost a and b. -/
theorem message_follows (h : Follows j c c' Rel ρ) (value : ∀ v e, Moves j Rel v 0 (c.value e) (c'.value e)) {a b : ℕ} (x : Call E)
    (before : ∀ m, Goes j Rel (Memory.view m) a (q.before x m) (q'.before x m))
    (after : ∀ m, Goes j Rel (Memory.view m) b (q.after x m) (q'.after x m)) (m : Memory E) (k s s' v w)
    (r : Rel (k + b + ρ.of x + a) m.view s s' w) :
    j.J w (message P c q x (m, s, v)) (message P c' q' x (m, s', v)) (Next Rel k) := by
  refine j.bind (before m _ s s' w r) fun s s' w r => j.bind (h.serve x m _ s s' w r) ?_
  rintro ⟨y, m', s⟩ ⟨_, _, s'⟩ w ⟨rfl, rfl, r⟩
  refine j.bind (after m' k s s' w r) fun s s' w r => ?_
  refine j.map (mid := fun a b w' => a.2 = b.2 ∧ Rel k m'.view a.1 b.1 w') ?_ fun _ _ _ e => ⟨rfl, rfl, e.1, e.2⟩
  split_ifs
  exacts [gather_follows value m' k _ s s' v w r, j.ret ⟨rfl, r⟩]
end

/-! ## Whole layers -/
open Proof.Up
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (F : Primitives E) (n N : ℕ) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code : Setting E → Dealt → Code (Two R V) E σ}
  {extra : Setting E → Extra (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)} {code' : Setting E → Dealt → Code (Two R' V') E σ'}
  {extra' : Setting E → Extra (Two R' V') E σ'} {s₀' : σ'} {ok' : σ' → Prop}
theorem vault_profile {o' : Q → Bool} {c : ℕ → ℕ} (h : ∀ P m s v z k, Weigh o' k (((extra P).reads m s v).oracle P m z) (c k)) :
    (vault F n N rel ν up code extra s₀ ok).Profile Call.isOra o' c := by
  rintro x s hx
  cases x <;> try cases hx
  exact ⟨_, Functor.map_map .., fun k => h _ _ _ _ _ k⟩
/-- The setting of a run with the keys κ. -/
abbrev setting (κ : Dealt) : Setting E := ⟨F, n, N, .above κ.1.table⟩
/-- Two layers over two boxes at fixed tables, where each request keeps a relation that may read the whole memory. -/
theorem vault_steps (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
    (Rel : Dealt → Memory E → σ × Cache → σ' × Cache → M.σ × M'.σ → Prop)
    (ups : ∀ (T : M.σ × M'.σ → Prop) z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => T) 0 (up z) (up' z))
    (fin : ∀ κ m s s' t t' (b : Bool), Rel κ m s s' (t, t') → M.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok s.1)) t ≤
      M'.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok' s'.1)) t')
    (step : ∀ κ x m s s' w, Rel κ m s s' w → (simJudge (beside g M.host) (beside g' M'.host)).J w
      (serve (setting F n N κ) (code (setting F n N κ) κ) (extra (setting F n N κ)) x (m, s))
      (serve (setting F n N κ) (code' (setting F n N κ) κ) (extra' (setting F n N κ)) x (m, s'))
      fun a b w' => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel κ a.2.1 a.2.2 b.2.2 w')
    {t₀ t₀'} (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (start : ∀ κ, Rel κ .start (s₀, 0) (s₀', 0) (t₀, t₀')) (B) :
    (M.under (vault F n N rel ν up code extra s₀ ok) g).worth B ≤ (M'.under (vault F n N rel ν' up' code' extra' s₀' ok') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault F n N rel ν up code extra s₀ ok; let L' := vault F n N rel ν' up' code' extra' s₀' ok'
  let Both (a : L.σ) (b : L'.σ) (w : M.σ × M'.σ) : Prop := ∃ κ m s s', a = (κ, m, s) ∧ b = (κ, m, s') ∧ Rel κ m s s' w
  have last (o a b w) (r : Both a b w) : j.J w (L.last o a) (L'.last o b) fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2 := by
    obtain ⟨κ, m, s, s', rfl, rfl, r⟩ := r
    have u := Judge.Still.forges (j := j) (T := fun _ => Rel κ m s s') (fun _ _ _ _ r => r) (ups _) κ.1.table o
      (if rel then m.freed else m.mus) 0 w r
    refine j.map u ?_
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    exact fin κ m s s' t t' b r
  have host (x a b w) (r : Both a b w) : j.J w (L.host x a) (L'.host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨κ, m, s, s', rfl, rfl, r⟩ := r
    exact j.map (step κ x m s s' w r) fun a b _ r => ⟨r.1, κ, a.2.1, a.2.2, b.2.2, rfl, by rw [r.2.1], r.2.2⟩
  have first : j.J (t₀, t₀') (L.first ()) (L'.first ()) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    have s := Judge.Still.start (j := j) (T := fun _ w => w = (t₀, t₀')) (fun _ _ _ _ r => r) (ups _) 0 (t₀, t₀') rfl
    refine j.map (mid := fun a b w => ∃ κ, a = (b.1, κ, .start, s₀) ∧ b.2 = (κ, .start, s₀') ∧ w = (t₀, t₀')) (j.bind s ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j.draw _ fun a _ => j.ret ⟨_, rfl, rfl, r⟩
    · rintro _ ⟨i, _⟩ _ ⟨κ, rfl, rfl, rfl⟩
      exact ⟨rfl, κ, _, _, _, rfl, rfl, start κ⟩
  refine (first_under M L g _).trans_le (le_of_le_of_eq ?_ (first_under M' L' g' _).symm)
  rw [e, e', avg_pure, avg_pure]
  refine first _ _ ?_
  rintro ⟨⟨i, a⟩, t⟩ ⟨⟨_, b⟩, t'⟩ ⟨rfl, r⟩
  exact val_le_rel (h := (M.under L g).host) (fin := (M.under L g).fin) (h' := (M'.under L' g').host) (fin' := (M'.under L' g').fin)
    (fun a b => Both a.1 b.1 (a.2, b.2)) (fun o a b r => last o a.1 b.1 _ r (fun a => M.fin a.1 a.2) (fun a => M'.fin a.1 a.2) fun _ _ l => l)
    (fun x a b G G' r l => (avg_under M L g ..).trans_le (le_of_le_of_eq (host x a.1 b.1 _ r (fun a => G (a.1.1, a.1.2, a.2))
      (fun a => G' (a.1.1, a.1.2, a.2)) fun a b r => by rw [← r.1]; exact l _ _ _ r.2) (avg_under M' L' g' ..).symm)) _ _ _ r
/-- The same from codes that follow each other, with equal caches. -/
theorem vault_le (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
    (Rel : View → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ (T : M.σ × M'.σ → Prop) z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => T) 0 (up z) (up' z))
    (fin : ∀ v s s' t t' (b : Bool) (p : Prop), Rel v s s' (t, t') → M.fin (b && decide (p ∧ ok s)) t ≤ M'.fin (b && decide (p ∧ ok' s')) t')
    (follows : ∀ P κ, Follows (simJudge (beside g M.host) (beside g' M'.host)) (code P κ) (code' P κ) (fun _ => Rel) .zero)
    (reads : ∀ P (m : Memory E) s s' v, Agree (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel m.view s s') 0
      ((extra P).reads m s v) ((extra' P).reads m s' v) m.keys)
    (before : ∀ P x m, Goes (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel) (Memory.view m) 0
      ((extra P).before x m) ((extra' P).before x m))
    (after : ∀ P x m, Goes (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel) (Memory.view m) 0
      ((extra P).after x m) ((extra' P).after x m))
    {t₀ t₀'} (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (start : Rel (fun _ => none, []) s₀ s₀' (t₀, t₀')) (B) :
    (M.under (vault F n N rel ν up code extra s₀ ok) g).worth B ≤ (M'.under (vault F n N rel ν' up' code' extra' s₀' ok') g').worth B := by
  refine vault_steps F n N rel M M' g g' (fun _ m s s' w => s.2 = s'.2 ∧ Rel m.view s.1 s'.1 w) ups (fun κ m s s' t t' b r => ?_)
    ?_ e e' (fun _ => ⟨rfl, start⟩) B
  · simpa only [and_assoc] using fin _ s.1 s'.1 t t' b (¬ m.bad ∧ ¬ m.book.bad) r.2
  rintro κ x m ⟨s, v⟩ ⟨s', _⟩ w ⟨rfl, r⟩
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact Judge.map _ ((reads _ m s s' v).oracle _ m (fun _ _ _ _ r => r) _ 0 w r) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  exact Judge.mono _ (message_follows (follows _ κ) (follows _ κ).value x (before _ x) (after _ x) m 0 s s' v w r)
    fun _ _ _ e => ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩
/-- The own calls of such a layer, for weights w on all its calls. A message costs at most p, and Rel k v s s' n says that n
pays for k more. -/
theorem vault_own {w : Q ⊕ Z → ℕ} {c : Q ⊕ Z → Bool} (le : ∀ y, (c y).toNat ≤ w y) (ρ : Rates) (Rel : ℕ → View → σ → σ → ℕ → Prop)
    (ups : ∀ v s s' z, (countJudge w).Still (Rel · v s s') ρ.u (up z) (up z))
    (follows : ∀ P κ, Follows (countJudge w) (code P κ) (code P κ) Rel ρ)
    (value : ∀ P κ v e, Moves (countJudge w) Rel v 0 ((code P κ).value e) ((code P κ).value e)) {a b p : ℕ}
    (before : ∀ P x m, Goes (countJudge w) Rel (Memory.view m) a ((extra P).before x m) ((extra P).before x m))
    (after : ∀ P x m, Goes (countJudge w) Rel (Memory.view m) b ((extra P).after x m) ((extra P).after x m))
    (price : b + (128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g) + a ≤ p) (start : ∀ k, Rel k (fun _ => none, []) s₀ s₀ k)
    {B : Caller E} {m : ℕ} (hB : Sends Call.isOra B m) :
    (vault F n N rel ν up code extra s₀ ok).Own Call.isOra c B (11 * ρ.u + p * m) := by
  have less (κ : Dealt) (v s s') : ∀ k k' n : ℕ, k ≤ k' → Rel k' v s s' n → Rel k v s s' n :=
    fun _ _ _ => (follows (setting F n N κ) κ).less _ _ _ _ _ _
  refine own_run (vault F n N rel ν up code extra s₀ ok) Call.isOra (w := fun _ => p) le
    (fun k s n => ∃ s', Rel k s.2.1.view s.2.2.1 s' n) (b := 8 * ρ.u) (K := p * m)
    (fun _ _ s _ l ⟨s', r⟩ => ⟨s', less s.1 _ _ _ _ _ _ l r⟩) ?_ ?_ (fun i => costs_sends (hB i) p fun _ _ => le_rfl) fun _ => ?_
  · rintro x k ⟨κ, m, s, v⟩ u hx ⟨s', l⟩
    have := message_follows (P := setting F n N κ) (follows (setting F n N κ) κ) (value _ κ) x (before (setting F n N κ) x)
      (after (setting F n N κ) x) m k s s' v u
      (less κ _ _ _ _ _ _ (by rw [Rates.of, if_neg hx]; omega) l)
    rw [← serve_message _ _ _ hx] at this
    exact Spent.bind this fun _ _ ⟨b, v⟩ => ⟨b.2.2.1, v.2.2.2⟩
  · rintro o s n ⟨s', l⟩
    exact Whole.costs_map (Spent.costs (Judge.Still.forges (less s.1 _ _ _) (ups _ _ _) _ o _ 0 n (by simpa using l)))
  · have κ : Dealt := ((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)
    have := start (8 * ρ.u + p * m + 3 * ρ.u)
    rw [show 11 * ρ.u + p * m = 8 * ρ.u + p * m + 3 * ρ.u by omega]
    exact Spent.bind (Spent.bind (Judge.Still.start (less κ _ _ _) (ups _ _ _) (8 * ρ.u + p * m) _ this)
      (P' := fun y n => Rel (8 * ρ.u + p * m) y.2.2.1.view y.2.2.2 s₀ n) fun _ _ ⟨_, v⟩ _ _ => v.2) fun _ _ v => ⟨s₀, v⟩
end Wide.Steady
end Graupel.Falls
