import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # Layers of the form vault with any verdict: simulations and own calls -/
noncomputable section
namespace Graupel.Falls.Wide.Steady.Ended
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge Proof.Up
open Graupel.Adaptive.Strong (Verdict Asker ended)
open scoped ENNReal
variable {Q Q' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} {Z Z' : Type} {V : Z → Type} {V' : Z' → Type}

/-- A program with no draw and at most k calls costs k times the price of one call. -/
theorem still_plain {j : Judge R R'} {T : ℕ → j.W → Prop} {c : ℕ} (less : ∀ k k' w, k ≤ k' → T k' w → T k w)
    {r : (z : Z) → Prog Q R (V z)} {r'} (h : ∀ z, j.Still T c (r z) (r' z)) {p : Prog Z V β} :
    ∀ {k}, Law.Plain (fun _ => true) p k → j.Still T (k * c) (p.via r) (p.via r') := by
  induction p with
  | ret a => exact fun _ => .pure less a
  | draw d f ih => exact fun u => u.elim
  | ask z f ih =>
    intro k u
    have e : k * c = (k - 1) * c + c := by have := u.2.1; obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩; simp [Nat.add_mul]
    rw [e]; exact (h z).bind fun a => ih a (u.2.2 a)
variable (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
/-- The layer vault with the verdict fin. -/
abbrev closing (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (code : Setting E → Dealt → Code (Two R V) E σ) (extra : Setting E → Extra (Two R V) E σ) (s₀ : σ) (ok : σ → Prop) :=
  ended F n N fin (vault F n N true ν up code extra s₀ ok) id up ok
variable {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code : Setting E → Dealt → Code (Two R V) E σ}
  {extra : Setting E → Extra (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)} {code' : Setting E → Dealt → Code (Two R' V') E σ'}
  {extra' : Setting E → Extra (Two R' V') E σ'} {s₀' : σ'} {ok' : σ' → Prop}
/-- Two layers over two boxes at fixed tables, where each request keeps a relation that may read the whole memory. -/
theorem vault_steps (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
    (Rel : Dealt → Memory E → σ × Cache → σ' × Cache → M.σ × M'.σ → Prop)
    (ups : ∀ (T : M.σ × M'.σ → Prop) z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => T) 0 (up z) (up' z))
    (done : ∀ κ m s s' t t' (b : Bool), Rel κ m s s' (t, t') → M.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok s.1)) t ≤
      M'.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok' s'.1)) t')
    (step : ∀ κ x m s s' w, Rel κ m s s' w → (simJudge (beside g M.host) (beside g' M'.host)).J w
      (serve (setting F n N κ) (code (setting F n N κ) κ) (extra (setting F n N κ)) x (m, s))
      (serve (setting F n N κ) (code' (setting F n N κ) κ) (extra' (setting F n N κ)) x (m, s'))
      fun a b w' => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel κ a.2.1 a.2.2 b.2.2 w')
    {t₀ t₀'} (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (start : ∀ κ, Rel κ .start (s₀, 0) (s₀', 0) (t₀, t₀')) (B) :
    (M.under (closing F n N fin ν up code extra s₀ ok) g).worth B ≤ (M'.under (closing F n N fin ν' up' code' extra' s₀' ok') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := closing F n N fin ν up code extra s₀ ok; let L' := closing F n N fin ν' up' code' extra' s₀' ok'
  let Both (a : L.σ) (b : L'.σ) (w : M.σ × M'.σ) : Prop := ∃ κ m s s', a = (κ, m, s) ∧ b = (κ, m, s') ∧ Rel κ m s s' w
  have last (o a b w) (r : Both a b w) : j.J w (L.last o a) (L'.last o b) fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2 := by
    obtain ⟨κ, m, s, s', rfl, rfl, r⟩ := r
    have u := Judge.Still.via (j := j) (T := fun _ => Rel κ m s s') (fun _ _ _ _ r => r) (ups _) (fin (setting F n N κ) κ m o) 0 w r
    refine j.map u ?_
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    exact done κ m s s' t t' b r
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
    (done : ∀ v s s' t t' (b : Bool) (p : Prop), Rel v s s' (t, t') → M.fin (b && decide (p ∧ ok s)) t ≤ M'.fin (b && decide (p ∧ ok' s')) t')
    (follows : ∀ P κ, Follows (simJudge (beside g M.host) (beside g' M'.host)) (code P κ) (code' P κ) (fun _ => Rel) .zero)
    (reads : ∀ P (m : Memory E) s s' v, Agree (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel m.view s s') 0
      ((extra P).reads m s v) ((extra' P).reads m s' v) m.keys)
    (before : ∀ P x m, Goes (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel) (Memory.view m) 0
      ((extra P).before x m) ((extra' P).before x m))
    (after : ∀ P x m, Goes (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel) (Memory.view m) 0
      ((extra P).after x m) ((extra' P).after x m))
    {t₀ t₀'} (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀')) (start : Rel (fun _ => none, []) s₀ s₀' (t₀, t₀')) (B) :
    (M.under (closing F n N fin ν up code extra s₀ ok) g).worth B ≤ (M'.under (closing F n N fin ν' up' code' extra' s₀' ok') g').worth B := by
  refine vault_steps F n N fin M M' g g' (fun _ m s s' w => s.2 = s'.2 ∧ Rel m.view s.1 s'.1 w) ups (fun κ m s s' t t' b r => ?_)
    ?_ e e' (fun _ => ⟨rfl, start⟩) B
  · simpa only [and_assoc] using done _ s.1 s'.1 t t' b (¬ m.bad ∧ ¬ m.book.bad) r.2
  rintro κ x m ⟨s, v⟩ ⟨s', _⟩ w ⟨rfl, r⟩
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact Judge.map _ ((reads _ m s s' v).oracle _ m (fun _ _ _ _ r => r) _ 0 w r) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  exact Judge.mono _ (message_follows (follows _ κ) (follows _ κ).value x (before _ x) (after _ x) m 0 s s' v w r)
    fun _ _ _ e => ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩
/-- The same from related states. -/
theorem vault_val (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
    (Rel : View → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ (T : M.σ × M'.σ → Prop) z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => T) 0 (up z) (up' z))
    (done : ∀ v s s' t t' (b : Bool) (p : Prop), Rel v s s' (t, t') → M.fin (b && decide (p ∧ ok s)) t ≤ M'.fin (b && decide (p ∧ ok' s')) t')
    (κ : Dealt) (follows : Follows (simJudge (beside g M.host) (beside g' M'.host)) (code (setting F n N κ) κ) (code' (setting F n N κ) κ)
      (fun _ => Rel) .zero)
    (reads : ∀ (m : Memory E) s s' v, Agree (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel m.view s s') 0
      ((extra (setting F n N κ)).reads m s v) ((extra' (setting F n N κ)).reads m s' v) m.keys)
    (before : ∀ x m, Goes (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel) (Memory.view m) 0
      ((extra (setting F n N κ)).before x m) ((extra' (setting F n N κ)).before x m))
    (after : ∀ x m, Goes (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel) (Memory.view m) 0
      ((extra (setting F n N κ)).after x m) ((extra' (setting F n N κ)).after x m))
    (p) (m : Memory E) (s s' v t t') (r : Rel m.view s s' (t, t')) :
    val (M.under (closing F n N fin ν up code extra s₀ ok) g).host (M.under (closing F n N fin ν up code extra s₀ ok) g).fin p ((κ, m, s, v), t) ≤
    val (M'.under (closing F n N fin ν' up' code' extra' s₀' ok') g').host (M'.under (closing F n N fin ν' up' code' extra' s₀' ok') g').fin p
      ((κ, m, s', v), t') := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := closing F n N fin ν up code extra s₀ ok; let L' := closing F n N fin ν' up' code' extra' s₀' ok'
  let Both (a : L.σ) (b : L'.σ) (w : M.σ × M'.σ) : Prop := ∃ m s s' v, a = (κ, m, s, v) ∧ b = (κ, m, s', v) ∧ Rel m.view s s' w
  have last (o a b w) (r : Both a b w) : j.J w (L.last o a) (L'.last o b) fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2 := by
    obtain ⟨m, s, s', v, rfl, rfl, r⟩ := r
    have u := Judge.Still.via (j := j) (T := fun _ => Rel m.view s s') (fun _ _ _ _ r => r) (ups _) (fin (setting F n N κ) κ m o) 0 w r
    refine j.map u ?_
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    simpa only [and_assoc, id] using done _ s s' t t' b (¬ m.bad ∧ ¬ m.book.bad) r
  have host (x a b w) (r : Both a b w) : j.J w (L.host x a) (L'.host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨m, s, s', v, rfl, rfl, r⟩ := r
    refine j.map (mid := Next (fun _ => Rel) 0) ?_ fun a b _ r =>
      ⟨r.1, a.2.1, a.2.2.1, b.2.2.1, a.2.2.2, rfl, by rw [r.2.1, r.2.2.1], r.2.2.2⟩
    by_cases hx : x.isOra
    · cases x <;> try cases hx
      exact j.map ((reads m s s' v).oracle _ m (fun _ _ _ _ r => r) _ 0 w r) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
    · rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
      exact message_follows follows follows.value x (before x) (after x) m 0 s s' v w r
  exact val_le_rel (h := (M.under L g).host) (fin := (M.under L g).fin) (h' := (M'.under L' g').host) (fin' := (M'.under L' g').fin)
    (fun a b => Both a.1 b.1 (a.2, b.2)) (fun o a b r => last o a.1 b.1 _ r (fun a => M.fin a.1 a.2) (fun a => M'.fin a.1 a.2) fun _ _ l => l)
    (fun x a b G G' r l => (avg_under M L g ..).trans_le (le_of_le_of_eq (host x a.1 b.1 _ r (fun a => G (a.1.1, a.1.2, a.2))
      (fun a => G' (a.1.1, a.1.2, a.2)) fun a b r => by rw [← r.1]; exact l _ _ _ r.2) (avg_under M' L' g' ..).symm)) p _ _
    ⟨m, s, s', v, rfl, rfl, r⟩
/-- The own calls of such a layer, for weights w on all its calls. A message costs at most p, and Rel k v s s' n says that n
pays for k more. -/
theorem vault_own {w : Q ⊕ Z → ℕ} {c : Q ⊕ Z → Bool} (le : ∀ y, (c y).toNat ≤ w y) (ρ : Rates) (Rel : ℕ → View → σ → σ → ℕ → Prop)
    (ups : ∀ v s s' z, (countJudge w).Still (Rel · v s s') ρ.u (up z) (up z))
    (follows : ∀ P κ, Follows (countJudge w) (code P κ) (code P κ) Rel ρ)
    (value : ∀ P κ v e, Moves (countJudge w) Rel v 0 ((code P κ).value e) ((code P κ).value e)) {a b p : ℕ}
    (before : ∀ P x m, Goes (countJudge w) Rel (Memory.view m) a ((extra P).before x m) ((extra P).before x m))
    (after : ∀ P x m, Goes (countJudge w) Rel (Memory.view m) b ((extra P).after x m) ((extra P).after x m))
    (price : b + (128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g) + a ≤ p) (start : ∀ k, Rel k (fun _ => none, []) s₀ s₀ k)
    (plain : ∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) {B : Asker E α} {m : ℕ} (hB : Sends Call.isOra B m) :
    (closing F n N fin ν up code extra s₀ ok).Own Call.isOra c B (11 * ρ.u + p * m) := by
  have less (κ : Dealt) (v s s') : ∀ k k' n : ℕ, k ≤ k' → Rel k' v s s' n → Rel k v s s' n :=
    fun _ _ _ => (follows (setting F n N κ) κ).less _ _ _ _ _ _
  refine own_run (closing F n N fin ν up code extra s₀ ok) Call.isOra (w := fun _ => p) le
    (fun k s n => ∃ s', Rel k s.2.1.view s.2.2.1 s' n) (b := 8 * ρ.u) (K := p * m)
    (fun _ _ s _ l ⟨s', r⟩ => ⟨s', less s.1 _ _ _ _ _ _ l r⟩) ?_ ?_ (fun i => costs_sends (hB i) p fun _ _ => le_rfl) fun _ => ?_
  · rintro x k ⟨κ, m, s, v⟩ u hx ⟨s', l⟩
    have := message_follows (P := setting F n N κ) (follows (setting F n N κ) κ) (value _ κ) x (before (setting F n N κ) x)
      (after (setting F n N κ) x) m k s s' v u
      (less κ _ _ _ _ _ _ (by rw [Rates.of, if_neg hx]; omega) l)
    rw [← serve_message _ _ _ hx] at this
    exact Spent.bind this fun _ _ ⟨b, v⟩ => ⟨b.2.2.1, v.2.2.2⟩
  · rintro o s n ⟨s', l⟩
    exact Whole.costs_map (Spent.costs (still_plain (less s.1 _ _ _) (ups _ _ _) (plain _ _ _ o) 0 n (by simpa using l)))
  · have κ : Dealt := ((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)
    have := start (8 * ρ.u + p * m + 3 * ρ.u)
    rw [show 11 * ρ.u + p * m = 8 * ρ.u + p * m + 3 * ρ.u by omega]
    exact Spent.bind (Spent.bind (Judge.Still.start (less κ _ _ _) (ups _ _ _) (8 * ρ.u + p * m) _ this)
      (P' := fun y n => Rel (8 * ρ.u + p * m) y.2.2.1.view y.2.2.2 s₀ n) fun _ _ ⟨_, v⟩ _ _ => v.2) fun _ _ v => ⟨s₀, v⟩
end Graupel.Falls.Wide.Steady.Ended
