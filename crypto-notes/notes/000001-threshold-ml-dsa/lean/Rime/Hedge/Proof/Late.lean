import Common.Hops.Proof.HiddenRelay
import Common.Hops.Proof.Basic
/-! # Calls at hidden names, on the shared table and on private cells

A program calls a table, and makes further calls e that read the point spot n e at the name n of a handle. With names drawn
at random, these calls may read private cells instead, in both directions, at the chance that a call of the table meets such a point. -/
noncomputable section
namespace Rime.Hedge
open Classical Function Common Common.Hop Common.Hop.Key
open scoped ENNReal
variable {O X Y E E' H N α : Type} {VO : O → Type}

abbrev Shared (VO : O → Type) (X Y : Type) : O ⊕ X → Type := Two VO fun _ => Y
abbrev Both (VO : O → Type) (X Y E : Type) : (O ⊕ X) ⊕ E → Type := Two (Shared VO X Y) fun _ => Y
variable (νO : (z : O) → PMF (VO z)) (μ : PMF Y) (pt : E → X)
abbrev shared : (z : O ⊕ X) → PMF (Shared VO X Y z) := laws νO fun _ => μ
abbrev both (E : Type) : (z : (O ⊕ X) ⊕ E) → PMF (Both VO X Y E z) := laws (shared νO μ) fun _ => μ
def early : (c : (O ⊕ X) ⊕ E) → Prog (O ⊕ X) (Shared VO X Y) (Both VO X Y E c)
  | .inl z => .ask z .ret
  | .inr e => .ask (.inr (pt e)) .ret
def Taken (z : O ⊕ X) : Prop := ∃ e, z = .inr (pt e)
def hit : Prog ((O ⊕ X) ⊕ E) (Both VO X Y E) α → Tab (Both VO X Y E) → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, S => avg p fun b => hit (k b) S
  | .ask (.inl z) k, S => if Taken pt z then 1 else cell (both νO μ E) (.inl z) S fun v S => hit (k v) S
  | .ask (.inr e) k, S => cell (both νO μ E) (.inr e) S fun v S => hit (k v) S
def Rel (T : Tab (Shared VO X Y)) (S : Tab (Both VO X Y E)) : Prop :=
  (∀ e, T (.inr (pt e)) = S (.inr e)) ∧ ∀ z, ¬ Taken pt z → T z = S (.inl z)

theorem up_ne {Z : Type} {V : Z → Type} {d : DecidableEq Z} {f : (z : Z) → V z} {a b : Z} {v : V b} (h : a ≠ b) : @update Z V d f b v a = f a :=
  update_of_ne h ..
theorem up_self {Z : Type} {V : Z → Type} {d : DecidableEq Z} {f : (z : Z) → V z} {a : Z} {v : V a} : @update Z V d f a v a = v := update_self ..
theorem avg_ask {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (c : Z) (k : V c → Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) :
    avg (lazy ν (.ask c k) T) φ = cell ν c T fun v T => avg (lazy ν (k v) T) φ := by
  unfold cell
  cases hc : T c with
  | some v => exact congrArg (avg · _) (lazy_ask_some _ hc)
  | none => exact (congrArg (avg · _) (lazy_ask_none _ hc)).trans (avg_bind' _ _ _)
theorem avg_one {β : Type} (p : PMF β) {φ : β → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) : avg p φ ≤ 1 := (avg_mono _ h).trans_eq (Key.avg_const _ _)
variable {pt}
theorem Rel.free {T : Tab (Shared VO X Y)} {S} (r : Rel pt T S) {z} (h : ¬ Taken pt z) (v) :
    Rel pt (@update _ _ (fun a b => propDecidable (a = b)) T z (some v)) (@update _ _ (fun a b => propDecidable (a = b)) S (.inl z) (some v)) :=
  ⟨fun e => by rw [up_ne fun u => h ⟨e, u.symm⟩, up_ne (by simp), r.1], fun z' h' => by
    by_cases u : z' = z
    · subst u; rw [up_self, up_self]
    · rw [up_ne u, up_ne (by simpa using u), r.2 z' h']⟩
theorem Rel.own (inj : Injective pt) {T : Tab (Shared VO X Y)} {S} (r : Rel pt T S) (e) (v : Y) :
    Rel pt (@update _ _ (fun a b => propDecidable (a = b)) T (.inr (pt e)) (some v)) (@update _ _ (fun a b => propDecidable (a = b)) S (.inr e) (some v)) :=
  ⟨fun e' => by
    by_cases u : e' = e
    · subst u; rw [up_self, up_self]
    · rw [up_ne (by simpa using fun a => u (inj a)), up_ne (by simpa using u), r.1], fun z h => by
    rw [up_ne fun u => h ⟨e, u⟩, up_ne (by simp), r.2 z h]⟩
/-- The two readings agree until a call of the table meets a point of a handle. -/
theorem near (inj : Injective pt) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) (p : Prog ((O ⊕ X) ⊕ E) (Both VO X Y E) α) : ∀ T S, Rel pt T S →
    avg (lazy (shared νO μ) (p.via (early pt)) T) φ ≤ avg (lazy (both νO μ E) p S) φ + hit νO μ pt p S ∧
    avg (lazy (both νO μ E) p S) φ ≤ avg (lazy (shared νO μ) (p.via (early pt)) T) φ + hit νO μ pt p S := by
  induction p with
  | ret a => exact fun _ _ _ => ⟨le_self_add, le_self_add⟩
  | draw q k ih =>
    intro T S r
    simp only [Prog.via, lazy, avg_bind', hit, ← avg_add]
    exact ⟨avg_mono _ fun b => (ih b T S r).1, avg_mono _ fun b => (ih b T S r).2⟩
  | ask c k ih =>
    intro T S r
    rcases c with z | e
    · by_cases h : Taken pt z
      · rw [hit, if_pos h]
        exact ⟨(avg_one _ hφ).trans le_add_self, (avg_one _ hφ).trans le_add_self⟩
      rw [hit, if_neg h, show (Prog.ask (.inl z) k).via (early pt) = .ask z fun v => (k v).via (early pt) from rfl, avg_ask, avg_ask]
      unfold cell
      rw [r.2 z h]
      cases S (.inl z) with
      | some v => exact ih v T S r
      | none =>
        exact ⟨(avg_mono _ fun v => (ih v _ _ (r.free h v)).1).trans_eq (avg_add (shared νO μ z) ..),
          (avg_mono _ fun v => (ih v _ _ (r.free h v)).2).trans_eq (avg_add (shared νO μ z) ..)⟩
    · rw [hit, show (Prog.ask (.inr e) k).via (early pt) = .ask (.inr (pt e)) fun v => (k v).via (early pt) from rfl, avg_ask, avg_ask]
      unfold cell
      rw [r.1 e]
      cases S (.inr e) with
      | some v => exact ih v T S r
      | none =>
        exact ⟨(avg_mono _ fun v => (ih v _ _ (r.own inj e v)).1).trans_eq (avg_add μ ..),
          (avg_mono _ fun v => (ih v _ _ (r.own inj e v)).2).trans_eq (avg_add μ ..)⟩

/-- The calls of the table at points that may hold a name. -/
def marked : (O ⊕ X) ⊕ E → Bool | .inl (.inr _) => true | _ => false
variable [Fintype H] [Fintype N] [Nonempty N] (who : E → H) (spot : N → E → X)
def placed (f : H → N) (e : E) : X := spot (f (who e)) e
variable {who spot}
theorem cell_le {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (c : Z) (T : Tab V) {F : V c → Tab V → ℝ≥0∞} {b} (h : ∀ v T, F v T ≤ b) :
    cell ν c T F ≤ b := by
  unfold cell
  cases T c with
  | some v => exact h _ _
  | none => exact (avg_mono _ fun _ => h _ _).trans_eq (Key.avg_const _ _)
theorem hit_le (name : X → N) (hn : ∀ n e, name (spot n e) = n) (p : Prog ((O ⊕ X) ⊕ E) (Both VO X Y E) α) : ∀ n S, Law.Calls marked p n →
    avg (unif (H → N)) (fun f => hit νO μ (placed who spot f) p S) ≤ n * (Fintype.card H * (Fintype.card N : ℝ≥0∞)⁻¹) := by
  induction p with
  | ret a => exact fun _ _ _ => by simp [hit, Key.avg_const]
  | draw q k ih =>
    intro n S c
    simp only [hit]; rw [avg_comm]
    exact (avg_le_avg fun b hb => ih b n S (c b hb)).trans_eq (Key.avg_const _ _)
  | ask c k ih =>
    intro n S h
    rcases c with (z | x) | e
    · have (f : H → N) : ¬ Taken (placed who spot f) (.inl z : O ⊕ X) := fun ⟨_, u⟩ => by cases u
      simp only [hit, this, if_false]; rw [avg_cell]
      exact cell_le _ _ _ fun v S => ih v n S (h.2 v)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := h.1; omega⟩
      calc _ ≤ avg (unif (H → N)) fun f => cell (both νO μ E) (.inl (.inr x)) S (fun v S => hit νO μ (placed who spot f) (k v) S) +
              ∑ i : H, indB (decide (f i = name x)) := by
            refine avg_mono _ fun f => ?_
            rw [hit]; split
            · next t =>
              obtain ⟨e, u⟩ := t
              obtain rfl : x = placed who spot f e := Sum.inr.inj u
              refine le_trans ?_ (le_add_left (Finset.single_le_sum (f := fun i => indB (decide (f i = name (placed who spot f e))))
                (fun _ _ => zero_le) (Finset.mem_univ (who e))))
              simp [indB, placed, hn]
            · exact le_self_add
        _ ≤ _ := by
            rw [avg_add, avg_sum, avg_cell]
            simp only [avg_name, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            rw [Nat.cast_succ, add_mul, one_mul]
            exact add_le_add (cell_le _ _ _ fun v S => ih v m S (h.2 v)) le_rfl
    · simp only [hit]; rw [avg_cell]
      exact cell_le _ _ _ fun v S => ih v n S (h.2 v)
/-- The loss for n marked calls: a call meets a name, or two names are equal. -/
def loss (H N : Type) [Fintype H] [Fintype N] (n : ℕ) : ℝ := n * Fintype.card H / Fintype.card N + Fintype.card H ^ 2 / (2 * Fintype.card N)
theorem late (i : Fintype (H → N)) (name : X → N) (hn : ∀ n e, name (spot n e) = n) (apart : ∀ n e e', who e = who e' → spot n e = spot n e' → e = e')
    (p : Prog ((O ⊕ X) ⊕ E) (Both VO X Y E) Bool) {n} (c : Law.Calls marked p n) :
    let a := (((@unif (H → N) i _).bind fun f => lazy (shared νO μ) (p.via (early (placed who spot f))) fun _ => none) true).toReal
    let b := (lazy (both νO μ E) p (fun _ => none) true).toReal
    a ≤ b + loss H N n ∧ b ≤ a + loss H N n := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  have pos : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  let bad (f : H → N) := hit νO μ (placed who spot f) p (fun _ => none) + indB (decide (¬ Injective f))
  have small : avg (unif (H → N)) bad ≤ .ofReal (loss H N n) := by
    rw [avg_add, loss, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((hit_le νO μ name hn p n _ c).trans_eq ?_) clash
    rw [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_assoc]
  have step (f : H → N) : avg (lazy (shared νO μ) (p.via (early (placed who spot f))) fun _ => none) indB ≤
        avg (lazy (both νO μ E) p fun _ => none) indB + bad f ∧ avg (lazy (both νO μ E) p fun _ => none) indB ≤
        avg (lazy (shared νO μ) (p.via (early (placed who spot f))) fun _ => none) indB + bad f := by
    by_cases inj : Injective f
    · have i : Injective (placed who spot f) := fun e e' u => by
        have w : who e = who e' := inj (by rw [← hn (f (who e)) e, ← hn (f (who e')) e']; exact congrArg name u)
        exact apart (f (who e)) e e' w (u.trans (by rw [placed, w]))
      have := near νO μ i ind_le p (fun _ => none) (fun _ => none) ⟨fun _ => rfl, fun _ _ => rfl⟩
      exact ⟨this.1.trans (add_le_add le_rfl le_self_add), this.2.trans (add_le_add le_rfl le_self_add)⟩
    · have : (1 : ℝ≥0∞) ≤ bad f := le_add_left (by simp [indB, inj])
      exact ⟨(avg_one _ ind_le).trans (le_add_left this), (avg_one _ ind_le).trans (le_add_left this)⟩
  have real {x y : ℝ≥0∞} (hy : y ≠ ⊤) (h : x ≤ y + .ofReal (loss H N n)) : x.toReal ≤ y.toReal + loss H N n := by
    have l : 0 ≤ loss H N n := by unfold loss; positivity
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg l, ENNReal.ofReal_toReal hy]
  refine ⟨real (PMF.apply_ne_top _ _) ?_, real (PMF.apply_ne_top _ _) ?_⟩ <;> rw [← avg_ind, ← avg_ind, avg_bind']
  · refine (avg_mono _ fun f => (step f).1).trans ?_
    rw [avg_add, Key.avg_const]; exact add_le_add le_rfl small
  · refine (Key.avg_const (unif (H → N)) _).symm.le.trans ((avg_mono _ fun f => (step f).2).trans ?_)
    rw [avg_add]; exact add_le_add le_rfl small

/-! ## Private cells as a table in the state -/
/-- Answers the calls of the second kind from a table that it fills by draws. -/
def keep : (c : (O ⊕ X) ⊕ E ⊕ E') → (E' → Option Y) → Prog ((O ⊕ X) ⊕ E) (Both VO X Y E) (Both VO X Y (E ⊕ E') c × (E' → Option Y))
  | .inl z, t => .ask (.inl z) fun v => .ret (v, t)
  | .inr (.inl e), t => .ask (.inr e) fun v => .ret (v, t)
  | .inr (.inr e), t => (t e).elim (.draw μ fun v => .ret (v, update t e (some v))) fun v => .ret (v, t)
def joined (S : Tab (Both VO X Y E)) (t : E' → Option Y) : Tab (Both VO X Y (E ⊕ E'))
  | .inl z => S (.inl z) | .inr (.inl e) => S (.inr e) | .inr (.inr e) => t e
omit [Fintype H] [Fintype N] [Nonempty N] in
theorem kept (p : Prog ((O ⊕ X) ⊕ E ⊕ E') (Both VO X Y (E ⊕ E')) α) : ∀ S t,
    lazy (both νO μ (E ⊕ E')) p (joined S t) = lazy (both νO μ E) (Prod.fst <$> p.serve (keep μ) t) S := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun S t => congrArg q.bind (funext fun b => ih b S t)
  | ask c k ih =>
    intro S t
    rcases c with z | e | e
    · show _ = lazy _ (.ask (.inl z) fun v => Prod.fst <$> (k v).serve (keep μ) t) S
      cases h : S (.inl z) with
      | some v => rw [lazy_ask_some _ h, lazy_ask_some _ (show joined S t (Sum.inl z) = _ from h), ih]
      | none =>
        rw [lazy_ask_none _ h, lazy_ask_none _ (show joined S t (Sum.inl z) = _ from h)]
        refine congrArg _ (funext fun v => Eq.trans (congrArg _ (funext fun c => ?_)) (ih v _ t))
        rcases c with z' | e' | e'
        · by_cases u : z' = z
          · subst u; simp only [joined, up_self]
          · rw [up_ne (by simpa using u), joined, joined, up_ne (by simpa using u)]
        · rw [up_ne (by simp), joined, joined, up_ne (by simp)]
        · rw [up_ne (by simp)]; rfl
    · show _ = lazy _ (.ask (.inr e) fun v => Prod.fst <$> (k v).serve (keep μ) t) S
      cases h : S (.inr e) with
      | some v => rw [lazy_ask_some _ h, lazy_ask_some _ (show joined S t (Sum.inr (Sum.inl e)) = _ from h), ih]
      | none =>
        rw [lazy_ask_none _ h, lazy_ask_none _ (show joined S t (Sum.inr (Sum.inl e)) = _ from h)]
        refine congrArg _ (funext fun v => Eq.trans (congrArg _ (funext fun c => ?_)) (ih v _ t))
        rcases c with z' | e' | e'
        · rw [up_ne (by simp), joined, joined, up_ne (by simp)]
        · by_cases u : e' = e
          · subst u; simp only [joined, up_self]
          · rw [up_ne (by simpa using u), joined, joined, up_ne (by simpa using u)]
        · rw [up_ne (by simp)]; rfl
    · rw [Prog.serve, keep]
      cases h : t e with
      | some v => rw [lazy_ask_some _ (show joined S t (Sum.inr (Sum.inr e)) = _ from h), ih]; rfl
      | none =>
        rw [lazy_ask_none _ (show joined S t (Sum.inr (Sum.inr e)) = _ from h)]
        refine congrArg (PMF.bind μ) (funext fun v => Eq.trans (congrArg _ (funext fun c => ?_)) (ih v S (update t e (some v))))
        rcases c with z' | e' | e'
        · rw [up_ne (by simp)]; rfl
        · rw [up_ne (by simp)]; rfl
        · by_cases u : e' = e
          · subst u; simp only [joined, up_self]
          · rw [up_ne (by simpa using u), joined, joined, up_ne u]
end Rime.Hedge
