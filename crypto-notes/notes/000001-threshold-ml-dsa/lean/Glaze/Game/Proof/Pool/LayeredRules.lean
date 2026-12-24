import Common.Tools.OracleTable
/-! # Two programs under two hosts, step by step -/
noncomputable section
namespace Glaze.Game.Hybrid.Lay
open Common Function Classical
open scoped ENNReal
variable {Q Q' Q₁ α β γ δ σ τ σ₁ : Type} {R : Q → Type} {R' : Q' → Type} {R₁ : Q₁ → Type}

/-- A coupling with no loss. -/
def Cp (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop := Coupled Rel 1 0 p q
namespace Cp
variable {Rel Rel' : α → β → Prop} {p : PMF α} {q : PMF β} {Out : γ → δ → Prop}
theorem mono (c : Cp Rel p q) (h : ∀ a b, Rel a b → Rel' a b) : Cp Rel' p q := Coupled.mono c h le_rfl le_rfl
theorem pure {a b} (r : Rel a b) : Cp Rel (.pure a) (.pure b) := Coupled.pure r
theorem bind {f : α → PMF γ} {g : β → PMF δ} (c : Cp Rel p q) (c₂ : ∀ a b, Rel a b → Cp Out (f a) (g b)) :
    Cp Out (p.bind f) (q.bind g) := by simpa [Cp] using Coupled.bind c c₂
theorem map {f : α → γ} {g : β → δ} (c : Cp (fun a b => Out (f a) (g b)) p q) : Cp Out (p.map f) (q.map g) := Coupled.map c
theorem map_left {f : α → γ} {Out : γ → β → Prop} (c : Cp (fun a b => Out (f a) b) p q) : Cp Out (p.map f) q := by
  have := map (g := id) c; rwa [PMF.map_id] at this
theorem map_right {g : β → δ} {Out : α → δ → Prop} (c : Cp (fun a b => Out a (g b)) p q) : Cp Out p (q.map g) := by
  have := map (f := id) c; rwa [PMF.map_id] at this
theorem of_map_right {g : β → δ} {Out : α → δ → Prop} (c : Cp Out p (q.map g)) : Cp (fun a b => Out a (g b)) p q :=
  Coupled.of_map (f := id) (by rwa [PMF.map_id])
theorem of_map_left {f : α → γ} {Out : γ → β → Prop} (c : Cp Out (p.map f) q) : Cp (fun a b => Out (f a) b) p q :=
  Coupled.of_map (g := id) (by rwa [PMF.map_id])
theorem same {Rel : α → α → Prop} (p : PMF α) (h : ∀ a ∈ p.support, Rel a a) : Cp Rel p p := fun F F' _ hF => by
  simpa using mean_mono p fun a ha => hF a a (h a ha)
theorem draw {f : α → PMF γ} {g : α → PMF δ} (p : PMF α) (c : ∀ a ∈ p.support, Cp Out (f a) (g a)) : Cp Out (p.bind f) (p.bind g) :=
  (same (Rel := fun a b => a = b ∧ a ∈ p.support) p fun _ h => ⟨rfl, h⟩).bind fun a _ e => e.1 ▸ c a e.2
theorem maps {f : α → γ} {g : α → δ} (p : PMF α) (c : ∀ a ∈ p.support, Out (f a) (g a)) : Cp Out (p.map f) (p.map g) :=
  map (same p c)
theorem right {Out : α → δ → Prop} {g : β → PMF δ} (c : ∀ b ∈ q.support, Cp Out p (g b)) : Cp Out p (q.bind g) := fun F F' h1 hF => by
  rw [mean_bind, one_mul, add_zero]
  exact le_mean _ fun b hb => by simpa using c b hb F F' h1 hF
theorem left {Out : γ → β → Prop} {f : α → PMF γ} (c : ∀ a ∈ p.support, Cp Out (f a) q) : Cp Out (p.bind f) q := fun F F' h1 hF => by
  rw [mean_bind]; exact mean_le _ fun a ha => c a ha F F' h1 hF
theorem and_left {E : α → Prop} (c : Cp Rel p q) (h : ∀ a ∈ p.support, E a) : Cp (fun a b => Rel a b ∧ E a) p q := fun F F' h1 hF => by
  refine le_trans (le_of_eq (mean_congr _ fun a ha => (if_pos (h a ha)).symm)) (c (fun a => if E a then F a else 0) F' (fun a => ?_)
    fun a b r => ?_)
  · split_ifs; exacts [h1 a, zero_le]
  · split_ifs with e; exacts [hF a b ⟨r, e⟩, zero_le]
theorem event (c : Cp Rel p q) {E : α → Prop} {E' : β → Prop} (h : ∀ a b, Rel a b → E a → E' b) :
    mean p (fun a => ind (E a)) ≤ mean q fun b => ind (E' b) := by
  simpa using c _ _ (fun a => ind_le_one (E a)) fun a b r => ind_mono (h a b r)
end Cp
attribute [irreducible] Cp

/-- What answers calls. -/
abbrev Host (Q : Type) (R : Q → Type) (σ : Type) := (x : Q) → σ → PMF (R x × σ)
/-- The runs of two programs are coupled so that results and last states meet `Post`. -/
def Sim (h : Host Q R σ) (h' : Host Q' R' τ) (p : Prog Q R α) (s : σ) (q : Prog Q' R' β) (t : τ) (Post : α → σ → β → τ → Prop) : Prop :=
  Cp (fun a b => Post a.1 a.2 b.1 b.2) (lawWith h p s) (lawWith h' q t)
/-- On each path all calls meet `ok` and the result meets `P`. -/
def Runs (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Runs ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Runs ok P (k r)
namespace Sim
variable {h : Host Q R σ} {h' : Host Q' R' τ} {p : Prog Q R α} {q : Prog Q' R' β} {s : σ} {t : τ} {P P' : α → σ → β → τ → Prop}
  {Post : γ → σ → δ → τ → Prop}
theorem mono (c : Sim h h' p s q t P) (m : ∀ a s b t, P a s b t → P' a s b t) : Sim h h' p s q t P' :=
  Cp.mono c fun _ _ => m _ _ _ _
theorem congr_left {p' s'} (e : lawWith h p s = lawWith h p' s') (c : Sim h h' p' s' q t P) : Sim h h' p s q t P := by
  unfold Sim; rw [e]; exact c
theorem congr_right {q' t'} (e : lawWith h' q t = lawWith h' q' t') (c : Sim h h' p s q' t' P) : Sim h h' p s q t P := by
  unfold Sim; rw [e]; exact c
theorem of_laws {μ ν} (e : lawWith h p s = μ) (e' : lawWith h' q t = ν) (c : Cp (fun a b => P a.1 a.2 b.1 b.2) μ ν) : Sim h h' p s q t P := by
  unfold Sim; rw [e, e']; exact c
theorem pure {a b} (r : P a s b t) : Sim h h' (Pure.pure a) s (Pure.pure b) t P := Cp.pure r
theorem seq {f : α → Prog Q R γ} {g : β → Prog Q' R' δ} (c : Sim h h' p s q t P)
    (c₂ : ∀ a s b t, P a s b t → Sim h h' (f a) s (g b) t Post) : Sim h h' (p >>= f) s (q >>= g) t Post := by
  unfold Sim; rw [lawWith_seq, lawWith_seq]; exact Cp.bind c fun a b r => c₂ _ _ _ _ r
theorem map_left {f : α → γ} {Post : γ → σ → β → τ → Prop} (c : Sim h h' p s q t fun a => Post (f a)) : Sim h h' (f <$> p) s q t Post := by
  unfold Sim; rw [lawWith_map]; exact Cp.map_left c
theorem map_right {g : β → δ} {Post : α → σ → δ → τ → Prop} (c : Sim h h' p s q t fun a s b => Post a s (g b)) :
    Sim h h' p s (g <$> q) t Post := by
  unfold Sim; rw [lawWith_map]; exact Cp.map_right c
theorem map {f : α → γ} {g : β → δ} (c : Sim h h' p s q t fun a s b => Post (f a) s (g b)) : Sim h h' (f <$> p) s (g <$> q) t Post :=
  map_left (map_right c)
theorem map_seq {f : α → γ} {g : β → Prog Q' R' δ} (c : Sim h h' p s q t P)
    (c₂ : ∀ a s b t, P a s b t → Sim h h' (Pure.pure (f a)) s (g b) t Post) : Sim h h' (f <$> p) s (q >>= g) t Post := seq c c₂
theorem draw {f : α → Prog Q R γ} {g : α → Prog Q' R' δ} (l : PMF α) (c : ∀ a ∈ l.support, Sim h h' (f a) s (g a) t Post) :
    Sim h h' (sample l >>= f) s (sample l >>= g) t Post := Cp.draw l c
/-- A part of the right side that the left side lacks. -/
theorem right {p : Prog Q R γ} {g : β → Prog Q' R' δ} (c : ∀ r ∈ (lawWith h' q t).support, Sim h h' p s (g r.1) r.2 Post) :
    Sim h h' p s (q >>= g) t Post := by
  unfold Sim; rw [lawWith_seq]; exact Cp.right c
theorem right_pure {p : Prog Q R γ} {g : β → Prog Q' R' δ} {b t'} (e : lawWith h' q t = .pure (b, t')) (c : Sim h h' p s (g b) t' Post) :
    Sim h h' p s (q >>= g) t Post := right fun r hr => by rw [e, PMF.mem_support_pure_iff] at hr; subst hr; exact c
theorem left_pure {q : Prog Q' R' δ} {f : α → Prog Q R γ} {a s'} (e : lawWith h p s = .pure (a, s')) (c : Sim h h' (f a) s' q t Post) :
    Sim h h' (p >>= f) s q t Post := congr_left (by rw [lawWith_seq, e, PMF.pure_bind]) c
theorem both_pure {a b t'} (e : lawWith h' q t = .pure (b, t')) (c : P a s b t') : Sim h h' (Pure.pure a) s q t P :=
  congr_right (q' := Pure.pure b) e (pure c)
theorem and_left {E : α → Prop} (c : Sim h h' p s q t P) (e : ∀ r ∈ (lawWith h p s).support, E r.1) :
    Sim h h' p s q t fun a s b t => P a s b t ∧ E a := Cp.and_left c e
theorem pure_left {a} (c : ∀ r ∈ (lawWith h' q t).support, P a s r.1 r.2) : Sim h h' (Pure.pure a) s q t P := by
  rw [← bind_pure q]; exact right fun r hr => pure (c r hr)
theorem ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p' q'} (e : c ↔ c') (y : c → Sim h h' p s q t P)
    (n : ¬ c → Sim h h' p' s q' t P) : Sim h h' (if c then p else p') s (if c' then q else q') t P := by
  by_cases x : c
  · rw [if_pos x, if_pos (e.1 x)]; exact y x
  · rw [if_neg x, if_neg (mt e.2 x)]; exact n x
theorem serve_left {k : (x : Q₁) → σ₁ → Prog Q R (R₁ x × σ₁)} {p : Prog Q₁ R₁ α} {u : σ₁} {P : α × σ₁ → σ → β → τ → Prop}
    (c : Sim (under h k) h' p (u, s) q t fun a w => P (a, w.1) w.2) : Sim h h' (p.serve k u) s q t P := by
  unfold Sim; rw [lawWith_serve]; exact Cp.map_left c
theorem serve_right {k : (x : Q₁) → σ₁ → Prog Q' R' (R₁ x × σ₁)} {q : Prog Q₁ R₁ β} {u : σ₁} {P : α → σ → β × σ₁ → τ → Prop}
    (c : Sim h (under h' k) p s q (u, t) fun a s b w => P a s (b, w.1) w.2) : Sim h h' p s (q.serve k u) t P := by
  unfold Sim; rw [lawWith_serve]; exact Cp.map_right c
theorem under_left {k : (x : Q₁) → σ₁ → Prog Q R (R₁ x × σ₁)} {x : Q₁} {u : σ₁} {P : R₁ x → σ₁ × σ → β → τ → Prop}
    (c : Sim h h' (k x u) s q t fun a s => P a.1 (a.2, s)) : Sim (under h k) h' (call x) (u, s) q t P := by
  unfold Sim; rw [lawWith_call]; exact Cp.map_left c
theorem under_right {k : (x : Q₁) → σ₁ → Prog Q' R' (R₁ x × σ₁)} {x : Q₁} {u : σ₁} {P : α → σ → R₁ x → σ₁ × τ → Prop}
    (c : Sim h h' p s (k x u) t fun a s b t => P a s b.1 (b.2, t)) : Sim h (under h' k) p s (call x) (u, t) P := by
  unfold Sim; rw [lawWith_call]; exact Cp.map_right c
/-- One program, with its calls answered in two ways. -/
theorem via {ok : Q₁ → Prop} {E : α → Prop} {Inv : σ → τ → Prop} {k : (x : Q₁) → Prog Q R (R₁ x)} {k' : (x : Q₁) → Prog Q' R' (R₁ x)}
    (step : ∀ x s t, ok x → Inv s t → Sim h h' (k x) s (k' x) t fun a s b t => a = b ∧ Inv s t)
    {p : Prog Q₁ R₁ α} (hp : Runs ok E p) (i : Inv s t) :
    Sim h h' (p.via k) s (p.via k') t fun a s b t => a = b ∧ E a ∧ Inv s t := by
  induction p generalizing s t with
  | ret a => exact pure ⟨rfl, hp, i⟩
  | draw l f ih => exact draw l fun a _ => ih a (hp a) i
  | ask x f ih => exact seq (step x s t hp.1 i) fun a s b t e => e.1 ▸ ih a (hp.2 a) e.2
theorem via_right {ok : Q → Prop} {E : α → Prop} {Inv : σ → τ → Prop} {k' : (x : Q) → Prog Q' R' (R x)}
    (step : ∀ x s t, ok x → Inv s t → Sim h h' (call x) s (k' x) t fun a s b t => a = b ∧ Inv s t)
    (hp : Runs ok E p) (i : Inv s t) : Sim h h' p s (p.via k') t fun a s b t => a = b ∧ E a ∧ Inv s t := by
  have := via step hp i; rwa [via_self] at this
theorem run {h' : Host Q R τ} {ok : Q → Prop} {E : α → Prop} {Inv : σ → τ → Prop}
    (step : ∀ x s t, ok x → Inv s t → Sim h h' (call x) s (call x) t fun a s b t => a = b ∧ Inv s t)
    (hp : Runs ok E p) (i : Inv s t) : Sim h h' p s p t fun a s b t => a = b ∧ E a ∧ Inv s t := by
  have := via_right step hp i; rwa [via_self] at this
/-- A loop, where what each pass leaves stays true as the left state grows. -/
theorem each {Inv : σ → τ → Prop} {Le : σ → σ → Prop} (refl : ∀ s, Le s s) (trans : ∀ s s' s'', Le s s' → Le s' s'' → Le s s'') {n : ℕ}
    {f : Fin n → Prog Q R α} {g : Fin n → Prog Q' R' β} {E : Fin n → α → β → σ → Prop} (stays : ∀ j a b s s', Le s s' → E j a b s → E j a b s')
    (step : ∀ j s t, Inv s t → Sim h h' (f j) s (g j) t fun a s' b t' => Inv s' t' ∧ Le s s' ∧ E j a b s') (i : Inv s t) :
    Sim h h' (Common.each n f) s (Common.each n g) t fun a s' b t' => Inv s' t' ∧ Le s s' ∧ ∀ j, E j (a j) (b j) s' := by
  induction n generalizing s t with
  | zero => exact pure ⟨i, refl s, fun j => j.elim0⟩
  | succ n ih =>
    exact seq (step 0 s t i) fun a s₁ b t₁ e => seq (ih (fun j => stays j.succ) (fun j => step j.succ) e.1) fun v s₂ w t₂ e' =>
      pure ⟨e'.1, trans _ _ _ e.2.1 e'.2.1, fun j => Fin.cases (stays 0 _ _ _ _ e'.2.1 e.2.2) (fun j => e'.2.2 j) j⟩
/-- A loop with equal values. -/
theorem each_eq {Inv : σ → τ → Prop} {n : ℕ} {f : Fin n → Prog Q R α} {g : Fin n → Prog Q' R' α}
    (step : ∀ j s t, Inv s t → Sim h h' (f j) s (g j) t fun a s b t => a = b ∧ Inv s t) (i : Inv s t) :
    Sim h h' (Common.each n f) s (Common.each n g) t fun a s b t => a = b ∧ Inv s t :=
  (each (Le := fun _ _ => True) (E := fun _ a b _ => a = b) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ e => e)
    (fun j s t i => (step j s t i).mono fun _ _ _ _ e => ⟨e.2, trivial, e.1⟩) i).mono fun _ _ _ _ e => ⟨funext e.2.2, e.1⟩
end Sim
theorem law_each_pure {h : Host Q R σ} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {s : σ}
    (e : ∀ j, lawWith h (f j) s = .pure (v j, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih fun j => e j.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail v)
theorem law_under {g : Host Q' R' τ} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (x : Q) (s : σ) (t : τ) :
    lawWith (under g k) (call x) (s, t) = (lawWith g (k x s) t).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
section
variable {Z : Type} {V : Z → Type}
/-- The table with one more value. -/
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
@[simp] theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne {T : Tab V} {z y : Z} {v : V z} (h : y ≠ z) : put T z v y = T y := update_of_ne h ..
theorem put_eq {T : Tab V} {z : Z} {v : V z} (h : T z = some v) : put T z v = T := by rw [put, ← h, update_eq_self]
/-- A cell of a table: its value, or a fresh draw. -/
theorem ro_eq (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : ro ν z T = ((T z).elim (ν z) .pure).map fun v => (v, put T z v) := by
  rcases e : T z with _ | v
  · exact ro_none ν e
  · rw [ro_some ν e, Option.elim_some, PMF.pure_map, put_eq e]
end
theorem mem_cell {o : Option α} {l : PMF α} {v w : α} (h : v ∈ (o.elim l .pure).support) (e : o = some w) : v = w := by
  subst e; simpa using h

namespace Runs
variable {ok : Q → Prop} {P : α → Prop} {P' : β → Prop}
theorem pure {a : α} (h : P a) : Runs ok P (Pure.pure a : Prog Q R α) := h
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Runs ok P p) (hf : ∀ a, P a → Runs ok P' (f a)) : Runs ok P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem seq {p : Prog Q R α} {f : α → Prog Q R β} (h : Runs ok (fun _ => True) p) (hf : ∀ a, Runs ok P' (f a)) : Runs ok P' (p >>= f) :=
  h.bind fun a _ => hf a
theorem map {p : Prog Q R α} {f : α → β} (h : Runs ok (fun a => P' (f a)) p) : Runs ok P' (f <$> p) := h.bind fun _ h => h
theorem call {x : Q} (h : ok x) : Runs ok (fun _ => True) (Common.call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem sample (p : PMF α) : Runs ok (fun _ => True) (Common.sample p : Prog Q R α) := fun _ => trivial
theorem ite {c : Prop} {_ : Decidable c} {p p' : Prog Q R α} (h : c → Runs ok P p) (h' : ¬ c → Runs ok P p') :
    Runs ok P (if c then p else p') := by split_ifs with e; exacts [h e, h' e]
theorem all (p : Prog Q R α) : Runs (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Runs ok (fun _ => True) (f i)) : Runs ok (fun _ => True) (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).seq fun a => (ih fun i => h i.succ).seq fun v => trivial
end Runs

end Glaze.Game.Hybrid.Lay
