import Common.Tools.Prog
import Common.Tools.Calls
import Common.Tools.Same

/-! # Programs beside a memory that follows their calls -/
noncomputable section
namespace MoulinTables.Opened.Step
open Common Function Classical Common.Prog
variable {Q Q' Q₁ Q₂ α β σ τ τ₁ : Type} {R : Q → Type} {R' : Q' → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}

/-- Each call is allowed by the memory at its time, and the end meets `post`. -/
def Runs (ok : Q → τ → Prop) (upd : (c : Q) → R c → τ → τ) : Prog Q R α → τ → (α → τ → Prop) → Prop
  | .ret a, h, post => post a h
  | .draw _ k, h, post => ∀ b, Runs ok upd (k b) h post
  | .ask c k, h, post => ok c h ∧ ∀ r, Runs ok upd (k r) (upd c r h) post

variable {ok : Q → τ → Prop} {upd : (c : Q) → R c → τ → τ} {ok' : Q' → τ → Prop} {upd' : (c : Q') → R' c → τ → τ} {h : τ}
namespace Runs
theorem bind {x : Prog Q R α} {f : α → Prog Q R β} {mid post} (a : Runs ok upd x h mid) (b : ∀ v h', mid v h' → Runs ok upd (f v) h' post) :
    Runs ok upd (x >>= f) h post := by
  induction x generalizing h with
  | ret v => exact b v h a
  | draw _ _ ih => exact fun v => ih v (a v)
  | ask _ _ ih => exact ⟨a.1, fun v => ih v (a.2 v)⟩
theorem map {x : Prog Q R α} {f : α → β} {mid} {post : β → τ → Prop} (a : Runs ok upd x h mid) (b : ∀ v h', mid v h' → post (f v) h') :
    Runs ok upd (f <$> x) h post := by
  rw [map_eq_pure_bind]; exact a.bind b
theorem mono {x : Prog Q R α} {mid post} (a : Runs ok upd x h mid) (b : ∀ v h', mid v h' → post v h') : Runs ok upd x h post := by
  have := a.map (f := id) b; rwa [id_map] at this
theorem call {c : Q} {post : R c → τ → Prop} (a : ok c h) (b : ∀ r, post r (upd c r h)) : Runs ok upd (call c) h post := ⟨a, b⟩
theorem ite {c : Prop} [Decidable c] {x y : Prog Q R α} {post} (a : c → Runs ok upd x h post) (b : ¬ c → Runs ok upd y h post) :
    Runs ok upd (if c then x else y) h post := by
  split
  exacts [a ‹_›, b ‹_›]
/-- A program with no marked call leaves the memory as it is. -/
theorem quiet {o : Q → Bool} {x : Prog Q R α} {P : α → Prop} (c : x.Calls o 0) (l : Leaves P x)
    (e : ∀ z, o z = false → ok z h ∧ ∀ r, upd z r h = h) : Runs ok upd x h fun a h' => h' = h ∧ P a := by
  induction x with
  | ret v => exact ⟨rfl, l⟩
  | draw _ _ ih => exact fun v => ih v (c v) (l v)
  | ask z k ih =>
    have hz : o z = false := by simpa using c.1
    exact ⟨(e z hz).1, fun r => by rw [(e z hz).2]; exact ih r (by simpa using c.2 r) (l r)⟩
/-- A host whose steps move the memory as the calls do. -/
theorem serve {k : (c : Q) → σ → Prog Q' R' (R c × σ)} (I : σ → τ → Prop)
    (e : ∀ c s h, I s h → ok c h → Runs ok' upd' (k c s) h fun r h' => h' = upd c r.1 h ∧ I r.2 h')
    {x : Prog Q R α} {post} (a : Runs ok upd x h post) {s} (i : I s h) : Runs ok' upd' (x.serve k s) h fun r h' => post r.1 h' ∧ I r.2 h' := by
  induction x generalizing h s with
  | ret v => exact ⟨a, i⟩
  | draw _ _ ih => exact fun v => ih v (a v) i
  | ask c f ih => exact (e c s h i a.1).bind fun r h' m => ih r.1 (m.1 ▸ a.2 r.1) m.2
theorem via {g : (c : Q) → Prog Q' R' (R c)} (e : ∀ c h, ok c h → Runs ok' upd' (g c) h fun r h' => h' = upd c r h)
    {x : Prog Q R α} {post} (a : Runs ok upd x h post) : Runs ok' upd' (x.via g) h post := by
  induction x generalizing h with
  | ret v => exact a
  | draw _ _ ih => exact fun v => ih v (a v)
  | ask c f ih => exact (e c h a.1).bind fun r h' m => ih r (m ▸ a.2 r)
/-- A host whose steps keep an invariant serves each program. -/
theorem steps {k : (c : Q') → σ → Prog Q R (R' c × σ)} (I : σ → τ → Prop) (e : ∀ c s h, I s h → Runs ok upd (k c s) h fun r h' => I r.2 h')
    (x : Prog Q' R' α) {s} (i : I s h) : Runs ok upd (x.serve k s) h fun r h' => I r.2 h' := by
  induction x generalizing h s with
  | ret v => exact i
  | draw _ _ ih => exact fun v => ih v i
  | ask c f ih => exact (e c s h i).bind fun r h' m => ih r.1 m
end Runs

theorem leaves_bind {J : α → Prop} {P : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (hx : Leaves J x) (h : ∀ a, J a → Leaves P (f a)) :
    Leaves P (x >>= f) := by
  induction x with
  | ret a => exact h a hx
  | draw _ _ ih => exact fun b => ih b (hx b)
  | ask _ _ ih => exact fun b => ih b (hx b)
theorem leaves_true (x : Prog Q R α) : Leaves (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_seq {P : β → Prop} (x : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (x >>= f) :=
  leaves_bind (leaves_true x) fun a _ => h a
theorem leaves_map {P : β → Prop} (x : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> x) := by
  rw [map_eq_pure_bind]; exact leaves_seq x h
theorem leaves_map' {J : α → Prop} {P : β → Prop} {x : Prog Q R α} {f : α → β} (hx : Leaves J x) (h : ∀ a, J a → P (f a)) : Leaves P (f <$> x) := by
  rw [map_eq_pure_bind]; exact leaves_bind hx h
theorem leaves_via {J : α → Prop} {x : Prog Q R α} (hx : Leaves J x) (g : (c : Q) → Prog Q' R' (R c)) : Leaves J (x.via g) := by
  induction x with
  | ret a => exact hx
  | draw _ _ ih => exact fun b => ih b (hx b)
  | ask c k ih => exact leaves_seq (g c) fun b => ih b (hx b)
theorem leaves_served {J : α → Prop} {x : Prog Q R α} (hx : Leaves J x) (k : (c : Q) → σ → Prog Q' R' (R c × σ)) (s : σ) :
    Leaves (fun r => J r.1) (x.serve k s) := by
  induction x generalizing s with
  | ret a => exact hx
  | draw _ _ ih => exact fun b => ih b (hx b) s
  | ask c f ih => exact leaves_seq (k c s) fun b => ih b.1 (hx b.1) b.2
theorem leaves_keeps {I : σ → Prop} {k : (c : Q) → σ → Prog Q' R' (R c × σ)} (e : ∀ c s, I s → Leaves (fun r => I r.2) (k c s)) (x : Prog Q R α) {s}
    (i : I s) : Leaves (fun r => I r.2) (x.serve k s) := by
  induction x generalizing s with
  | ret a => exact i
  | draw _ _ ih => exact fun b => ih b i
  | ask c f ih => exact leaves_bind (e c s i) fun b m => ih b.1 m
theorem leaves_mono {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by
  have := leaves_map' (f := id) h i; rwa [id_map] at this
theorem leaves_and {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (h' : Leaves P' x) : Leaves (fun a => P a ∧ P' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact fun b => ih b (h b) (h' b)
theorem bind_leaves {J : α → Prop} {x : Prog Q R α} {f g : α → Prog Q R β} (hx : Leaves J x) (h : ∀ a, J a → f a = g a) : x >>= f = x >>= g := by
  induction x with
  | ret a => exact h a hx
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hx b))
  | ask c k ih => exact congrArg (Prog.ask c) (funext fun b => ih b (hx b))
theorem zero_bind {o : Q → Bool} {x : Prog Q R α} {f : α → Prog Q R β} (a : x.Calls o 0) (b : ∀ y, (f y).Calls o 0) : (x >>= f).Calls o 0 :=
  Calls.bind_le a b le_rfl
theorem zero_via {o : Q → Bool} {o' : Q' → Bool} {g : (c : Q) → Prog Q' R' (R c)} (e : ∀ c, o c = false → (g c).Calls o' 0) {x : Prog Q R α}
    (a : x.Calls o 0) : (x.via g).Calls o' 0 := by
  induction x with
  | ret v => trivial
  | draw _ _ ih => exact fun v => ih v (a v)
  | ask z k ih => exact zero_bind (e z (by simpa using a.1)) fun r => ih r (by simpa using a.2 r)
theorem zero_serve {o : Q → Bool} {o' : Q' → Bool} {k : (c : Q) → σ → Prog Q' R' (R c × σ)} (e : ∀ c s, o c = false → (k c s).Calls o' 0)
    {x : Prog Q R α} (a : x.Calls o 0) (s : σ) : (x.serve k s).Calls o' 0 := by
  induction x generalizing s with
  | ret v => trivial
  | draw _ _ ih => exact fun v => ih v (a v) s
  | ask z f ih => exact zero_bind (e z s (by simpa using a.1)) fun r => ih r.1 (by simpa using a.2 r.1) r.2

/-- If a host answers each allowed call by a call below and the move of the memory, it does so along a whole program. -/
theorem served {g : (c : Q) → Prog Q₁ R₁ (R c)} {k : (c : Q₁) → τ → Prog Q₂ R₂ (R₁ c × τ)} {e : (c : Q) → Prog Q₂ R₂ (R c)}
    (one : ∀ c h, ok c h → (g c).serve k h = (fun a => (a, upd c a h)) <$> e c) {x : Prog Q R α} {post} (a : Runs ok upd x h post)
    {φ : τ → τ₁} {ψ : α → τ₁} (p : ∀ v h', post v h' → φ h' = ψ v) :
    (fun r => (r.1, φ r.2)) <$> (x.via g).serve k h = (fun v => (v, ψ v)) <$> x.via e ∧ Leaves (fun r => post r.1 r.2) ((x.via g).serve k h) := by
  induction x generalizing h with
  | ret v => exact ⟨congrArg (fun t => Prog.ret (v, t)) (p v h a), a⟩
  | draw l f ih => exact ⟨congrArg (Prog.draw l) (funext fun b => (ih b (a b)).1), fun b => (ih b (a b)).2⟩
  | ask c f ih =>
    have e₁ : ((Prog.ask c f).via g).serve k h = e c >>= fun r => ((f r).via g).serve k (upd c r h) := by
      rw [ask_eq, via_bind, via_call, serve_seq, one c h a.1, bind_map_left]
    rw [e₁, ask_eq, via_bind, via_call, map_bind, map_bind]
    exact ⟨congrArg _ (funext fun r => (ih r (a.2 r)).1), leaves_seq _ fun r => (ih r (a.2 r)).2⟩

/-- Two hosts may change places if they do so on each call under an invariant, with a map between the memories of the upper one. -/
theorem swap {k : (c : Q) → τ₁ → Prog Q₁ R₁ (R c × τ₁)} {L : (c : Q₁) → σ → Prog Q₂ R₂ (R₁ c × σ)}
    {t : (c : Q) → σ → Prog Q' R' (R c × σ)} {k' : (c : Q') → τ → Prog Q₂ R₂ (R' c × τ)} (φ : τ → τ₁) (J : τ → σ → Prop)
    (e : ∀ c h s, J h s → (k c (φ h)).serve L s = (fun r => ((r.1.1, φ r.2), r.1.2)) <$> (t c s).serve k' h ∧
      Leaves (fun r => J r.2 r.1.2) ((t c s).serve k' h)) (P : Prog Q R α) (h : τ) (s : σ) (j : J h s) :
    (P.serve k (φ h)).serve L s = (fun r => ((r.1.1, φ r.2), r.1.2)) <$> (P.serve t s).serve k' h := by
  induction P using Prog.induction_do generalizing h s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih _ _ _ j]
  | hc x f ih =>
    simp only [serve_seq, serve_call, (e _ _ _ j).1, bind_map_left, map_bind]
    exact bind_leaves (e _ _ _ j).2 fun r hr => ih _ _ _ hr

theorem fst_abs (abs : σ → τ) {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> k x s = k' x (abs s)) (p : Prog Q R α) (s : σ) :
    Prod.fst <$> p.serve k s = Prod.fst <$> p.serve k' (abs s) := by rw [← serve_abs abs e, Functor.map_map]
/-- Private oracles stay apart from a change of the other calls. -/
theorem keeps_via {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (c : Q) → Prog Q' R' (R c))
    {g' : (c : Q ⊕ Z) → Prog (Q' ⊕ Z) (Two R' V) (Two R V c)} (l : ∀ c, g' (.inl c) = (g c).via fun y => call (R := Two R' V) (.inl y))
    (r : ∀ z, g' (.inr z) = call (R := Two R' V) (.inr z)) (x : Prog (Q ⊕ Z) (Two R V) α) (T) :
    (x.via g').serve (keeps ν) T = (x.serve (keeps ν) T).via g := by
  rw [serve_via, via_serve]
  congr 1; funext c T
  rcases c with c | z
  · rw [l, serve_via]
    simp only [serve_call, keeps, via_map, via_call]
    rw [serve_still, via_self]
  · rw [r, serve_call]
    simp only [keeps]; split <;> rfl
/-- A program that makes no private call. -/
theorem keeps_left {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (x : Prog Q R α) (T) :
    (x.via fun y => call (R := Two R V) (.inl y)).serve (keeps ν) T = (·, T) <$> x := by
  rw [serve_via]
  simp only [serve_call, keeps]
  rw [serve_still, via_self]

end MoulinTables.Opened.Step
