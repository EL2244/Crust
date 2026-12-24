import Ogive.Proof.Terms.LedgerSums
import Common.Tools.Law
import Common.Tools.Prog
/-! # Conditions on each call along a run, and the ledger along a caller -/
noncomputable section
namespace Ogive
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Q Q' σ τ α β : Type} {R : Q → Type} {R' : Q' → Type} (k : (x : Q) → σ → PMF (R x × σ)) (ok : σ → Q → Prop)

/-- Under the host k from the state s, each call meets ok at its state, and the result meets E with the last state. -/
def Along : Prog Q R α → σ → (α → σ → Prop) → Prop
  | .ret a, s, E => E a s
  | .draw p f, s, E => ∀ b ∈ p.support, Along (f b) s E
  | .ask x f, s, E => ok s x ∧ ∀ r ∈ (k x s).support, Along (f r.1) r.2 E
variable {k ok} {p : Prog Q R α} {s : σ} {E E' : α → σ → Prop}
@[simp] theorem along_pure {a : α} : Along k ok (pure a) s E ↔ E a s := Iff.rfl
theorem along_sample {ρ : PMF α} : Along k ok (sample ρ) s E ↔ ∀ b ∈ ρ.support, E b s := Iff.rfl
theorem along_call {x : Q} {E : R x → σ → Prop} : Along k ok (call x) s E ↔ ok s x ∧ ∀ r ∈ (k x s).support, E r.1 r.2 := Iff.rfl
theorem along_bind {f : α → Prog Q R β} {E : β → σ → Prop} : Along k ok (p >>= f) s E ↔ Along k ok p s fun a t => Along k ok (f a) t E := by
  induction p generalizing s with
  | ret a => rfl
  | draw ρ g ih => exact forall₂_congr fun b _ => ih b
  | ask x g ih => exact and_congr_right fun _ => forall₂_congr fun r _ => ih r.1
theorem along_map {f : α → β} {E : β → σ → Prop} : Along k ok (f <$> p) s E ↔ Along k ok p s fun a t => E (f a) t := along_bind
theorem Along.mono (h : Along k ok p s E) (e : ∀ a t, E a t → E' a t) : Along k ok p s E' := by
  induction p generalizing s with
  | ret a => exact e _ _ h
  | draw ρ g ih => exact fun b m => ih b (h b m)
  | ask x g ih => exact ⟨h.1, fun r m => ih r.1 (h.2 r m)⟩
theorem Along.bind {f : α → Prog Q R β} {E' : β → σ → Prop} (h : Along k ok p s E) (e : ∀ a t, E a t → Along k ok (f a) t E') :
    Along k ok (p >>= f) s E' := along_bind.2 (h.mono e)
theorem Along.weaken {ok' : σ → Q → Prop} (h : Along k ok p s E) (e : ∀ s x, ok s x → ok' s x) : Along k ok' p s E := by
  induction p generalizing s with
  | ret a => exact h
  | draw ρ g ih => exact fun b m => ih b (h b m)
  | ask x g ih => exact ⟨e _ _ h.1, fun r m => ih r.1 (h.2 r m)⟩
theorem Along.and {ok' : σ → Q → Prop} (h : Along k ok p s E) (h' : Along k ok' p s E') :
    Along k (fun s x => ok s x ∧ ok' s x) p s fun a t => E a t ∧ E' a t := by
  induction p generalizing s with
  | ret a => exact ⟨h, h'⟩
  | draw ρ g ih => exact fun b m => ih b (h b m) (h' b m)
  | ask x g ih => exact ⟨⟨h.1, h'.1⟩, fun r m => ih r.1 (h.2 r m) (h'.2 r m)⟩
/-- What calls that meet ok keep holds at the end. -/
theorem Along.keeps {I : σ → Prop} (step : ∀ x s, I s → ok s x → ∀ r ∈ (k x s).support, I r.2) (h : Along k ok p s E) (i : I s) :
    Along k (fun s x => ok s x ∧ I s) p s fun a t => E a t ∧ I t := by
  induction p generalizing s with
  | ret a => exact ⟨h, i⟩
  | draw ρ g ih => exact fun b m => ih b (h b m) i
  | ask x g ih => exact ⟨⟨h.1, i⟩, fun r m => ih r.1 (h.2 r m) (step x s i h.1 r m)⟩
theorem Along.support (h : Along k ok p s E) : ∀ r ∈ (lawWith k p s).support, E r.1 r.2 := by
  induction p generalizing s with
  | ret a => intro r m; rw [mem_lawWith_pure.1 m]; exact h
  | draw ρ g ih => intro r m; obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; exact ih b (h b hb) r m
  | ask x g ih => intro r m; obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; exact ih b.1 (h.2 b hb) r m
/-- An invariant that gives ok and that each call keeps. -/
theorem along_inv {I : σ → Prop} (e : ∀ s x, I s → ok s x) (step : ∀ x s, I s → ∀ r ∈ (k x s).support, I r.2) (p : Prog Q R α) (i : I s) :
    Along k ok p s fun _ t => I t := by
  induction p generalizing s with
  | ret a => exact i
  | draw ρ g ih => exact fun b _ => ih b i
  | ask x g ih => exact ⟨e _ _ i, fun r m => ih r.1 (step x s i r m)⟩
/-- The same for a program whose calls all lie in a class. -/
theorem along_class {I : σ → Prop} {c : Q → Bool} (e : ∀ s x, ¬ c x → I s → ok s x) (step : ∀ x s, ¬ c x → I s → ∀ r ∈ (k x s).support, I r.2)
    (h : Law.Calls c p 0) (i : I s) : Along k ok p s fun _ t => I t := by
  induction p generalizing s with
  | ret a => exact i
  | draw ρ g ih => exact fun b m => ih b (h b m) i
  | ask x g ih =>
    have n : ¬ c x := fun m => by simpa [m] using h.1
    exact ⟨e _ _ n i, fun r m => ih r.1 (by simpa using h.2 r.1) (step x s n i r m)⟩
theorem along_each {n : ℕ} {f : Fin n → Prog Q R α} {I : σ → Prop} {P : Fin n → α → Prop}
    (h : ∀ i s, I s → Along k ok (f i) s fun a t => P i a ∧ I t) (i : I s) : Along k ok (each n f) s fun v t => (∀ i, P i (v i)) ∧ I t := by
  induction n generalizing s with
  | zero => exact ⟨fun i => i.elim0, i⟩
  | succ n ih =>
    refine (h 0 s i).bind fun a t m => (ih (fun j => h j.succ) m.2).bind fun v u m' => ⟨fun j => ?_, m'.2⟩
    exact Fin.cases m.1 m'.1 j
theorem along_mapM {ι : Type} {l : List ι} {f : ι → Prog Q R α} {I : σ → Prop} (h : ∀ i ∈ l, ∀ s, I s → Along k ok (f i) s fun _ t => I t) (i : I s) :
    Along k ok (l.mapM f) s fun _ t => I t := by
  induction l generalizing s with
  | nil => rw [List.mapM_nil]; exact i
  | cons j l ih =>
    rw [List.mapM_cons]
    exact (h j (List.mem_cons_self ..) s i).bind fun _ _ m => (ih (fun j r => h j (List.mem_cons_of_mem _ r)) m).bind fun _ _ m => m
/-- A program under a host of its own, whose answers keep J. -/
theorem along_serve {h : (x : Q') → τ → Prog Q R (R' x × τ)} {J : τ → σ → Prop} (step : ∀ x u s, J u s → Along k ok (h x u) s fun r t => J r.2 t)
    (A : Prog Q' R' α) {u : τ} (j : J u s) : Along k ok (A.serve h u) s fun r t => J r.2 t := by
  induction A generalizing u s with
  | ret a => exact j
  | draw ρ g ih => exact fun b _ => ih b j
  | ask x g ih => exact (step x u s j).bind fun r t m => ih r.1 m
/-- The same with a budget of the calls that o marks. -/
theorem along_serve_calls {h : (x : Q') → τ → Prog Q R (R' x × τ)} {o : Q' → Bool} {J : ℕ → τ → σ → Prop}
    (step : ∀ x n u s, (o x).toNat ≤ n → J n u s → Along k ok (h x u) s fun r t => J (n - (o x).toNat) r.2 t)
    {A : Prog Q' R' α} {n : ℕ} (c : Law.Calls o A n) {u : τ} (j : J n u s) : Along k ok (A.serve h u) s fun r t => ∃ m, J m r.2 t := by
  induction A generalizing n u s with
  | ret a => exact ⟨n, j⟩
  | draw ρ g ih => exact fun b m => ih b (c b m) j
  | ask x g ih => exact (step x n u s c.1 j).bind fun r t m => ih r.1 (c.2 r.1) m
theorem along_play {I : Type} {f : Prog Q R (I × τ)} {h : (x : Q') → τ → Prog Q R (R' x × τ)} {l : α → τ → Prog Q R β} {J : τ → σ → Prop}
    {E : β → σ → Prop} (first : Along k ok f s fun y t => J y.2 t) (step : ∀ x u s, J u s → Along k ok (h x u) s fun r t => J r.2 t)
    (last : ∀ a u s, J u s → Along k ok (l a u) s E) (A : I → Prog Q' R' α) : Along k ok (play f h l A) s E :=
  first.bind fun y _ j => (along_serve step (A y.1) j).bind fun r t j => last r.1 r.2 t j

namespace Terms
variable {𝒯 : Terms} {a : 𝒯.Vals} {k : (x : 𝒯.Call) → 𝒯.State → PMF (x.Reply × 𝒯.State)} {p : Prog 𝒯.Call Call.Reply α} {s : 𝒯.State}
/-- The host keeps the books at the values a. -/
def Books (a : 𝒯.Vals) (k : (x : 𝒯.Call) → 𝒯.State → PMF (x.Reply × 𝒯.State)) : Prop := ∀ x s, ∀ r ∈ (k x s).support, r.2 = s.next a x r.1
theorem books_pure (a : 𝒯.Vals) (y : (x : 𝒯.Call) → 𝒯.State → x.Reply) : Books a fun x s => .pure (y x s, s.next a x (y x s)) :=
  fun _ _ _ m => by rw [(PMF.mem_support_pure_iff _ _).1 m]
theorem books_step (late : Bool) (G : 𝒯.Table) : Books (val late G) fun x s => .pure (step late G x s) := books_pure _ _
/-- **The ledger along a caller.** -/
theorem paid_along {τ : 𝒯.Tariff} (b : Books a k) {E : α → 𝒯.State → Prop} (h : Along k (fun s x => ¬ s.hit → τ.Fair s x) p s E) (i : s.Paid τ) :
    ∀ r ∈ (lawWith k p s).support, E r.1 r.2 ∧ r.2.Paid τ :=
  (h.keeps (I := State.Paid τ) (fun x s i f r m => b x s r m ▸ i.next a f r.1) i).support
theorem tidy_along (b : Books a k) (p : Prog 𝒯.Call Call.Reply α) (i : s.Tidy) : ∀ r ∈ (lawWith k p s).support, r.2.Tidy :=
  lawWith_inv (Inv := State.Tidy) (fun x s i r m => b x s r m ▸ i.next a x r.1) p i
/-- A size of the state that grows only at marked calls. -/
theorem size_along (b : Books a k) (μ : 𝒯.State → ℕ) (o : 𝒯.Call → Bool) (g : ∀ s x y, μ (State.next s a x y) ≤ μ s + (o x).toNat) {n : ℕ}
    (c : Law.Calls o p n) : ∀ r ∈ (lawWith k p s).support, μ r.2 ≤ μ s + n := fun r m => by
  obtain ⟨_, e⟩ := lawWith_inv_calls (Inv := fun n' t => μ t + n' ≤ μ s + n) (fun x t n' l i y hy => by
    have := g t x y.1; rw [b x t y hy]; omega) c le_rfl r m
  omega
section
variable (b : Books a k) {n : ℕ}
include b
theorem asked_along (c : Law.Calls Call.isAsk p n) : ∀ r ∈ (lawWith k p s).support, r.2.asked.length ≤ s.asked.length + n :=
  size_along b (·.asked.length) _ (fun s x y => (s.asked_next a x y).le) c
theorem made_along (c : Law.Calls Call.isNew p n) : ∀ r ∈ (lawWith k p s).support, r.2.made.length ≤ s.made.length + n :=
  size_along b (·.made.length) _ (fun s x y => s.made_next a x y) c
theorem tried_along (c : Law.Calls Call.isTest p n) : ∀ r ∈ (lawWith k p s).support, r.2.tried.length ≤ s.tried.length + n :=
  size_along b (·.tried.length) _ (fun s x y => (s.tried_next a x y).le) c
theorem count_along (c : Law.Calls Call.isCounted p n) : ∀ r ∈ (lawWith k p s).support, r.2.count ≤ s.count + n :=
  size_along b State.count _ (fun s x y => s.count_next a x y) c
end
end Terms
end Ogive
