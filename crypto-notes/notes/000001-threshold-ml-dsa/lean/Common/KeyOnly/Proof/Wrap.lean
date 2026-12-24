import Common.KeyOnly.Proof.Top
import Common.Tools.Prog
/-! # A program around an adversary that forwards its oracle calls -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
variable {Q Q' α α' β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' c : Q' → Bool}

theorem spends_via {c : Q → Bool} {c' : Q' → Bool} (g : (x : Q) → Prog Q' R' (R x)) (hg : ∀ x, (g x).Calls c' (c x).toNat)
    {p : Prog Q R α} {n : ℕ} (h : Law.Spends c p n fun _ _ => True) : Law.Spends c' (p.via g) n fun _ _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    refine spends_bind (spends_mono (spends_of (hg x) (leaves_true _) (n - (c x).toNat)) (by have := h.1; omega)
      fun r m m' le y => spends_mono (ih r (h.2 r)) (y.1.trans le) fun _ _ _ _ _ => trivial)
def up (p : Prog Q' R' β) : Prog (Q' ⊕ Empty) (Two R' Nothing) β := p.via fun y => call (R := Two R' Nothing) (.inl y)
theorem aside_up (ν) (p : Prog Q' R' β) : aside ν (up p) = p := by
  unfold aside
  generalize (fun _ => none : (z : Empty) → Option (Nothing z)) = T
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
variable (p : Prog Q' R' σ) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (last : α → σ → Prog Q' R' α') (A : Prog Q R α)
def wrapped : Prog Q' R' α' := p >>= fun s => A.serve host s >>= fun r => last r.1 r.2
def wrap : Layer Unit R α Unit R' α' :=
  ⟨σ, Empty, Nothing, fun e => e.elim, fun _ => up (p >>= fun s => pure ((), s)), fun x s => up (host x s), fun a s => up (last a s)⟩
theorem run_wrap : (wrap p host last).run (fun _ => A) = fun _ => wrapped p host last A := by
  funext u
  refine Eq.trans ?_ (aside_up (wrap p host last).ν _)
  simp only [wrapped, up, via_bind, via_serve, Layer.run, wrap]
  exact congrArg _ (Law.bind_assoc ..)
/-- The host forwards each oracle call as one oracle call. -/
def Forwards (o : Q → Bool) (o' : Q' → Bool) : Prop :=
  ∀ x s, o x → ∃ y, ∃ f : R' y → R x, o' y ∧ host x s = .ask y fun r => .ret (f r, s)
variable {p host last A} {j e N : ℕ} (idle : p.Calls (fun _ => true) 0)
include idle in
theorem own_wrap (sends : Sends o (fun _ : Unit => A) N) (step : ∀ x s, ¬ o x → Law.Spends c (host x s) j fun _ _ => True)
    (fin : ∀ a s, Law.Spends c (last a s) e fun _ _ => True) : (wrap p host last).Own o (onBelow c) (fun _ => A) (j * N + e) := by
  have lift {β} {x : Prog Q' R' β} {n} (h : Law.Spends c x n fun _ _ => True) :
      Law.Spends (onBelow (Z := Empty) c) (up x) n fun _ _ => True := spends_via _ (fun y => Prog.Calls.call _) h
  refine (Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ N sends).2.1 (fun _ m => j * m + e) _ ⟨fun _ => ?_, fun x s m hx => ?_, fun a s m => ?_⟩
  · exact Pass.spends_up (lift (spends_true ((idle.of_le fun _ _ => rfl).bind fun _ => Prog.Calls.pure _ 0))) (Nat.zero_le _)
      fun _ a b _ h => by omega
  · exact Pass.spends_up (lift (step x s hx)) (by rw [Nat.mul_succ]; omega) fun _ a b _ h => by rw [Nat.mul_succ] at h; omega
  · exact calls_of_spends (spends_mono (lift (fin a s)) (Nat.le_add_left ..) fun _ _ _ _ _ => trivial)
theorem profile_wrap (fwd : Forwards host o o') : (wrap p host last).Profile o o' fun k => k := fun x s hx => by
  obtain ⟨y, f, hy, e⟩ := fwd x s hx
  exact ⟨.ask (.inl y) fun r => .ret (f r), congrArg up e, fun k => ⟨hy, le_rfl, fun _ => trivial⟩⟩
include idle in
theorem bounds_wrapped [some : Nonempty σ] (fwd : Forwards host o o') (sends : Sends o (fun _ : Unit => A) N)
    (step : ∀ x s, ¬ o x → Law.Spends o' (host x s) j fun _ _ => True) (fin : ∀ a s, Law.Spends o' (last a s) e fun _ _ => True)
    {v : Gains} (h : v.Bounds o fun _ : Unit => A) :
    (v.under (fun k => k) (j * N + e)).Bounds o' fun _ : Unit => wrapped p host last A :=
  run_wrap p host last A ▸ (Pass.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_wrap fwd)).1 some _ v _
    (own_wrap idle sends step fin) h
include idle in
theorem sends_wrapped (fwd : Forwards host o o') (sends : Sends o (fun _ : Unit => A) N)
    (step : ∀ x s, ¬ o x → Law.Spends (!o' ·) (host x s) j fun _ _ => True)
    (fin : ∀ a s, Law.Spends (!o' ·) (last a s) e fun _ _ => True) :
    Sends o' (fun _ : Unit => wrapped p host last A) (j * N + e) :=
  run_wrap p host last A ▸ (Pass.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_wrap fwd)).2.1 _ _ (own_wrap idle sends step fin)
theorem law_calls_bind {x : Prog Q' R' β} {f : β → Prog Q' R' α'} {a b : ℕ} (h : Law.Spends c x a fun _ _ => True)
    (hf : ∀ r, Law.Calls c (f r) b) : Law.Calls c (x >>= f) (a + b) := by
  induction x generalizing a with
  | ret r => exact Law.calls_mono (hf r) (Nat.le_add_left ..)
  | draw p k ih => exact fun r hr => ih r (h r hr)
  | ask y k ih => have := h.1; exact ⟨by omega, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
include idle in
theorem calls_wrapped (fwd : Forwards host o o') (sends : Sends o (fun _ : Unit => A) N)
    (step : ∀ x s, ¬ o x → Law.Spends o' (host x s) j fun _ _ => True) (fin : ∀ a s, Law.Spends o' (last a s) e fun _ _ => True)
    {q : ℕ} (h : Law.Calls o A q) : Law.Calls o' (wrapped p host last A) (q + (j * N + e)) := by
  refine Law.calls_mono (law_calls_bind (spends_true (idle.of_le fun _ _ => rfl)) (b := q + (j * N + e)) fun s => ?_) (by omega)
  replace sends : Law.Calls (!o ·) A N := sends ()
  show Law.Calls o' ((A.serve host s).bind fun r => last r.1 r.2) _
  induction A generalizing s q N with
  | ret a => exact Law.calls_mono (calls_of_spends (fin a s)) (by omega)
  | draw p k ih => exact fun b hb => ih b (h b hb) s (sends b hb)
  | ask x k ih =>
    have h1 := h.1; have h2 := sends.1
    rw [Prog.serve, Law.bind_assoc]
    cases hx : o x with
    | true =>
      obtain ⟨y, f, hy, e⟩ := fwd x s hx
      rw [e]; simp only [hx, Bool.toNat_true] at h1
      refine ⟨by rw [hy, Bool.toNat_true]; omega, fun r => Law.calls_mono (ih _ (h.2 _) s (sends.2 _)) ?_⟩
      simp only [hx, hy, Bool.toNat_true, Bool.not_true, Bool.toNat_false, Nat.sub_zero]; omega
    | false =>
      simp only [hx, Bool.not_false, Bool.toNat_true] at h2
      obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      refine Law.calls_mono (law_calls_bind (step x s (by simp [hx])) fun r => ih _ (h.2 _) r.2 (sends.2 _)) ?_
      simp only [hx, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Nat.add_sub_cancel, Nat.mul_succ]; omega
end Common.KeyOnly
