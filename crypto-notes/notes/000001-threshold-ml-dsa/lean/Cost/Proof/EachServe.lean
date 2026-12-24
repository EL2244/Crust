import Cost.Proof.Each
/-! # via and serve inside a program

A host reads values of its own, which t holds. The code of a host gets t, then its state if it has one, then the call. -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {J : Port Q R} {J' : Port Q' R'} {E : Library}
  {v t : Val} {r : Rep α} {c c' ct : Code} {n n' C : ℕ}

/-! ## Hosts under a cap on the credit -/
/-- Each call has some reply. -/
def Port.Total (J : Port Q R) : Prop := ∀ x u, J.call x u → ∃ r w, J.reply x r w
theorem Sim.leaf (T : J.Total) {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m) : ∃ a y g, P a y g := by
  induction h with
  | ret h => exact ⟨_, _, _, h⟩
  | ask hc _ ih => obtain ⟨r, w, h⟩ := T _ _ hc; obtain ⟨a, y, g, h⟩ := ih r w h; exact ⟨a, y, _, h⟩
  | draw C _ _ _ ih => obtain ⟨z, hz⟩ := C.support_nonempty; obtain ⟨a, y, g, h⟩ := ih z hz; exact ⟨a, y, _, h⟩
  | alike _ _ _ ih => exact ih
/-- Hosts, where the credit and the charge of the call come to at most C. So a counter under the credit is short. -/
structure HostsTo (C : ℕ) (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (J' : Port Q' R') (S : ℕ → Rep σ)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Code) : Prop where
  call : ∀ x v s t k, J.call x (.inl v) → S k s t → k + J.fee x ≤ C → Sim δ J' (fun y (z : Val × ℕ) g => J.reply x y.1 z.1.fst ∧
    ∃ k', S k' y.2 z.1.snd ∧ z.2 + 1 + g + k' ≤ J.fee x + k) (h x s) (run E c (pair v t))
  pass : ∀ x z s, J.call x (.inr z) → Sim δ J' (fun y (w : Val) g => J.reply x y.1 w ∧ y.2 = s ∧ g ≤ J.fee x) (h x s)
    (Common.call (Sum.inr z))
theorem Sim.serveTo {S : ℕ → Rep σ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (H : HostsTo C E δ J J' S h c) (T : J.Total)
    {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (hp : Sim δ J P p m) :
    ∀ s t k n, S k s t → (∀ a y g, P a y g → k + g ≤ C) → Sim δ J' (fun (a : α × σ) (z : γ × Val × ℕ) g' => ∃ g k',
      P a.1 z.1 g ∧ S k' a.2 z.2.1 ∧ z.2.2 + g' + k' ≤ n + g + k) (p.serve h s) (m.serve (hand E c) (t, n)) := by
  induction hp with
  | ret h => exact fun s t k n hS _ => .ret ⟨0, k, h, hS, by simp⟩
  | @ask P x u k k' hc hk ih =>
    intro s t κ n hS hC
    have cap : κ + J.fee x ≤ C := by
      obtain ⟨r, w, h⟩ := T _ _ hc; obtain ⟨a, y, g, h⟩ := (hk r w h).leaf T
      have := hC _ _ _ h; omega
    have key : Sim δ J' (fun (y : R x × σ) (z : Val × Val × ℕ) g => J.reply x y.1 z.1 ∧ ∃ k', S k' y.2 z.2.1 ∧
        k' ≤ J.fee x + κ ∧ z.2.2 + g + k' ≤ n + J.fee x + κ) (h x s) (hand E c u (t, n)) := by
      cases u with
      | inl v => exact (H.call x v s t κ hc hS cap).right _ fun y z g ⟨h1, k', h2, h3⟩ => ⟨h1, k', h2, by omega, by simp only; omega⟩
      | inr z => exact (H.pass x z s hc).right _ fun y w g ⟨h1, h2, h3⟩ => ⟨h1, κ, h2 ▸ hS, by omega, by simp only; omega⟩
    refine key.bind fun y z g ⟨h1, k1, h2, h3, h4⟩ => (ih y.1 z.1 h1 y.2 z.2.1 k1 z.2.2 h2 fun a y g hP => ?_).mono ?_
    · have := hC _ _ _ hP; omega
    · rintro a w g' ⟨g2, k2, h4, h5, h6⟩
      exact ⟨_, k2, h4, h5, by omega⟩
  | draw D b hD _ ih =>
    refine fun s t κ n hS hC => .draw D b hD fun z hz => (ih z hz s t κ n hS fun a y g hP => ?_).mono ?_
    · have := hC _ _ _ hP; omega
    · rintro a w g' ⟨g2, k2, h4, h5, h6⟩
      exact ⟨_, k2, h4, h5, by omega⟩
  | alike h h' _ ih => exact fun s t κ n hS hC => .alike (h.serve_left _ _) (h'.serve_left _ _) (ih s t κ n hS hC)

/-! ## via -/
/-- The code c plays g, a host with no state. -/
structure Vias (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (J' : Port Q' R') (t : Val) (g : (x : Q) → Prog Q' R' (R x)) (c : Code) :
    Prop where
  call : ∀ x u, J.call x (.inl u) → Sim δ J' (fun y (z : Val × ℕ) e => J.reply x y z.1 ∧ z.2 + e + 7 ≤ J.fee x) (g x)
    (run E c (pair t u))
  pass : ∀ x z, J.call x (.inr z) → Sim δ J' (fun y (w : Val) e => J.reply x y w ∧ e ≤ J.fee x) (g x) (Common.call (Sum.inr z))
/-- The usual case: each call is a value, and Ex gives the answer. -/
theorem Vias.of {g : (x : Q) → Prog Q' R' (R x)} (no : ∀ x z, ¬ J.call x (.inr z))
    (h : ∀ x u, J.call x (.inl u) → ∃ n, Ex E δ J' (pair t u) (g x) (J.reply x) c n ∧ n + 7 ≤ J.fee x) : Vias E δ J J' t g c :=
  ⟨fun x u hc => let ⟨_, h1, h2⟩ := h x u hc; h1.out.mono fun _ _ _ ⟨a, b⟩ => ⟨a, by omega⟩, fun x z hc => (no x z hc).elim⟩
abbrev viaHost (c : Code) : Code := .pair (.comp c (.pair .snd .fst)) .snd
theorem via_serve (g : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) :
    p.via g = (p.serve (fun x _ => (g x).bind fun r => .ret (r, ())) ()).bind fun r => .ret r.1 := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => rw [Prog.via, Prog.serve, bind_bind, bind_bind]; exact congrArg _ (funext ih)
theorem Vias.hosts {g : (x : Q) → Prog Q' R' (R x)} (H : Vias E δ J J' t g c) :
    Hosts E δ J J' (fun _ _ w => w = t) (fun x _ => (g x).bind fun r => .ret (r, ())) (viaHost c) where
  call x u s w k hc hw := by
    subst hw
    refine ((H.call x u hc).maps _ _).right _ ?_
    rintro _ _ e ⟨y, z, ⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨h1, 0, rfl, by simp only; omega⟩
  pass x z s hc := (H.pass x z hc).left _ fun y w e ⟨h1, h2⟩ => ⟨h1, rfl, h2⟩
theorem Sim.via {g : (x : Q) → Prog Q' R' (R x)} (H : Vias E δ J J' t g c') {P : α → Val × ℕ → ℕ → Prop} {p : Prog Q R α}
    (h : Sim δ J P p (run E c v)) : Sim δ J' (fun a (z : Val × ℕ) e => ∃ y g, P a y g ∧ z.1 = y.1 ∧ z.2 + e ≤ y.2 + g + 3)
      (p.via g) (run E (.comp .fst (.serve c (viaHost c'))) (pair v t)) := by
  rw [via_serve, run, run_serve]
  refine ((Sim.serve H.hosts h () t 0 0 rfl).maps _ _).right _ ?_
  rintro _ _ e ⟨a, z, ⟨g₀, k, h1, -, h2⟩, rfl, rfl⟩
  exact ⟨z.1, g₀, h1, rfl, by simp only at *; omega⟩
/-- From v, the code ct gives what the host g reads, and c plays g. The calls that g answers are held by J. -/
class Via (E : Library) (δ : ℝ≥0∞) (J' : Port Q' R') (v : Val) (g : (x : Q) → Prog Q' R' (R x)) (J : outParam (Port Q R))
    (ct c : outParam Code) (n : outParam ℕ) : Prop where
  out : ∃ t m, run E ct v = pure (t, m) ∧ m ≤ n ∧ Vias E δ J J' t g c
theorem Via.of {g : (x : Q) → Prog Q' R' (R x)} {x : β} {r' : Rep β} (h : Ev E v x r' ct n)
    (H : ∀ t, r' x t → Vias E δ J J' t g c) : Via E δ J' v g J ct c n :=
  let ⟨t, m, h1, h2, h3⟩ := h.out; ⟨t, m, h1, h3, H t h2⟩
abbrev viaCode (c ct c' : Code) : Code := .comp (.comp .fst (.serve c (viaHost c'))) (.pair .id ct)
instance Ex.via {g : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R α} [H : Via E δ J' v g J ct c' n'] [h : Ex E δ J v p r c n] :
    Ex E δ J' v (p.via g) r (viaCode c ct c') (n + n' + 6) := by
  obtain ⟨t, m, h1, h2, H⟩ := H.out
  refine ⟨?_⟩
  rw [run, run, h1]
  refine (Sim.via H h.out).right _ ?_
  rintro a z e ⟨y, g, ⟨h3, h4⟩, h5, h6⟩
  exact ⟨h5 ▸ h3, by simp only; omega⟩

/-! ## serve -/
/-- The code c plays the host h. It gets t, the state and the call. -/
structure Hosted (C : ℕ) (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (J' : Port Q' R') (t : Val) (S : ℕ → Rep σ)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Code) : Prop where
  call : ∀ x u s w k, J.call x (.inl u) → S k s w → k + J.fee x ≤ C → Sim δ J' (fun y (z : Val × ℕ) g => J.reply x y.1 z.1.fst ∧
    ∃ k', S k' y.2 z.1.snd ∧ z.2 + g + k' + 21 ≤ J.fee x + k) (h x s) (run E c (pair (pair t w) u))
  pass : ∀ x z s, J.call x (.inr z) → Sim δ J' (fun y (w : Val) g => J.reply x y.1 w ∧ y.2 = s ∧ g ≤ J.fee x) (h x s)
    (Common.call (Sum.inr z))
abbrev stateHost (c : Code) : Code := .comp (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd)))
  (.pair .id (.comp c (.pair .snd .fst)))
theorem Hosted.hosts {S : ℕ → Rep σ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (H : Hosted C E δ J J' t S h c) :
    HostsTo C E δ J J' (fun k s w => ∃ u, w = pair t u ∧ S k s u) h (stateHost c) where
  call x u s w k hc := by
    rintro ⟨w, rfl, hS⟩ cap
    refine (((H.call x u s w k hc hS cap).right' _).right' _).right _ ?_
    rintro y _ e ⟨_, ⟨z, ⟨h1, k', h2, h3⟩, rfl⟩, rfl⟩
    exact ⟨h1, k', ⟨_, rfl, h2⟩, by simp only; omega⟩
  pass := H.pass
/-- A host that needs no cap serves any port. -/
theorem Hosted.free {S : ℕ → Rep σ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (H : ∀ C, Hosted C E δ J J' t S h c) :
    Hosts E δ J J' (fun k s w => ∃ u, w = pair t u ∧ S k s u) h (stateHost c) :=
  ⟨fun x u s w k hc hS => (H _).hosts.call x u s w k hc hS le_rfl, (H 0).pass⟩
/-- serve, on the program's input v, the host's values t and its state w. The result is the value and the state. -/
abbrev serveCode (c c' : Code) : Code := .comp (.pair .fst (.comp .snd .snd)) (.serve c (stateHost c'))
theorem Sim.served {S : ℕ → Rep σ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (H : (J.Total ∧ Hosted C E δ J J' t S h c') ∨ ∀ C, Hosted C E δ J J' t S h c') {P : α → Val × ℕ → ℕ → Prop}
    {p : Prog Q R α} (hp : Sim δ J P p (run E c v)) {s w k} (hS : S k s w) (cap : ∀ a y g, P a y g → k + g ≤ C) :
    Sim δ J' (fun a (z : Val × ℕ) e => ∃ y g k', P a.1 y g ∧ z.1.fst = y.1 ∧ S k' a.2 z.1.snd ∧ z.2 + e + k' ≤ y.2 + g + k + 7)
      (p.serve h s) (run E (serveCode c c') (pair v (pair t w))) := by
  rw [run, run_serve]
  have key := H.elim (fun H => Sim.serveTo H.2.hosts H.1 hp s _ k 0 ⟨w, rfl, hS⟩ cap)
    fun H => Sim.serve (Hosted.free H) hp s _ k 0 ⟨w, rfl, hS⟩
  refine (key.right' _).right _ ?_
  rintro a _ e ⟨z, ⟨g, k', h1, ⟨u, h2, h3⟩, h4⟩, rfl⟩
  exact ⟨z.1, g, k', h1, rfl, by simp only [Val.snd, h2]; exact h3, by simp only at *; omega⟩
/-- From v, the code ct gives what the host h reads, and c plays h on states that S holds, under the cap C. -/
class Serve (E : Library) (δ : ℝ≥0∞) (J' : Port Q' R') (v : Val) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (J : outParam (Port Q R)) (S : outParam (ℕ → Rep σ)) (ct c : outParam Code) (n C : outParam ℕ) : Prop where
  out : ∃ t m, run E ct v = pure (t, m) ∧ m ≤ n ∧ ((J.Total ∧ Hosted C E δ J J' t S h c) ∨ ∀ C, Hosted C E δ J J' t S h c)
/-- The state is held with some credit up to k. -/
def within (S : ℕ → Rep σ) (k : ℕ) : Rep σ := fun s w => ∃ j ≤ k, S j s w
/-- serve from a state with the credit k. The credit after is at most the steps that the bound allows. -/
theorem Ex.serve' {S : ℕ → Rep σ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {s : σ} {cs : Code} {k ns : ℕ}
    (H : Serve E δ J' v h J S ct c' n' C) (hp : Ex E δ J v p r c n) (hs : Ev E v s (S k) cs ns) (cap : k + n ≤ C) :
    Ex E δ J' v (p.serve h s) (both r (within S (n + k + 7))) (.comp (serveCode c c') (.pair .id (.pair ct cs)))
      (n + n' + ns + k + 11) := by
  obtain ⟨t, m, h1, h2, H⟩ := H.out; obtain ⟨w, j, h3, h4, h5⟩ := hs.out
  refine ⟨?_⟩
  have e : run E (.pair ct cs) v = Pure.pure (pair t w, m + j + 1) := by rw [run, h1, h3]; rfl
  rw [run, run, e]
  refine (Sim.served H hp.out h4 fun a y g h => by have := h.2; omega).right _ ?_
  rintro a z e ⟨y, g, k', ⟨h6, h7⟩, h8, h9, h10⟩
  exact ⟨⟨h8 ▸ h6, k', by omega, h9⟩, by simp only; omega⟩
end Cost
