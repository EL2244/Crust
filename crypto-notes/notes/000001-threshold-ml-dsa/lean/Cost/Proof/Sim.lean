import Cost.Proof.Judge
/-! # Closure rules for programs

Sim is closed under weakening, bind, map and serve. The instances of Ex read a program as it stands. -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q Q' α β γ γ' σ : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library}

namespace Sim
theorem mono {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m) :
    ∀ {P' : α → γ → ℕ → Prop}, (∀ a y g, P a y g → P' a y g) → Sim δ J P' p m := by
  induction h with
  | ret h => exact fun H => .ret (H _ _ _ h)
  | ask hc _ ih => exact fun H => .ask hc fun r w hr => ih r w hr fun a y g => H a y _
  | draw C b hC _ ih => exact fun H => .draw C b hC fun z hz => ih z hz fun a y g => H a y _
  | alike h h' _ ih => exact fun H => .alike h h' (ih H)
theorem bind {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m) {k : α → Prog Q R β}
    {k' : γ → Run γ'} : ∀ {P' : β → γ' → ℕ → Prop},
    (∀ a y g, P a y g → Sim δ J (fun b z g' => P' b z (g + g')) (k a) (k' y)) → Sim δ J P' (p.bind k) (m.bind k') := by
  induction h with
  | ret h => exact fun H => (H _ _ _ h).mono fun a y g => by simp
  | ask hc _ ih =>
    refine fun H => .ask hc fun r w hr => ih r w hr fun a y g hP => (H a y _ hP).mono fun b z g' => ?_
    exact fun h => by rwa [Nat.add_right_comm] at h
  | draw C j hC _ ih =>
    refine fun H => .draw C j hC fun z hz => ih z hz fun a y g hP => (H a y _ hP).mono fun b z g' => ?_
    exact fun h => by rwa [Nat.add_right_comm] at h
  | alike h h' _ ih => exact fun H => .alike (h.bind_left _) (h'.bind_left _) (ih H)
theorem bind_ret (p : Prog Q R α) : p.bind .ret = p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
/-- A map on the machine's side alone. -/
theorem right {P : α → γ → ℕ → Prop} {P' : α → γ' → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m)
    (f : γ → γ') (H : ∀ a y g, P a y g → P' a (f y) g) : Sim δ J P' p (m.bind fun y => .ret (f y)) := by
  rw [← bind_ret p]; exact h.bind fun a y g hP => .ret (H a y g hP)
theorem right' {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m) (f : γ → γ') :
    Sim δ J (fun a z g => ∃ y, P a y g ∧ z = f y) p (m.bind fun y => .ret (f y)) := h.right f fun _ y _ hy => ⟨y, hy, rfl⟩
theorem map {P : α → γ → ℕ → Prop} {P' : β → γ' → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m)
    (e : α → β) (f : γ → γ') (H : ∀ a y g, P a y g → P' (e a) (f y) g) : Sim δ J P' (e <$> p) (f <$> m) :=
  h.bind fun a y g hP => .ret (H a y g hP)
theorem maps {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m) (e : α → β) (f : γ → γ') :
    Sim δ J (fun b z g => ∃ a y, P a y g ∧ b = e a ∧ z = f y) (p.bind fun a => .ret (e a)) (m.bind fun y => .ret (f y)) :=
  h.map e f fun a y _ hy => ⟨a, y, hy, rfl, rfl⟩
/-- A map on the program's side alone. -/
theorem left {P : α → γ → ℕ → Prop} {P' : β → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m)
    (e : α → β) (H : ∀ a y g, P a y g → P' (e a) y g) : Sim δ J P' (p.bind fun a => .ret (e a)) m := by
  rw [← bind_ret m]; exact h.bind fun a y g hP => .ret (H a y g hP)
/-- A wider port, and a larger slack. -/
theorem port {δ' : ℝ≥0∞} {J₂ : Port Q R} (hδ : δ ≤ δ') (H : ∀ x u, J.call x u → J₂.call x u ∧ J₂.fee x = J.fee x ∧
    ∀ r w, J₂.reply x r w → J.reply x r w) {P : β → γ → ℕ → Prop} {p : Prog Q R β} {m : Run γ} (h : Sim δ J P p m) :
    Sim δ' J₂ P p m := by
  induction h with
  | ret h => exact .ret h
  | ask hc _ ih => obtain ⟨a, b, c⟩ := H _ _ hc; exact .ask a fun r w hr => b ▸ ih r w (c r w hr)
  | draw C b hC _ ih => exact .draw C b (fun s => (hC s).trans (add_le_add_right (mul_le_mul_left hδ _) _)) ih
  | alike h h' _ ih => exact .alike h h' ih
/-- Both sides draw from one law, which each may read through a map. -/
theorem drawn {X Y Z : Type} {P : α → γ → ℕ → Prop} (l : PMF X) (e : X → Y) (f : X → Z) {k : Y → Prog Q R α} {k' : Z → Run γ}
    (H : ∀ x ∈ l.support, Sim δ J P (k (e x)) (k' (f x))) : Sim δ J P (.draw (l.map e) k) (.draw (l.map f) k') := by
  have h : l.map f = (l.map fun x => (e x, f x)).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [h]
  refine .draw _ 0 (fun s => by rw [PMF.map_comp]; exact le_self_add) fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact H x hx
theorem same {X : Type} {P : α → γ → ℕ → Prop} (l : PMF X) {k : X → Prog Q R α} {k' : X → Run γ}
    (H : ∀ x ∈ l.support, Sim δ J P (k x) (k' x)) : Sim δ J P (.draw l k) (.draw l k') := by
  have := drawn l id id H; rwa [PMF.map_id] at this
/-- A draw from a law within δ of the one that is played costs one charge. -/
theorem near {X : Type} {P : α → γ → ℕ → Prop} {l l' : PMF X} (h : ∀ s, l.toOuterMeasure s ≤ l'.toOuterMeasure s + δ)
    {Y : Type} (f : X → Y) {k : X → Prog Q R α} {k' : Y → Run γ}
    (H : ∀ x ∈ l'.support, Sim δ J (fun a y g => P a y (g + 1)) (k x) (k' (f x))) :
    Sim δ J P (.draw l k) (.draw (l'.map f) k') := by
  have e : l'.map f = (l'.map fun x => (x, f x)).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [e]
  refine .draw _ 1 (fun s => ?_) fun z hz => ?_
  · rw [show (l'.map fun x => (x, f x)).map Prod.fst = l' by rw [PMF.map_comp]; exact PMF.map_id l']; simpa using h s
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact H x hx
end Sim
theorem bind_bind {X Y Z : Type} (p : Prog Q R X) (g : X → Prog Q R Y) (h : Y → Prog Q R Z) :
    (p.bind g).bind h = p.bind fun x => (g x).bind h := by
  induction p with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext ih)
  | ask _ _ ih => exact congrArg _ (funext ih)

/-! ## A host with a state under a credit -/
/-- The handler of serve. -/
def hand (E : Library) (h : Code) : (u : Val ⊕ ℕ × Val) → Val × ℕ → Run (Val × Val × ℕ)
  | .inl x, s => (fun r => (r.1.fst, r.1.snd, s.2 + r.2 + 1)) <$> run E h (pair x s.1)
  | .inr z, s => (·, s) <$> call (Sum.inr z)
theorem run_serve (e h : Code) (v : Val) : run E (.serve e h) v =
    (fun r => (pair r.1.1 r.2.1, r.1.2 + r.2.2 + 1)) <$> (run E e v.fst).serve (hand E h) (v.snd, 0) := by
  rw [run]; congr 2
/-- The code c plays the host h. Its steps, its charges and the credit after are at most the charge of the call and
the credit before. A call of the reduction's own oracle passes through. -/
structure Hosts (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (J' : Port Q' R') (S : ℕ → Rep σ)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Code) : Prop where
  call : ∀ x v s t k, J.call x (.inl v) → S k s t → Sim δ J' (fun y (z : Val × ℕ) g => J.reply x y.1 z.1.fst ∧
    ∃ k', S k' y.2 z.1.snd ∧ z.2 + 1 + g + k' ≤ J.fee x + k) (h x s) (run E c (pair v t))
  pass : ∀ x z s, J.call x (.inr z) → Sim δ J' (fun y (w : Val) g => J.reply x y.1 w ∧ y.2 = s ∧ g ≤ J.fee x) (h x s)
    (Common.call (Sum.inr z))
theorem Sim.serve {J' : Port Q' R'} {S : ℕ → Rep σ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Code}
    (H : Hosts E δ J J' S h c) {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (hp : Sim δ J P p m) :
    ∀ s t k n, S k s t → Sim δ J' (fun (a : α × σ) (z : γ × Val × ℕ) g' => ∃ g k', P a.1 z.1 g ∧ S k' a.2 z.2.1 ∧
      z.2.2 + g' + k' ≤ n + g + k) (p.serve h s) (m.serve (hand E c) (t, n)) := by
  induction hp with
  | ret h => exact fun s t k n hS => .ret ⟨0, k, h, hS, by simp⟩
  | @ask P x u k k' hc _ ih =>
    intro s t κ n hS
    have key : Sim δ J' (fun (y : R x × σ) (z : Val × Val × ℕ) g => J.reply x y.1 z.1 ∧ ∃ k', S k' y.2 z.2.1 ∧
        z.2.2 + g + k' ≤ n + J.fee x + κ) (h x s) (hand E c u (t, n)) := by
      cases u with
      | inl v => exact (H.call x v s t κ hc hS).right _ fun y z g ⟨h1, k', h2, h3⟩ => ⟨h1, k', h2, by simp only; omega⟩
      | inr z => exact (H.pass x z s hc).right _ fun y w g ⟨h1, h2, h3⟩ => ⟨h1, κ, h2 ▸ hS, by simp only; omega⟩
    refine key.bind fun y z g ⟨h1, k1, h2, h3⟩ => (ih y.1 z.1 h1 y.2 z.2.1 k1 z.2.2 h2).mono ?_
    rintro a w g' ⟨g2, k2, h4, h5, h6⟩
    exact ⟨_, k2, h4, h5, by omega⟩
  | draw C b hC _ ih =>
    refine fun s t κ n hS => .draw C b hC fun z hz => (ih z hz s t κ n hS).mono ?_
    rintro a w g' ⟨g2, k2, h4, h5, h6⟩
    exact ⟨_, k2, h4, h5, by omega⟩
  | alike h h' _ ih => exact fun s t κ n hS => .alike (h.serve_left _ _) (h'.serve_left _ _) (ih s t κ n hS)
/-- serve, from a pair of the program's input and the host's state. -/
theorem Ex.serve {J' : Port Q' R'} {S : ℕ → Rep σ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c e : Code}
    (H : Hosts E δ J J' S h c) {v t : Val} {p : Prog Q R α} {r : Rep α} {n k : ℕ} (hp : Ex E δ J v p r e n) {s : σ}
    (hS : S k s t) : Sim δ J' (fun (a : α × σ) (y : Val × ℕ) g => r a.1 y.1.fst ∧ ∃ k', S k' a.2 y.1.snd ∧
      y.2 + g + k' ≤ n + k + 1) (p.serve h s) (run E (.serve e c) (pair v t)) := by
  rw [run_serve]
  refine (Sim.serve H hp.out s t k 0 hS).right _ ?_
  rintro a z g ⟨g', k', ⟨h1, h2⟩, h3, h4⟩
  exact ⟨h1, k', h3, by simp only; omega⟩

/-! ## Instances -/
variable {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' : ℕ}
theorem Ex.mono {p : Prog Q R α} (h : Ex E δ J v p r c n) {r₁ : Rep α} (hr : ∀ a w, r a w → r₁ a w) (hn : n ≤ n') :
    Ex E δ J v p r₁ c n' := ⟨h.out.mono fun a y g ⟨h1, h2⟩ => ⟨hr _ _ h1, h2.trans hn⟩⟩
instance Ex.pure {e : α} [h : Ev E v e r c n] : Ex E δ J v (pure e) r c n := by
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  exact ⟨h1 ▸ .ret ⟨h2, h3⟩⟩
/-- Code c runs on v, and code c' runs on v with the result. -/
theorem Sim.next {p : Prog Q R α} (h : Ex E δ J v p r c n) {k : α → Prog Q R β} {P' : β → Val × ℕ → ℕ → Prop}
    (H : ∀ a w m g, r a w → m + g ≤ n →
      Sim δ J (fun b y g' => P' b (y.1, 1 + m + 1 + y.2 + 1) (g + g')) (k a) (run E c' (pair v w))) :
    Sim δ J P' (p.bind k) (run E (.comp c' (.pair .id c)) v) := by
  have h1 : Sim δ J (fun a (y : Val × ℕ) g => ∃ w m, y = (pair v w, 1 + m + 1) ∧ r a w ∧ m + g ≤ n) p
      (run E (.pair .id c) v) := h.out.right _ fun a y g hy => ⟨y.1, y.2, rfl, hy⟩
  refine h1.bind ?_
  rintro a _ g ⟨w, m, rfl, hr, hn⟩
  exact (H a w m g hr hn).right _ fun b y g' hy => hy
instance Ex.bind {p : Prog Q R α} {k : α → Prog Q R β} {f : Held r → Rep β} [h : Ex E δ J v p r c n]
    [h' : ∀ z : Held r, Ex E δ J (pair v z.w) (k z.a) (f z) c' n'] [e : Const f r'] :
    Ex E δ J v (p >>= k) r' (.comp c' (.pair .id c)) (n + n' + 3) := by
  obtain rfl := e.out
  exact ⟨Sim.next h fun a w m g hr hn => (h' ⟨a, w, hr⟩).out.mono fun b y g' ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
instance Ex.map {p : Prog Q R α} {f : α → β} {s : Held r → Rep β} [h : Ex E δ J v p r c n]
    [h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (s z) c' n'] [e : Const s r'] :
    Ex E δ J v (f <$> p) r' (.comp c' (.pair .id c)) (n + n' + 3) :=
  Ex.bind (k := fun a => Pure.pure (f a)) (h' := fun z => Ex.pure (h := h' z))
/-- A value that r holds is a call of at most s bits, charged at most f. -/
class Asks (J : Port Q R) (x : Q) (r : Rep Q) (s f : outParam ℕ) : Prop where
  out : ∀ w, r x w → J.call x (.inl w) ∧ w.size ≤ s ∧ J.fee x ≤ f
instance Ex.call {x : Q} {r : Rep Q} {s f : ℕ} [h : Ev E v x r c n] [a : Asks J x r s f] :
    Ex E δ J v (call x) (J.reply x) (.comp .ask c) (n + s + f + 1) := by
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  obtain ⟨h4, h5, h6⟩ := a.out w h2
  refine ⟨?_⟩
  rw [run, h1]
  exact .ask h4 fun y u hy => .ret ⟨hy, by simp only; omega⟩
/-- A value that r holds is a point of own oracle j, of at most s bits, for the price f. -/
class Keeps (E : Library) (J : Port Q R) (x : Q) (r : Rep Q) (j s f : outParam ℕ) : Prop where
  out : ∀ w, r x w → J.call x (.inr (j, w)) ∧ w.size ≤ s ∧ E.fee j w + J.fee x ≤ f
instance Ex.keep {x : Q} {r : Rep Q} {j s f : ℕ} [h : Ev E v x r c n] [a : Keeps E J x r j s f] :
    Ex E δ J v (Common.call x) (J.reply x) (.comp (.keep j) c) (n + 2 * s + f + 1) := by
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  obtain ⟨h4, h5, h6⟩ := a.out w h2
  refine ⟨?_⟩
  rw [run, h1]
  exact .ask h4 fun y u hy => .ret ⟨hy, by simp only; omega⟩
/-- A draw from law j at an input that c makes, read through m. -/
theorem Ex.drawn {x : β} {l : PMF α} {j f : ℕ} (h : Ev E v x r' c n) (m : Val → α) (H : ∀ u, r' x u →
    (E.law j u).map m = l ∧ E.fee j u ≤ f ∧ ∀ w ∈ (E.law j u).support, r (m w) w) :
    Ex E δ J v (Common.sample l) r (.comp (.draw j) c) (n + f + 2) := by
  obtain ⟨u, k, h1, h2, h3⟩ := h.out; obtain ⟨rfl, h5, h6⟩ := H u h2
  refine ⟨?_⟩
  rw [run, h1]
  change Sim _ _ _ (.draw _ .ret) (.draw (E.law j u) _)
  have := Sim.drawn (δ := δ) (J := J) (P := fun a (y : Val × ℕ) g => r a y.1 ∧ y.2 + g ≤ n + f + 2) (E.law j u) m id
    (k := .ret) (k' := fun w => .ret (w, k + (E.fee j u + 1) + 1)) fun w hw => .ret ⟨h6 w hw, by simp only; omega⟩
  rwa [PMF.map_id] at this
/-- A draw from l, where law j gives the codes of a law l' within δ of it. -/
theorem Ex.near [Data α] {x : β} {l l' : PMF α} {j f : ℕ} (h : Ev E v x r' c n)
    (near : ∀ s, l.toOuterMeasure s ≤ l'.toOuterMeasure s + δ)
    (H : ∀ u, r' x u → E.law j u = l'.map code ∧ E.fee j u ≤ f) (hr : ∀ a ∈ l'.support, r a (code a)) :
    Ex E δ J v (Common.sample l) r (.comp (.draw j) c) (n + f + 3) := by
  obtain ⟨u, k, h1, h2, h3⟩ := h.out; obtain ⟨h4, h5⟩ := H u h2
  refine ⟨?_⟩
  rw [run, h1]
  change Sim _ _ _ (.draw _ .ret) (.draw (E.law j u) _)
  rw [h4]
  exact Sim.near near code fun a ha => .ret ⟨hr a ha, by simp only; omega⟩
/-- Law j of E at the number u gives the codes of l, which r holds, for the price f. -/
class Listed (E : Library) [Data α] (l : PMF α) (j u : outParam ℕ) (r : outParam (Rep α)) (f : outParam ℕ) : Prop where
  out : E.law j (num u) = l.map code ∧ (∀ a ∈ l.support, r a (code a)) ∧ E.fee j (num u) ≤ f
instance Ex.sample [Data α] {l : PMF α} {j u f : ℕ} [h : Listed E l j u r f] :
    Ex E δ J v (sample l) r (.comp (.draw j) (.num u)) (u.size + f + 3) := by
  obtain ⟨h1, h2, h3⟩ := h.out
  refine ⟨?_⟩
  change Sim _ _ _ (.draw l .ret) (.draw (E.law j (num u)) _)
  have := Sim.drawn (δ := δ) (J := J) (P := fun a (y : Val × ℕ) g => r a y.1 ∧ y.2 + g ≤ u.size + f + 3) l id code
    (k := .ret) (k' := fun w => .ret (w, u.size + 1 + (E.fee j (num u) + 1) + 1)) fun a ha => .ret ⟨h2 a ha, by simp only; omega⟩
  rw [PMF.map_id, ← h1] at this
  exact this
/-- The result is held anew by more code. -/
theorem Ex.recode {p : Prog Q R α} {r₁ : Rep α} (h : Ex E δ J v p r c n) (h' : ∀ z : Held r, Ev E z.w z.a r₁ c' n') :
    Ex E δ J v p r₁ (.comp c' c) (n + n' + 1) := ⟨by
  rw [← Sim.bind_ret p]
  refine h.out.bind fun a y g ⟨h1, h2⟩ => ?_
  obtain ⟨w, m, h3, h4, h5⟩ := (h' ⟨a, _, h1⟩).out
  change Sim _ _ _ _ (Prog.bind (run E c' y.1) _)
  rw [h3]
  exact .ret ⟨h4, by simp only; omega⟩⟩
/-- The program does not read a new part of the input. -/
theorem Ex.after {p : Prog Q R α} {u : Val} {k : ℕ} (h : Ex E δ J u p r c n) (e : run E c' v = Pure.pure (u, k)) :
    Ex E δ J v p r (.comp c c') (n + k + 1) := ⟨by
  rw [run, e]
  exact h.out.right _ fun a y g ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
theorem evAfter {a : α} {u : Val} {k : ℕ} (h : Ev E u a r c n) (e : run E c' v = Pure.pure (u, k)) :
    Ev E v a r (.comp c c') (n + k + 1) := by
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  exact ⟨w, k + m + 1, by rw [run, e]; change Prog.bind (run E c u) _ = _; rw [h1]; rfl, h2, by omega⟩
theorem evTwice {a : α} {b : β} (h : Ev E v a r c n) (h' : Ev E v b r' c' n') :
    ∃ x y m, run E (.pair c c') v = Pure.pure (pair x y, m) ∧ r a x ∧ r' b y ∧ m ≤ n + n' + 1 := by
  obtain ⟨x, m, h1, h2, h3⟩ := h.out; obtain ⟨y, m', h4, h5, h6⟩ := h'.out
  exact ⟨x, y, m + m' + 1, by rw [run, h1, h4]; rfl, h2, h5, by omega⟩
/-- The code of a test on an option: e on none, and t on the input with the value. -/
abbrev orElse (c t e : Code) : Code :=
  .comp (.ite .snd (.comp t (.pair .fst (.comp .snd .snd))) (.comp e .fst)) (.pair .id c)
instance Ex.elim {o : Option α} {p : Prog Q R β} {k : α → Prog Q R β} {f : Held r → Rep β} {r₁ r₂ : Rep β}
    [h : Ev E v o (maybe r) c n] [h' : Ex E δ J v p r₁ c' n']
    [h'' : ∀ z : Held r, Ex E δ J (pair v z.w) (k z.a) (f z) c'' n''] [e : Const f r₂] [j : Join r₁ r₂ r'] :
    Ex E δ J v (o.elim p k) r' (orElse c c'' c') (n + max n' n'' + 11) := by
  obtain rfl := e.out
  refine ⟨Sim.next (k := fun o : Option α => o.elim p k) (Ex.pure (h := h)) fun a w m g hr hn => ?_⟩
  rw [run]
  change Sim _ _ _ _ (Prog.bind (if w = num 0 then _ else _) _)
  cases a with
  | none =>
    rw [if_pos (show w = num 0 from hr)]
    refine (h'.out.right' _).right _ ?_
    rintro b _ g' ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨j.left _ _ h1, by simp only at *; omega⟩
  | some a =>
    rw [if_neg (by rintro rfl; exact absurd hr.1 (by simp [Val.fst]))]
    refine ((h'' ⟨a, w.snd, hr.2⟩).out.right' _).right _ ?_
    rintro b _ g' ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨j.right _ _ h1, by simp only at *; omega⟩
/-- A test, for any statements on the two branches. -/
theorem Sim.test {P : Prop} {b : ℕ} (h : Ev E v P (sized b) c n) {p : Prog Q R β} {T : β → Val × ℕ → ℕ → Prop}
    (yes : ∀ m ≤ n, P → Sim δ J (fun a y g => T a (y.1, m + y.2 + 1) g) p (run E c' v))
    (no : ∀ m ≤ n, ¬ P → Sim δ J (fun a y g => T a (y.1, m + y.2 + 1) g) p (run E c'' v)) :
    Sim δ J T p (run E (.ite c c' c'') v) := by
  obtain ⟨w, m, h1, ⟨hw, -⟩, h3⟩ := h.out
  rw [run, h1]
  change Sim _ _ _ _ (Prog.bind (if w = num 0 then _ else _) _)
  by_cases hP : P
  · rw [if_neg (by simp [hw, code, hP])]; exact (yes m h3 hP).right _ fun _ _ _ => id
  · rw [if_pos (by simp [hw, code, hP])]; exact (no m h3 hP).right _ fun _ _ _ => id
instance Ex.dite {P : Prop} {_ : Decidable P} {b : ℕ} {p : P → Prog Q R β} {p' : ¬ P → Prog Q R β} {f : PLift P → Rep β}
    {f' : PLift (¬ P) → Rep β} {r₁ r₂ : Rep β} [h : Ev E v P (sized b) c n]
    [h' : ∀ e : PLift P, Ex E δ J v (p e.down) (f e) c' n'] [h'' : ∀ e : PLift (¬ P), Ex E δ J v (p' e.down) (f' e) c'' n'']
    [e : Const f r₁] [e' : Const f' r₂] [j : Join r₁ r₂ r'] :
    Ex E δ J v (dite P p p') r' (.ite c c' c'') (n + max n' n'' + 1) := by
  obtain rfl := e.out; obtain rfl := e'.out
  refine ⟨Sim.test h (fun m hm hP => ?_) fun m hm hP => ?_⟩
  · rw [dif_pos hP]; exact (h' ⟨hP⟩).out.mono fun a y g ⟨h1, h2⟩ => ⟨j.left _ _ h1, by simp only; omega⟩
  · rw [dif_neg hP]; exact (h'' ⟨hP⟩).out.mono fun a y g ⟨h1, h2⟩ => ⟨j.right _ _ h1, by simp only; omega⟩
instance Ex.ite {P : Prop} {_ : Decidable P} {b : ℕ} {p p' : Prog Q R β} {r₁ r₂ : Rep β} [h : Ev E v P (sized b) c n]
    [h' : Ex E δ J v p r₁ c' n'] [h'' : Ex E δ J v p' r₂ c'' n''] [j : Join r₁ r₂ r'] :
    Ex E δ J v (if P then p else p') r' (.ite c c' c'') (n + max n' n'' + 1) :=
  Ex.dite (p := fun _ => p) (p' := fun _ => p') (f := fun _ => r₁) (f' := fun _ => r₂)
end Cost
