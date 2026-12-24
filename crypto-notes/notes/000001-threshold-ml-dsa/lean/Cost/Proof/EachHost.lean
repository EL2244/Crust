import Cost.Proof.EachLoop
import Cost.Proof.EachServe
/-! # Steps that are written on the state: calls that may refuse, via and serve in a step, parts of a state, and the
facts on hosts that a step gives -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q Q' α β ε σ σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {J : Port Q R} {J' : Port Q' R'} {E : Library}
  {Φ : σ → ℕ} {S S₀ S' : Rep σ} {re : Rep ε} {v : Val} {r : Rep α} {r' : Rep β} {c c' ct : Code} {n n' C : ℕ}

/-! ## A program that does not read the state -/
/-- The program's value gives the outcome, as in there with or without mapError. -/
theorem St.outside {p : Prog Q R β} {f : β → Except ε α} (h : Ex E δ J v p r' c n) (H : ∀ a w, r' a w → outcome re r (f a) w) :
    St E δ J Φ re v S (.mk fun s => (fun a => (f a, s)) <$> p) r S (.pair (.comp c .fst) .snd) (n + 4) := ⟨fun s t hS => by
  refine (h.out.maps (fun a => (f a, s)) _).right _ ?_
  rintro _ _ g ⟨a, y, ⟨h1, h2⟩, rfl, rfl⟩
  exact ⟨H _ _ h1, hS, by simp only; omega⟩⟩
instance St.there {p : Prog Q R (Except ε α)} {r₀ : Rep ε} [h : Ex E δ J v p (outcome r₀ r) c n] [u : Sub r₀ re] :
    St E δ J Φ re v S (.mk fun s => (·, s) <$> p) r S (.pair (.comp c .fst) .snd) (n + 4) :=
  St.outside (f := id) h fun | .error _, _, x => ⟨x.1, u.out _ _ x.2⟩ | .ok _, _, x => x
instance St.thereAny {ε' : Type} {p : Prog Q R (Except ε' α)} {r₀ : Rep ε'} {f : ε' → ε} [h : Ex E δ J v p (outcome r₀ r) c n] :
    St E δ J Φ any v S (.mk fun s => (fun o => (o.mapError f, s)) <$> p) r S (.pair (.comp c .fst) .snd) (n + 4) :=
  St.outside h fun | .error _, _, x => ⟨x.1, trivial⟩ | .ok _, _, x => x
instance St.passed {p : Prog Q R β} {f : β → α} [h : Ex E δ J v (f <$> p) r c n] :
    St E δ J Φ re v S (.mk fun s => (fun a => (.ok (f a), s)) <$> p) r S (tagged 1 c) (n + 7) := ⟨fun s t hS => by
  have := (St.lift (Φ := Φ) (re := re) (h := h)).out s t hS
  change Sim _ _ _ (((p.bind _).bind _).bind _) _ at this
  rw [bind_bind, bind_bind] at this
  exact this⟩

/-! ## Tests that are decided classically. Under a binder, search would put another instance in the place of a free one. -/
section
variable {P : Prop} {S₁ : Rep σ}
instance St.iteClassical {m m' : Steps ε σ R α} {b n'' : ℕ} {c'' : Code} {r₁ r₂ : Rep α} [h : Ev E v P (sized b) c n]
    [h' : St E δ J Φ re v S m r₁ S₀ c' n'] [h'' : St E δ J Φ re v S m' r₂ S₁ c'' n''] [j : Join r₁ r₂ r] [j' : Join S₀ S₁ S'] :
    St E δ J Φ re v S (@_root_.ite _ P (propDecidable P) m m') r S' (.ite (.comp c .fst) c' c'') (n + 2 + max n' n'' + 1) := St.ite
instance St.diteClassical {b n'' : ℕ} {c'' : Code} {m : P → Steps ε σ R α} {m' : ¬ P → Steps ε σ R α} {r₁ r₂ : Rep α}
    {f : PLift P → Rep α} {f' : PLift (¬ P) → Rep α} {g : PLift P → Rep σ} {g' : PLift (¬ P) → Rep σ}
    [h : Ev E v P (sized b) c n] [h' : ∀ e : PLift P, St E δ J Φ re v S (m e.down) (f e) (g e) c' n']
    [h'' : ∀ e : PLift (¬ P), St E δ J Φ re v S (m' e.down) (f' e) (g' e) c'' n''] [e : Const f r₁] [e' : Const f' r₂]
    [d : Drop g S₀] [d' : Drop g' S₁] [j : Join r₁ r₂ r] [j' : Join S₀ S₁ S'] :
    St E δ J Φ re v S (@_root_.dite _ P (propDecidable P) m m') r S' (.ite (.comp c .fst) c' c'') (n + 2 + max n' n'' + 1) :=
  St.dite (h' := h') (h'' := h'')
instance Ex.iteClassical {p p' : Prog Q R α} {b n'' : ℕ} {c'' : Code} {r₁ r₂ : Rep α} [h : Ev E v P (sized b) c n]
    [h' : Ex E δ J v p r₁ c' n'] [h'' : Ex E δ J v p' r₂ c'' n''] [j : Join r₁ r₂ r] :
    Ex E δ J v (@_root_.ite _ P (propDecidable P) p p') r (.ite c c' c'') (n + max n' n'' + 1) := Ex.ite
instance Ex.diteClassical {b n'' : ℕ} {c'' : Code} {p : P → Prog Q R α} {p' : ¬ P → Prog Q R α} {f : PLift P → Rep α}
    {f' : PLift (¬ P) → Rep α} {r₁ r₂ : Rep α} [h : Ev E v P (sized b) c n] [h' : ∀ e : PLift P, Ex E δ J v (p e.down) (f e) c' n']
    [h'' : ∀ e : PLift (¬ P), Ex E δ J v (p' e.down) (f' e) c'' n''] [e : Const f r₁] [e' : Const f' r₂] [j : Join r₁ r₂ r] :
    Ex E δ J v (@_root_.dite _ P (propDecidable P) p p') r (.ite c c' c'') (n + max n' n'' + 1) := Ex.dite (h' := h') (h'' := h'')
/-- simp only [ite_classical] gives each test the classical instance. -/
theorem ite_classical {X : Type _} (h : Decidable P) (a b : X) : @ite X P h a b = @ite X P (propDecidable P) a b := by congr
theorem dite_classical {X : Type _} (h : Decidable P) (a : P → X) (b : ¬ P → X) :
    @dite X P h a b = @dite X P (propDecidable P) a b := by congr
end

/-! ## Steps that never refuse -/
theorem St.widen {m : Steps ε σ R α} {re' : Rep ε} (h : St E δ J Φ re v S m r S' c n) (H : ∀ e w, re e w → re' e w) :
    St E δ J Φ re' v S m r S' c n := ⟨fun s t hS => (h.out s t hS).mono fun
  | (.error _, _), _, _, ⟨a, b⟩ => ⟨⟨a.1, H _ _ a.2⟩, b⟩ | (.ok _, _), _, _, a => a⟩
/-- Where refusals are held by never, the state after bind is the state after the rest. -/
instance (priority := 1050) St.bindSure {m : Steps ε σ R α} {k : α → Steps ε σ R β} {f : Held r → Rep β} {g : Held r → Rep σ}
    [h : St E δ J Φ never v S m r S₀ c n] [h' : ∀ z : Held r, St E δ J Φ never (pair v z.w) S₀ (k z.a) (f z) (g z) c' n']
    [e : Const f r'] [d : Drop g S'] : St E δ J Φ never v S (m >>= k) r' S' (andThen c c') (n + n' + 23) := by
  obtain rfl := e.out
  exact ⟨fun s t hS => Sim.andThen (h.out s t hS) (fun e s' y g u => u.1.2.elim) fun a s' y g ⟨h1, h2, h3⟩ =>
    ⟨by rw [h1.1]; simp, ((h' ⟨a, _, h1.2⟩).out s' _ h2).mono fun b z g' ⟨h4, h5, h6⟩ =>
      ⟨h4, d.out _ _ _ h5, by simp only at *; omega⟩⟩⟩

/-! ## via and serve -/
abbrev viaStep (c ct c' : Code) : Code := .comp (.comp .fst (.serve c (viaHost c'))) (.pair .id (.comp ct .fst))
instance St.via {g : (x : Q) → Prog Q' R' (R x)} {m : Steps ε σ R α} [H : Via E δ J' v g J ct c' n']
    [h : St E δ J Φ re v S m r S' c n] :
    St E δ J' Φ re v S (.mk fun s => (m.run.run s).via g) r S' (viaStep c ct c') (n + n' + 8) := ⟨fun s t hS => by
  obtain ⟨u, k, h1, h2, H⟩ := H.out
  rw [run, run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E ct v) _) _) _)
  rw [h1]
  refine (Sim.via H (h.out s t hS)).right _ ?_
  rintro a z e ⟨y, g, ⟨h3, h4, h5⟩, h6, h7⟩
  exact ⟨h6 ▸ h3, h6 ▸ h4, by simp only; omega⟩⟩
abbrev zoomCode (c cg cp : Code) : Code :=
  .comp (.pair (.comp .fst .snd) (.comp cp (.pair (.comp .snd .fst) (.comp .snd .snd))))
    (.pair .id (.comp c (.pair .fst (.comp cg .snd))))
/-- A step on a part of the state, which cg reads and cp writes back. -/
theorem St.zoom {m : Steps ε σ₁ R α} {get : σ → σ₁} {put : σ → σ₁ → σ} {Φ₁ : σ₁ → ℕ} {S₁ S₁' : Rep σ₁} {cg cp : Code} {a b : ℕ}
    (h : St E δ J Φ₁ re v S₁ m r S₁' c n) (hg : ∀ s t, S s t → Ev E t (get s) S₁ cg a)
    (hp : ∀ s t x w, S s t → S₁' x w → Ev E (pair t w) (put s x) S' cp b) (hΦ : ∀ s x, Φ (put s x) + Φ₁ (get s) ≤ Φ₁ x + Φ s) :
    St E δ J Φ re v S (.mk fun s => (fun x => (x.1, put s x.2)) <$> m.run.run (get s)) r S' (zoomCode c cg cp)
      (n + a + b + 20) := ⟨fun s t hS => by
  obtain ⟨u, i, h1, h2, h3⟩ := (hg s t hS).out
  rw [run, run, run, run, run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E cg t) _) _) _) _) _)
  rw [h1]
  refine Sim.bind (((h.out _ _ h2).right' _).right' _) ?_
  rintro ⟨o, x⟩ _ g ⟨_, ⟨y, ⟨h4, h5, h6⟩, rfl⟩, rfl⟩
  obtain ⟨w, j, h7, h8, h9⟩ := (hp s t x _ hS h5).out
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E cp (pair t y.1.snd)) _) _) _)
  rw [h7]
  exact .ret ⟨h4, h8, by have := hΦ s x; simp only at *; omega⟩⟩
/-- A step on the first part of a pair. -/
theorem St.first {m : Steps ε σ₁ R α} {Φ : σ₁ × σ₂ → ℕ} {Φ₁ : σ₁ → ℕ} {S₁ S₁' : Rep σ₁} {S₂ : Rep σ₂}
    (h : St E δ J Φ₁ re v S₁ m r S₁' c n) (hΦ : ∀ s x, Φ (x, s.2) + Φ₁ s.1 ≤ Φ₁ x + Φ s) :
    St E δ J Φ re v (both S₁ S₂) (.mk fun s => (fun x => (x.1, x.2, s.2)) <$> m.run.run s.1) r (both S₁' S₂)
      (zoomCode c .fst (.pair .snd (.comp .snd .fst))) (n + 26) :=
  St.zoom (get := Prod.fst) (put := fun s x => (x, s.2)) (a := 1) (b := 5) h (fun s t u => ⟨_, _, rfl, u.1, le_rfl⟩)
    (fun s t x w u u' => ⟨_, _, rfl, ⟨u', u.2⟩, le_rfl⟩) hΦ
/-- The form of here in toAll: the upper game's step on the first part, with its calls answered by g. -/
theorem St.viaFirst {g : (x : Q) → Prog Q' R' (R x)} {m : Steps ε σ₁ R α} {Φ : σ₁ × σ₂ → ℕ} {Φ₁ : σ₁ → ℕ} {S₁ S₁' : Rep σ₁}
    {S₂ : Rep σ₂} (H : Via E δ J' v g J ct c' n') (h : St E δ J Φ₁ re v S₁ m r S₁' c n)
    (hΦ : ∀ s x, Φ (x, s.2) + Φ₁ s.1 ≤ Φ₁ x + Φ s) :
    St E δ J' Φ re v (both S₁ S₂) (.mk fun s => (fun x => (x.1, x.2, s.2)) <$> (m.run.run s.1).via g) r (both S₁' S₂)
      (zoomCode (viaStep c ct c') .fst (.pair .snd (.comp .snd .fst))) (n + n' + 8 + 26) :=
  St.first (St.via (H := H) (h := h)) hΦ
abbrev memCode (c ct c' : Code) : Code :=
  .comp (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (.comp (serveCode c c')
    (.pair (.pair .fst (.comp .fst .snd)) (.pair (.comp ct .fst) (.comp .snd .snd))))
/-- The form of mem: the upper step on the first part, served by a host on the second. Φ₂ is the host's credit. -/
theorem St.mem {h : (x : Q) → σ₂ → Prog Q' R' (R x × σ₂)} {m : Steps ε σ₁ R α} {Φ : σ₁ × σ₂ → ℕ} {Φ₁ : σ₁ → ℕ} {Φ₂ : σ₂ → ℕ}
    {S₁ S₁' : Rep σ₁} {S₂ : Rep σ₂} (H : Serve E δ J' v h J (fun k s w => S₂ s w ∧ Φ₂ s ≤ k) ct c' n' C)
    (hm : St E δ J Φ₁ re v S₁ m r S₁' c n) (hΦ : ∀ s, Φ s = Φ₁ s.1 + Φ₂ s.2)
    (cap : ∀ s t, both S₁ S₂ s t → n + Φ s ≤ C) :
    St E δ J' Φ re v (both S₁ S₂) (.mk fun s => (fun r => (r.1.1, r.1.2, r.2)) <$> (m.run.run s.1).serve h s.2) r
      (both S₁' S₂) (memCode c ct c') (n + n' + 30) := ⟨fun s t hS => by
  obtain ⟨u, i, h1, h2, H⟩ := H.out
  have e : run E (.pair (.pair .fst (.comp .fst .snd)) (.pair (.comp ct .fst) (.comp .snd .snd))) (pair v t) =
      Pure.pure (pair (pair v t.fst) (pair u t.snd), i + 12) := by
    simp only [run]
    change Prog.bind (Prog.bind (Prog.bind (run E ct v) _) _) _ = _
    rw [h1]
    exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
  rw [run, run, e]
  refine ((Sim.served H (hm.out s.1 _ hS.1) (k := Φ₂ s.2) ⟨hS.2, le_rfl⟩ fun a y g ⟨_, _, h⟩ => by
    have := cap s t hS; rw [hΦ] at this; omega).maps _ _).right _ ?_
  rintro _ _ e ⟨a, z, ⟨y, g, k', ⟨h3, h4, h5⟩, h6, ⟨h7, h8⟩, h9⟩, rfl, rfl⟩
  exact ⟨h6 ▸ h3, ⟨h6 ▸ h4, h7⟩, by rw [hΦ, hΦ]; simp only at *; omega⟩⟩
/-- The form of kept: a program on the second part, which cannot refuse. -/
theorem St.kept {p : σ₂ → Prog Q R (α × σ₂)} {Φ : σ₁ × σ₂ → ℕ} {Φ₂ : σ₂ → ℕ} {S₁ : Rep σ₁} {S₂ S₂' : Rep σ₂}
    (h : ∀ s t, S₂ s t → Sim δ J (fun a (y : Val × ℕ) g => r a.1 y.1.fst ∧ S₂' a.2 y.1.snd ∧ y.2 + g + Φ₂ a.2 ≤ n + Φ₂ s)
      (p s) (run E c (pair v t))) (hΦ : ∀ s x, Φ (s.1, x) + Φ₂ s.2 ≤ Φ₂ x + Φ s) :
    St E δ J Φ re v (both S₁ S₂) (.mk fun s => (fun r => (.ok r.1, s.1, r.2)) <$> p s.2) r (both S₁ S₂')
      (.comp (.pair (.pair (.num 1) (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd)))
        (.pair .id (.comp c (.pair .fst (.comp .snd .snd))))) (n + 25) := ⟨fun s t hS => by
  refine (((h s.2 _ hS.2).maps _ _).right' _).right _ ?_
  rintro _ _ g ⟨_, ⟨a, y, ⟨h1, h2, h3⟩, rfl, rfl⟩, rfl⟩
  exact ⟨⟨rfl, h1⟩, ⟨hS.1, h2⟩, by have := hΦ s a.2; simp only [Nat.size_one] at *; omega⟩⟩
theorem St.keptEx {p : σ₂ → Prog Q R (α × σ₂)} {Φ : σ₁ × σ₂ → ℕ} {S₁ : Rep σ₁} {S₂ S₂' : Rep σ₂}
    (h : ∀ z : Held S₂, Ex E δ J (pair v z.w) (p z.a) (both r S₂') c n) (hΦ : ∀ s x, Φ (s.1, x) ≤ Φ s) :
    St E δ J Φ re v (both S₁ S₂) (.mk fun s => (fun r => (.ok r.1, s.1, r.2)) <$> p s.2) r (both S₁ S₂')
      (.comp (.pair (.pair (.num 1) (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd)))
        (.pair .id (.comp c (.pair .fst (.comp .snd .snd))))) (n + 25) :=
  St.kept (Φ₂ := fun _ => 0) (fun s t u => (h ⟨s, t, u⟩).out.mono fun _ _ _ ⟨a, b⟩ => ⟨a.1, a.2, b⟩) fun s x => by simpa using hΦ s x

/-! ## From a step to a fact on a host -/
/-- The outcome is written anew: a refusal by ce and a value by ca. -/
abbrev outCode (ce ca : Code) : Code := .pair (.ite (.comp .fst .fst) (.pair (.num 1) (.comp ca (.comp .snd .fst)))
  (.pair (.num 0) (.comp ce (.comp .snd .fst)))) .snd
/-- The step's outcome as the code of Except, beside the state. This is the form that Certified and Hosts ask for. -/
theorem St.host [Data ε] [Data α] {m : Steps ε σ R α} {ce ca : Code} {a b : ℕ} (h : St E δ J Φ re v S m r S' c n)
    (he : ∀ z : Held re, Ev E z.w z.a (fun x w => w = code x) ce a) (ha : ∀ z : Held r, Ev E z.w z.a (fun x w => w = code x) ca b)
    {s t} (hS : S s t) : Sim δ J (fun x (y : Val × ℕ) g => y.1.fst = code x.1 ∧ S' x.2 y.1.snd ∧
      y.2 + g + Φ x.2 ≤ n + max a b + 14 + Φ s) (m.run.run s) (run E (.comp (outCode ce ca) c) (pair v t)) := by
  rw [← Sim.bind_ret (m.run.run s)]
  refine (h.out s t hS).bind ?_
  rintro ⟨x, s'⟩ y g ⟨h1, h2, h3⟩
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (if y.1.fst.fst = num 0 then _ else _) _) _) _)
  cases x with
  | error e =>
    obtain ⟨w, j, h4, h5, h6⟩ := (he ⟨e, _, h1.2⟩).out
    rw [if_pos h1.1]
    change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E ce y.1.fst.snd) _) _) _) _) _)
    rw [h4]
    exact .ret ⟨congrArg (pair _) h5, h2, by simp only [Nat.size_zero] at *; omega⟩
  | ok x =>
    obtain ⟨w, j, h4, h5, h6⟩ := (ha ⟨x, _, h1.2⟩).out
    rw [if_neg (by rw [h1.1]; simp)]
    change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E ca y.1.fst.snd) _) _) _) _) _)
    rw [h4]
    exact .ret ⟨congrArg (pair _) h5, h2, by simp only [Nat.size_one] at *; omega⟩
theorem coded_unit {re : Rep Unit} (z : Held re) : Ev E z.w z.a (fun x w => w = code x) (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem coded_sized [Data α] {b : ℕ} (z : Held (sized b : Rep α)) : Ev E z.w z.a (fun x w => w = code x) .id 1 :=
  ⟨_, _, rfl, z.ok.1, le_rfl⟩
/-- How refusals of a type are held when no statement says so. -/
class Refusal (ε : Type) (re : outParam (Rep ε)) : Prop where
instance : Refusal Unit any := ⟨⟩
instance : Refusal Bool (sized 2) := ⟨⟩
/-- A step run from a state that a term gives, as a program. -/
instance St.ran {m : Steps ε σ R α} {s : σ} {cs : Code} [Refusal ε re] [hs : Ev E v s S cs n'] [h : St E δ J (fun _ => 0) re v S m r S' c n]
    [b : Bare S' S₀] : Ex E δ J v (m.run.run s) (both (outcome re r) S₀) (.comp c (.pair .id cs)) (n + n' + 3) := ⟨by
  obtain ⟨t, j, h1, h2, h3⟩ := hs.out
  rw [run, run, h1]
  exact (h.out s t h2).right _ fun a y g ⟨h4, h5, h6⟩ => ⟨⟨h4, b.out _ _ h5⟩, by simp only at *; omega⟩⟩
end Cost
