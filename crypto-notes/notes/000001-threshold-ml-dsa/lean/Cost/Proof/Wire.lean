import Cost.Proof.Sim
import Cost.Proof.Table
import Cost.Proof.JoinLaw
/-! # Routines for marked calls

The code that answers marked calls may not draw, loop or serve. Plain counts its calls from its text, on all inputs.
A routine over a lower routine is read as one program: via moves inward to the calls, so no serve is needed. -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q Q' Q'' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {δ : ℝ≥0∞} {E : Library}

/-! ## Calls on each path -/
theorem plain_mono {o : Q → Bool} : ∀ {p : Prog Q R α} {k k' : ℕ}, Law.Plain o p k → k ≤ k' → Law.Plain o p k'
  | .ret _, _, _, _, _ => trivial
  | .ask _ _, _, _, h, e => ⟨h.1, by have := h.2.1; omega, fun r => plain_mono (h.2.2 r) (by omega)⟩
theorem plain_bind {o : Q → Bool} {f : α → Prog Q R β} {k' : ℕ} (h' : ∀ a, Law.Plain o (f a) k') :
    ∀ {p : Prog Q R α} {k : ℕ}, Law.Plain o p k → Law.Plain o (p.bind f) (k + k')
  | .ret a, _, _ => plain_mono (h' a) (Nat.le_add_left _ _)
  | .ask _ _, _, h => ⟨h.1, by have := h.2.1; omega, fun r =>
      plain_mono (plain_bind h' (h.2.2 r)) (by have := h.2.1; omega)⟩
theorem plain_map {o : Q → Bool} {p : Prog Q R α} {k : ℕ} (f : α → β) (h : Law.Plain o p k) :
    Law.Plain o (p.bind fun a => .ret (f a)) k := plain_bind (f := fun a => .ret (f a)) (k' := 0) (fun _ => trivial) h
theorem plain_via {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (h' : ∀ x, o x → Law.Plain o' (g x) 1) :
    ∀ {p : Prog Q R α} {k : ℕ}, Law.Plain o p k → Law.Plain o' (p.via g) k
  | .ret a, _, _ => trivial
  | .ask x _, _, h => plain_mono (plain_bind (fun r => plain_via h' (h.2.2 r)) (h' x h.1)) (by have := h.2.1; omega)
theorem plain_bind_of {o : Q → Bool} {f : α → Prog Q R β} {k' : ℕ} {P : α → Prop} (h' : ∀ a, P a → Law.Plain o (f a) k') :
    ∀ {p : Prog Q R α} {k : ℕ}, Law.Plain o p k → Leaves P p → Law.Plain o (p.bind f) (k + k')
  | .ret a, _, _, u => plain_mono (h' a u) (Nat.le_add_left _ _)
  | .ask _ _, _, h, u => ⟨h.1, by have := h.2.1; omega, fun r =>
      plain_mono (plain_bind_of h' (h.2.2 r) (u r)) (by have := h.2.1; omega)⟩
theorem leaves_map {P : β → Prop} {f : α → β} (h : ∀ a, P (f a)) : ∀ p : Prog Q R α, Leaves P (p.bind fun a => .ret (f a))
  | .ret a => h a | .draw _ k => fun b => leaves_map h (k b) | .ask _ k => fun r => leaves_map h (k r)
/-- On each input the code draws nothing, asks only values that m marks, and makes at most k calls on each path. -/
class Plain (m : Val → Bool) (c : Code) (k : outParam ℕ) : Prop where
  out : ∀ E v, Law.Plain (Sum.elim m fun _ => true) (run E c v) k
/-- On each input the code gives a value that m marks. -/
class Yields (m : Val → Bool) (c : Code) : Prop where out : ∀ E v, Leaves (fun r => m r.1 = true) (run E c v)
/-- The marker of all values, and that of values under the tag 0. -/
def anyCall : Val → Bool := fun _ => true
def leftCall (v : Val) : Bool := v.fst = num 0
variable {m : Val → Bool}
theorem Plain.mono {c : Code} {k k' : ℕ} (h : Plain m c k) (e : k ≤ k') : Plain m c k' := ⟨fun E v => plain_mono (h.out E v) e⟩
instance : Plain m .id 0 := ⟨fun _ _ => trivial⟩
instance : Plain m .fst 0 := ⟨fun _ _ => trivial⟩
instance : Plain m .snd 0 := ⟨fun _ _ => trivial⟩
instance {n} : Plain m (.num n) 0 := ⟨fun _ _ => trivial⟩
instance {o} : Plain m (.op o) 0 := ⟨fun _ _ => trivial⟩
instance {w} : Plain m (quote w) 0 := ⟨fun E v => run_quote E v w ▸ trivial⟩
instance : Plain anyCall .ask 1 := ⟨fun _ _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩
instance {j} : Plain m (.keep j) 1 := ⟨fun _ _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩
instance {c} : Yields leftCall (.pair (.num 0) c) :=
  ⟨fun E v => leaves_map (f := fun y : Val × ℕ => (pair (num 0) y.1, 1 + y.2 + 1)) (fun _ => by simp [leftCall, Val.fst]) _⟩
section
variable {f g e : Code} {a b d : ℕ}
instance [h : Plain m f a] [h' : Plain m g b] : Plain m (.pair f g) (a + b) :=
  ⟨fun E v => plain_bind (fun _ => plain_map _ (h'.out E v)) (h.out E v)⟩
instance [h : Plain m f a] [h' : Plain m g b] : Plain m (.comp f g) (b + a) :=
  ⟨fun E v => plain_bind (fun y : Val × ℕ => plain_map (fun z : Val × ℕ => (z.1, y.2 + z.2 + 1)) (h.out E y.1)) (h'.out E v)⟩
instance (priority := 500) [h : Plain m g b] [y : Yields m g] : Plain m (.comp .ask g) (b + 1) :=
  ⟨fun E v => plain_bind_of (f := fun a : Val × ℕ => (run E .ask a.1).bind fun z => .ret (z.1, a.2 + z.2 + 1))
    (fun _ u => ⟨u, Nat.one_pos, fun _ => trivial⟩) (h.out E v) (y.out E v)⟩
instance [h : Plain m f a] [h' : Plain m g b] [h'' : Plain m e d] : Plain m (.ite f g e) (a + max b d) :=
  ⟨fun E v => plain_bind (fun y => plain_map _ (by
    split_ifs
    exacts [plain_mono (h''.out E v) (le_max_right _ _), plain_mono (h'.out E v) (le_max_left _ _)])) (h.out E v)⟩
end
/-- The layer of a reduction whose ans is plain answers marked calls pointwise. -/
theorem Reduction.pointwise {I I' α' : Type} [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α]
    [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] (M : Reduction) (o : Q → Bool) {k : ℕ} (h : Plain m M.ans k)
    {below : Q' → Bool} (hm : ∀ y : Q', m (code y) → below y) : Law.Pointwise o (Sum.elim below fun _ => true) k
      (M.layer (I := I) (R := R) (α := α) (I' := I') (R' := R') (α' := α') E o).host := fun x s hx => by
  refine ⟨(fun r => decode r.1) <$> link E M.ans (pair (code x) s), plain_map _ ?_, ?_⟩
  · rw [link_eq]
    refine plain_via (fun u hu => ?_) (h.out E _)
    rcases u with u | u
    · rw [down]; split_ifs with e
      exacts [⟨hm _ (e.choose_spec.symm ▸ hu), Nat.one_pos, fun _ => trivial⟩, trivial]
    · exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩
  · exact (if_pos hx).trans (bind_bind (link E M.ans (pair (code x) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)).symm
theorem leftCall_isLeft [Data α] [Data β] : ∀ y : α ⊕ β, leftCall (code y) → y.isLeft
  | .inl _, _ => rfl | .inr _, h => by simp [leftCall, code, Val.fst] at h

/-! ## via moves inward -/
theorem via_bind (g : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (k : α → Prog Q R β) :
    (p.bind k).via g = (p.via g).bind fun a => (k a).via g := by
  induction p with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext ih)
  | ask x _ ih => exact (congrArg _ (funext ih)).trans (bind_bind _ _ _).symm
theorem via_via (g : (x : Q) → Prog Q' R' (R x)) (g' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) :
    (p.via g).via g' = p.via fun x => (g x).via g' := by
  induction p with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext ih)
  | ask x _ ih => exact (via_bind _ _ _).trans (congrArg _ (funext ih))
/-- A host that keeps its state at the calls of p answers them by g. -/
theorem serve_eq_via {o : Q → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {g : (x : Q) → Prog Q' R' (R x)} {s : σ}
    (H : ∀ x, o x → h x s = (·, s) <$> g x) : ∀ {p : Prog Q R α} {k : ℕ}, Law.Plain o p k → p.serve h s = (·, s) <$> p.via g
  | .ret a, _, _ => rfl
  | .ask x f, _, u => by
    rw [Prog.serve, H x u.1, Prog.via]
    exact (bind_bind _ _ _).trans ((congrArg _ (funext fun r => serve_eq_via H (u.2.2 r))).trans (bind_bind _ _ _).symm)
variable {J : Port Q' R'} {g : (x : Q) → Prog Q' R' (R x)} {v : Val} {r : Rep α} {r' : Rep β} {c : Code} {n : ℕ}
instance Ex.viaPure {a : α} [h : Ex E δ J v (Pure.pure a) r c n] : Ex E δ J v ((Pure.pure a : Prog Q R α).via g) r c n := h
instance Ex.viaRet {a : α} [h : Ex E δ J v (Pure.pure a) r c n] : Ex E δ J v ((Prog.ret a : Prog Q R α).via g) r c n := h
instance Ex.ret {J : Port Q R} {a : α} [h : Ex E δ J v (Pure.pure a) r c n] : Ex E δ J v (.ret a) r c n := h
instance Ex.viaCall {x : Q} {r : Rep (R x)} [h : Ex E δ J v (g x) r c n] : Ex E δ J v ((Common.call x).via g) r c n := by
  rw [← Sim.bind_ret (g x)] at h; exact h
instance Ex.viaSample {l : PMF α} [h : Ex E δ J v (Common.sample l) r c n] :
    Ex E δ J v ((Common.sample l : Prog Q R α).via g) r c n := h
instance Ex.viaBind {p : Prog Q R α} {k : α → Prog Q R β} [h : Ex E δ J v (p.via g >>= fun a => (k a).via g) r' c n] :
    Ex E δ J v ((p >>= k).via g) r' c n := (via_bind g p k).symm ▸ h
instance Ex.viaMap {p : Prog Q R α} {f : α → β} [h : Ex E δ J v (f <$> p.via g) r' c n] :
    Ex E δ J v ((f <$> p).via g) r' c n := (via_bind g p _).symm ▸ h
instance Ex.viaVia {g₀ : (x : Q'') → Prog Q R (R'' x)} {p : Prog Q'' R'' α} [h : Ex E δ J v (p.via fun x => (g₀ x).via g) r c n] :
    Ex E δ J v ((p.via g₀).via g) r c n := (via_via g₀ g p).symm ▸ h
instance Ex.viaIte {P : Prop} {d : PLift (Decidable P)} {p p' : Prog Q R α}
    [h : Ex E δ J v (@_root_.ite _ P d.down (p.via g) (p'.via g)) r c n] :
    Ex E δ J v ((@_root_.ite _ P d.down p p').via g) r c n := by split_ifs at h ⊢ <;> exact h
instance Ex.viaDite {P : Prop} {d : PLift (Decidable P)} {p : P → Prog Q R α} {p' : ¬ P → Prog Q R α}
    [h : Ex E δ J v (@_root_.dite _ P d.down (fun e => (p e).via g) fun e => (p' e).via g) r c n] :
    Ex E δ J v ((@_root_.dite _ P d.down p p').via g) r c n := by
  split_ifs at h ⊢ <;> exact h
instance Ex.viaElim {o : Option β} {p : Prog Q R α} {k : β → Prog Q R α}
    [h : Ex E δ J v (o.elim (p.via g) fun a => (k a).via g) r c n] : Ex E δ J v ((o.elim p k).via g) r c n := by
  cases o <;> exact h
/-- A call with a continuation, as some hosts write it. -/
instance Ex.ask {J : Port Q R} {x : Q} {k : R x → Prog Q R α} [h : Ex E δ J v (Common.call x >>= k) r c n] :
    Ex E δ J v (.ask x k) r c n := h
instance Ex.viaAsk {x : Q} {k : R x → Prog Q R α} [h : Ex E δ J v (g x >>= fun a => (k a).via g) r c n] :
    Ex E δ J v ((Prog.ask x k).via g) r c n := h
end Cost
