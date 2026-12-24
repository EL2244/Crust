import RobustTables.Proof.Blame.Tools
import RobustTables.Proof.Sound.KeepsNet

/-! # Blame with accounts as messages: code of both networks side by side -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Ordering
variable {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns Y C} {u u' u'' : Sim Y C} {v : Ideal X} {α β γ δ : Type} {D : ℤ}

variable (Y C C' ε) in
/-- The premises, and the claims on calls. -/
structure Kit : Prop where
  (fine : X.Fine C C' ε) (ok : Y.Ok C)
  (outer : Outer) (inside : Inside) (tells : Tells) (owns : Owns) (keeps : Blame.Keeps) (recorded : Recorded) (moves : OnMoves) (small : OnSmall)
theorem grows_trans (h : Grows u u') (h' : Grows u' u'') : Grows u u'' :=
  ⟨h.count.trans h'.count, Sound.Keep.later_trans h.later h'.later, fun j c e => h'.told j c (h.told j c e), List.Subset.trans h.note h'.note,
    fun z a e => h'.table z a (h.table z a e), fun z a e => h'.vals z a (h.vals z a e), h'.key.trans h.key, List.Subset.trans h.signed h'.signed, h.shown.trans h'.shown,
    fun k e => h'.fixed k (h.fixed k e), fun j s l w e => h'.said j s l w (h.said j s l w e)⟩
theorem Kit.stays (k : Kit Y C C' ε) (x) (u : Sim Y C) (h : u.Bad) : ∀ r ∈ (onDeed C' Q key g x u).support, r.2.Bad := fun r hr =>
  (k.recorded p X Y C C' Q ε key g k.fine k.ok x u r.1 r.2 hr).2.1 h
theorem Kit.acts (k : Kit Y C C' ε) {c : Y.Player C α} {a} (h : Acts C' Q key g c u a u') (e : u.Bad) : u'.Bad :=
  lawWith_inv k.stays c e (a, u') (mem_path.2 h)

variable (C' Q key g) in
/-- Code of the simulated network beside code of the ideal one. -/
def Pair (c : Y.Player C α) (c' : X.Player β) (u : Sim Y C) (v : Ideal X) (R : α → Sim Y C → β → Ideal X → Prop) : Prop :=
  Coupled (fun r r' => r.2.Bad ∨ R r.1 r.2 r'.1 r'.2) 1 0 (lawWith (onDeed C' Q key g) c u) (lawWith (onMove C' Q key g) c' v)
namespace Pair
variable {c : Y.Player C α} {c' : X.Player β} {R R₁ : α → Sim Y C → β → Ideal X → Prop} {R' : γ → Sim Y C → δ → Ideal X → Prop}
theorem pure {a : α} {b : β} (h : R a u b v) : Pair C' Q key g (pure a) (pure b) u v R := Coupled.pure (.inr h)
theorem mono (h : Pair C' Q key g c c' u v R) (e : ∀ a u b v, R a u b v → R₁ a u b v) : Pair C' Q key g c c' u v R₁ :=
  Coupled.mono h (fun _ _ => Or.imp_right (e _ _ _ _)) le_rfl le_rfl
theorem bind (k : Kit Y C C' ε) {f : α → Y.Player C γ} {f' : β → X.Player δ} (h : Pair C' Q key g c c' u v R)
    (e : ∀ a u b v, R a u b v → Pair C' Q key g (f a) (f' b) u v R') : Pair C' Q key g (c >>= f) (c' >>= f') u v R' :=
  until_bind (R := fun r r' => R r.1 r.2 r'.1 r'.2) (R' := fun r r' => R' r.1 r.2 r'.1 r'.2) k.stays h fun _ _ => e _ _ _ _
theorem map {f : α → γ} {f' : β → δ} (h : Pair C' Q key g c c' u v fun a u b v => R' (f a) u (f' b) v) : Pair C' Q key g (f <$> c) (f' <$> c') u v R' := by
  unfold Pair; rw [lawWith_map, lawWith_map]; exact Coupled.map h
theorem left {R' : γ → Sim Y C → β → Ideal X → Prop} {f : α → γ} (h : Pair C' Q key g c c' u v fun a u b v => R' (f a) u b v) : Pair C' Q key g (f <$> c) c' u v R' := by
  have := map (R' := R') (f' := id) h
  rwa [id_map] at this
/-- The left side may use its path. -/
theorem path (h : Pair C' Q key g c c' u v R) : Pair C' Q key g c c' u v fun a u' b v' => R a u' b v' ∧ Acts C' Q key g c u a u' :=
  Coupled.mono (coupled_supp h) (fun _ _ e => e.1.imp_right fun r => ⟨r, mem_path.1 e.2.1⟩) le_rfl le_rfl
/-- A fact that holds off a bad event. -/
theorem bad (h : Pair C' Q key g c c' u v fun a u b v => u.Bad ∨ R a u b v) : Pair C' Q key g c c' u v R :=
  Coupled.mono h (fun _ _ e => e.elim .inl id) le_rfl le_rfl
theorem each (k : Kit Y C C' ε) {I : Sim Y C → Ideal X → Prop} {n : ℕ} {f : Fin n → Y.Player C α} {f' : Fin n → X.Player α} {P : Fin n → α → Sim Y C → Prop}
    (stays : ∀ i a u u', P i a u → Grows u u' → P i a u')
    (h : ∀ i u v, I u v → Pair C' Q key g (f i) (f' i) u v fun a u' b v' => a = b ∧ I u' v' ∧ Grows u u' ∧ P i a u') (i : I u v) :
    Pair C' Q key g (each n f) (each n f') u v fun a u' b v' => a = b ∧ I u' v' ∧ Grows u u' ∧ ∀ i, P i (a i) u' := by
  induction n generalizing u v with
  | zero => exact pure ⟨rfl, i, .refl _, fun i => i.elim0⟩
  | succ n ih =>
    rw [each_succ, each_succ]
    refine (h 0 u v i).bind k ?_
    rintro a u₁ _ v₁ ⟨rfl, i₁, l₁, p₁⟩
    refine (ih (P := fun i => P i.succ) (fun i => stays i.succ) (fun i => h i.succ) i₁).bind k ?_
    rintro w u₂ _ v₂ ⟨rfl, i₂, l₂, p₂⟩
    exact pure ⟨rfl, i₂, grows_trans l₁ l₂, Fin.cases (stays _ _ _ _ p₁ l₂) p₂⟩
theorem forM (k : Kit Y C C' ε) {I : Sim Y C → Ideal X → Prop} {l : List α} {f : α → Y.Player C Unit} {f' : α → X.Player Unit}
    (h : ∀ i u v, I u v → Pair C' Q key g (f i) (f' i) u v fun _ u' _ v' => I u' v' ∧ Grows u u') (i : I u v) :
    Pair C' Q key g (l.forM f) (l.forM f') u v fun _ u' _ v' => I u' v' ∧ Grows u u' := by
  induction l generalizing u v with
  | nil => exact pure ⟨i, .refl _⟩
  | cons a l ih => exact (h a u v i).bind k fun _ _ _ _ e => (ih e.1).mono fun _ _ _ _ e' => ⟨e'.1, grows_trans e.2 e'.2⟩
theorem foldlM (k : Kit Y C C' ε) {I : α → Sim Y C → β → Ideal X → Prop} {l : List γ} {f : α → γ → Y.Player C α} {f' : β → γ → X.Player β}
    (h : ∀ i a u b v, I a u b v → Pair C' Q key g (f a i) (f' b i) u v I) {a b} (i : I a u b v) : Pair C' Q key g (l.foldlM f a) (l.foldlM f' b) u v I := by
  induction l generalizing a b u v with
  | nil => exact pure i
  | cons x l ih => rw [List.foldlM_cons, List.foldlM_cons]; exact (h x a u b v i).bind k fun _ _ _ _ e => ih e
end Pair

variable {Z : Y.Cheats C} {b : Keys Y} {N : Y.Net Z.σ} {N' : X.Net (cheats C' Z (extras g) b).σ}
variable (key) in
/-- The relation inside an order. -/
structure Mid (D : ℤ) (N : Y.Net Z.σ) (u : Sim Y C) (N' : X.Net (cheats C' Z (extras g) b).σ) (v : Ideal X) : Prop where
  inv : Upheld C' key g u
  near : Near D u v
  held : N'.own = (N, heldOf u)
  fixed : N'.fixed = N.fixed
  front : N.front = u.front
  named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed
  off : N.off ⊆ C
/-- Code of honest parties. -/
theorem Mid.outer (k : Kit Y C C' ε) {c : X.Player α} (safe : Safely Passed (fun _ => True) c) (m : Mid key D N u N' v) :
    Pair C' Q key g (passed c) c u v fun a u' a' v' => a = some a' ∧ Mid key D N u' N' v' ∧ Grows u u' :=
  Pair.mono (R := fun a u' a' v' => a = some a' ∧ Upheld C' key g u' ∧ Near D u' v' ∧ Grows u u' ∧ heldOf u' = heldOf u ∧ u'.front = u.front)
    (k.outer p X Y C C' Q ε key g k.fine k.ok α c D u v safe m.inv m.near)
    fun _ _ _ _ ⟨e, i, n, l, h, f⟩ => ⟨e, ⟨i, n, h ▸ m.held, m.fixed, f ▸ m.front, f ▸ m.named, m.off⟩, l⟩
theorem passed_play (x : X.Move) : passed (Y := Y) (C := C) (Firm.play x) = Ledger.does (.move x) :=
  congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
theorem acts_does {x : Y.Deed C} {r} (h : Acts C' Q key g (Ledger.does x) u r u') : Step C' Q key g (.inr x) u r u' :=
  (path_call (x := Sum.inr x) (R := Two (fun _ => Out) Ledger.Deed.Reply)).1 h
/-- One move. -/
theorem Mid.move (k : Kit Y C C' ε) {x : X.Move} (h : Passed (.inr x)) (m : Mid key D N u N' v) :
    Pair C' Q key g (Ledger.does (.move x)) (Firm.play x) u v fun a u' a' v' => a = some a' ∧ Mid key D N u' N' v' ∧ Grows u u' ∧
      Moves C C' Q key (low g) (.inr x) u.state a' u'.state ∧ u'.count = u.count + deedFee (Y := Y) (C := C) (.inr (.move x)) := by
  have := (m.outer (Q := Q) k (c := Firm.play x) (.call h)).path
  rw [passed_play] at this
  refine this.mono fun a u' a' v' ⟨⟨e, m', l⟩, s⟩ => ⟨e, m', l, ?_, (k.recorded p X Y C C' Q ε key g k.fine k.ok _ u a u' (acts_does s)).1⟩
  obtain ⟨-, w, e', t⟩ := (((k.moves p X Y C C' Q ε key g k.fine k.ok u u' m.inv).2.1 x a (acts_does s)).2.2.2 h)
  obtain rfl : w = a' := Option.some.inj (e'.symm.trans e)
  exact t
theorem within_map (e : Extras Y C) (F told) (f : α → β) (c : Y.Player C α) (w) :
    within C' e F told (f <$> c) w = (fun r => (f r.1, r.2)) <$> within C' e F told c w := by
  simp only [within, lowered, serve_map, Functor.map_map]
/-- The part of the network that the cheaters of the ideal run carry out. -/
theorem Mid.clerk (k : Kit Y C C' ε) {w : X.Word} {c : Y.Player C α} {f : α → w.Reply × Y.Net Z.σ} {post : α → Prop} (e : clerk Z w N = f <$> c)
    (safe : Safely (Fitting N.fixed u.state N.front (toldBy w)) post c) (m : Mid key D N u N' v) :
    Pair C' Q key g c (Firm.tell (cheats C' Z (extras g) b) w N') u v fun a u' a' v' => post a ∧ a'.1 = (f a).1 ∧ a'.2.own = ((f a).2, heldOf u') ∧
      a'.2.fixed = N'.fixed ∧ Upheld C' key g u' ∧ Near D u' v' ∧ Grows u u' ∧ u'.front = u.front := by
  have := k.inside p X Y C C' Q ε key g k.fine k.ok α c post N.fixed u.state (toldBy w) D u N'.asked v (m.front ▸ safe) m.inv m.near (.refl _) m.named
  unfold Pair
  rw [Firm.tell, lawWith_map, lawWith_serve, PMF.map_comp]
  simp only [m.held, m.fixed, e, within_map, m.front, Functor.map_map]
  rw [lawWith_map, PMF.map_comp, ← PMF.map_id (lawWith _ c u)]
  exact Coupled.map (this.mono (fun r r' h => h.imp_right fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, _, h₇⟩ =>
    ⟨h₂, by rw [id, h₁]; rfl, by rw [id, h₁, h₃]; rfl, rfl, h₄, h₅, h₆, h₇⟩) le_rfl le_rfl)
/-- A word that the cheaters of the simulated run answer alone. -/
theorem Mid.tell (k : Kit Y C C' ε) {w : X.Word} (e : Blame.clerk Z w N = Ledger.tell Z (.word w) N) (m : Mid key D N u N' v) :
    Pair C' Q key g (Ledger.tell Z (.word w) N) (Firm.tell (cheats C' Z (extras g) b) w N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  refine (m.clerk k (f := id) (e.trans (id_map _).symm) (k.tells p X Y C Z (.word w) N u.state (toldBy w))).mono ?_
  rintro ⟨a, M⟩ u' a' v' ⟨⟨o, T, rfl⟩, e₁, e₂, e₃, i, n, l, f⟩
  exact ⟨e₁.symm, ⟨i, n, e₂, e₃.trans m.fixed, f ▸ m.front, f ▸ m.named, m.off⟩, l⟩

/-! ## From code to orders -/
theorem Mid.of_tied {l n} (t : Tied C' key g Z b l n (N, u) (N', v)) : Mid key (2 * u.count.2.2 - n) N u N' v :=
  ⟨t.inv, t.near, t.held, t.own.fixed.trans (by rw [t.held]), t.front, t.named, t.off⟩
theorem laid_later {s t : X.State} (h : Later s t) {x : Listing p} (e : Laid s.2.1.desk x) : Laid t.2.1.desk x := by
  have stay {y} (a : s.2.1.desk.named y ≠ none) : t.2.1.desk.named y ≠ none := by
    obtain ⟨m, a⟩ := Option.ne_none_iff_exists'.1 a; simp [h.desk y m a]
  exact ⟨stay e.1, fun y hy => stay (e.2 y hy)⟩
theorem ready_later (r : Ready u) (i : Upheld C' key g u) (i' : Upheld C' key g u') (l : Grows u u') : Ready u' := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 r.key
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 r.named
  refine ⟨by simp [l.later.key w hw], ?_, fun j hj => l.shown (r.shown j hj)⟩
  show u'.up.1.1.1.names none ≠ none
  rw [i'.tracks.1, l.later.names none m (i.tracks.1 ▸ hm)]; simp
theorem Mid.tied {l n n'} {M : Y.Net Z.σ} {M' v'} (t : Tied C' key g Z b l n (N, u) (N', v)) (m : Mid key (2 * u.count.2.2 - n) M u' M' v') (e : Grows u u')
    (o : Own C' g Z b M') (c : 2 * u.count.2.2 + n' ≤ 2 * u'.count.2.2 + n) : Tied C' key g Z b l n' (M, u') (M', v') :=
  ⟨m.inv, ready_later t.ready t.inv m.inv e, ⟨m.near.state, m.near.hash, m.near.tries, m.near.others.trans (by dsimp only; omega)⟩, o, m.held, m.front, m.named, m.off,
    fun x hx => laid_later e.later (t.laid x hx)⟩
/-- An order, from the code of both networks. -/
theorem alike (k : Kit Y C C' ε) {x : Bytes ⊕ X.Order} {pre post} (own : ∀ σ τ, pre σ τ → Own C' g Z b τ.1)
    (h : ∀ N u N' v, pre (N, u) (N', v) → Pair C' Q key g (Ledger.network Z x N) (Firm.network C (cheats C' Z (extras g) b) x N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ (Own C' g Z b a'.2 → post a.1 (a.2, u') (a'.2, v'))) : Alike C' Q key g Z b pre (call x) post := by
  rintro ⟨N, u⟩ ⟨N', v⟩ e
  rw [lawWith_call, lawWith_call]
  have c : Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ (Own C' g Z b r'.2.1 → post r.1 r.2 r'.2)) 1 0 (simOrder C' Q key Z g x (N, u))
      (idealOrder C' Q key Z g b x (N', v)) := Coupled.map (h N u N' v e)
  exact (coupled_supp c).mono (fun r r' a => a.1.imp_right fun w => ⟨w.1, w.2 (k.owns p X Y C C' Q ε key g k.fine k.ok Z b x _ (own _ _ e) r' a.2.2)⟩) le_rfl le_rfl

end Ordering
end RobustTables.Blame
