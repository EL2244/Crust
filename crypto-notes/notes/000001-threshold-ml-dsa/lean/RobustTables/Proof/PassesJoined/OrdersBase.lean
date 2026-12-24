import RobustTables.Proof.PassesJoined.Orders
import RobustTables.Proof.Sound.KeepsNet

/-! # Blame with joined accounts and the run on messages: code of both networks side by side -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
namespace Ordering
open MoulinCores (coupled_seq coupled_binds)
open RobustTables.Blame (until_bind coupled_supp coupled_left mem_path)
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {u u' u'' : Sim J C} {v : Ideal X} {α β γ δ : Type} {D : ℤ}

variable (J C U ε) in
/-- The premises, and the claims on calls. -/
structure Kit : Prop where
  (fine : X.Fine C U.1 ε) (ok : J.Ok C)
  (outer : Outer) (inside : Inside) (tells : Tells) (owns : Owns) (keeps : Onward.Keeps) (recorded : Recorded) (moves : OnMoves) (small : OnSmall) (turns : OnTurn)
theorem grows_trans (h : Grows u u') (h' : Grows u' u'') : Grows u u'' :=
  ⟨h.count.trans h'.count, Sound.Keep.later_trans h.later h'.later, fun j c e => h'.told j c (h.told j c e), List.Subset.trans h.note h'.note,
    fun z a e => h'.table z a (h.table z a e), fun z a e => h'.vals z a (h.vals z a e), h'.key.trans h.key, List.Subset.trans h.signed h'.signed, h.shown.trans h'.shown,
    fun k e => h'.fixed k (h.fixed k e), fun j s l x e => h'.said j s l x (h.said j s l x e), fun k e => h'.known k (h.known k e),
    fun n o e => h'.offers n o (h.offers n o e), fun z a e => h'.trail z a (h.trail z a e)⟩
theorem grows_refl (u : Sim J C) : Grows u u :=
  ⟨le_rfl, ⟨fun _ => id, subset_rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun _ => subset_rfl,
    fun _ _ o h => ⟨o, h, rfl, List.prefix_refl _⟩⟩, fun _ _ => id, List.Subset.refl _, fun _ _ => id, fun _ _ => id, rfl, List.Subset.refl _, subset_rfl, fun _ => id,
    fun _ _ _ _ => id, fun _ => id, fun _ _ => id, fun _ _ => id⟩
/-- An offer that stands stays. -/
theorem begun_later (i : Upheld U w key g u) (i' : Upheld U w key g u') (l : Grows u u') {n} (h : u.board.offers n ≠ none) : u'.board.offers n ≠ none := by
  have a : u.board.offers n = (u.track.offers n).map (·.1) := congrFun i.tracks.2.2 n
  have a' : u'.board.offers n = (u'.track.offers n).map (·.1) := congrFun i'.tracks.2.2 n
  rw [a] at h
  cases e : u.track.offers n with
  | none => exact (h (by rw [e]; rfl)).elim
  | some o => rw [a', l.offers n o e]; nofun
theorem opened_calm {s t : X.State} (h : Calm s t) : opened t = opened s := by
  obtain ⟨T, h⟩ := h
  have e : t.2.2.nonces = s.2.2.nonces := congrArg (·.2.2.nonces) h
  exact funext fun a => congrArg (fun n : Name → _ => (n a).reply) e
theorem Kit.stays (k : Kit J C U ε) (x) (u : Sim J C) (h : u.Bad) : ∀ r ∈ (onDeed U w Q key g x u).support, r.2.Bad := fun r hr =>
  (k.recorded p X J C U w Q ε key g k.fine k.ok x u r.1 r.2 hr).2.1 h
theorem Kit.acts (k : Kit J C U ε) {c : J.Player C α} {a} (h : Acts U w Q key g c u a u') (e : u.Bad) : u'.Bad :=
  lawWith_inv k.stays c e (a, u') (mem_path.2 h)

variable (U w Q key g) in
/-- Code of the simulated network beside code of the ideal one. -/
def Pair (c : J.Player C α) (c' : X.Player β) (u : Sim J C) (v : Ideal X) (R : α → Sim J C → β → Ideal X → Prop) : Prop :=
  Coupled (fun r r' => r.2.Bad ∨ R r.1 r.2 r'.1 r'.2) 1 0 (lawWith (onDeed U w Q key g) c u) (lawWith (onMove U Q key g) c' v)
namespace Pair
variable {c : J.Player C α} {c' : X.Player β} {R R₁ : α → Sim J C → β → Ideal X → Prop} {R' : γ → Sim J C → δ → Ideal X → Prop}
theorem pure {a : α} {b : β} (h : R a u b v) : Pair U w Q key g (pure a) (pure b) u v R := Coupled.pure (.inr h)
theorem mono (h : Pair U w Q key g c c' u v R) (e : ∀ a u b v, R a u b v → R₁ a u b v) : Pair U w Q key g c c' u v R₁ :=
  Coupled.mono h (fun _ _ => Or.imp_right (e _ _ _ _)) le_rfl le_rfl
theorem bind (k : Kit J C U ε) {f : α → J.Player C γ} {f' : β → X.Player δ} (h : Pair U w Q key g c c' u v R)
    (e : ∀ a u b v, R a u b v → Pair U w Q key g (f a) (f' b) u v R') : Pair U w Q key g (c >>= f) (c' >>= f') u v R' :=
  until_bind (R := fun r r' => R r.1 r.2 r'.1 r'.2) (R' := fun r r' => R' r.1 r.2 r'.1 r'.2) k.stays h fun _ _ => e _ _ _ _
theorem map {f : α → γ} {f' : β → δ} (h : Pair U w Q key g c c' u v fun a u b v => R' (f a) u (f' b) v) : Pair U w Q key g (f <$> c) (f' <$> c') u v R' := by
  unfold Pair; rw [lawWith_map, lawWith_map]; exact Coupled.map h
theorem left {R' : γ → Sim J C → β → Ideal X → Prop} {f : α → γ} (h : Pair U w Q key g c c' u v fun a u b v => R' (f a) u b v) : Pair U w Q key g (f <$> c) c' u v R' := by
  have := map (R' := R') (f' := id) h
  rwa [id_map] at this
/-- The left side may use its path. -/
theorem path (h : Pair U w Q key g c c' u v R) : Pair U w Q key g c c' u v fun a u' b v' => R a u' b v' ∧ Acts U w Q key g c u a u' :=
  Coupled.mono (coupled_supp h) (fun _ _ e => e.1.imp_right fun r => ⟨r, mem_path.1 e.2.1⟩) le_rfl le_rfl
/-- A fact that holds off a bad event. -/
theorem bad (h : Pair U w Q key g c c' u v fun a u b v => u.Bad ∨ R a u b v) : Pair U w Q key g c c' u v R :=
  Coupled.mono h (fun _ _ e => e.elim .inl id) le_rfl le_rfl
theorem each (k : Kit J C U ε) {I : Sim J C → Ideal X → Prop} {n : ℕ} {f : Fin n → J.Player C α} {f' : Fin n → X.Player α} {P : Fin n → α → Sim J C → Prop}
    (stays : ∀ i a u u', P i a u → Grows u u' → P i a u')
    (h : ∀ i u v, I u v → Pair U w Q key g (f i) (f' i) u v fun a u' b v' => a = b ∧ I u' v' ∧ Grows u u' ∧ P i a u') (i : I u v) :
    Pair U w Q key g (each n f) (each n f') u v fun a u' b v' => a = b ∧ I u' v' ∧ Grows u u' ∧ ∀ i, P i (a i) u' := by
  induction n generalizing u v with
  | zero => exact pure ⟨rfl, i, grows_refl _, fun i => i.elim0⟩
  | succ n ih =>
    rw [each_succ, each_succ]
    refine (h 0 u v i).bind k ?_
    rintro a u₁ _ v₁ ⟨rfl, i₁, l₁, p₁⟩
    refine (ih (P := fun i => P i.succ) (fun i => stays i.succ) (fun i => h i.succ) i₁).bind k ?_
    rintro x u₂ _ v₂ ⟨rfl, i₂, l₂, p₂⟩
    exact pure ⟨rfl, i₂, grows_trans l₁ l₂, Fin.cases (stays _ _ _ _ p₁ l₂) p₂⟩
theorem forM (k : Kit J C U ε) {I : Sim J C → Ideal X → Prop} {l : List α} {f : α → J.Player C Unit} {f' : α → X.Player Unit}
    (h : ∀ i u v, I u v → Pair U w Q key g (f i) (f' i) u v fun _ u' _ v' => I u' v' ∧ Grows u u') (i : I u v) :
    Pair U w Q key g (l.forM f) (l.forM f') u v fun _ u' _ v' => I u' v' ∧ Grows u u' := by
  induction l generalizing u v with
  | nil => exact pure ⟨i, grows_refl _⟩
  | cons a l ih => exact (h a u v i).bind k fun _ _ _ _ e => (ih e.1).mono fun _ _ _ _ e' => ⟨e'.1, grows_trans e.2 e'.2⟩
theorem foldlM (k : Kit J C U ε) {I : α → Sim J C → β → Ideal X → Prop} {l : List γ} {f : α → γ → J.Player C α} {f' : β → γ → X.Player β}
    (h : ∀ i a u b v, I a u b v → Pair U w Q key g (f a i) (f' b i) u v I) {a b} (i : I a u b v) : Pair U w Q key g (l.foldlM f a) (l.foldlM f' b) u v I := by
  induction l generalizing a b u v with
  | nil => exact pure i
  | cons x l ih => rw [List.foldlM_cons, List.foldlM_cons]; exact (h x a u b v i).bind k fun _ _ _ _ e => ih e
end Pair

variable {Z : J.Cheats C} {b : Keys J.Y} {N : J.Net Z.σ} {N' : X.Net (cheats U w Z (extras g) b).σ}
variable (key) in
/-- The relation inside an order. -/
structure Mid (D : ℤ) (N : J.Net Z.σ) (u : Sim J C) (N' : X.Net (cheats U w Z (extras g) b).σ) (v : Ideal X) : Prop where
  inv : Upheld U w key g u
  near : Near D u v
  held : N'.own = (N, heldOf u, opened u.state)
  fixed : N'.fixed = N.fixed
  front : N.front = u.front
  named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed
  off : N.off ⊆ C ∧ ¬ N.stalled
  begun : ∀ n ∈ N.begun, u.board.offers n ≠ none
/-- Code of honest parties. -/
theorem Mid.outer (k : Kit J C U ε) {c : X.Player α} (safe : Safely Passed (fun _ => True) c) (m : Mid key D N u N' v) :
    Pair U w Q key g (passed c) c u v fun a u' a' v' => a = some a' ∧ Mid key D N u' N' v' ∧ Grows u u' :=
  Pair.mono (R := fun a u' a' v' => a = some a' ∧ Upheld U w key g u' ∧ Near D u' v' ∧ Grows u u' ∧ heldOf u' = heldOf u ∧ u'.front = u.front ∧ opened u'.state = opened u.state)
    (k.outer p X J C U w Q ε key g k.fine k.ok α c D u v safe m.inv m.near)
    fun _ _ _ _ ⟨e, i, n, l, h, f, o⟩ => ⟨e, ⟨i, n, by rw [h, o]; exact m.held, m.fixed, f ▸ m.front, f ▸ m.named, m.off, fun c hc => begun_later m.inv i l (m.begun c hc)⟩, l⟩
theorem passed_play (x : X.Move) : passed (J := J) (C := C) (Firm.play x) = Knit.does (.move (.inl x)) :=
  congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
theorem acts_does {x : J.Deed C} {r} (h : Acts U w Q key g (Knit.does x) u r u') : Step U w Q key g (.inr x) u r u' :=
  (path_call (x := Sum.inr x) (R := Two (fun _ => Out) Knit.Deed.Reply)).1 h
/-- One move. -/
theorem Mid.move (k : Kit J C U ε) {x : X.Move} (h : Passed (.inr x)) (m : Mid key D N u N' v) :
    Pair U w Q key g (Knit.does (.move (.inl x))) (Firm.play x) u v fun a u' a' v' => a = some a' ∧ Mid key D N u' N' v' ∧ Grows u u' ∧
      Moves C U.1 Q key (low g) (.inr x) u.state a' u'.state ∧ u'.count = u.count + deedFee (J := J) (C := C) (.inr (.move (.inl x))) := by
  have := (m.outer (Q := Q) k (c := Firm.play x) (.call h)).path
  rw [passed_play] at this
  refine this.mono fun a u' a' v' ⟨⟨e, m', l⟩, s⟩ => ⟨e, m', l, ?_, (k.recorded p X J C U w Q ε key g k.fine k.ok _ u a u' (acts_does s)).1⟩
  obtain ⟨-, -, y, e', t⟩ := (((k.moves p X J C U w Q ε key g k.fine k.ok u u' m.inv).2.1 x a (acts_does s)).2.2.2.2 h)
  obtain rfl : y = a' := Option.some.inj (e'.symm.trans e)
  exact t
theorem within_map' (e : Extras J C) (F o told) (f : α → β) (c : J.Player C α) (h) :
    within U w e F o told (f <$> c) h = (fun r => (f r.1, r.2)) <$> within U w e F o told c h := by
  simp only [within, lowered, serve_map, Functor.map_map]
/-- The part of the network that the cheaters of the ideal run carry out. -/
theorem Mid.clerk (k : Kit J C U ε) {x : X.Word} {c : J.Player C α} {f : α → x.Reply × J.Net Z.σ} {post : α → Prop} (e : clerk Z x N = f <$> c)
    (safe : Safely (Fitting N.fixed N.begun u.state N.front (Blame.toldBy x)) post c) (m : Mid key D N u N' v) :
    Pair U w Q key g c (Firm.tell (cheats U w Z (extras g) b) x N') u v fun a u' a' v' => post a ∧ a'.1 = (f a).1 ∧
      a'.2.own = ((f a).2, heldOf u', heard (opened u'.state) x) ∧ a'.2.fixed = N'.fixed ∧ Upheld U w key g u' ∧ Near D u' v' ∧ Grows u u' ∧ u'.front = u.front ∧
      Calm u.state u'.state := by
  have := k.inside p X J C U w Q ε key g k.fine k.ok α c post N.fixed N.begun u.state (Blame.toldBy x) D u N'.asked v (m.front ▸ safe) m.inv m.near (.refl _) m.named m.begun
  unfold Pair
  rw [Firm.tell, lawWith_map, lawWith_serve, PMF.map_comp]
  simp only [m.held, m.fixed, e, within_map', m.front, Functor.map_map]
  rw [lawWith_map, PMF.map_comp, ← PMF.map_id (lawWith _ c u)]
  exact Coupled.map (this.mono (fun r r' h => h.imp_right fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₈, h₇⟩ =>
    ⟨h₂, by rw [id, h₁]; rfl, by rw [id, h₁, h₃, opened_calm h₈]; rfl, rfl, h₄, h₅, h₆, h₇, h₈⟩) le_rfl le_rfl)
theorem Kit.fits (k : Kit J C U ε) (x) (N : J.Net Z.σ) (s told) :
    Safely (Fitting N.fixed N.begun s N.front told) (fun r => ∃ o T, r.2 = { N with own := o, asked := T }) (Knit.tell Z x N) :=
  (k.tells p X J C Z x N s told).mono (fun _ h => h.1) fun _ h => h
/-- A word that the cheaters of the simulated run answer alone. -/
theorem Mid.tell (k : Kit J C U ε) {x : X.Word} (e : Onward.clerk Z x N = Knit.tell Z (.word x) N) (m : Mid key D N u N' v) (h : ∀ o, heard o x = o := by intro _; rfl) :
    Pair U w Q key g (Knit.tell Z (.word x) N) (Firm.tell (cheats U w Z (extras g) b) x N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  refine (m.clerk k (f := id) (e.trans (id_map _).symm) (k.fits (.word x) N u.state (Blame.toldBy x))).mono ?_
  rintro ⟨a, M⟩ u' a' v' ⟨⟨o, T, rfl⟩, e₁, e₂, e₃, i, n, l, f, -⟩
  exact ⟨e₁.symm, ⟨i, n, by rw [e₂, h]; rfl, e₃.trans m.fixed, f ▸ m.front, f ▸ m.named, m.off, fun c hc => begun_later m.inv i l (m.begun c hc)⟩, l⟩

/-! ## From code to orders -/
theorem Mid.of_tied {l n} (t : Tied U w key g Z b l n (N, u) (N', v)) : Mid key (2 * u.count.2.2 - n) N u N' v :=
  ⟨t.inv, t.near, t.held, t.own.fixed.trans (by rw [t.held]), t.front, t.named, t.off, t.begun⟩
theorem laid_later {s t : X.State} (h : Later s t) {x : Listing p} (e : Laid s.2.1.desk x) : Laid t.2.1.desk x := by
  have stay {y} (a : s.2.1.desk.named y ≠ none) : t.2.1.desk.named y ≠ none := by
    obtain ⟨m, a⟩ := Option.ne_none_iff_exists'.1 a; simp [h.desk y m a]
  exact ⟨stay e.1, fun y hy => stay (e.2 y hy)⟩
theorem ready_later (r : Ready u) (i : Upheld U w key g u) (i' : Upheld U w key g u') (l : Grows u u') : Ready u' := by
  obtain ⟨x, hw⟩ := Option.ne_none_iff_exists'.1 r.key
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 r.named
  refine ⟨by simp [l.later.key x hw], ?_, fun j hj => l.shown (r.shown j hj)⟩
  have a : u.front.names = u.state.1.names := i.tracks.1.1
  have a' : u'.front.names = u'.state.1.names := i'.tracks.1.1
  rw [a', l.later.names none m (a ▸ hm)]; simp
theorem Mid.tied {l n n'} {M : J.Net Z.σ} {M' v'} (t : Tied U w key g Z b l n (N, u) (N', v)) (m : Mid key (2 * u.count.2.2 - n) M u' M' v') (e : Grows u u')
    (o : Own U w g Z b M') (c : 2 * u.count.2.2 + n' ≤ 2 * u'.count.2.2 + n) : Tied U w key g Z b l n' (M, u') (M', v') :=
  ⟨m.inv, ready_later t.ready t.inv m.inv e, ⟨m.near.state, m.near.hash, m.near.tries, m.near.others.trans (by dsimp only; omega)⟩, o, m.held, m.front, m.named, m.off, m.begun,
    fun x hx => laid_later e.later (t.laid x hx)⟩
/-- An order, from the code of both networks. -/
theorem alike (k : Kit J C U ε) {x : Bytes ⊕ X.Order} {pre post} (own : ∀ σ τ, pre σ τ → Own U w g Z b τ.1)
    (h : ∀ N u N' v, pre (N, u) (N', v) → Pair U w Q key g (Knit.network Z x N) (Firm.network C (cheats U w Z (extras g) b) x N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ (Own U w g Z b a'.2 → post a.1 (a.2, u') (a'.2, v'))) : Alike U w Q key g Z b pre (call x) post := by
  rintro ⟨N, u⟩ ⟨N', v⟩ e
  rw [lawWith_call, lawWith_call]
  have c : Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ (Own U w g Z b r'.2.1 → post r.1 r.2 r'.2)) 1 0 (simOrder U w Q key Z g x (N, u))
      (idealOrder U w Q key Z g b x (N', v)) := Coupled.map (h N u N' v e)
  exact (coupled_supp c).mono (fun r r' a => a.1.imp_right fun y => ⟨y.1, y.2 (k.owns p X J C U w Q ε key g k.fine k.ok Z b x _ (own _ _ e) r' a.2.2)⟩) le_rfl le_rfl

end Ordering

end RobustTables.Passes.Onward
