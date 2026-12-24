import RobustTables.Proof.Blame.Rules
import RobustTables.Proof.Sound.Orders
import RobustTables.Proof.Sound.UnluckyReads

/-! # The signatures and the pads of a dispute: tools -/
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
open MoulinCores (coupled_seq coupled_binds coupled_right)
namespace Parting

section General
variable {Z σ τ α β : Type} {V : Z → Type}
/-- A relation that holds of all values that can occur. -/
theorem coupled_both {R : α → β → Prop} {μ : PMF α} {μ' : PMF β} (h : ∀ a ∈ μ.support, ∀ b ∈ μ'.support, R a b) : Coupled R 1 0 μ μ' :=
  (coupled_supp (coupled_left (R := fun _ _ => True) μ' fun _ _ _ => trivial)).mono (fun a b e => h a e.2.1 b e.2.2) le_rfl le_rfl
theorem path_proj {st : (x : Z) → σ → V x → σ → Prop} {st' : (x : Z) → τ → V x → τ → Prop} (f : σ → τ) (h : ∀ x s r t, st x s r t → st' x (f s) r (f t))
    {c : Prog Z V α} {s a t} (hc : Path st c s a t) : Path st' c (f s) a (f t) := by
  induction c generalizing s with
  | ret _ => obtain ⟨rfl, rfl⟩ := hc; exact ⟨rfl, rfl⟩
  | draw l k ih => obtain ⟨b, hb, hc⟩ := hc; exact ⟨b, hb, ih b hc⟩
  | ask x k ih => obtain ⟨r, w, hb, hc⟩ := hc; exact ⟨r, f w, h _ _ _ _ hb, ih r hc⟩
/-- A path that ends with no bad event has met none. -/
theorem path_clean {st : (x : Z) → σ → V x → σ → Prop} {B : σ → Prop} (stays : ∀ x s r t, st x s r t → B s → B t) {c : Prog Z V α} {s a t}
    (hc : Path st c s a t) (n : ¬ B t) : ¬ B s ∧ Path (fun x s r t => st x s r t ∧ ¬ B t) c s a t := by
  induction c generalizing s with
  | ret _ => obtain ⟨rfl, rfl⟩ := hc; exact ⟨n, rfl, rfl⟩
  | draw l k ih => obtain ⟨b, hb, hc⟩ := hc; exact ⟨(ih b hc).1, b, hb, (ih b hc).2⟩
  | ask x k ih => obtain ⟨r, w, hb, hc⟩ := hc; exact ⟨fun e => (ih r hc).1 (stays _ _ _ _ hb e), r, w, ⟨hb, (ih r hc).1⟩, (ih r hc).2⟩
theorem clean_end {st : (x : Z) → σ → V x → σ → Prop} {B : σ → Prop} {c : Prog Z V α} {s a t}
    (hc : Path (fun x s r t => st x s r t ∧ ¬ B t) c s a t) (n : ¬ B s) : ¬ B t :=
  (Path.keeps (I := fun s => ¬ B s) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ h _ => ⟨h.2, trivial⟩) hc n).1
/-- The answers of the parties in `S`, with a property of the state and the parties that have answered. -/
theorem path_round {st : (x : Z) → σ → V x → σ → Prop} {S : Finset p.Party} {f : p.Party → Prog Z V (Option β)} {I : Finset p.Party → σ → Prop}
    {P : p.Party → Option β → Prop} (step : ∀ D j s a t, j ∈ S → j ∉ D → I D s → Path st (f j) s a t → I (insert j D) t ∧ P j a) {s t : σ} {b}
    (h : Path st (each p.N fun j => if j ∈ S then f j else pure none) s b t) (i : I ∅ s) : I S t ∧ (∀ j ∈ S, P j (b j)) ∧ ∀ j ∉ S, b j = none := by
  have k := path_each (I := fun n s => I {j ∈ S | j.val < n} s) (P := fun j a => (j ∈ S → P j a) ∧ (j ∉ S → a = none)) (fun j s a t i h => ?_) h (by simpa using i)
  · exact ⟨by simpa [filter_true_of_mem fun (j : p.Party) _ => j.2] using k.1, fun j => (k.2 j).1, fun j => (k.2 j).2⟩
  rcases path_ite.1 h with ⟨m, h⟩ | ⟨m, rfl, rfl⟩
  · have e : ({l ∈ S | l.val < j.val + 1} : Finset p.Party) = insert j {l ∈ S | l.val < j.val} := by
      ext l; simp only [mem_filter, mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
      exact ⟨fun ⟨a, b⟩ => b.elim (fun b => .inr ⟨a, b⟩) .inl, fun b => b.elim (fun b => ⟨b ▸ m, .inr b⟩) fun b => ⟨b.1, .inl b.2⟩⟩
    have := step _ j s a t m (by simp) i h
    exact ⟨e ▸ this.1, fun _ => this.2, fun c => (c m).elim⟩
  · have e : ({l ∈ S | l.val < j.val + 1} : Finset p.Party) = {l ∈ S | l.val < j.val} := by
      ext l; simp only [mem_filter, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
      exact ⟨fun ⟨a, b⟩ => b.elim (fun b => ⟨a, b⟩) fun b => (m (b ▸ a)).elim, fun b => ⟨b.1, .inl b.2⟩⟩
    exact ⟨e ▸ i, fun c => (m c).elim, fun _ => rfl⟩
end General

variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {Z : Y.Cheats C} {b : Keys Y} {u u' u'' : Sim Y C} {ε : ℝ}
theorem grows_trans (h : Grows u u') (h' : Grows u' u'') : Grows u u'' :=
  ⟨h.count.trans h'.count, Sound.Unluck.later_trans h.later h'.later, fun j c e => h'.told j c (h.told j c e), List.Subset.trans h.note h'.note, fun z a e => h'.table z a (h.table z a e),
    fun z a e => h'.vals z a (h.vals z a e), h'.key.trans h.key, List.Subset.trans h.signed h'.signed, h.shown.trans h'.shown, fun k e => h'.fixed k (h.fixed k e),
    fun j s l v e => h'.said j s l v (h.said j s l v e)⟩
theorem passes_grow (h : Grows u u') {j m σ} (e : Passes u.book j m σ) : Passes u'.book j m σ :=
  ⟨h.key ▸ e.1, e.2.imp (fun x => h.shown x) fun x => h.signed x⟩
/-- What a state without the two records fixes. -/
theorem of_bare {s t : X.State} (e : bare s = bare t) : ∃ a o, t = (s.1, { s.2.1 with signed := a, opened := o }, s.2.2) := by
  obtain ⟨F, W, V⟩ := s; obtain ⟨F', W', V'⟩ := t
  simp only [bare, Prod.mk.injEq, Held.mk.injEq] at e
  obtain ⟨rfl, ⟨a, b, c, -, -, d⟩, rfl⟩ := e
  exact ⟨W'.signed, W'.opened, by dsimp only; rw [a, b, c, d]⟩
theorem of_calm {s t : X.State} (e : Calm s t) : ∃ a o T, t = (s.1, { s.2.1 with signed := a, opened := o }, { s.2.2 with shifts := T }) := by
  obtain ⟨T, e⟩ := e
  obtain ⟨a, o, e⟩ := of_bare e.symm
  exact ⟨a, o, T, e⟩
theorem calm_of_bare {s t t' : X.State} (h : Calm s t) (e : bare t' = bare t) : Calm s t' := let ⟨T, h⟩ := h; ⟨T, e.trans h⟩
/-- A path of moves of the ideal run. -/
theorem plays_of {α : Type} {c : X.Player α} {v : Ideal X} {r} (h : r ∈ (lawWith (onMove C' Q key g) c v).support) : Plays C C' Q key (low g) c v.2 r.1 r.2.2 :=
  path_proj Prod.snd (fun x s r t h => by
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
    cases e; exact hy) (mem_path.1 h)
theorem mem_onMove {x v r v'} (h : (r, v') ∈ (onMove C' Q key g x v).support) : Moves C C' Q key (low g) x v.2 r v'.2 ∧ v'.1 = v.1 + moveFee x := by
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
  cases e; exact ⟨hy, rfl⟩
/-- The relation after an order. -/
theorem tied_next {l} {k k' : ℕ} {σ τ} (h : Tied C' key g Z b l k σ τ) {N : Y.Net Z.σ} {N' v D} (up : Upheld C' key g u) (grows : Grows σ.2 u) (front : u.front = σ.2.front)
    (near : Near D u v) (le : D ≤ 2 * u.count.2.2 - k') (own : Own C' g Z b N') (held : N'.own = (N, heldOf u)) (e : N.front = σ.1.front)
    (fixed : N.fixed = σ.1.fixed) (off : N.off ⊆ C) : Tied C' key g Z b l k' (N, u) (N', v) where
  inv := up
  ready := ⟨let ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h.ready.key; (grows.later.key x hx).trans_ne nofun, front ▸ h.ready.named,
    fun j hj => grows.shown (h.ready.shown j hj)⟩
  near := near.mono le
  own := own
  held := held
  front := e.trans (h.front.trans front.symm)
  named := fun y hy => fixed ▸ h.named y (front ▸ hy)
  off := off
  laid := fun x hx => by
    have stay {y} (n : σ.2.state.2.1.desk.named y ≠ none) : u.state.2.1.desk.named y ≠ none := by
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 n; rw [grows.later.desk y m hm]; nofun
    exact ⟨stay (h.laid x hx).1, fun y hy => stay ((h.laid x hx).2 y hy)⟩
/-- The part of the network under a word, in both runs. -/
theorem tell_twin (inside : Inside) (fine : X.Fine C C' ε) (ok : Y.Ok C) (w : X.Word) {N : Y.Net Z.σ} {N' : X.Net (cheats C' Z (extras g) b).σ}
    {v : Ideal X} {D} (held : N'.own = (N, heldOf u)) (fixed : N'.fixed = N.fixed) (front : N.front = u.front) (named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed)
    (up : Upheld C' key g u) (near : Near D u v) (safe : Safely (Fitting N.fixed u.state u.front (toldBy w)) (fun _ => True) (clerk Z w N)) :
    Coupled (fun r r' => r.2.Bad ∨ r'.1.1 = r.1.1 ∧ r'.1.2.own = (r.1.2, heldOf r.2) ∧ Upheld C' key g r.2 ∧ Near D r.2 r'.2 ∧ Grows u r.2 ∧ r.2.front = u.front ∧
        Acts C' Q key g (clerk Z w N) u r.1 r.2 ∧ r'.2.2.2.1 = v.2.2.1) 1 0
      (lawWith (onDeed C' Q key g) (clerk Z w N) u) (lawWith (onMove C' Q key g) (Firm.tell (cheats C' Z (extras g) b) w N') v) := by
  have a := inside p X Y C C' Q ε key g fine ok _ (clerk Z w N) _ N.fixed u.state (toldBy w) D u N'.asked v safe up near (Calm.refl _) named
  have c : Coupled (fun r r' => r.2.Bad ∨ r'.1.1 = r.1.1 ∧ r'.1.2.own = (r.1.2, heldOf r.2) ∧ Upheld C' key g r.2 ∧ Near D r.2 r'.2 ∧ Grows u r.2 ∧ r.2.front = u.front) 1 0
      (lawWith (onDeed C' Q key g) (clerk Z w N) u) (lawWith (onMove C' Q key g) (Firm.tell (cheats C' Z (extras g) b) w N') v) := by
    rw [Firm.tell, lawWith_map, lawWith_serve, PMF.map_comp, fixed]
    show Coupled _ 1 0 _ (PMF.map _ (lawWith (onPeep C' Q key g N.fixed) (_ <$> within C' (extras g) N'.own.1.front (toldBy w) (clerk Z w N'.own.1) N'.own.2) (N'.asked, v)))
    rw [held, lawWith_map, PMF.map_comp, ← PMF.map_id (lawWith (onDeed C' Q key g) (clerk Z w N) u)]
    dsimp only
    rw [front]
    refine Coupled.map (a.mono (fun r r' e => e.imp_right fun e => ?_) le_rfl le_rfl)
    obtain ⟨e₁, -, e₂, e₃, e₄, e₅, -, e₆⟩ := e
    exact ⟨congrArg Prod.fst e₁.symm, Prod.ext (congrArg Prod.snd e₁.symm) e₂.symm, e₃, e₄, e₅, e₆⟩
  refine (coupled_supp c).mono (fun r r' e => e.1.imp_right fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, mem_path.1 e.2.1, ?_⟩) le_rfl le_rfl
  exact (tell_quiet (plays_of e.2.2)).held
/-- An order, from the code of both networks. -/
theorem order_twin (owns : ∀ x τ, Own C' g Z b τ.1 → ∀ r ∈ (idealOrder C' Q key Z g b x τ).support, Own C' g Z b r.2.1) {x : X.Order} {σ : Left' Z} {τ : Right' C' g Z b}
    (own : Own C' g Z b τ.1) {J : x.Reply → Left' Z → Right' C' g Z b → Prop}
    (h : Coupled (fun r r' => r.2.Bad ∨ r.1.1 = r'.1.1 ∧ (Own C' g Z b r'.1.2 → J r.1.1 (r.1.2, r.2) (r'.1.2, r'.2))) 1 0
      (lawWith (onDeed C' Q key g) (Ledger.network Z (.inr x) σ.1) σ.2) (lawWith (onMove C' Q key g) (Firm.network C (cheats C' Z (extras g) b) (.inr x) τ.1) τ.2)) :
    Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ J r.1 r.2 r'.2) 1 0 (lawWith (simOrder C' Q key Z g) (order x) σ) (lawWith (idealOrder C' Q key Z g b) (order x) τ) := by
  rw [order, lawWith_call, lawWith_call]
  have c : Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ (Own C' g Z b r'.2.1 → J r.1 r.2 r'.2)) 1 0 (simOrder C' Q key Z g (.inr x) σ) (idealOrder C' Q key Z g b (.inr x) τ) :=
    Coupled.map h
  exact (coupled_supp c).mono (fun r r' e => e.1.imp_right fun y => ⟨y.1, y.2 (owns _ τ own r' e.2.2)⟩) le_rfl le_rfl

end Parting
end RobustTables.Blame
