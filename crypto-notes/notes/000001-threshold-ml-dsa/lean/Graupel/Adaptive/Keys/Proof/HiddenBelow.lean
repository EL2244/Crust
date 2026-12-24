import Graupel.Adaptive.Keys.Proof.HiddenNames
import Common.Hops.Proof.TableName
import Graupel.Adaptive.Keys.Proof.HopKeys
/-! # Hidden keys: the real steps over the game on late keys, at fixed tables -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof Judge
open Graupel.Falls.Mirror (Data Floor Low reply go)
open Graupel.Falls.Wide (Setting Memory Dealt Ground Follows Tools names pair shownKeys)
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal
variable {E : Evaluator} {Q α β σ τ : Type} {R : Q → Type}

/-! ## Late keys that are read from a table -/
section
open Keyed
variable {N H X : Type} {Y : X → Type} (may : H → X → Prop) [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x))
/-- The game on late names, where a name is read from its cell when it is first shown. -/
def listed : Common.Game Unit (Call.Reply (N := N) Y may) Bool := box (V := Keyed.Cell.Ans Y) (Keyed.Cell.law ν) ([] : List (H × N)) (fun
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ may p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .ask (.name h) fun n => .ret (n, s ++ [(h, n)])) fun _ => True
theorem listed_eq (B) : (listed (N := N) may ν).chance B = (late may ν).chance B := by
  rw [listed, late, Moment.chance_box, Moment.chance_box]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  generalize B () = p
  suffices k : ∀ (s : List (H × N)) T T', (∀ z, (∀ h, z ≠ .name h) → T z = T' z) → (∀ h, (∀ y ∈ s, y.1 ≠ h) → T (.name h) = none) →
      lazy (Keyed.Cell.law ν) (Moment.rest _ _ p s) T = lazy (Keyed.Cell.law ν) (Moment.rest _ _ p s) T' from
    k [] _ _ (fun _ _ => rfl) fun _ _ => rfl
  induction p with
  | ret a => exact fun _ _ _ _ _ => rfl
  | draw q k ih => exact fun s T T' a b => congrArg q.bind (funext fun c => ih c s T T' a b)
  | ask x k ih =>
    intro s T T' a b
    have cell (z : Keyed.Cell N H X) (n : ∀ h, z ≠ .name h) {f f' : z.Ans Y → Prog _ _ Bool}
        (u : ∀ v T T', (∀ z, (∀ h, z ≠ .name h) → T z = T' z) → (∀ h, (∀ y ∈ s, y.1 ≠ h) → T (.name h) = none) →
          lazy (Keyed.Cell.law ν) (f v) T = lazy (Keyed.Cell.law ν) (f' v) T') :
        lazy (Keyed.Cell.law ν) (.ask z f) T = lazy (Keyed.Cell.law ν) (.ask z f') T' := by
      cases e : T z with
      | some v => rw [lazy_ask_some _ e, lazy_ask_some _ (a z n ▸ e)]; exact u v T T' a b
      | none =>
        rw [lazy_ask_none _ e, lazy_ask_none _ (a z n ▸ e)]
        refine congrArg _ (funext fun v => u v _ _ (fun y m => ?_) fun h m => (update_of_ne (n h).symm ..).trans (b h m))
        by_cases c : y = z
        · subst c; rw [update_self, update_self]
        · rw [update_of_ne c, update_of_ne c, a y m]
    rw [Moment.rest_ask, Moment.rest_ask]
    cases x <;> dsimp only
    · split <;> rename_i e <;> simp only [e] <;> exact cell _ (fun _ e => by cases e) fun v => ih v s
    · exact cell _ (fun _ e => by cases e) fun v => ih v s
    · rename_i h
      split <;> rename_i e <;> simp only [e]
      · exact ih _ s T T' a b
      · have new : ∀ y ∈ s, y.1 ≠ h := by simpa using e
        refine (lazy_ask_none _ (b h new)).trans (congrArg (PMF.bind _) (funext fun v => ih v _ _ T' (fun y m => ?_) fun h' m => ?_))
        · rw [update_of_ne (m h), a y m]
        · have : h' ≠ h := (m (h, v) (by simp)).symm
          rw [update_of_ne (by simpa using this)]; exact b h' fun y u => m y (by simp [u])
end
abbrev Shown := List ((Party × Party) × Key)
variable (D : Data) (own : Party × Party → (x : PrfInput) → x.Ans) (K : Picked)
/-- The cells of this game. -/
def cells : (z : Keyed.Cell Key (Party × Party) PrfInput) → z.Ans PrfInput.Ans | .base k x => D.prf k x | .own h x => own h x | .name h => D.K h
abbrev boxed := (listed (N := Key) names PrfInput.dist).fix (cells D own)
theorem boxed_eval (h x ok l) : (boxed D own).host (.eval h x ok) l = .pure (own h x, l) := Up.host_on ..
theorem boxed_ask (k x) {l : Shown} (f : ∀ p ∈ l, ¬ (p.2 = k ∧ names p.1 x)) : (boxed D own).host (.ask k x) l = .pure (D.prf k x, l) := by
  refine (Up.host_on ..).trans ?_
  dsimp only; split
  · rename_i p e; have := List.find?_some e; exact absurd (@of_decide_eq_true _ (_) this) (f p (List.mem_of_find?_eq_some e))
  · rfl
theorem boxed_show (h) {l : Shown} (f : ∀ p ∈ l, p.1 ≠ h) : (boxed D own).host (.show h) l = .pure (D.K h, l ++ [(h, D.K h)]) := by
  refine (Up.host_on ..).trans ?_
  dsimp only; split
  · rename_i p e; have := List.find?_some e; exact absurd (@of_decide_eq_true _ (_) this) (f p (List.mem_of_find?_eq_some e))
  · rfl
/-- The data in which the private table stands at the keys that were not picked. -/
def merged : Data := ⟨D.ground, fun k x => if K (pair x) = none ∧ k = D.K (pair x) then own (pair x) x else D.prf k x, fun p => (K p).getD (D.K p)⟩
abbrev judge := simJudge (flat (merged D own K).low) (beside D.ground (boxed D own).host)
/-- The keys in the list are shown and were not picked, and the picked keys are shown. -/
def Listed (v : Picked) (l : Shown) : Prop := (∀ y ∈ l, v y.1 = some y.2 ∧ K y.1 = none) ∧ ∀ p k, K p = some k → v p = some k
theorem shows (v : Picked) (hv : ∀ p, v p = none → K p = none) : ∀ {k : ℕ} (h : Fin k → Party × Party), Injective h → ∀ l : Shown,
    (∀ b u, (h b, u) ∈ l → v (h b) ≠ none) → (judge D own K).J ((), l) (each k fun b => (v (h b)).elim (call (Sum.inl (Keyed.Call.show (h b)))) pure)
      (each k fun b => (v (h b)).elim (call (Sum.inl (Keyed.Call.show (h b)))) pure) fun u u' (w : Unit × Shown) => u = u' ∧
        (∀ b x, v (h b) = some x → u b = x) ∧ ∀ y ∈ w.2, y ∈ l ∨ ∃ b, y = (h b, u b) ∧ v (h b) = none
  | 0, _, _, _, _ => Judge.ret _ ⟨rfl, fun b => b.elim0, fun _ u => .inl u⟩
  | k + 1, h, inj, l, hl => by
    refine Judge.bind _ (mid := fun u u' (w : Unit × Shown) => u = u' ∧ (∀ x, v (h 0) = some x → u = x) ∧
      ∀ y ∈ w.2, y ∈ l ∨ y = (h 0, u) ∧ v (h 0) = none) ?_ ?_
    · beta_reduce
      cases e : v (h 0) with
      | some u => exact Judge.ret _ ⟨rfl, fun _ e => Option.some.inj e, fun _ u => .inl u⟩
      | none =>
        have f : ∀ y ∈ l, y.1 ≠ h 0 := fun y m c => hl 0 y.2 (c ▸ m) e
        refine sim_of (.pure (D.K (h 0))) (·, ()) (fun u => (u, l ++ [(h 0, u)])) ?_
          ((lawWith_call ..).trans ((boxed_show D own _ f).trans (Eq.symm (PMF.pure_map ..)))) fun u => ⟨rfl, nofun, fun y m => by simpa using m⟩
        refine (lawWith_call ..).trans (Eq.trans ?_ (Eq.symm (PMF.pure_map ..)))
        simp only [flat, Data.low, merged, hv _ e]; rfl
    · rintro u _ ⟨⟨⟩, l'⟩ ⟨rfl, same, sub⟩
      refine Judge.bind _ (shows v hv (fun b => h b.succ) (inj.comp (Fin.succ_injective _)) l' fun b x m => ?_) ?_
      · exact (sub _ m).elim (hl _ x) fun c => absurd (inj (congrArg Prod.fst c.1)) (Fin.succ_ne_zero b)
      · rintro y _ w ⟨rfl, same', sub'⟩
        exact Judge.ret _ ⟨rfl, fun b => Fin.cases same same' b, fun y m => (sub' y m).elim (fun m => (sub y m).imp_right fun c => ⟨0, c⟩)
          fun ⟨b, c⟩ => .inr ⟨b.succ, c⟩⟩
/-- The routines with no answer at a key that is not shown. -/
def mute {γ : Type} (t : Tools R γ) : Tools R γ := { t with other _ x := pure x.dist.support_nonempty.some }
theorem follows (P : Setting E) (κ : Dealt) : Follows (judge D own K) (Wide.plain P κ (mute Falls.Mirror.tools))
    (Wide.plain P κ (mute (keyedTools K))) (fun _ v s s' w => s = s' ∧ Listed K v.1 w.2) .zero := by
  have side {T} (z : Ground) : (judge D own K).Still (fun _ => T) 0 (call (Sum.inr z)) (call (Sum.inr z)) :=
    still_pure (D.ground z) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  have prf {T : Unit × Shown → Prop} (u : ∀ w, T w → ∀ y ∈ w.2, K y.1 = none) (x : PrfInput) :
      (judge D own K).Still (fun _ => T) 0 (Falls.Mirror.prf x) ((keyedTools K).prf x) := by
    refine still_at ((merged D own K).key x) (fun _ _ => lawWith_call ..) fun w r => ?_
    simp only [keyedTools, Data.key, merged]
    cases e : K (pair x) with
    | none => exact (lawWith_call ..).trans ((boxed_eval ..).trans (by simp))
    | some k =>
      refine (lawWith_call ..).trans ((boxed_ask D own k x fun y m c => ?_).trans (by simp))
      rw [show pair x = y.1 from c.2, u w r y m] at e; cases e
  refine Wide.plain_follows P κ (o := 0) (fun _ _ _ _ _ _ _ => id) (fun _ _ _ z => side (.top z)) (fun _ _ _ z => side (.seal z))
    (fun _ _ _ z => side (.coin z)) (fun _ _ _ _ _ _ _ => prf (fun _ r y m => (r.2.1 y m).2) _) (fun _ _ _ _ => prf (fun _ r y m => (r.2.1 y m).2) _)
    (fun _ _ _ _ _ _ => .pure (fun _ _ _ _ => id) _) (fun _ _ _ _ _ _ _ => ((side (.mask _)).map _).map _) ?_ ?_ fun _ _ _ _ _ _ => id
  · rintro v x k s _ w ⟨rfl, u⟩
    exact Judge.mono _ (Still.gateReal (j := judge D own K) (T := fun _ (w : Unit × Shown) => Listed K v.1 w.2) (fun _ _ _ _ => id)
      (fun e => prf (fun _ r y m => (r.1 y m).2) (.gate e.1.1 e.1.2 e.2.1 e.2.2)) (mask := fun z => call (Sum.inr (Ground.mask z)))
      (mask' := fun z => call (Sum.inr (Ground.mask z))) (fun z => side (.mask z)) x s 0 w u) fun _ _ _ e => e.1 ▸ ⟨rfl, rfl, e.2⟩
  · rintro v i k s _ ⟨⟨⟩, l⟩ ⟨rfl, r⟩
    have none (p) (e : v.1 p = none) : K p = none := Option.eq_none_iff_forall_ne_some.2 fun k u => by rw [r.2 _ k u] at e; cases e
    have inj : Injective fun a : Party => (min i a, max i a) := fun a b e => by
      obtain ⟨u, v⟩ := Prod.mk.inj e; rcases le_total i a with c | c <;> rcases le_total i b with d | d <;> simp_all
    refine Judge.mono _ (shows D own K v.1 none _ inj l fun b u m => by rw [(r.1 _ m).1]; nofun) ?_
    rintro K' _ w ⟨rfl, same, sub⟩
    refine ⟨rfl, rfl, fun y m => (sub y m).elim (fun m => ⟨shown_stays same (r.1 y m).1, (r.1 y m).2⟩) ?_,
      fun p k u => shown_stays same (r.2 p k u)⟩
    rintro ⟨b, rfl, new⟩
    refine ⟨?_, none _ new⟩
    rcases le_total i b with c | c
    · simp [shownKeys, c]
    · simp only [shownKeys, min_eq_right c, max_eq_left c, c, and_self, if_true, le_rfl, and_true]
      split_ifs with d; exacts [d ▸ rfl, rfl]
theorem serve_mute {γ : Type} (P : Setting E) (κ : Dealt) (t : Tools R γ) (x : Wide.Call E) (s : Memory E × γ)
    (h : ∀ k y, x = .ora (.inr (k, y)) → s.1.keys (pair y) = some k) :
    (Wide.plain P κ (mute t)).serve P x s = (Wide.plain P κ t).serve P x s := by
  have tests (a b c) : ∀ l, (Wide.plain P κ (mute t)).tests a b c l = (Wide.plain P κ t).tests a b c l := fun l => by
    induction l with
    | nil => rfl
    | cons k l ih => funext s; simp only [Wide.Code.tests, ih]; rfl
  obtain ⟨m, s⟩ := s
  cases x
  case ora z =>
    rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨k, y⟩
    case inr => simp only [Wide.Code.serve, Wide.Code.oracle]; rw [if_pos (h k y rfl), if_pos (h k y rfl)]; cases y <;> rfl
    all_goals rfl
  all_goals simp only [Wide.Code.serve, tests] <;> rfl

/-! ## Which keys the memory holds -/
/-- The keys of each party that fell after the change are shown, and no other key that was not picked. -/
structure Told (C : Finset Party) (m : Memory E) : Prop where
  sub : C ⊆ m.book.marked
  fall : ∀ i, m.falling = some i → i ∉ C ∧ i ∈ m.book.marked
  all : ∀ i ∈ m.book.marked, i ∉ C → m.falling ≠ some i → ∀ a, (m.keys (min i a, max i a)).isSome
  only : ∀ p, (m.keys p).isSome → (p.1 ∈ C ↔ p.2 ∈ C) → p.1 ≤ p.2 ∧ p.1 ∉ C ∧ p.2 ∉ C ∧ (p.1 ∈ m.book.marked ∨ p.2 ∈ m.book.marked)
theorem Told.step {C} {P : Setting E} {m m' : Memory E} (h : Told C m) (s : Wide.Step P m m') : Told C m' := by
  have keep {m' : Memory E} (a : m'.book.marked = m.book.marked) (b : m'.falling = m.falling) (c : m'.keys = m.keys) : Told C m' :=
    ⟨a ▸ h.1, a ▸ b ▸ h.2, a ▸ b ▸ c ▸ h.3, a ▸ c ▸ h.4⟩
  cases s
  case «unseal» => split_ifs; exacts [keep rfl rfl rfl, keep (List.foldlRecOn (motive := fun b : Book _ => b.marked = m.book.marked) _ _ rfl fun _ u _ _ => u) rfl rfl]
  case mark i free _ =>
    have up (j) (u : j ∈ m.book.marked) : j ∈ insert i m.book.marked := Finset.mem_insert_of_mem u
    refine ⟨fun j u => up j (h.1 u), ?_, fun j u c n => h.3 j ((Finset.mem_insert.1 u).resolve_left fun e => n (e ▸ rfl)) c (by rw [free.1]; nofun),
      fun p u e => (h.4 p u e).imp_right (.imp_right (.imp_right (.imp (up _) (up _))))⟩
    rintro _ ⟨⟩; exact ⟨fun u => free.2 (h.1 u), Finset.mem_insert_self ..⟩
  case finish i K fall _ _ _ =>
    obtain ⟨out, marked⟩ := h.2 i fall
    refine ⟨h.1, nofun, fun j u c _ a => ?_, fun p u e => ?_⟩
    · dsimp only; split_ifs with x y
      any_goals rfl
      refine h.3 j u c (fun e => ?_) a
      obtain rfl : i = j := Option.some.inj (fall.symm.trans e)
      rcases le_total i a with z | z
      exacts [x ⟨min_eq_left z, le_max_left ..⟩, y ⟨max_eq_left z, min_le_left ..⟩]
    · dsimp only at u; split_ifs at u with x y
      · exact ⟨x.1 ▸ x.2, x.1 ▸ out, fun z => out (x.1 ▸ e.2 z), .inl (x.1 ▸ marked)⟩
      · exact ⟨y.1 ▸ y.2, fun z => out (y.1 ▸ e.1 z), y.1 ▸ out, .inr (y.1 ▸ marked)⟩
      · exact h.4 p u e
  all_goals exact keep (by first | rfl | simp) rfl rfl

/-! ## Runs in which each call is safe -/
section
variable (H : (x : Q) → σ → R x × σ) (safe : Q → σ → Prop)
def Runs : Prog Q R α → σ → Prop
  | .ret _, _ => True
  | .draw _ k, s => ∀ b, Runs (k b) s
  | .ask y k, s => safe y s ∧ Runs (k (H y s).1) (H y s).2
variable {H safe}
theorem sim_runs {H' : (x : Q) → τ → PMF (R x × τ)} (Rel : σ → τ → Prop)
    (h : ∀ y s t, Rel s t → safe y s → Sim (fun a b => a.1 = b.1 ∧ Rel a.2 b.2) (.pure (H y s)) (H' y t)) (p : Prog Q R α) :
    ∀ s t, Runs H safe p s → Rel s t → Sim (fun a b => a.1 = b.1 ∧ Rel a.2 b.2) (lawWith (fun y s => .pure (H y s)) p s) (lawWith H' p t) := by
  induction p with
  | ret a => exact fun _ _ _ r => .pure ⟨rfl, r⟩
  | draw q k ih => exact fun s t u r => .draw q fun b _ => ih b s t (u b) r
  | ask y k ih =>
    refine fun s t u r => (h y s t r u.1).supp.bind fun a ⟨_, _⟩ ⟨m, e, r⟩ => ?_
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    cases e; exact ih _ _ _ u.2 r
theorem Runs.bind {p : Prog Q R α} {f : α → Prog Q R β} (n : NoDraw p) : ∀ {s}, Runs H safe p s →
    Runs H safe (f (go H p s).1) (go H p s).2 → Runs H safe (p >>= f) s := by
  induction p with
  | ret a => exact fun _ u => u
  | draw q k ih => exact n.elim
  | ask y k ih => exact fun u v => ⟨u.1, ih _ (n _) u.2 v⟩
theorem Runs.map {p : Prog Q R α} (f : α → β) : ∀ {s}, Runs H safe p s → Runs H safe (f <$> p) s := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun u b => ih b (u b)
  | ask y k ih => exact fun u => ⟨u.1, ih _ u.2⟩
theorem runs_free {w : Q → ℕ} (h : ∀ y s, w y = 0 → safe y s) {p : Prog Q R α} (n : NoDraw p) (c : Whole.Costs w p 0) : ∀ s, Runs H safe p s := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact n.elim
  | ask y k ih => exact fun s => ⟨h y s (Nat.le_zero.1 c.1), ih _ (n _) (by simpa using c.2 _) _⟩
end
end Graupel.Adaptive.After.Hidden
