import Graupel.Adaptive.Keys.Proof.HopToss
import Graupel.Adaptive.Whole.Proof.HopKeys
import Graupel.Adaptive.Whole.Proof.HopSeals
/-! # After influenced keys: hidden keys are drawn when they are shown, and picked keys are read in the open -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Falls.Wide
open Graupel.Proof.Up (beside)
open Graupel.Proof.Whole (sided)
open scoped ENNReal
variable {Q Q' γ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}

/-! ## The calls at named keys -/
attribute [local irreducible] each in
/-- The real steps make at most 512 calls of the PRF for each request. -/
theorem plain_counts {w : Q → ℕ} (P : Setting E) (κ : Dealt) {t : Tools R γ}
    (up : ∀ z, (countJudge w).Still (· ≤ ·) 0 (t.up z) (t.up z)) («seal» : ∀ z, (countJudge w).Still (· ≤ ·) 0 (t.seal z) (t.seal z))
    (toss : ∀ z, (countJudge w).Still (· ≤ ·) 0 (t.toss z) (t.toss z)) (prf : ∀ x, (countJudge w).Still (· ≤ ·) 1 (t.prf x) (t.prf x))
    (other : ∀ k x, (countJudge w).Still (· ≤ ·) 1 (t.other k x) (t.other k x)) (key : ∀ h, (countJudge w).Still (· ≤ ·) 0 (t.key h) (t.key h))
    (gate : ∀ x s, (countJudge w).Still (· ≤ ·) (match x with | .edge _ => 1 | .send .. => 256 | _ => 0) (t.gate x s) (t.gate x s)) :
    Follows (countJudge w) (plain P κ t) (plain P κ t) (fun k _ _ _ n => k ≤ n) ⟨0, 1, 0, 0, 512, 0, 0⟩ := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have read (z) : (countJudge w).Still (· ≤ ·) 1 (t.read z) (t.read z) := prf _
  have pad (k x S i) : (countJudge w).Still (· ≤ ·) (128 * 1) (t.pad k x S i) (t.pad k x S i) :=
    .map _ (Still.each le fun _ => .ite (prf _) (.pure le _))
  have more {α : Type} {p : Prog Q R α} {c c'} (h : (countJudge w).Still (· ≤ ·) c p p) (l : c ≤ c') :
    (countJudge w).Still (· ≤ ·) c' p p := h.mono le l
  exact {
    less := fun _ _ _ _ _ _ => le_trans, low := Nat.zero_le _, low' := Nat.zero_le _, up := fun _ _ _ => up
    commit := fun _ _ _ _ _ => more («seal» _) (Nat.zero_le _), coin := fun _ _ _ _ => count_moves fun _ => (toss _).map _
    gate := fun _ s _ d i k a => count_still (more ((gate (.ask d i k a) s).map _) (Nat.zero_le _)), other := fun _ _ _ _ _ _ => other _ _
    edge := fun _ _ _ _ _ => count_moves fun _ => (prf _).map _, value := fun _ e => count_moves fun s => gate (.edge e) s
    look := fun _ _ _ => read
    lot := fun _ _ _ _ _ => count_moves fun _ => more ((read _).bind (c' := 0) fun _ => («seal» _).map _) (by decide)
    fix := fun _ _ _ => count_moves fun _ => more ((Still.nonce le P read _ _).bind fun _ => (pad _ _ _ _).bind fun _ => (read _).bind fun _ =>
      («seal» _).bind (c' := 0) fun _ => .pure le _) (by decide)
    bare := fun _ _ _ _ _ => count_moves fun _ => more ((read _).map _) (by decide)
    «unseal» := fun _ _ _ => count_moves fun _ => more ((read _).map _) (by decide)
    test := fun _ _ _ _ => count_moves fun _ => («seal» _).map _
    settle := fun _ _ _ => count_goes fun _ => .pure le _, free := fun _ d i a o => count_goes fun s => (gate (.free d i a o) s).map _
    emit := fun _ i y W => count_moves fun s => more (c := 256 + 56 * 1)
      ((Still.each le fun a => .ite (read ⟨i, y, .wOpener, ⟨W.rid P, a, 0⟩⟩) (.pure le _)).bind fun r => gate (.send (W.view P) i W.t.signers W.I r) s) (by decide)
    tell := fun _ _ => count_moves fun _ => more ((Still.value P read _ _).bind fun _ => (pad _ _ _ _).map _) (by decide)
    close := fun _ _ _ _ => count_moves fun _ => more ((Still.response le P read up _ _ _ _).bind fun _ => (pad _ _ _ _).bind fun _ =>
      (Still.lock le P read up _ _ _ _).bind fun _ => (pad _ _ _ _).bind (c' := 0) fun _ => .pure le _) (by decide)
    mark := fun _ _ => count_moves fun _ => .pure le _, sync := fun _ _ _ => count_goes fun _ => .pure le _
    finish := fun _ _ k _ _ n r => more (Still.each0 le fun _ => .elim (key _) fun _ => .pure le _) (Nat.zero_le _) k n r
    grow := fun _ _ _ _ _ _ r => r, frees := rfl }
variable (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool) (B : Asker S E)
theorem key_asks (n1 : 1 ≤ n) {q m : ℕ} (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B m) {o : Keyed.Call Key names → Bool}
    (o2 : ∀ h, o (.show h) = false) : Law.Calls o ((keyed S F n N rel).run B ()) (q + 512 * m) := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  let w (x : Keyed.Call Key names) : ℕ := (o x).toNat
  have below (x : Keyed.Call Key names) (c : ℕ) (l : w x ≤ c) : (countJudge (sided w 0)).Still (· ≤ ·) c
      (call (Sum.inl x) : Prog _ (Two (Keyed.Call.Reply PrfInput.Ans names) Ground.Ans) _) (call (Sum.inl x)) := by
    simpa using still_count (φ := 0) (Whole.costs_call (R := Two (Keyed.Call.Reply PrfInput.Ans names) Ground.Ans)
      (w := sided w 0) (Sum.inl x) l)
  have prf (K x) : (countJudge (sided w 0)).Still (· ≤ ·) 1 ((keyedTools K).prf x) ((keyedTools K).prf x) :=
    .elim (below _ 1 (Bool.toNat_le _)) fun k => below (.ask k x) 1 (Bool.toNat_le _)
  have follows (K P κ) := plain_counts (E := E) (w := sided w 0) P κ (t := keyedTools K) (fun z => side_free w (Ground.top z))
    (fun z => side_free w (Ground.seal z)) (fun z => side_free w (Ground.coin z)) (prf K) (fun k x => below (.ask k x) 1 (Bool.toNat_le _))
    (fun h => below (.show h) 0 (by simp [w, o2])) fun x s => by
      have value (e : Falls.Gate.Edge) := prf K (.gate e.1.1 e.1.2 e.2.1 e.2.2)
      cases x
      · exact (side_free w (Ground.mask _)).map _
      · exact (value _).map _
      · exact Still.mono le (c := 0 + 0 + 128 * 1 + 128 * 1) ((Still.each le fun _ => .ite (.map _ (value _)) (.pure le _)).bind fun _ =>
          (Still.each le fun _ => .ite (.map _ (value _)) (.pure le _)).bind fun _ =>
          (Still.each0 le fun _ => .ite (.map _ (side_free w (Ground.mask _))) (.pure le _)).bind (c' := 0) fun _ => .pure le _) le_rfl
      · exact .pure le _
  refine Law.calls_mono (Whole.Costs.calls (w := w) (n := 11 * 0 + (1 * q + 512 * m)) (vault_costs S F n N rel (ν := Ground.law)
    (s₀ := Falls.Gate.Record.start) (ok := (¬ ·.bad)) ⟨0, 1, 0, 0, 512, 0, 0⟩ 0 n1 (fun k _ _ _ n => k ≤ n) (fun _ k _ _ _ n => k ≤ n)
    (fun z => side_free w (Ground.top z)) (fun _ _ _ _ z => side_free w (Ground.top z)) (fun P κ => .of (follows _ P κ)) follows
    (fun _ => le_rfl) (fun C d k s s' m r => ?_) (priced_le h h' le_rfl le_rfl)) fun _ => le_rfl) (by omega)
  exact ⟨s', r⟩

/-! ## The gate with given values, at a fixed table -/
section
open Falls.Gate
variable (g : (z : (Gate.real).Z) → (Gate.real).V z)
/-- The game at the table g. -/
abbrev gateAt := Game.fix Gate.real g
theorem gate_first : (gateAt g).first = .pure ((), none, .start, fun _ => none) := rfl
theorem gate_load (v : Gate.Values) (s : Record × Gate.Values) :
    (gateAt g).host (.inr v) (none, s) = .pure ((), some true, { s.1 with read := fun e => (v e).isSome }, v) := rfl
theorem gate_host (x : Falls.Gate.Call) (b : Option Bool) (s : Record × Gate.Values) (h : b.isSome ∨ x.isAsk) :
    raise ((Gate.real).host (.inl x) (b, s)) = (fun r => (r.1, b, r.2, s.2)) <$>
      realHost (fun e => (s.2 e).elim (call (Sum.inl e)) pure) (fun z => call (Sum.inr z)) x s.1 := by
  refine (congrArg raise (if_pos h)).trans ((raise_map ..).trans ((congrArg _ (raise_lower _)).trans ?_))
  exact Functor.map_map ..
theorem gate_ask (d i k a) (s) : (gateAt g).host (.inl (.ask d i k a)) s = .pure (g (.inr (d, i, k, a)), s) :=
  congrArg (fixed g) (gate_host (.ask d i k a) s.1 s.2 (.inr rfl))
theorem gate_fin (b : Bool) (s : Record × Gate.Values) : (gateAt g).fin b (some true, s) = indB (b && decide (¬ s.1.bad)) :=
  (avg_true _).symm.trans ((avg_pure ..).trans (congrArg (fun c => indB (b && c)) (decide_eq_decide.2 .rfl)))
end

/-! ## The step between the two boxes -/
/-- Keys that are shown in one loop are uniform, and the new entries of the list belong to pairs with no key so far. -/
theorem shows {Z τ : Type} {V : Z → Type} {H' : (x : Q') → τ → PMF (R' x × τ)} (g₀ : (z : Z) → V z) (g) (K : Picked) (t : τ) :
    ∀ {k : ℕ} (h : Fin k → Party × Party), Injective h → ∀ l : List ((Party × Party) × Key), (∀ b u, (h b, u) ∈ l → K (h b) ≠ none) →
    (simJudge (beside g₀ (lateAt g)) H').J (l, t) (each k fun b => (K (h b)).elim (call (Sum.inl (Keyed.Call.show (h b)))) pure)
      (each k fun b => (K (h b)).elim (sample (unif Key)) pure) fun v v' (w : List _ × τ) => v = v' ∧ w.2 = t ∧ (∀ b u, K (h b) = some u → v b = u) ∧
        ∀ y ∈ w.1, y ∈ l ∨ ∃ b, y = (h b, v b) ∧ K (h b) = none
  | 0, _, _, _, _ => Judge.ret _ ⟨rfl, rfl, fun b => b.elim0, fun _ u => .inl u⟩
  | k + 1, h, inj, l, hl => by
    refine Judge.bind _ (mid := fun u u' (w : List _ × τ) => u = u' ∧ w.2 = t ∧ (∀ x, K (h 0) = some x → u = x) ∧
      ∀ y ∈ w.1, y ∈ l ∨ y = (h 0, u) ∧ K (h 0) = none) ?_ ?_
    · beta_reduce
      cases e : K (h 0) with
      | some u => exact Judge.ret _ ⟨rfl, rfl, fun _ e => Option.some.inj e, fun _ u => .inl u⟩
      | none =>
        have f : ∀ y ∈ l, y.1 ≠ h 0 := fun y m c => hl 0 y.2 (c ▸ m) e
        exact sim_of (unif Key) (fun u => (u, l ++ [(h 0, u)])) (·, t) ((lawWith_call ..).trans (lateAt_show g _ f)) rfl
          fun u => ⟨rfl, rfl, nofun, fun y m => by simpa using m⟩
    · rintro u _ ⟨l', _⟩ ⟨rfl, rfl, same, sub⟩
      refine Judge.bind _ (shows g₀ g K _ (fun b => h b.succ) (inj.comp (Fin.succ_injective _)) l' fun b x m => ?_) ?_
      · exact (sub _ m).elim (hl _ x) fun c => absurd (inj (congrArg Prod.fst c.1)) (Fin.succ_ne_zero b)
      · rintro v _ w ⟨rfl, e, same', sub'⟩
        refine Judge.ret _ ⟨rfl, e, fun b => Fin.cases same same' b, fun y m => (sub' y m).elim (fun m => (sub y m).imp_right fun c => ⟨0, c⟩)
          fun ⟨b, c⟩ => .inr ⟨b.succ, c⟩⟩
/-- A key that is shown stays shown when another party falls. -/
theorem shown_stays {K₀ : Picked} {i : Party} {K : Party → Key} (same : ∀ b u, K₀ (min i b, max i b) = some u → K b = u) {p k}
    (h : K₀ p = some k) : shownKeys K₀ i K p = some k := by
  simp only [shownKeys]
  split_ifs with c c
  · exact congrArg some (same _ _ (by rwa [min_eq_left c.2, max_eq_right c.2, ← c.1]))
  · exact congrArg some (same _ _ (by rwa [min_eq_right c.2, max_eq_left c.2, ← c.1]))
  · exact h
/-- The routines of the layer gated. -/
def gatedTools : Tools (Two (Named Falls.Gate.Call.Reply Gate.Values) Table'.Ans) Unit where
  up z := table (.top z)
  «seal» z := table (.seal z)
  toss z := table (.coin z)
  prf | .pad i j k x => part k <$> table (.pad ((k, x), i, j)) | .gate .. => pure 0 | .coins i s u x => table (.place ⟨i, s, u, x⟩)
  other k x := table (.prf k x)
  key _ := sample (unif Key)
  gate x _ := (·, ()) <$> call (Sum.inl (Sum.inl x))
section
variable {g₀ : (z : Ground) → z.Ans} {g₁ : (z : Keyed.Cell Key (Party × Party) PrfInput) → z.Ans PrfInput.Ans} {g : (z : Table') → z.Ans}
  {g₂ : (z : (Gate.real).Z) → (Gate.real).V z}
/-- The tables of the two games agree. -/
structure Matches (g₀ : (z : Ground) → z.Ans) (g₁ : (z : Keyed.Cell Key (Party × Party) PrfInput) → z.Ans PrfInput.Ans)
    (g : (z : Table') → z.Ans) (g₂ : (z : (Gate.real).Z) → (Gate.real).V z) : Prop where
  (top : ∀ z, g (.top z) = g₀ (.top z)) («seal» : ∀ z, g (.seal z) = g₀ (.seal z)) (coin : ∀ z, g (.coin z) = g₀ (.coin z))
  (mask : ∀ z, g₂ (.inr z) = g₀ (.mask z)) (base : ∀ k x, g (.prf k x) = g₁ (.base k x))
  (pad : ∀ i j k x, part k (g (.pad ((k, x), i, j))) = g₁ (.own (i, j) (.pad i j k x)))
  (place : ∀ i s u x, g (.place ⟨i, s, u, x⟩) = g₁ (.own (i, i) (.coins i s u x)))
  (value : ∀ i j d k, g₂ (.inl ((i, j), d, k)) = g₁ (.own (i, j) (.gate i j d k)))
/-- Two programs that give one value and keep the states below, on worlds that meet T. -/
theorem still_at {τ τ' α : Type} {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')} {T : τ × τ' → Prop} {p : Prog Q R α}
    {p' : Prog Q' R' α} (a : α) (e : ∀ w, T w → lawWith H p w.1 = .pure (a, w.1)) (e' : ∀ w, T w → lawWith H' p' w.2 = .pure (a, w.2)) :
    (simJudge H H').Still (fun _ => T) 0 p p' := fun _ w r F F' l => by
  rw [e w r, e' w r, avg_pure, avg_pure]; exact l _ _ ⟨rfl, r⟩
theorem law_table {τ : Type} {H : (x : Q) → τ → PMF (R x × τ)} {z : Table'} {v} (e : g z = v) (t) :
    lawWith (beside g H) (table z) t = .pure (v, t) := (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, t)) e)
variable (g₁) in
/-- The value of the PRF for the pair that x names. -/
def keyValue (K : Picked) (x : PrfInput) : x.Ans := (K (pair x)).elim (g₁ (.own (pair x) x)) fun k => g₁ (.base k x)
theorem law_prf {K : Picked} {l : List ((Party × Party) × Key)} (h : ∀ y ∈ l, K y.1 = none) (x) :
    lawWith (beside g₀ (lateAt g₁)) ((keyedTools K).prf x) l = .pure (keyValue g₁ K x, l) := by
  simp only [keyedTools, keyValue]
  cases e : K (pair x) with
  | none => exact (lawWith_call ..).trans (lateAt_eval ..)
  | some k => exact (lawWith_call ..).trans (lateAt_ask _ k x fun y m c => by rw [show pair x = y.1 from c.2, h y m] at e; cases e)
variable (a : Matches g₀ g₁ g g₂) (P : Setting E) (κ : Dealt)
include a
theorem key_before : Before (plain P κ (keyedTools fun _ => none)) (simJudge (beside g₀ (lateAt g₁)) (beside g (gateAt g₂).host))
    (plain P κ gatedTools) (fun _ _ s _ w => w = (([] : List _), none, s, fun _ => none)) 0 0 := by
  refine ⟨fun _ _ _ _ _ _ _ r => r, fun _ _ _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.top z)),
    fun _ _ _ st x => still_pure _ (fun _ => lawWith_call ..) (law_table (a.seal (st, x))), fun _ tid L p k s _ w r => ?_,
    fun _ s _ d i κ b => ?_, fun _ s _ k x => ?_, fun _ _ _ _ _ _ _ r => Judge.ret _ ⟨rfl, r⟩⟩
  · exact Judge.map _ (still_pure (T := fun w => w = (([] : List _), none, s, fun _ => none)) _ (fun _ => lawWith_call ..)
      (law_table (a.coin (tid, L, p))) k w r) fun _ _ _ e => e
  · refine still_pure (g₀ (.mask (d, i, κ, b))) (fun _ => PMF.pure_bind ..) fun t => ?_
    exact (congrArg (PMF.bind · _) (gate_ask g₂ d i _ b t)).trans ((PMF.pure_bind ..).trans (congrArg (fun v => PMF.pure (v, t)) (a.mask _)))
  · refine still_at (g₁ (.base k x)) ?_ fun w _ => law_table (a.base k x) _
    rintro _ rfl
    exact (lawWith_call ..).trans (lateAt_ask _ k x nofun)
omit a in
variable (g) in
/-- After the change: the box holds the given values, and the keys that were drawn late are shown and were not picked. -/
def Loaded (K : Picked) (v : View) (s : Falls.Gate.Record) (_ : Unit)
    (w : List ((Party × Party) × Key) × Option Bool × Falls.Gate.Record × Gate.Values) : Prop :=
  w.2 = (some true, s, valuesOf g K) ∧ (∀ y ∈ w.1, v.1 y.1 = some y.2 ∧ K y.1 = none) ∧ ∀ p k, K p = some k → v.1 p = some k
theorem key_after (K : Picked) (own : ∀ i, K (i, i) = none) :
    Follows (simJudge (beside g₀ (lateAt g₁)) (beside (cover (written (padsOf g K)) g) (gateAt g₂).host)) (plain P κ (keyedTools K))
      (plain P κ gatedTools) (fun _ => Loaded g K) .zero := by
  refine plain_follows P κ (o := 0) (fun _ _ _ _ _ _ _ r => r) (fun _ _ _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.top z)))
    (fun _ _ _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.seal z)))
    (fun _ _ _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.coin z)))
    (fun _ _ _ i i' k x => still_at _ (fun w r => law_prf (fun y m => (r.2.1 y m).2) _) fun w _ => ?_)
    (fun _ _ _ z => still_at _ (fun w r => law_prf (fun y m => (r.2.1 y m).2) _) fun w _ => law_table ?_ _)
    (fun v _ _ k x ne => still_at (g₁ (.base k x)) (fun w r => ?_) fun w _ => ?_) ?_ ?_ ?_ fun _ _ _ _ _ _ r => r
  · refine (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, w.2)) ?_)))
    simp only [cover, written, padsOf, keyValue, pair]
    cases K (i, i')
    exacts [a.pad .., (part_whole ..).trans (a.base ..)]
  · simp only [keyValue, pair, own]; exact a.place ..
  · exact (lawWith_call ..).trans (lateAt_ask _ k x fun y m c => ne (c.2.symm ▸ c.1 ▸ (r.2.1 y m).1))
  · exact law_table (g := cover (written (padsOf g K)) g) (z := .prf k x) (a.base k x) _
  · refine fun v s _ d i k b => still_pure (g₀ (.mask (d, i, k, b))) (fun _ => PMF.pure_bind ..) fun t => ?_
    exact (congrArg (PMF.bind · _) (gate_ask g₂ d i _ b t)).trans ((PMF.pure_bind ..).trans (congrArg (fun v => PMF.pure (v, t)) (a.mask _)))
  · rintro v x k s _ ⟨l, _⟩ ⟨rfl, r⟩
    refine Judge.mapR _ (sim_right (h := fun x s => raise ((Gate.real).host x s))
      (post := fun b b' w => b.1 = b' ∧ w.2 = (some true, b.2, valuesOf g K) ∧ w.1 = l) ?_) fun _ _ _ e => ⟨e.1, e.2.1, e.2.2 ▸ r⟩
    erw [gate_host x (some true) (s, valuesOf g K) (.inl rfl)]
    refine Judge.mapR _ (mid := fun b b' (w : _ × Unit) => b = b' ∧ w.1 = l) ?_ fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
    refine Still.gateReal (j := simJudge _ _) (T := fun _ (w : _ × Unit) => w.1 = l) (fun _ _ _ _ r => r)
      (value := fun e => (keyedTools K).prf (.gate e.1.1 e.1.2 e.2.1 e.2.2)) (fun e => ?_)
      (mask := fun z => call (Sum.inr (Ground.mask z))) (fun z => ?_) x s 0 (l, ()) rfl
    · refine still_at _ (fun w u => law_prf (fun y m => (r.1 y (u ▸ m)).2) _) fun w _ => ?_
      simp only [valuesOf, keyValue, pair]
      cases K (e.1.1, e.1.2)
      exacts [(lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, ())) (a.value ..)), congrArg (fun v => PMF.pure (v, ())) (a.base ..)]
    · exact still_pure (g₀ (.mask z)) (fun _ => lawWith_call ..) fun _ => (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, ())) (a.mask z))
  · rintro v i k s _ ⟨l, t⟩ r
    have inj : Injective fun a : Party => (min i a, max i a) := fun a b e => by
      obtain ⟨u, v⟩ := Prod.mk.inj e; rcases le_total i a with c | c <;> rcases le_total i b with d | d <;> simp_all
    refine Judge.mono _ (shows _ _ v.1 t _ inj l fun b u m => by rw [(r.2.1 _ m).1]; nofun) ?_
    rintro K' _ w ⟨rfl, e, same, sub⟩
    refine ⟨rfl, e.trans r.1, fun y m => (sub y m).elim (fun m => ⟨shown_stays same (r.2.1 y m).1, (r.2.1 y m).2⟩) ?_,
      fun p k u => shown_stays same (r.2.2 p k u)⟩
    rintro ⟨b, rfl, new⟩
    refine ⟨?_, Option.eq_none_iff_forall_ne_some.2 fun k u => by rw [r.2.2 _ k u] at new; cases new⟩
    rcases le_total i b with c | c
    · simp [shownKeys, c]
    · simp only [shownKeys, min_eq_right c, max_eq_left c, c, and_self, if_true, le_rfl, and_true]
      split_ifs with d; exacts [d ▸ rfl, rfl]
end
/-- The tables of both games are those of the hop with no change. -/
def leftPart : Up.Part ((keyed S F n N rel).comp (Keyed.late names PrfInput.dist)) Both.law :=
  ⟨(Wide.leftPart F n N rel).e, (Wide.leftPart F n N rel).m, (Wide.leftPart F n N rel).inj, (Wide.leftPart F n N rel).law⟩
def rightPart : Up.Part ((gated S F n N rel).comp Gate.real) Both.law :=
  ⟨(Wide.rightPart F n N rel).e, (Wide.rightPart F n N rel).m, (Wide.rightPart F n N rel).inj, (Wide.rightPart F n N rel).law⟩
theorem key_entry (n1 : 1 ≤ n) :
    (Keyed.late names PrfInput.dist).chance ((keyed S F n N rel).run B) ≤ Game.chance Gate.real ((gated S F n N rel).run B) := by
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (leftPart S F n N rel) (rightPart S F n N rel) B B fun G => (congrArg (·.worth B) (Up.fix_comp ..)).trans_le
    (le_of_le_of_eq ?_ (congrArg (·.worth B) (Up.fix_comp ..)).symm)
  let g₀ (z : Ground) : z.Ans := (leftPart S F n N rel).pull G (.inl z)
  let g₁ (z : Keyed.Cell Key (Party × Party) PrfInput) : z.Ans PrfInput.Ans := (leftPart S F n N rel).pull G (.inr z)
  let g (z : Table') : z.Ans := (rightPart S F n N rel).pull G (.inl z)
  let g₂ (z : (Gate.real).Z) : (Gate.real).V z := (rightPart S F n N rel).pull G (.inr z)
  have a : Matches g₀ g₁ g g₂ := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have fin (b : Bool) (l) : ((Keyed.late (N := Key) names PrfInput.dist).fix g₁).fin b l = indB b :=
    (Up.fin_on ..).trans ((avg_true _).symm.trans ((avg_pure ..).trans (by simp)))
  refine vault_le S F n N rel ((Keyed.late names PrfInput.dist).fix g₁) (gateAt g₂) g₀ g rfl (gate_first g₂) n1 (fun l => fin false l)
    (fun _ s _ w => w = (([] : List _), none, s, fun _ => none)) (fun z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.top z)))
    (key_before a) rfl ?_ B
  rintro C d s _ _ - rfl G G' l
  refine (congrArg (avg · G) (lawWith_pure ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G') ((law_load ..).trans
    ((congrArg _ ((lawWith_call ..).trans (gate_load g₂ _ _))).trans (PMF.pure_map ..)))).symm)
  rw [avg_pure, avg_pure]
  let K := picked d C
  refine l _ _ fun h κ p => vault_val _ n N rel _ (gateAt g₂) g₀ g (Loaded g K)
    (fun _ _ _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.top z))) ?_ κ ?_ p _ _ _ _ _ ⟨?_, nofun, fun _ _ u => u⟩
  · rintro v s _ t _ b p ⟨rfl, -⟩
    refine (fin ..).trans_le (le_of_le_of_eq (indB_le ?_) (gate_fin ..).symm)
    simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
  · have := follows_via (j := simJudge (beside g₀ (lateAt g₁)) (beside (cover (written (padsOf g K)) g) (gateAt g₂).host))
      (j' := simJudge (beside g₀ (lateAt g₁)) (beside g (gateAt g₂).host)) (r := call) (r' := ahead (written (padsOf g K))) id
      (fun u F F' l => by rw [via_self, lawWith_ahead]; exact u F F' l)
      (key_after a ⟨named F h, n, N, .above κ.1.table⟩ κ K fun i => if_pos .rfl)
    rw [via_call] at this
    exact this
  · simp only [valuesOf, Option.isSome_map]; rfl
theorem keyed_le : Keyed := fun S _ F n N rel B n1 _ _ q m h h' => by
  have := keysApart Key _ _ PrfInput.Ans names PrfInput.dist ((keyed S F n N rel).run B) (.counted (q + 512 * m))
    (fun _ _ _ a b => a.symm.trans b)
    ((Pass.meets _ _ _ _ _).1 _ _ fun _ => key_asks S F n N rel B n1 h h' fun _ => rfl)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [show Fintype.card Key = 256 ^ 32 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]; norm_num
  simp only [Gains.counted, c] at this
  rw [real, chance_comp]
  have p : (0 : ℝ) < 2 ^ 256 := pow_pos two_pos _
  generalize (2 : ℝ) ^ 256 = y at this p ⊢
  have e : (0 : ℝ) ≤ ((1 : ℕ) * ((q + 512 * m : ℕ) : ℝ) + (0 : ℕ)) * (1 / y) :=
    mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (one_div_pos.2 p).le
  refine (near_zero this (add_nonneg (chance_nonneg ..) e)).trans (add_le_add (key_entry S F n N rel B n1) (le_of_eq ?_))
  push_cast; ring
end Graupel.Adaptive.After
