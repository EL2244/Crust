import Graupel.Adaptive.Quantum.Proof.After.Tools
import Graupel.Adaptive.Quantum.Proof.Keys
/-! # After influenced keys: hidden keys are drawn when they are shown, for a caller with gains -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Common (onBelow)
open Graupel.Falls.Wide (Setting Memory Dealt Table' Ground View Follows Both names pair shownKeys count_moves side_free lateAt
  lateAt_ask lateAt_show plain_follows)
open Graupel.Falls.Wide.Steady (Cache Extra weigh_oracle weigh_cell weigh_ite shownBy message serve_message)
open Graupel.Falls.Wide.Steady.SealHop (goes_pure)
open Graupel.Proof.Up (beside)
open Graupel.Proof.Whole (sided)
variable {E : Evaluator} (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool) (B : Asker S E)
namespace KeyHop
/-- The code of the layer keyed after the change. -/
abbrev code (K : Picked) (P : Setting E) (κ : Dealt) :
    Wide.Code (Two (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Ground.Ans) E Falls.Gate.Record :=
  { Wide.plain P κ (keyedTools K) with value e γ := if (K e.1).isSome then pure (0, γ) else (keyedTools K).gate (.edge e) γ }

/-! ## Counts -/
section
variable {o : Keyed.Call Key names → Bool}
theorem weigh_reads (h : ∀ k x, o (.ask k x)) (K) (P : Setting E) (m s v z k) :
    Weigh o k (((keyedExtra K).reads m s v).oracle P m z) (max k 1) :=
  weigh_oracle P m (fun _ => weigh_cell (le_max_right ..)) (fun _ _ => weigh_cell (le_max_right ..)) (fun _ => weigh_cell (le_max_right ..))
    (fun _ _ _ _ => weigh_cell (le_max_right ..)) (fun _ _ => Wide.Steady.weigh_below (h ..) (le_max_left ..))
    (fun _ x => by
      cases x
      exacts [Wide.Steady.weigh_below (h ..) (le_max_left ..), weigh_ite (Wide.Steady.weigh_below (h ..) (le_max_left ..)) trivial,
        Wide.Steady.weigh_below (h ..) (le_max_left ..)]) z
theorem profile (h : ∀ k x, o (.ask k x)) : (keyed S F n N rel).Profile (isOra S) o (max · 1) :=
  vault_profile S F n N rel (fun P m s z k => weigh_reads h _ P m s 0 z k) fun K P m s v z k => weigh_reads h K P m s v z k
/-- The layer's own steps call the PRF at a picked key at most 512 times for each request. -/
theorem asks (n1 : 1 ≤ n) (o1 : ∀ h x k, o (.eval h x k) = false) (o2 : ∀ h, o (.show h) = false) {m : ℕ} (h : Sends (isOra S) B m) :
    (keyed S F n N rel).Own (isOra S) (onBelow o) B (11 * 0 + 512 * m) := by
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
  have value (K P κ e s) : (countJudge (sided w 0)).Still (· ≤ ·) 0 ((code (E := E) K P κ).value e s) ((code K P κ).value e s) := by
    dsimp only
    split_ifs with c; · exact .pure le _
    have c : K (pair (.gate e.1.1 e.1.2 e.2.1 e.2.2)) = none := Option.not_isSome_iff_eq_none.1 c
    refine .map _ ?_
    simp only [c]
    exact below _ 0 (by simp [w, o1])
  unfold keyed
  refine vault_own S F n N rel (w := sided w 0) (c := onBelow o) (by rintro (x | z) <;> exact le_rfl) 0 512 n1 (fun k _ _ _ n => k ≤ n)
    (fun _ k _ _ _ n => k ≤ n) (fun _ _ _ _ _ _ => le_trans) (fun _ _ _ _ _ _ _ => le_trans) (fun z => side_free w (Ground.top z))
    (fun _ _ _ _ z => side_free w (Ground.top z)) (fun P κ _ i k s s' m _ => (follows _ P κ).mark (fun _ => none, []) i k s s' m)
    (fun K P κ => message_spent (c := code K P κ) (ρ := ⟨0, 1, 0, 0, 512, 0, 0⟩)
      { follows K P κ with value := fun _ e => count_moves fun s => (value K P κ e s).mono le zero_le_one }
      (fun _ e => count_moves fun s => value K P κ e s) (a := 0) (b := 0) (fun _ _ => goes_pure) (fun _ _ => goes_pure) le_rfl)
    (fun _ => le_rfl) (fun C d k s s' m r => ?_) h
  exact ⟨s', (Nat.le_add_right ..).trans r⟩
end

/-! ## The entry into the games on the gate -/
theorem reads_stay {Z : Type} {V : Z → Type} {value mask} (x : Falls.Gate.Call) (s : Falls.Gate.Record) :
    Leaves (fun r => ∀ e, s.read e → r.2.read e) (Falls.Gate.realHost (V := V) value mask x s) := by
  have shows (s : Falls.Gate.Record) (y e) (h : s.read e) : (s.show y).read e := by
    unfold Falls.Gate.Record.show; split_ifs; · exact h
    dsimp only; rw [update_apply]; split_ifs; exacts [rfl, h]
  have fold (f : Party → Falls.Gate.Edge) (e) : ∀ (l : List Party) (s : Falls.Gate.Record), s.read e → (l.foldl (fun s j => s.show (f j)) s).read e := by
    intro l; induction l with
    | nil => exact fun _ => id
    | cons j l ih => exact fun s h => ih _ (shows s _ e h)
  cases x
  · exact leaves_map _ fun _ _ => id
  · exact leaves_map _ fun _ => shows s _
  · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ e h => fold _ e _ _ ?_
    split_ifs <;> exact h
  · exact fun _ => id
/-- Keys that are shown in one loop are uniform, and the new entries of the list are those of the pairs with no key so far. -/
theorem shows {Q' Z τ : Type} {R' : Q' → Type} {V : Z → Type} {H' : (x : Q') → τ → PMF (R' x × τ)} (g₀ : (z : Z) → V z) (g) (K : Picked) (t : τ) :
    ∀ {k : ℕ} (h : Fin k → Party × Party), Injective h → ∀ l : List ((Party × Party) × Key), (∀ b u, (h b, u) ∈ l → K (h b) ≠ none) →
    (simJudge (beside g₀ (lateAt g)) H').J (l, t) (each k fun b => (K (h b)).elim (call (Sum.inl (Keyed.Call.show (h b)))) pure)
      (each k fun b => (K (h b)).elim (sample (unif Key)) pure) fun v v' (w : List _ × τ) => v = v' ∧ w.2 = t ∧ (∀ b u, K (h b) = some u → v b = u) ∧
        (∀ y ∈ w.1, y ∈ l ∨ ∃ b, y = (h b, v b) ∧ K (h b) = none) ∧ l ⊆ w.1 ∧ ∀ b, K (h b) = none → (h b, v b) ∈ w.1
  | 0, _, _, _, _ => Judge.ret _ ⟨rfl, rfl, fun b => b.elim0, fun _ u => .inl u, List.Subset.refl _, fun b => b.elim0⟩
  | k + 1, h, inj, l, hl => by
    refine Judge.bind _ (mid := fun u u' (w : List _ × τ) => u = u' ∧ w.2 = t ∧ (∀ x, K (h 0) = some x → u = x) ∧
      (∀ y ∈ w.1, y ∈ l ∨ y = (h 0, u) ∧ K (h 0) = none) ∧ l ⊆ w.1 ∧ (K (h 0) = none → (h 0, u) ∈ w.1)) ?_ ?_
    · beta_reduce
      cases e : K (h 0) with
      | some u => exact Judge.ret _ ⟨rfl, rfl, fun _ e => Option.some.inj e, fun _ u => .inl u, List.Subset.refl _, nofun⟩
      | none =>
        have f : ∀ y ∈ l, y.1 ≠ h 0 := fun y m c => hl 0 y.2 (c ▸ m) e
        exact sim_of (unif Key) (fun u => (u, l ++ [(h 0, u)])) (·, t) ((lawWith_call ..).trans (lateAt_show g _ f)) rfl
          fun u => ⟨rfl, rfl, nofun, fun y m => by simpa using m, List.subset_append_left .., fun _ => by simp⟩
    · rintro u _ ⟨l', _⟩ ⟨rfl, rfl, same, sub, up, new⟩
      refine Judge.bind _ (shows g₀ g K _ (fun b => h b.succ) (inj.comp (Fin.succ_injective _)) l' fun b x m => ?_) ?_
      · exact (sub _ m).elim (hl _ x) fun c => absurd (inj (congrArg Prod.fst c.1)) (Fin.succ_ne_zero b)
      · rintro v _ w ⟨rfl, e, same', sub', up', new'⟩
        refine Judge.ret _ ⟨rfl, e, fun b => Fin.cases same same' b, fun y m => (sub' y m).elim (fun m => (sub y m).imp_right fun c => ⟨0, c⟩)
          fun ⟨b, c⟩ => .inr ⟨b.succ, c⟩, List.Subset.trans up up', fun b => Fin.cases (fun c => up' (new c)) new' b⟩
section
variable {g₀ : (z : Ground) → z.Ans} {g₁ : (z : Keyed.Cell Key (Party × Party) PrfInput) → z.Ans PrfInput.Ans} {g : (z : Table') → z.Ans}
  {g₂ : (z : (Gate.real).Z) → (Gate.real).V z}
abbrev World := List ((Party × Party) × Key) × Option Bool × Falls.Gate.Record × Gate.Values
variable (g) in
/-- After the change, each shown key was picked or drawn late, and the values of picked pairs count as read. -/
def Held (K : Picked) (v : View) (s : Falls.Gate.Record) (u : Unit) (w : World) : Prop :=
  Loaded g K v s u w ∧ (∀ p k, v.1 p = some k → K p = none → (p, k) ∈ w.1) ∧ ∀ e, (K e.1).isSome → s.read e
variable (a : Matches g₀ g₁ g g₂) (P : Setting E) (κ : Dealt) (K : Picked)
omit P κ in
variable (g₀ g₁ g g₂) in
abbrev judge := simJudge (beside g₀ (lateAt g₁)) (beside (covered g K) (gateAt g₂).host)
include a
theorem law_pad (i i' k x t) : lawWith (beside (covered g K) (gateAt g₂).host) (Wide.part k <$> Wide.table (.pad ((k, x), i, i'))) t =
    .pure (keyValue g₁ K (.pad i i' k x), t) := by
  refine (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, t)) ?_)))
  simp only [cover, written, padsOf, keyValue, pair]
  cases K (i, i')
  exacts [a.pad .., (part_whole ..).trans (a.base ..)]
theorem masks {T} (d i k b) : (judge g₀ g₁ g g₂ K).Still (fun _ => T) 0 (call (Sum.inr (Ground.mask (d, i, k, b))))
    (call (Sum.inl (Sum.inl (Falls.Gate.Call.ask d i k b)))) :=
  still_pure (g₀ (.mask (d, i, k, b))) (fun _ => lawWith_call ..) fun t =>
    (lawWith_call ..).trans ((gate_ask g₂ d i _ b t).trans (congrArg (fun v => PMF.pure (v, t)) (a.mask _)))
theorem follows (own : ∀ i, K (i, i) = none) :
    Follows (judge g₀ g₁ g g₂ K) (Wide.plain P κ (keyedTools K)) (Wide.plain P κ gatedTools) (fun _ => Held g K) .zero := by
  refine plain_follows P κ (o := 0) (fun _ _ _ _ _ _ _ r => r) (fun _ _ _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.top z)))
    (fun _ _ _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.seal z)))
    (fun _ _ _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.coin z)))
    (fun _ _ _ i i' k x => still_at _ (fun w r => law_prf (fun y m => (r.1.2.1 y m).2) _) fun w _ => law_pad a K ..)
    (fun _ _ _ z => still_at _ (fun w r => law_prf (fun y m => (r.1.2.1 y m).2) _) fun w _ => law_table ?_ _)
    (fun v _ _ k x ne => still_at (g₁ (.base k x)) (fun w r => ?_) fun w _ => ?_) ?_ ?_ ?_ fun _ _ _ _ _ _ r => r
  · simp only [keyValue, pair, own]; exact a.place ..
  · exact (lawWith_call ..).trans (lateAt_ask _ k x fun y m c => ne (c.2.symm ▸ c.1 ▸ (r.1.2.1 y m).1))
  · exact law_table (g := covered g K) (z := .prf k x) (a.base k x) _
  · refine fun v s _ d i k b => still_pure (g₀ (.mask (d, i, k, b))) (fun _ => PMF.pure_bind ..) fun t => ?_
    exact (congrArg (PMF.bind · _) (gate_ask g₂ d i _ b t)).trans ((PMF.pure_bind ..).trans (congrArg (fun v => PMF.pure (v, t)) (a.mask _)))
  · rintro v x k s _ ⟨l, _⟩ ⟨⟨rfl, r⟩, all, read⟩
    refine Judge.mapR _ (sim_right (h := fun x s => raise ((Gate.real).host x s))
      (post := fun b b' w => b.1 = b' ∧ w.2 = (some true, b.2, valuesOf g K) ∧ w.1 = l ∧ ∀ e, s.read e → b.2.read e) ?_)
      fun _ _ _ e => ⟨e.1, ⟨e.2.1, e.2.2.1 ▸ r⟩, e.2.2.1 ▸ all, fun y u => e.2.2.2 y (read y u)⟩
    erw [gate_host x (some true) (s, valuesOf g K) (.inl rfl)]
    refine Judge.mapR _ (mid := fun b b' (w : _ × Unit) => (∀ e, s.read e → b.2.read e) ∧ b = b' ∧ w.1 = l) ?_
      fun _ _ _ e => ⟨e.2.1 ▸ rfl, e.2.1 ▸ rfl, e.2.2, e.1⟩
    refine sim_leaves (p := (keyedTools K).gate x s) (reads_stay (value := fun e => (keyedTools K).prf (.gate e.1.1 e.1.2 e.2.1 e.2.2))
      (mask := fun z => call (Sum.inr (Ground.mask z))) x s) (Still.gateReal (j := simJudge _ _) (T := fun _ (w : _ × Unit) => w.1 = l) (fun _ _ _ _ r => r)
      (value := fun e => (keyedTools K).prf (.gate e.1.1 e.1.2 e.2.1 e.2.2)) (fun e => ?_)
      (mask := fun z => call (Sum.inr (Ground.mask z))) (fun z => ?_) x s 0 (l, ()) rfl)
    · refine still_at _ (fun w u => law_prf (fun y m => (r.1 y (u ▸ m)).2) _) fun w _ => ?_
      simp only [valuesOf, keyValue, pair]
      cases K (e.1.1, e.1.2)
      exacts [(lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, ())) (a.value ..)), congrArg (fun v => PMF.pure (v, ())) (a.base ..)]
    · exact still_pure (g₀ (.mask z)) (fun _ => lawWith_call ..) fun _ => (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, ())) (a.mask z))
  · rintro v i k s _ ⟨l, t⟩ ⟨r, all, read⟩
    have inj : Injective fun a : Party => (min i a, max i a) := fun a b e => by
      obtain ⟨u, v⟩ := Prod.mk.inj e; rcases le_total i a with c | c <;> rcases le_total i b with d | d <;> simp_all
    refine Judge.mono _ (shows _ _ v.1 t _ inj l fun b u m => by rw [(r.2.1 _ m).1]; nofun) ?_
    rintro K' _ ⟨l' : List ((Party × Party) × Key), t'⟩ ⟨rfl, e, same, sub, up, new⟩
    have each (b) (c : K (min i b, max i b) = none) : ((min i b, max i b), K' b) ∈ l' := by
      cases d : v.1 (min i b, max i b) with
      | none => exact new b d
      | some u => rw [same b u d]; exact up (all _ _ d c)
    refine ⟨rfl, ⟨e.trans r.1, fun y m => ?_, fun p k u => shown_stays same (r.2.2 p k u)⟩, fun p u c no => ?_, read⟩
    · refine (sub y m).elim (fun m => ⟨shown_stays same (r.2.1 y m).1, (r.2.1 y m).2⟩) ?_
      rintro ⟨b, rfl, new⟩
      refine ⟨?_, Option.eq_none_iff_forall_ne_some.2 fun k u => by rw [r.2.2 _ k u] at new; cases new⟩
      rcases le_total i b with c | c
      · simp [shownKeys, c]
      · simp only [shownKeys, min_eq_right c, max_eq_left c, c, and_self, if_true, le_rfl, and_true]
        split_ifs with d; exacts [d ▸ rfl, rfl]
    · obtain ⟨p1, p2⟩ := p
      simp only [shownKeys] at c
      split_ifs at c with d d
      · cases c; have := each p2; rw [min_eq_left d.2, max_eq_right d.2, ← d.1] at this; exact this no
      · cases c; have := each p1; rw [min_eq_right d.2, max_eq_left d.2, ← d.1] at this; exact this no
      · exact up (all _ _ c no)
/-- The routines of the layer gated for oracle calls. -/
def gatedExtra : Extra (Two (Named Falls.Gate.Call.Reply Gate.Values) Table'.Ans) E Unit := .only fun _ _ v =>
  { up z := Wide.table (.top z), commit st o := Wide.table (.seal (st, o)), coin p := Wide.table (.coin p)
    gate d i κ a := call (Sum.inl (Sum.inl (Falls.Gate.Call.ask d i κ a))), other k x := Wide.table (.prf k x)
    shown := shownBy (fun z => Wide.table (.pad z)) v }
omit a in
variable (g) in
/-- The caches agree off the picked pairs, and the right one holds the values of these pairs. -/
def Cached (v v' : Cache) : Prop := (∀ e, K e.1 = none → v e = v' e) ∧ ∀ e x, valuesOf g K e = some x → v' e = x
theorem agree (own : ∀ i, K (i, i) = none) (m : Memory E) (s v v') (c : Cached g K v v') :
    Wide.Steady.Agree (judge g₀ g₁ g g₂ K) (fun _ => Held g K m.view s ()) 0 ((keyedExtra K).reads m s v) (gatedExtra.reads m () v') m.keys := by
  have ask {k x} (e : m.keys (pair x) = some k) (w : World) (r : Held g K m.view s () w) :
      lawWith (beside g₀ (lateAt g₁)) ((keyedTools K).other k x) w.1 = .pure (keyValue g₁ K x, w.1) := by
    unfold keyValue
    cases d : K (pair x) with
    | none => exact (lawWith_call ..).trans (Wide.Steady.KeyHop.lateAt_shown _ k x (r.2.1 _ _ e d))
    | some k' =>
      obtain rfl : k = k' := Option.some.inj (e.symm.trans (r.1.2.2 _ _ d))
      exact (lawWith_call ..).trans (lateAt_ask _ k x fun y u c => by rw [show pair x = y.1 from c.2, (r.1.2.1 y u).2] at d; cases d)
  refine ⟨fun z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.top z)),
    fun st o => still_pure _ (fun _ => lawWith_call ..) (law_table (a.seal (st, o))),
    fun z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.coin z)), masks a K,
    fun k x ne => still_at (g₁ (.base k x)) (fun w r => ?_) fun w _ => law_table (g := covered g K) (z := .prf k x) (a.base k x) _,
    fun k x e => ?_⟩
  · exact (lawWith_call ..).trans (lateAt_ask _ k x fun y u c => ne (c.2.symm ▸ c.1 ▸ (r.1.2.1 y u).1))
  rcases x with ⟨i, j, u, x⟩ | ⟨i, j, d, u⟩ | ⟨i, t, u, x⟩
  · exact still_at _ (ask e) fun w _ => law_pad a K ..
  · show Still _ _ 0 (if (K (i, j)).isSome then (keyedTools K).other k (.gate i j d u) else pure (v ((i, j), d, u))) (pure (v' ((i, j), d, u)))
    cases p : K (i, j) with
    | none => rw [if_neg nofun, c.1 ((i, j), d, u) p]; exact .pure (fun _ _ _ _ r => r) _
    | some k' =>
      rw [if_pos Option.isSome_some, c.2 ((i, j), d, u) (keyValue g₁ K (.gate i j d u)) (by simp only [valuesOf, keyValue, pair, p, a.base]; rfl)]
      exact still_at _ (ask e) fun _ _ => rfl
  · refine still_at _ (ask e) fun w _ => law_table ?_ _
    simp only [keyValue, pair, own]; exact a.place ..
theorem gathers (own : ∀ i, K (i, i) = none) (m : Memory E) : ∀ (l : List Falls.Gate.Edge) s v v' w, Held g K m.view s () w → Cached g K v v' →
    (judge g₀ g₁ g g₂ K).J w (Wide.Steady.gather (code K P κ) m l (s, v)) (Wide.Steady.gather (Wide.plain P κ gatedTools) m l ((), v'))
      fun b b' w => Held g K m.view b.1 () w ∧ Cached g K b.2 b'.2
  | [], _, _, _, _, r, c => Judge.ret _ ⟨r, c⟩
  | e :: l, s, v, v', w, r, c => by
    refine Judge.bind _ (mid := fun b b' w => Held g K m.view b.1 () w ∧ Cached g K b.2 b'.2) ?_
      fun b b' w u => gathers own m l b.1 b.2 b'.2 w u.1 u.2
    split_ifs; swap; · exact Judge.ret _ ⟨r, c⟩
    dsimp only
    cases p : K e.1 with
    | none =>
      rw [if_neg nofun]
      refine Judge.map _ ((follows a P κ K own).value _ e 0 s () w r) fun b b' _ u => ⟨u.2, fun y q => ?_, fun y x q => ?_⟩
      · simp only [update_apply, u.1, c.1 y q]
      · have ne : y ≠ e := by rintro rfl; simp [valuesOf, p] at q
        dsimp only; rw [update_of_ne ne]; exact c.2 y x q
    | some k =>
      rw [if_pos Option.isSome_some]
      obtain ⟨l, _⟩ := w
      obtain ⟨⟨rfl, r⟩, all, read⟩ := r
      let x := g (.prf k (.gate e.1.1 e.1.2 e.2.1 e.2.2))
      have val : valuesOf g K e = some x := by simp only [valuesOf, p]; rfl
      have box : (gateAt g₂).host (.inl (.edge e)) (some true, s, valuesOf g K) = .pure (x, some true, s, valuesOf g K) := by
        refine (congrArg (fixed g₂) (gate_host (.edge e) (some true) (s, valuesOf g K) (.inl rfl))).trans ?_
        simp only [Falls.Gate.realHost, val, Falls.Gate.Record.show, read e (by rw [p]; rfl), if_true]
        rfl
      refine sim_of (.pure ()) (fun _ => ((s, update v e 0), l)) (fun _ => (((), update v' e x), some true, s, valuesOf g K))
        (Eq.symm (PMF.pure_map ..)) ?_ fun _ => ⟨⟨⟨rfl, r⟩, all, read⟩, fun y q => ?_, fun y z q => ?_⟩
      · have law : lawWith (beside (covered g K) (gateAt g₂).host) ((Wide.plain P κ gatedTools).value e ()) (some true, s, valuesOf g K) =
            .pure ((x, ()), some true, s, valuesOf g K) := (congrArg (PMF.bind · _) box).trans (PMF.pure_bind ..)
        exact (lawWith_map ..).trans ((congrArg _ law).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
      · have ne : y ≠ e := by rintro rfl; rw [p] at q; cases q
        dsimp only; rw [update_of_ne ne, update_of_ne ne]; exact c.1 y q
      · dsimp only; rw [update_apply]; split_ifs with u
        exacts [Option.some.inj (val.symm.trans (u ▸ q)), c.2 y z q]
omit a in
theorem serve_code {x : Wide.Call E} (h : ¬ x.isOra) (s) : (code K P κ).serve P x s = (Wide.plain P κ (keyedTools K)).serve P x s := by
  have t := Wide.Steady.tests_same (c := code K P κ) (c' := Wide.plain P κ (keyedTools K)) rfl
  obtain ⟨m, s⟩ := s
  cases x <;> first | exact absurd rfl h | (simp only [Wide.Code.serve, t]; try rfl)
theorem step (own : ∀ i, K (i, i) = none) (x : Wide.Call E) (m : Memory E) (s v v' w) (r : Held g K m.view s () w) (c : Cached g K v v') :
    (judge g₀ g₁ g g₂ K).J w (Wide.Steady.serve P (code K P κ) (keyedExtra K) x (m, s, v))
      (Wide.Steady.serve P (Wide.plain P κ gatedTools) gatedExtra x (m, (), v'))
      fun b b' w => b.1 = b'.1 ∧ b.2.1 = b'.2.1 ∧ Held g K b.2.1.view b.2.2.1 () w ∧ Cached g K b.2.2.2 b'.2.2.2 := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact Judge.map _ ((agree a K own m s v v' c).oracle P m (fun _ _ _ _ r => r) _ 0 w r) fun _ _ _ e => ⟨e.1, rfl, e.2, c⟩
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  show (judge g₀ g₁ g g₂ K).J w ((code K P κ).serve P x (m, s) >>= _) ((Wide.plain P κ gatedTools).serve P x (m, ()) >>= _) _
  rw [serve_code P κ K hx]
  refine Judge.bind _ ((follows a P κ K own).serve x m 0 s () w r) ?_
  rintro ⟨y, m', s⟩ ⟨_, _, _⟩ w ⟨rfl, rfl, r⟩
  refine Judge.map _ (mid := fun b b' w => Held g K m'.view b.1 () w ∧ Cached g K b.2 b'.2) ?_ fun _ _ _ e => ⟨rfl, rfl, e⟩
  split_ifs
  exacts [gathers a P κ K own m' _ s v v' w r c, Judge.ret _ ⟨r, c⟩]
omit K in
theorem early : Early (Wide.plain P κ (keyedTools fun _ => none)) (keyedExtra fun _ => none)
    (simJudge (beside g₀ (lateAt g₁)) (beside g (gateAt g₂).host)) (Wide.plain P κ gatedTools) gatedExtra
    (fun _ _ s _ w => w = (([] : List _), none, s, fun _ => none)) 0 0 := by
  have b := key_before a P κ
  refine ⟨b.less, fun C s _ => ⟨b.up C s (), fun st o => b.commit C s () st o,
    fun z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.coin z)), fun d i k t => ?_, fun k x _ => b.other C s () k x, nofun⟩, b.mark⟩
  exact still_pure (g₀ (.mask (d, i, k, t))) (fun _ => lawWith_call ..) fun u =>
    (lawWith_call ..).trans ((gate_ask g₂ d i _ t u).trans (congrArg (fun v => PMF.pure (v, u)) (a.mask _)))
omit a P κ K in
theorem late_fin (b : Bool) (l) : ((Keyed.late (N := Key) names PrfInput.dist).fix g₁).fin b l = indB b :=
  (Up.fin_on ..).trans ((avg_true _).symm.trans ((avg_pure ..).trans (by simp)))
omit P in
/-- The order on the last stages. -/
theorem after_le (own : ∀ i, K (i, i) = none) (F : Primitives E) (C) (s : Falls.Gate.Record) (p) :
    let L := ((Keyed.late names PrfInput.dist).fix g₁).under (Wide.Steady.vault F n N rel Ground.law (fun z => call (Sum.inr (Ground.top z)))
      (code K) (fun _ => keyedExtra K) .start (¬ ·.bad)) g₀
    let L' := (gateAt g₂).under (Wide.Steady.vault F n N rel Table'.law (fun z => Wide.table (.top z)) (fun P κ => Wide.plain P κ gatedTools)
      (fun _ => gatedExtra) () fun _ => True) (covered g K)
    val L.host L.fin p ((κ, fresh C K, { s with read := fun e => (K e.1).isSome }, 0), []) ≤
      val L'.host L'.fin p ((κ, fresh C K, (), cacheOf g K), some true, { s with read := fun e => (valuesOf g K e).isSome }, valuesOf g K) := by
  intro L L'
  have fin := late_fin (g₁ := g₁)
  refine Wide.Steady.vault_from _ n N rel _ (gateAt g₂) g₀ (covered g K) κ
    (fun m s s' w => Held g K m.view s.1 () w ∧ Cached g K s.2 s'.2) (fun _ => False) (fun _ _ => False.elim) ?_
    (fun _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (g := covered g K) (z := .top z) (a.top z))) ?_
    (fun x m s s' w r _ _ => step a _ κ K own x m s.1 s.2 s'.2 w r.1 r.2) p _ _ _ _ _
    ⟨⟨⟨?_, nofun, fun _ _ u => u⟩, fun p k (u : K p = some k) v => (nomatch u.symm.trans v), fun _ => id⟩, fun e u => ?_, fun e x u => ?_⟩
  · rintro b t (u | rfl); exacts [u.elim, fin false t]
  · rintro m s _ t _ b ⟨⟨⟨rfl, -⟩, -⟩, -⟩
    refine (fin ..).trans_le (le_of_le_of_eq (indB_le ?_) (gate_fin ..).symm)
    simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
  · simp only [valuesOf, Option.isSome_map]; rfl
  · show (0 : Key) = (valuesOf g K e).getD 0
    rw [valuesOf, u]; rfl
  · show (valuesOf g K e).getD 0 = x
    rw [u]; rfl
end
def leftPart : Up.Part ((keyed S F n N rel).comp (Keyed.late names PrfInput.dist)) Both.law :=
  ⟨(Wide.leftPart F n N rel).e, (Wide.leftPart F n N rel).m, (Wide.leftPart F n N rel).inj, (Wide.leftPart F n N rel).law⟩
def rightPart : Up.Part ((gated S F n N rel).comp Gate.real) Both.law :=
  ⟨(Wide.rightPart F n N rel).e, (Wide.rightPart F n N rel).m, (Wide.rightPart F n N rel).inj, (Wide.rightPart F n N rel).law⟩
attribute [local irreducible] padsAt valuesAt in
theorem entry (n1 : 1 ≤ n) :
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
  refine vault_le S F n N rel ((Keyed.late names PrfInput.dist).fix g₁) (gateAt g₂) g₀ g rfl (gate_first g₂) n1 (late_fin false)
    (fun _ s _ w => w = (([] : List _), none, s, fun _ => none)) ?_ ?_ ?_ ?_ B
  · exact fun z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.top z))
  · exact fun P κ => early a P κ
  · rfl
  rintro C d s u _ - rfl G G' l
  refine (congrArg (avg · G) (lawWith_pure ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G')
    ((law_load (enter := fun v _ => call (Sum.inl (Sum.inr v))) (picked d C) u g (gateAt g₂).host _).trans
    ((congrArg _ ((lawWith_call ..).trans (gate_load g₂ _ _))).trans (PMF.pure_map ..)))).symm)
  rw [avg_pure, avg_pure]
  let K := picked d C
  refine l _ _ fun h κ p => le_of_le_of_eq ?_ (Wide.Steady.under_ahead _ n N rel (gateAt g₂) _ (fun _ => rfl) g p _).symm
  exact after_le n N rel a κ _ (fun i => if_pos .rfl) _ C s p
end KeyHop
open KeyHop in
set_option exponentiation.threshold 600 in
theorem keyed_le : Keyed := fun S _ F n N rel B n1 _ _ v m _ gains sends => by
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have s₀ : (keyed S F n N rel).σ := .inl (false, (κ, 0), .start, .start)
  have near := keysApart Key _ _ PrfInput.Ans names PrfInput.dist ((keyed S F n N rel).run B) _ (fun _ _ _ a b => a.symm.trans b)
    (Pass.bounds_layer s₀ (profile S F n N rel fun _ _ => rfl) (asks S F n N rel B n1 (fun _ _ _ => rfl) (fun _ => rfl) sends) gains)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [show Fintype.card Key = 256 ^ 32 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]; norm_num
  simp only [Gains.under, max_self, mul_zero, zero_add, one_mul, c, show 512 = 2 ^ 9 from rfl] at near
  rw [← chance_comp] at near
  exact chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (KeyHop.entry S F n N rel B n1) _) le_rfl near
end Graupel.Adaptive.After.Steady
