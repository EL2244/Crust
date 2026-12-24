import Graupel.Adaptive.Quantum.Proof.Seals
/-! # Keys are drawn when they are shown, for a caller with gains -/
noncomputable section
namespace Graupel.Falls.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open Common (onBelow)
open SealHop (goes_pure)
variable {Q' : Type} {R' : Q' → Type} {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool) (B : Caller E)
namespace KeyHop

/-! ## Counts -/
section
variable {o : Keyed.Call Key names → Bool}
theorem profile (h : ∀ k x, o (.ask k x)) : (keyed F n N rel).Profile Call.isOra o (max · 1) :=
  vault_profile F n N rel fun P m _ _ z _ => weigh_oracle P m (fun _ => weigh_cell (le_max_right ..))
    (fun _ _ => weigh_cell (le_max_right ..)) (fun _ => weigh_cell (le_max_right ..)) (fun _ _ _ _ => weigh_cell (le_max_right ..))
    (fun _ _ => weigh_below (h ..) (le_max_left ..))
    (fun _ x => by cases x; exacts [weigh_below (h ..) (le_max_left ..), trivial, weigh_below (h ..) (le_max_left ..)]) z
/-- The layer's own steps do not call the PRF at a key. -/
theorem no_asks (o1 : ∀ h x k, o (.eval h x k) = false) (o2 : ∀ h, o (.show h) = false) {m : ℕ} (h : Sends Call.isOra B m) :
    (keyed F n N rel).Own Call.isOra (onBelow o) B 0 := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  let w (x : Keyed.Call Key names) : ℕ := (o x).toNat
  have sh (h) : w (.show h) ≤ 0 := by simp [w, o2]
  have ev (x) : w (.eval (pair x) x rfl) ≤ 0 := by simp [w, o1]
  have below (x : Keyed.Call Key names) (c : ℕ) (l : w x ≤ c) : (countJudge (Whole.sided w 0)).Still (· ≤ ·) c
      (call (Sum.inl x) : Prog _ (Two (Keyed.Call.Reply PrfInput.Ans names) Ground.Ans) _) (call (Sum.inl x)) := by
    simpa using still_count (φ := 0) (Whole.costs_call (R := Two (Keyed.Call.Reply PrfInput.Ans names) Ground.Ans)
      (w := Whole.sided w 0) (Sum.inl x) l)
  have gate (x s) := Still.gateReal le (fun e : Gate.Edge => below _ 0 (ev (.gate e.1.1 e.1.2 e.2.1 e.2.2)))
    (fun z => side_free w (Ground.mask z)) x s
  have := vault_own F n N rel (w := Whole.sided w 0) (c := onBelow o) (ν := Ground.law) (up := keyedTools.up) (s₀ := Gate.Record.start)
    (ok := (¬ ·.bad)) (code := fun P κ => plain P κ keyedTools) (extra := fun _ => .only fun _ _ v =>
      { up := keyedTools.up, commit st o := keyedTools.seal (st, o), coin := keyedTools.toss
        gate d i κ a := call (Sum.inr (Ground.mask (d, i, κ, a))), other := keyedTools.other
        shown k | .gate i j d t => pure (v ((i, j), d, t)) | x => keyedTools.other k x })
    (by rintro (x | z) <;> exact le_rfl) ⟨0, 1, 0, 0, 0, 0, 0⟩ (fun k _ _ _ n => k ≤ n) (fun _ _ _ z => side_free _ (Ground.top z))
    (fun P κ => plain_follows P κ (t := keyedTools) (t' := keyedTools)
      (fun _ _ _ _ _ _ => le_trans) (fun _ _ _ z => side_free _ (Ground.top z)) (fun _ _ _ z => side_free _ (Ground.seal z))
      (fun _ _ _ z => side_free _ (Ground.coin z)) (fun _ _ _ i i' k x => below _ 0 (ev (.pad i i' k x)))
      (fun _ _ _ z => below _ 0 (ev (.coins z.j z.string z.u z.x)))
      (fun _ _ _ k x _ => below (.ask k x) 1 (Bool.toNat_le _)) (fun _ s _ _ _ _ _ k w r => count_any ((gate _ s).map _) r fun a _ l => ⟨a, rfl, l⟩)
      (fun _ x k s _ w r => count_any (gate x s) r fun a _ l => ⟨a, rfl, l⟩)
      (fun v i k _ _ w r => Still.each0 le (fun a => .elim (below (.show (min i a, max i a)) 0 (sh _)) fun _ => .pure le _) k w r)
      fun _ _ _ _ _ _ r => r)
    (fun _ _ _ e => count_moves fun s => gate (.edge e) s) (a := 0) (b := 0) (p := 0) (fun _ _ _ => goes_pure) (fun _ _ _ => goes_pure)
    le_rfl (fun _ => le_rfl) h
  rwa [zero_mul] at this
end

/-! ## The entry into the games on the gate -/
theorem lateAt_shown (g k x) {l : List _} (f : (pair x, k) ∈ l) : lateAt g (.ask k x) l = .pure (g (.own (pair x) x), l) := by
  refine (Up.host_on ..).trans ?_
  dsimp only; split
  · rename_i p e; have := List.find?_some e
    obtain ⟨p, _⟩ := p
    obtain rfl : pair x = p := (@of_decide_eq_true _ (_) this).2
    rfl
  · rename_i e; exact absurd (@decide_eq_true _ (_) ⟨rfl, rfl⟩) (List.find?_eq_none.1 e _ f)
section
variable {Z τ : Type} {V : Z → Type} {H' : (x : Q') → τ → PMF (R' x × τ)} {g₀ : (z : Z) → V z} {g} {T : List ((Party × Party) × Key) × τ → Prop}
  {k : Key} {x : PrfInput} {p' : Prog Q' R' x.Ans}
/-- A call under a key that was not shown for the pair reads the plain table, and one under the shown key reads the pair's own. -/
theorem ask_base {K : Party × Party → Option Key} (sub : ∀ w, T w → ∀ y ∈ w.1, K y.1 = some y.2) (ne : K (pair x) ≠ some k)
    (e : ∀ t, lawWith H' p' t = .pure (g (.base k x), t)) :
    (simJudge (Up.beside g₀ (lateAt g)) H').Still (fun _ => T) 0 (call (Sum.inl (Keyed.Call.ask k x))) p' := by
  rintro _ ⟨l : List ((Party × Party) × Key), t⟩ r
  have f : ∀ y ∈ l, ¬ (y.2 = k ∧ names y.1 x) := fun y m c => ne (c.2.symm ▸ c.1 ▸ sub _ r y m)
  exact sim_of (.pure (g (.base k x))) (·, l) (·, t) ((lawWith_call ..).trans ((lateAt_ask _ k x f).trans (PMF.pure_map (·, l) _).symm))
    ((e t).trans (PMF.pure_map (·, t) _).symm) fun _ => ⟨rfl, r⟩
theorem ask_own (mem : ∀ w, T w → (pair x, k) ∈ w.1) (e : ∀ t, lawWith H' p' t = .pure (g (.own (pair x) x), t)) :
    (simJudge (Up.beside g₀ (lateAt g)) H').Still (fun _ => T) 0 (call (Sum.inl (Keyed.Call.ask k x))) p' := by
  rintro _ ⟨l : List ((Party × Party) × Key), t⟩ r
  exact sim_of (.pure (g (.own (pair x) x))) (·, l) (·, t)
    ((lawWith_call ..).trans ((lateAt_shown _ k x (mem _ r)).trans (PMF.pure_map (·, l) _).symm))
    ((e t).trans (PMF.pure_map (·, t) _).symm) fun _ => ⟨rfl, r⟩
end
/-- Keys that are shown in one loop are uniform, and they join the list. -/
theorem shows {Z τ : Type} {V : Z → Type} {H' : (x : Q') → τ → PMF (R' x × τ)} (g₀ : (z : Z) → V z) (g) (K : Party × Party → Option Key) (t : τ) :
    ∀ {k : ℕ} (h : Fin k → Party × Party), Injective h → ∀ l : List ((Party × Party) × Key), (∀ b u, (h b, u) ∈ l → K (h b) ≠ none) →
    (simJudge (Up.beside g₀ (lateAt g)) H').J (l, t) (each k fun b => (K (h b)).elim (call (Sum.inl (Keyed.Call.show (h b)))) pure)
      (each k fun b => (K (h b)).elim (sample (unif Key)) pure) fun v v' (w : List _ × τ) => v = v' ∧ w.2 = t ∧ (∀ b u, K (h b) = some u → v b = u) ∧
        (∀ y ∈ w.1, y ∈ l ∨ ∃ b, y = (h b, v b)) ∧ l ⊆ w.1 ∧ ∀ b, K (h b) = none → (h b, v b) ∈ w.1
  | 0, _, _, _, _ => Judge.ret _ ⟨rfl, rfl, fun b => b.elim0, fun _ u => .inl u, List.Subset.refl _, fun b => b.elim0⟩
  | k + 1, h, inj, l, hl => by
    refine Judge.bind _ (mid := fun u u' (w : List _ × τ) => u = u' ∧ w.2 = t ∧ (∀ x, K (h 0) = some x → u = x) ∧
      (∀ y ∈ w.1, y ∈ l ∨ y = (h 0, u)) ∧ l ⊆ w.1 ∧ (K (h 0) = none → (h 0, u) ∈ w.1)) ?_ ?_
    · beta_reduce
      cases e : K (h 0) with
      | some u => exact Judge.ret _ ⟨rfl, rfl, fun _ e => Option.some.inj e, fun _ u => .inl u, List.Subset.refl _, nofun⟩
      | none =>
        have f : ∀ y ∈ l, y.1 ≠ h 0 := fun y m c => hl 0 y.2 (c ▸ m) e
        exact sim_of (unif Key) (fun u => (u, l ++ [(h 0, u)])) (·, t) ((lawWith_call ..).trans (lateAt_show g _ f)) rfl
          fun u => ⟨rfl, rfl, nofun, fun y m => by simpa using m, List.subset_append_left .., fun _ => by simp⟩
    · rintro u _ ⟨l', _⟩ ⟨rfl, rfl, same, sub, up, new⟩
      refine Judge.bind _ (shows g₀ g K _ (fun b => h b.succ) (inj.comp (Fin.succ_injective _)) l' fun b x m => ?_) ?_
      · exact (sub _ m).elim (hl _ x) fun c => absurd (inj (congrArg Prod.fst c)) (Fin.succ_ne_zero b)
      · rintro v _ w ⟨rfl, e, same', sub', up', new'⟩
        refine Judge.ret _ ⟨rfl, e, fun b => Fin.cases same same' b, fun y m => (sub' y m).elim (fun m => (sub y m).imp_right fun c => ⟨0, c⟩)
          fun ⟨b, c⟩ => .inr ⟨b.succ, c⟩, List.Subset.trans up up', fun b => Fin.cases (fun c => up' (new c)) new' b⟩
def leftPart : Up.Part ((keyed F n N rel).comp (Keyed.late names PrfInput.dist)) Both.law :=
  let p := Wide.leftPart F n N rel; ⟨p.e, p.m, p.inj, p.law⟩
def rightPart : Up.Part ((gated F n N rel).comp Gate.real) Both.law :=
  let p := Wide.rightPart F n N rel; ⟨p.e, p.m, p.inj, p.law⟩
theorem entry : (Keyed.late names PrfInput.dist).chance ((keyed F n N rel).run B) ≤ Gate.real.chance ((gated F n N rel).run B) := by
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (leftPart F n N rel) (rightPart F n N rel) B B fun g => (congrArg (·.worth B) (Up.fix_comp ..)).trans_le
    (le_of_le_of_eq ?_ (congrArg (·.worth B) ((Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (box_fix ..)))).symm)
  have own {τ Q' : Type} {R' : Q' → Type} {H' : (x : Q') → τ → PMF (R' x × τ)} {T} (x : PrfInput) {p' : Prog Q' R' x.Ans}
      (e' : ∀ t, lawWith H' p' t = .pure ((leftPart F n N rel).pull g (.inr (.own (pair x) x)), t)) :
      (simJudge (Up.beside (fun z => (leftPart F n N rel).pull g (.inl z)) (lateAt fun z => (leftPart F n N rel).pull g (.inr z))) H').Still
        (fun _ => T) 0 (keyedTools.prf x) p' := still_pure _ (fun _ => (lawWith_call ..).trans (lateAt_eval ..)) e'
  refine vault_le F n N rel _ _ _ _ (fun v s _ (w : List _ × _) => s = w.2 ∧ (∀ y ∈ w.1, v.1 y.1 = some y.2) ∧ ∀ p k, v.1 p = some k → (p, k) ∈ w.1)
    (fun _ z => ?_) (fun _ s _ l t b p r => ?_) (fun P κ => ?_) (fun P m s _ v => ?_) (fun _ _ _ => goes_pure) (fun _ _ _ => goes_pure)
    rfl rfl ⟨rfl, nofun, nofun⟩ B
  · exact still_pure (g (.ground (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · refine le_of_eq_of_le ((Up.fin_on ..).trans ((avg_true _).symm.trans (avg_pure ..))) (indB_le ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← show s = t from r.1]; tauto
  swap
  · refine ⟨fun z => still_pure (g (.ground (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..,
      fun st o => still_pure (g (.ground (.seal (st, o)))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..,
      fun z => still_pure (g (.ground (.coin z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..,
      fun d i k a => still_pure (g (.ground (.mask (d, i, k, a)))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..,
      fun k x e => ask_base (fun _ r => r.2.1) e fun _ => lawWith_call .., fun k x e => ?_⟩
    cases x
    · exact ask_own (fun _ r => r.2.2 _ _ e) fun _ => (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))
    · exact .pure (fun _ _ _ _ r => r) _
    · exact ask_own (fun _ r => r.2.2 _ _ e) fun _ => lawWith_call ..
  refine plain_follows P κ (t := keyedTools) (t' := gatedTools) (o := 0) (fun _ _ _ _ _ _ _ r => r)
    (fun _ _ _ z => still_pure (g (.ground (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    (fun _ _ _ z => still_pure (g (.ground (.seal z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    (fun _ _ _ z => still_pure (g (.ground (.coin z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    (fun _ _ _ i i' k x => own (.pad i i' k x) fun _ => (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)))
    (fun _ _ _ z => own (.coins z.j z.string z.u z.x) fun _ => lawWith_call ..) 
    (fun _ _ _ _ _ e => ask_base (fun _ r => r.2.1) e fun _ => lawWith_call ..) ?_ ?_ ?_ fun _ _ _ _ _ _ r => r
  · rintro v s _ d i k a _ ⟨l, t⟩ r
    refine sim_of (.pure (g (.ground (.mask (d, i, k, a))))) (·, l) (·, t) ?_ ?_ fun _ => ⟨rfl, r⟩
    · exact (PMF.pure_bind ..).trans (PMF.pure_map (·, l) _).symm
    · exact (PMF.pure_bind ..).trans (PMF.pure_map (·, t) _).symm
  · rintro v x k s _ ⟨l, _⟩ ⟨rfl, r⟩
    refine Judge.mapR _ (sim_right (post := fun a b w => a.1 = b ∧ a.2 = w.2 ∧ w.1 = l) ?_) fun _ _ _ e => ⟨e.1, e.2.1, e.2.2 ▸ r⟩
    refine Judge.mono _ (mid := fun a b (w : _ × Unit) => a = b ∧ w.1 = l) ?_ fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
    refine Still.gateReal (j := simJudge _ _) (T := fun _ (w : _ × Unit) => w.1 = l) (fun _ _ _ _ r => r)
      (value := fun e => keyedTools.prf (.gate e.1.1 e.1.2 e.2.1 e.2.2)) (fun e => ?_)
      (mask := fun z => call (Sum.inr (Ground.mask z))) (fun z => ?_) x s 0 (l, ()) rfl
    · exact own (.gate e.1.1 e.1.2 e.2.1 e.2.2) fun _ => lawWith_call ..
    · exact still_pure (g (.ground (.mask z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · rintro v i k s _ ⟨l, t⟩ r
    have inj : Injective fun a : Party => (min i a, max i a) := fun a b e => by
      obtain ⟨u, v⟩ := Prod.mk.inj e; rcases le_total i a with c | c <;> rcases le_total i b with d | d <;> simp_all
    refine Judge.mono _ (shows _ _ v.1 t _ inj l fun b u m => by rw [r.2.1 _ m]; nofun) ?_
    rintro K _ ⟨l' : List ((Party × Party) × Key), t'⟩ ⟨rfl, e, same, sub, up, new⟩
    have all (b) : ((min i b, max i b), K b) ∈ l' := by
      cases c : v.1 (min i b, max i b) with
      | none => exact new b c
      | some u => rw [same b u c]; exact up (r.2.2 _ _ c)
    refine ⟨rfl, r.1.trans e.symm, fun y m => (sub y m).elim (fun m => ?_) ?_, fun p u c => ?_⟩
    · have := r.2.1 y m
      simp only [shownKeys]
      split_ifs with c c
      · exact congrArg some (same _ _ (by rwa [min_eq_left c.2, max_eq_right c.2, ← c.1]))
      · exact congrArg some (same _ _ (by rwa [min_eq_right c.2, max_eq_left c.2, ← c.1]))
      · exact this
    · rintro ⟨b, rfl⟩
      rcases le_total i b with c | c
      · simp [shownKeys, c]
      · simp only [shownKeys, min_eq_right c, max_eq_left c, c, and_self, if_true, le_rfl, and_true]
        split_ifs with d; exacts [d ▸ rfl, rfl]
    · obtain ⟨p1, p2⟩ := p
      simp only [shownKeys] at c
      split_ifs at c with d d
      · cases c; have := all p2; rwa [min_eq_left d.2, max_eq_right d.2, ← d.1] at this
      · cases c; have := all p1; rwa [min_eq_right d.2, max_eq_left d.2, ← d.1] at this
      · exact up (r.2.2 _ _ c)
end KeyHop
open KeyHop in
set_option exponentiation.threshold 600 in
theorem keys : Keys := fun _ F n N rel B _ _ _ v m _ gains sends => by
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have s₀ : (keyed F n N rel).σ := ((κ, 0), .start, .start, 0)
  have near := keysApart Key _ _ PrfInput.Ans names PrfInput.dist ((keyed F n N rel).run B) _ (fun _ _ _ a b => a.symm.trans b)
    (Pass.bounds_layer s₀ (profile F n N rel fun _ _ => rfl) (no_asks F n N rel B (fun _ _ _ => rfl) (fun _ => rfl) sends) gains)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [show Fintype.card Key = 256 ^ 32 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]; norm_num
  simp only [Gains.under, max_self, mul_zero, add_zero, c] at near
  rw [← chance_comp] at near
  exact chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (KeyHop.entry F n N rel B) _) le_rfl near
end Graupel.Falls.Wide.Steady
