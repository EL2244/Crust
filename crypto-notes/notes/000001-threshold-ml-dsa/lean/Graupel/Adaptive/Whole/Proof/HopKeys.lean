import Common.Hops.Main
import Graupel.Adaptive.Whole.Proof.HopToss
/-! # Keys are drawn when they are shown -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open scoped ENNReal
variable {Q Q' γ γ' : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}

section
variable {j : Judge R R'} (P : Setting E) (κ : Dealt) {t : Tools R γ} {t' : Tools R' γ'} {Rel : ℕ → View → γ → γ' → j.W → Prop} {o : ℕ}
theorem plain_follows (less : ∀ k k' v s s' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w)
    (up : ∀ v s s' z, j.Still (Rel · v s s') 0 (t.up z) (t'.up z)) («seal» : ∀ v s s' z, j.Still (Rel · v s s') 0 (t.seal z) (t'.seal z))
    (toss : ∀ v s s' z, j.Still (Rel · v s s') 0 (t.toss z) (t'.toss z))
    (pad : ∀ v s s' i i' k x, j.Still (Rel · v s s') 0 (t.prf (.pad i i' k x)) (t'.prf (.pad i i' k x)))
    (read : ∀ v s s' z, j.Still (Rel · v s s') 0 (t.read z) (t'.read z))
    (other : ∀ (v : View) s s' k x, v.1 (pair x) ≠ some k → j.Still (Rel · v s s') o (t.other k x) (t'.other k x))
    (ask : ∀ v s s' d i k a, j.Still (Rel · v s s') 0 (Prod.fst <$> t.gate (.ask d i k a) s) (Prod.fst <$> t'.gate (.ask d i k a) s'))
    (gate : ∀ v x, Moves j Rel v 0 (t.gate x) (t'.gate x))
    (finish : ∀ (v : View) i k s s' w, Rel k v s s' w → j.J w (each 128 fun a => (v.1 (min i a, max i a)).elim (t.key (min i a, max i a)) pure)
      (each 128 fun a => (v.1 (min i a, max i a)).elim (t'.key (min i a, max i a)) pure)
      fun K K' w' => K = K' ∧ Rel k (shownKeys v.1 i K, v.2) s s' w')
    (grow : ∀ k (v : View) y s s' w, Rel k v s s' w → Rel k (v.1, y :: v.2) s s' w) :
    Follows j (plain P κ t) (plain P κ t') Rel ⟨0, o, 0, 0, 0, 0, 0⟩ := by
  have ls (v s s') : ∀ k k' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w := fun _ _ _ => less _ _ _ _ _ _
  have pads (v s s' k x S i) : j.Still (Rel · v s s') 0 (t.pad k x S i) (t'.pad k x S i) :=
    .map _ (Still.each0 (ls _ _ _) fun _ => .ite (pad _ _ _ _ _ _ _) (.pure (ls _ _ _) _))
  have moves {α : Type} {v n} {p : Prog Q R α} {p'} (u : ∀ s s', j.Still (Rel · v s s') 0 p p') :
      Moves j Rel v n (fun s => (·, s) <$> p) fun s => (·, s) <$> p' :=
    fun k s s' w r => j.map (u s s' k w (less _ _ _ _ _ _ (Nat.le_add_right ..) r)) fun _ _ _ e => e
  have up' {α : Type} {v s s'} {p : Prog Q R α} {p'} (u : j.Still (Rel · v s s') 0 p p') : j.Still (Rel · v s s') o p p' :=
    u.mono (ls _ _ _) (Nat.zero_le _)
  refine {
    less := less, low := Nat.zero_le _, low' := Nat.zero_le _, up := up, commit := fun _ _ _ _ _ => up' («seal» _ _ _ _)
    coin := fun _ _ _ _ => moves fun _ _ => toss _ _ _ _, gate := fun _ _ _ _ _ _ _ => up' (ask _ _ _ _ _ _ _), other := other
    edge := fun _ _ _ _ _ => moves fun _ _ => pad _ _ _ _ _ _ _
    value := fun v e k s s' w r => gate v (.edge e) k s s' w (less _ _ _ _ _ _ (Nat.le_add_right ..) r)
    look := fun _ _ _ _ => up' (read _ _ _ _)
    bare := fun _ _ _ _ _ => moves fun _ _ => read _ _ _ _, «unseal» := fun _ _ _ => moves fun _ _ => read _ _ _ _
    test := fun _ _ _ _ k s s' w r => j.map («seal» _ s s' _ k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
    settle := fun _ _ _ _ _ _ _ r => j.ret r
    free := fun v _ _ _ _ k s s' w r => j.map (gate v _ k s s' w r) fun _ _ _ e => e.2
    mark := fun _ _ _ _ _ _ r => j.ret ⟨rfl, r⟩, sync := fun _ _ _ _ _ _ _ r => j.ret r
    finish := finish, grow := grow, frees := rfl
    lot := fun v _ _ _ _ k s s' w r => j.bind (read v s s' _ k w r) fun _ _ w e =>
      e.1 ▸ j.map («seal» v s s' _ k w e.2) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
    emit := fun v _ _ _ k s s' w r => ?_
    tell := fun m _ k s s' w r => j.bind (Still.value P (read _ s s') _ _ k w r) fun _ _ w e =>
      e.1 ▸ j.map (pads _ s s' _ _ _ _ k w e.2) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
    fix := fun v _ _ k s s' w r => ?_, close := fun m _ _ _ k s s' w r => ?_ }
  · refine j.bind (Still.nonce (ls v s s') P (read _ _ _) _ _ k w r) ?_
    rintro _ _ w ⟨rfl, r⟩
    refine j.bind (pads v s s' _ _ _ _ k w r) ?_
    rintro _ _ w ⟨rfl, r⟩
    refine j.bind (read v s s' _ k w r) ?_
    rintro _ _ w ⟨rfl, r⟩
    exact j.bind («seal» v s s' _ k w r) fun _ _ _ e => j.ret ⟨e.1 ▸ rfl, e.2⟩
  · refine j.bind (Still.each0 (ls v s s') (fun _ => ?_) k w r) fun _ _ w e => e.1 ▸ gate v _ k s s' w e.2
    exact .ite (read _ _ _ _) (.pure (ls _ _ _) _)
  · refine j.bind (Still.response (ls _ s s') P (read _ _ _) (up _ _ _) _ _ _ _ k w r) ?_
    rintro _ _ w ⟨rfl, r⟩
    refine j.bind (pads _ s s' _ _ _ _ k w r) ?_
    rintro _ _ w ⟨rfl, r⟩
    refine j.bind (Still.lock (ls _ s s') P (read _ _ _) (up _ _ _) _ _ _ _ k w r) ?_
    rintro _ _ w ⟨rfl, r⟩
    exact j.bind (pads _ s s' _ _ _ _ k w r) fun _ _ _ e => j.ret ⟨e.1 ▸ rfl, e.2⟩
end
variable (F : Primitives E) (n N : ℕ) (rel : Bool) (B : Caller E)
/-- The routines of the layers keyed and gated. -/
def keyedTools : Tools (Two (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Ground.Ans) Gate.Record where
  up z := call (Sum.inr (Ground.top z))
  «seal» z := call (Sum.inr (Ground.seal z))
  toss z := call (Sum.inr (Ground.coin z))
  prf x := call (Sum.inl (Keyed.Call.eval (pair x) x rfl))
  other k x := call (Sum.inl (Keyed.Call.ask k x))
  key h := call (Sum.inl (Keyed.Call.show h))
  gate := Gate.realHost (fun e => call (Sum.inl (Keyed.Call.eval e.1 (PrfInput.gate e.1.1 e.1.2 e.2.1 e.2.2) rfl))) fun z => call (Sum.inr (Ground.mask z))
def gatedTools : Tools (Two Gate.Call.Reply Table'.Ans) Unit where
  up z := table (.top z)
  «seal» z := table (.seal z)
  toss z := table (.coin z)
  prf | .pad i j k x => part k <$> table (.pad ((k, x), i, j)) | .gate .. => pure 0 | .coins i s u x => table (.place ⟨i, s, u, x⟩)
  other k x := table (.prf k x)
  key _ := sample (unif Key)
  gate x _ := (·, ()) <$> call (Sum.inl x)
theorem key_asks {q : ℕ} (h : ∀ i, Law.Calls Call.isOra (B i) q) {o : Keyed.Call Key names → Bool} (o1 : ∀ h x k, o (.eval h x k) = false)
    (o2 : ∀ h, o (.show h) = false) : Law.Calls o ((keyed F n N rel).run B ()) q := by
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
  have := vault_costs F n N rel (w := w) (ν := Ground.law) (s₀ := Gate.Record.start) (ok := (¬ ·.bad)) ⟨0, 1, 0, 0, 0, 0, 0⟩
    (fun k _ _ _ n => k ≤ n) (fun _ _ _ z => side_free _ (Ground.top z))
    (fun P κ => plain_follows P κ (t := keyedTools) (t' := keyedTools)
      (fun _ _ _ _ _ _ => le_trans) (fun _ _ _ z => side_free _ (Ground.top z)) (fun _ _ _ z => side_free _ (Ground.seal z))
      (fun _ _ _ z => side_free _ (Ground.coin z)) (fun _ _ _ i i' k x => below _ 0 (ev (.pad i i' k x)))
      (fun _ _ _ z => below _ 0 (ev (.coins z.j z.string z.u z.x)))
      (fun _ _ _ k x _ => below (.ask k x) 1 (Bool.toNat_le _)) (fun _ s _ _ _ _ _ k w r => count_any ((gate _ s).map _) r fun a _ l => ⟨a, rfl, l⟩)
      (fun _ x k s _ w r => count_any (gate x s) r fun a _ l => ⟨a, rfl, l⟩)
      (fun v i k _ _ w r => Still.each0 le (fun a => .elim (below (.show (min i a, max i a)) 0 (sh _)) fun _ => .pure le _) k w r)
      fun _ _ _ _ _ _ r => r)
    (fun _ => le_rfl) (B := B) (K := 1 * q) fun i => (Whole.costs_of_calls (w := fun x => x.isOra.toNat) (h i) fun x => by simp).weaken
      (fun x => by unfold Rates.of; cases x.isOra <;> simp) le_rfl
  exact Law.calls_mono (this.calls fun _ => le_rfl) (by simp)

/-- The tables of both games. A pad is a part of a quadruple. -/
inductive Both | ground (z : Ground) | base (k : Key) (x : PrfInput) | own (h : Party × Party) (x : PrfInput) | name (h : Party × Party) | rest (z : Table')
abbrev Both.Ans : Both → Type
  | ground z => z.Ans | base _ x => x.Ans | own _ (.pad ..) => Pads | own _ x => x.Ans | name _ => Key | rest z => z.Ans
def Both.law : (z : Both) → PMF z.Ans
  | ground z => z.law | base _ x => x.dist | own _ (.pad ..) => unif _ | own _ (.gate i j d k) => (PrfInput.gate i j d k).dist
  | own _ (.coins i s u x) => (PrfInput.coins i s u x).dist | name _ => unif _ | rest z => z.law
instance : ∀ z : Both, Countable z.Ans
  | .ground (.top z) => Up.Sums.top_countable z
  | .ground (.seal _) | .ground (.coin _) | .ground (.mask _) | .own _ (.pad ..) | .name _ => inferInstance
  | .base _ x => prf_countable x
  | .own _ (.gate i j d k) => prf_countable (.gate i j d k)
  | .own _ (.coins i s u x) => prf_countable (.coins i s u x)
  | .rest z => table_countable z
theorem unif_fst {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α :=
  (Reprogram.unif_prod fun u : α × β => PMF.pure u.1).trans ((congrArg _ (funext fun a => PMF.bind_const _ (PMF.pure a))).trans (PMF.bind_pure _))
theorem unif_snd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.snd = unif β :=
  (Reprogram.unif_prod fun u : α × β => PMF.pure u.2).trans ((PMF.bind_const _ _).trans (PMF.bind_pure _))
theorem unif_third {α β γ δ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] [Fintype δ] [Nonempty δ] :
    (unif (α × β × γ × δ)).map (·.2.2.1) = unif γ ∧ (unif (α × β × γ × δ)).map (·.2.2.2) = unif δ := by
  have e : ((unif (α × β × γ × δ)).map Prod.snd).map Prod.snd = unif (γ × δ) := by rw [unif_snd, unif_snd]
  rw [← unif_fst (α := γ) (β := δ), ← unif_snd (α := γ) (β := δ), ← e]
  simp only [PMF.map_comp]; exact ⟨rfl, rfl⟩
theorem part_law (i j k x) : (unif Pads).map (part k) = (PrfInput.pad i j k x).dist := by
  cases k
  · exact unif_fst
  · exact (PMF.map_comp Prod.snd _ Prod.fst).symm.trans (by rw [unif_snd]; exact unif_fst)
  · exact unif_third.1
  · exact unif_third.2
def leftPart : Up.Part ((keyed F n N rel).comp (Keyed.late names PrfInput.dist)) Both.law where
  e | .inl z => .ground z | .inr (.base k x) => .base k x | .inr (.own h x) => .own h x | .inr (.name h) => .name h
  m | .inl _ | .inr (.base ..) | .inr (.name _) | .inr (.own _ (.gate ..)) | .inr (.own _ (.coins ..)) => id
    | .inr (.own _ (.pad _ _ k _)) => part k
  inj := by rintro (a | a | a | a) (b | b | b | b) h <;> cases h <;> rfl
  law := by rintro (z | _ | ⟨_, _ | _ | _⟩ | _) <;> first | exact PMF.map_id _ | exact part_law ..
def rightPart : Up.Part ((gated F n N rel).comp Gate.real) Both.law where
  e | .inl (.top z) => .ground (.top z) | .inl (.seal z) => .ground (.seal z) | .inl (.coin z) => .ground (.coin z)
    | .inl (.pad ((k, x), i, j)) => .own (i, j) (.pad i j k x) | .inl (.place ⟨i, s, u, x⟩) => .own (i, i) (.coins i s u x)
    | .inl (.prf k x) => .base k x | .inl z => .rest z
    | .inr (.inl ((i, j), d, k)) => .own (i, j) (.gate i j d k) | .inr (.inr z) => .ground (.mask z)
  m | .inl (.top _) | .inl (.seal _) | .inl (.coin _) | .inl (.pad ((_, _), _, _)) | .inl (.place ⟨_, _, _, _⟩) | .inl (.prf ..)
    | .inl (.own _) | .inl (.gate _) | .inl (.fresh _) | .inr (.inl ((_, _), _, _)) | .inr (.inr _) => id
  inj := by
    rintro ((_ | _ | _ | _ | _ | ⟨⟨_, _⟩, _, _⟩ | ⟨_, _, _, _⟩ | _ | _) | ⟨⟨_, _⟩, _, _⟩ | _)
      ((_ | _ | _ | _ | _ | ⟨⟨_, _⟩, _, _⟩ | ⟨_, _, _, _⟩ | _ | _) | ⟨⟨_, _⟩, _, _⟩ | _) h <;> cases h <;> rfl
  law := by rintro ((_ | _ | _ | _ | _ | ⟨⟨_, _⟩, _, _⟩ | ⟨_, _, _, _⟩ | _ | _) | ⟨⟨_, _⟩, _, _⟩ | _) <;> exact PMF.map_id _
/-- The host of the game with late keys, at the table g. -/
abbrev lateAt (g) := ((Keyed.late (N := Key) names PrfInput.dist).fix g).host
theorem lateAt_eval (g h x ok l) : lateAt g (.eval h x ok) l = .pure (g (.own h x), l) := Up.host_on ..
theorem lateAt_ask (g k x) {l : List _} (f : ∀ p ∈ l, ¬ (p.2 = k ∧ names p.1 x)) : lateAt g (.ask k x) l = .pure (g (.base k x), l) := by
  refine (Up.host_on ..).trans ?_
  dsimp only; split
  · rename_i p e; have := List.find?_some e; exact absurd (@of_decide_eq_true _ (_) this) (f p (List.mem_of_find?_eq_some e))
  · rfl
theorem lateAt_show (g h) {l : List _} (f : ∀ p ∈ l, p.1 ≠ h) : lateAt g (.show h) l = (unif Key).map fun u => (u, l ++ [(h, u)]) := by
  refine (Up.host_on ..).trans ?_
  dsimp only; split
  · rename_i p e; have := List.find?_some e; exact absurd (@of_decide_eq_true _ (_) this) (f p (List.mem_of_find?_eq_some e))
  · rfl
/-- Keys that are shown in one loop are uniform, and they join the list. -/
theorem shows {Z τ : Type} {V : Z → Type} {H' : (x : Q') → τ → PMF (R' x × τ)} (g₀ : (z : Z) → V z) (g) (K : Party × Party → Option Key) (t : τ) :
    ∀ {k : ℕ} (h : Fin k → Party × Party), Injective h → ∀ l : List ((Party × Party) × Key), (∀ b u, (h b, u) ∈ l → K (h b) ≠ none) →
    (simJudge (Up.beside g₀ (lateAt g)) H').J (l, t) (each k fun b => (K (h b)).elim (call (Sum.inl (Keyed.Call.show (h b)))) pure)
      (each k fun b => (K (h b)).elim (sample (unif Key)) pure) fun v v' (w : List _ × τ) => v = v' ∧ w.2 = t ∧ (∀ b u, K (h b) = some u → v b = u) ∧
        ∀ y ∈ w.1, y ∈ l ∨ ∃ b, y = (h b, v b)
  | 0, _, _, _, _ => Judge.ret _ ⟨rfl, rfl, fun b => b.elim0, fun _ u => .inl u⟩
  | k + 1, h, inj, l, hl => by
    refine Judge.bind _ (mid := fun u u' (w : List _ × τ) => u = u' ∧ w.2 = t ∧ (∀ x, K (h 0) = some x → u = x) ∧
      ∀ y ∈ w.1, y ∈ l ∨ y = (h 0, u)) ?_ ?_
    · beta_reduce
      cases e : K (h 0) with
      | some u => exact Judge.ret _ ⟨rfl, rfl, fun _ e => Option.some.inj e, fun _ u => .inl u⟩
      | none =>
        have f : ∀ y ∈ l, y.1 ≠ h 0 := fun y m c => hl 0 y.2 (c ▸ m) e
        exact sim_of (unif Key) (fun u => (u, l ++ [(h 0, u)])) (·, t) ((lawWith_call ..).trans (lateAt_show g _ f)) rfl
          fun u => ⟨rfl, rfl, nofun, fun y m => by simpa using m⟩
    · rintro u _ ⟨l', _⟩ ⟨rfl, rfl, same, sub⟩
      refine Judge.bind _ (shows g₀ g K _ (fun b => h b.succ) (inj.comp (Fin.succ_injective _)) l' fun b x m => ?_) ?_
      · exact (sub _ m).elim (hl _ x) fun c => absurd (inj (congrArg Prod.fst c)) (Fin.succ_ne_zero b)
      · rintro v _ w ⟨rfl, e, same', sub'⟩
        refine Judge.ret _ ⟨rfl, e, fun b => Fin.cases same same' b, fun y m => (sub' y m).elim (fun m => (sub y m).imp_right fun c => ⟨0, c⟩)
          fun ⟨b, c⟩ => .inr ⟨b.succ, c⟩⟩
theorem key_entry : (Keyed.late names PrfInput.dist).chance ((keyed F n N rel).run B) ≤ Gate.real.chance ((gated F n N rel).run B) := by
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (leftPart F n N rel) (rightPart F n N rel) B B fun g => (congrArg (·.worth B) (Up.fix_comp ..)).trans_le
    (le_of_le_of_eq ?_ (congrArg (·.worth B) ((Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (box_fix ..)))).symm)
  refine vault_le F n N rel _ _ _ _ (fun v s _ (w : List _ × _) => s = w.2 ∧ ∀ y ∈ w.1, v.1 y.1 = some y.2) (fun _ _ _ z => ?_)
    (fun _ s _ l t b p r => ?_) rfl rfl (fun P κ => ?_) ⟨rfl, nofun⟩ B
  · exact still_pure (g (.ground (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · refine le_of_eq_of_le ((Up.fin_on ..).trans ((avg_true _).symm.trans (avg_pure ..))) (indB_le ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← show s = t from r.1]; tauto
  have own {τ Q' : Type} {R' : Q' → Type} {H' : (x : Q') → τ → PMF (R' x × τ)} {T} (x : PrfInput) {p' : Prog Q' R' x.Ans}
      (e' : ∀ t, lawWith H' p' t = .pure ((leftPart F n N rel).pull g (.inr (.own (pair x) x)), t)) :
      (simJudge (Up.beside (fun z => (leftPart F n N rel).pull g (.inl z)) (lateAt fun z => (leftPart F n N rel).pull g (.inr z))) H').Still
        (fun _ => T) 0 (keyedTools.prf x) p' := still_pure _ (fun _ => (lawWith_call ..).trans (lateAt_eval ..)) e'
  refine plain_follows P κ (t := keyedTools) (t' := gatedTools) (o := 0) (fun _ _ _ _ _ _ _ r => r)
    (fun _ _ _ z => still_pure (g (.ground (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    (fun _ _ _ z => still_pure (g (.ground (.seal z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    (fun _ _ _ z => still_pure (g (.ground (.coin z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    (fun _ _ _ i i' k x => own (.pad i i' k x) fun _ => (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)))
    (fun _ _ _ z => own (.coins z.j z.string z.u z.x) fun _ => lawWith_call ..) ?_ ?_ ?_ ?_ fun _ _ _ _ _ _ r => r
  · rintro v s _ k x ne _ ⟨l : List ((Party × Party) × Key), t⟩ r
    have f : ∀ y ∈ l, ¬ (y.2 = k ∧ names y.1 x) := fun y m c => ne (c.2.symm ▸ c.1 ▸ r.2 y m)
    exact sim_of (.pure (g (.base k x))) (·, l) (·, t) ((lawWith_call ..).trans ((lateAt_ask _ k x f).trans (PMF.pure_map (·, l) _).symm))
      ((lawWith_call ..).trans (PMF.pure_map (·, t) _).symm) fun _ => ⟨rfl, r⟩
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
    refine Judge.mono _ (shows _ _ v.1 t _ inj l fun b u m => by rw [r.2 _ m]; nofun) ?_
    rintro K _ w ⟨rfl, e, same, sub⟩
    refine ⟨rfl, r.1.trans e.symm, fun y m => (sub y m).elim (fun m => ?_) ?_⟩
    · have := r.2 y m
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
theorem keys : Keys := fun _ F n N rel B _ _ _ q h => by
  have := keysApart Key _ _ PrfInput.Ans names PrfInput.dist ((keyed F n N rel).run B) (.counted q) (fun _ _ _ a b => a.symm.trans b)
    ((Pass.meets _ _ _ _ _).1 _ q fun _ => key_asks F n N rel B h (fun _ _ _ => rfl) fun _ => rfl)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [show Fintype.card Key = 256 ^ 32 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]; norm_num
  simp only [Gains.counted, c] at this
  rw [early, chance_comp]
  have p : (0 : ℝ) < 2 ^ 256 := pow_pos two_pos _
  generalize (2 : ℝ) ^ 256 = y at this p ⊢
  have e : (0 : ℝ) ≤ ((1 : ℕ) * q + (0 : ℕ)) * (1 / y) :=
    mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (one_div_pos.2 p).le
  refine (near_zero this (add_nonneg (chance_nonneg ..) e)).trans (add_le_add (key_entry F n N rel B) (le_of_eq ?_))
  push_cast; ring
end Graupel.Falls.Wide
