import Graupel.Adaptive.Whole.Proof.HopWait
/-! # Pads show nothing but sums -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool) (B : Caller E) {π : Type}

/-- The dealer's draws. -/
def dealing : Prog Table' Table'.Ans Dealt := do
  let κ ← (Two.Up.start engine).via fun z => call (Table'.top z); let a ← sample (unif (Fin (n - 1) → RQ))
  pure (κ, shares n (ringElement κ.x') a)
theorem dealing_calls : Law.Calls (!Table'.shared ·) (dealing n) 0 :=
  calls_add (m := 0) (calls_via (k := 0) (c := fun _ => true) (n := 3) (by
    simp only [Two.Up.start]; exact fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ _ => trivial
theorem padded_chance (s₀ : π) (good pad) : ENNReal.ofReal ((padded F n N rel s₀ good pad).chance B) =
    avg (lazyT Table'.law (dealing n) fun _ => none) fun y => .ofReal (Game.chance (started (padded F n N rel s₀ good pad) y.2
      y.1.1.table.toPublic (y.1, .start, .start s₀ (.start _))) B) := by
  have : ∀ z, Countable ((padded F n N rel s₀ good pad).V z) := table_countable
  have e : raise ((padded F n N rel s₀ good pad).first ()) =
      (fun κ => (κ.1.table.toPublic, κ, .start, .start s₀ (.start _))) <$> dealing n := by
    simp only [padded, vault, dealing, raise, Common.via_bind, via_via, via_sample, Common.via_pure, _root_.map_bind, map_pure, table, via_call]
  refine Eq.trans ?_ (congrArg _ (funext fun y => (started_chance ..).symm))
  rw [ofReal_chance, Game.play, play, e]
  exact (congrArg (· true) (lazy_bind ..)).trans ((bind_true ..).trans ((congrArg (avg · _) (lazyT_map ..)).trans (avg_map ..)))
variable (κ : Dealt)
/-- The setting for the keys κ. -/
abbrev setting : Setting E := ⟨F, n, N, .above κ.1.table⟩
/-- The same steps over the games on pads. -/
def boxed : Layer (Public engine) (Call.Reply (E := E)) Output Unit (Pad.Call.Reply (pads (setting F n N κ))) Bool :=
  vault F n N rel Table'.law (fun z => table (.top z)) (fun _ κ' => waiting (setting F n N κ) κ' (fun x _ => (·, ()) <$> call (Sum.inl x))
    (Toss.host coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))) (.start () (.start _))
    fun s => ¬ s.seals.clash ∧ ¬ s.coins.bad
variable (T : Tab Table'.Ans)
def from' := started (boxed F n N rel κ) T κ.1.table.toPublic (κ, .start, .start () (.start _))
/-- The tables of a game with its own pads, among those of the layer and a box. -/
def padPart (s₀ : π) (good pad) (i s) :
    Up.Part (started (padded F n N rel s₀ good pad) T i s) (laws Table'.law fun _ : Edge => unif Pads) where
  e | .pad z => .inr z | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
variable {T} (hT : ∀ z, T (.pad z) = none)
theorem side_countable : ∀ z : Table' ⊕ Edge, Countable (Two Table'.Ans (fun _ => Pads) z)
  | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Pads)
include hT in
theorem real_le : Game.chance (started (realPads F n N rel) T κ.1.table.toPublic (κ, .start, .start .start (.start _))) B ≤
    (Pad.real _).chance ((from' F n N rel κ T).run B) := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (padPart F n N rel T _ _ _ _ _) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g =>
    ((fix_bottom ..).trans ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans ((started_worth ..).trans (avg_pure ..))).symm)
  refine vault_val F n N rel bottom _ _ _ (fun _ s s' w => s.Same s' ∧ s.coins = s'.coins ∧ s.pads = w.2) ?_ ?_ κ ?_ _ _ _ _ _ _ ?_
  · exact fun _ _ _ z => side_same (Table'.top z) rfl
  rotate_right; · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine fun _ s s' _ t b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, ← show _ = t from r.2.2]; tauto
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a a' (w : _ × _) => a.2 = a'.2 ∧ a.1 = w.2) (o := 0) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z h => side_same z (by cases z <;> first | rfl | cases h)) ?_ ?_
  · rintro x k p c _ _ ⟨u, t⟩ ⟨rfl, rfl⟩
    refine Judge.mapR _ (sim_right (post := fun a b w => a.1 = b ∧ a.2 = w.2) (Judge.mono _
      (Still.padReal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) x p k _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    exact still_pure (g (.inr z)) (fun _ => (lawWith_call ..).trans (by simp only [Up.beside, cover, hT]; rfl)) fun _ => lawWith_call ..
  · rintro x k p c _ _ w ⟨rfl, r⟩
    exact Judge.mono _ (Still.toss (j := simJudge _ _) (T := fun _ (w : _ × _) => p = w.2) (fun _ _ _ _ r => r) (fun z => side_same (Table'.coin z) (congrArg (T (.coin z)).getD rfl))
      (fun a u => side_same (Table'.fresh (a, u)) (congrArg (T (.fresh (a, u))).getD rfl)) x c k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
abbrev unfolded (s : Ideal E) : Pad.State (pads (setting F n N κ)) := ⟨s.1, s.2.1, s.2.2⟩
include hT in
theorem ideal_le : (Pad.ideal _).chance ((from' F n N rel κ T).run B) ≤
    Game.chance (started (idealPads F n N rel) T κ.1.table.toPublic (κ, .start, .start (.start, fun _ => none, 0) (.start _))) B := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (ν := laws Table'.law fun _ : Edge => unif Pads) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ (padPart F n N rel T _ _ _ _ _) B B fun g =>
    ((congrArg (·.worth B) ((Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans
      ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((fix_bottom ..).trans ((started_worth ..).trans (avg_pure ..))).symm)
  refine vault_val F n N rel _ bottom _ _ (fun _ s s' w => s.Same s' ∧ s.coins = s'.coins ∧ w.1 = unfolded F n N κ s'.pads)
    ?_ ?_ κ ?_ _ _ _ _ _ _ ?_
  · exact fun _ _ _ z => side_same (Table'.top z) rfl
  rotate_right; · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine fun _ s s' t _ b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, show t = _ from r.2.2]; tauto
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a (a' : Ideal E × _) (w : _ × _) => a.2 = a'.2 ∧ w.1 = unfolded F n N κ a'.1)
    (o := 0) (fun _ _ _ _ _ _ r => r) (fun _ _ z h => side_same z (by cases z <;> first | rfl | cases h)) ?_ ?_
  · rintro x k _ c p _ ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.map _ (sim_left (post := fun a b w => a = b.1 ∧ w.1 = b.2) (Judge.mono _
      (Still.padIdeal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) x _ k _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    exact still_pure (g (.inr z)) (fun _ => lawWith_call ..) fun _ => (lawWith_call ..).trans (by simp only [Up.beside, cover, hT]; rfl)
  · rintro x k _ c p _ w ⟨rfl, r⟩
    exact Judge.mono _ (Still.toss (j := simJudge _ _) (T := fun _ (w : _ × _) => w.1 = unfolded F n N κ p) (fun _ _ _ _ r => r)
      (fun z => side_same (Table'.coin z) (congrArg (T (.coin z)).getD rfl)) (fun a u => side_same (Table'.fresh (a, u)) (congrArg (T (.fresh (a, u))).getD rfl)) x c k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
theorem pads' (box : Pad.Uniform) : Pads' := fun _ F n N rel B _ _ _ => by
  beta_reduce
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), realPads, idealPads, padded_chance, padded_chance]
  refine avg_le_avg fun y h => ENNReal.ofReal_le_ofReal ?_
  have hT (z) : y.2 (.pad z) = none := lazyT_untouched _ (dealing_calls n) _ y h _ rfl
  exact (real_le F n N rel B y.1 hT).trans ((box _ _).trans (ideal_le F n N rel B y.1 hT))
end Graupel.Falls.Wide
