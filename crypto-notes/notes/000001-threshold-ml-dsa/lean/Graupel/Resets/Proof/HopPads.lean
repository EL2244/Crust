import Graupel.Adaptive.Whole.Proof.HopPads
import Graupel.Resets.Proof.HopWait
/-! # Graupel under copies: pads show nothing but sums -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law table_countable side_countable)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls Judge
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool) (B : Caller E) {π : Type}

/-- The dealer's draws, on the tables alone. -/
abbrev dealt : Prog Table' Table'.Ans Dealt := dealing n fun z => call (Falls.Wide.Table'.top z)
theorem dealt_calls : Law.Calls (!Falls.Wide.Table'.shared ·) (dealt n) 0 :=
  calls_add (m := 0) (calls_via (k := 0) (c := fun _ => true) (n := 3) (by
    simp only [Two.Up.start]; exact fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ _ _ _ => trivial
theorem padded_chance (s₀ : π) (good pad) : ENNReal.ofReal ((padded F n N C rel s₀ good pad).chance B) =
    avg (lazyT Table'.law (dealt n) fun _ => none) fun y => .ofReal (Game.chance (started (padded F n N C rel s₀ good pad) y.2
      (y.1.handed C) (y.1, .start, .start s₀ (.start _))) B) := by
  have : ∀ z, Countable ((padded F n N C rel s₀ good pad).V z) := table_countable
  have e : raise ((padded F n N C rel s₀ good pad).first ()) =
      (fun κ => (κ.handed C, κ, .start, .start s₀ (.start _))) <$> dealt n := by
    simp only [padded, vault, dealing, raise, Common.via_bind, via_via, via_sample, Common.via_pure, _root_.map_bind, map_pure, table, via_call]
  refine Eq.trans ?_ (congrArg _ (funext fun y => (started_chance ..).symm))
  rw [ofReal_chance, Game.play, play, e]
  exact (congrArg (· true) (lazy_bind ..)).trans ((bind_true ..).trans ((congrArg (avg · _) (lazyT_map ..)).trans (avg_map ..)))
variable (κ : Dealt)
/-- The same steps over the games on pads. -/
def boxed : Layer Handed (Call.Reply (E := E)) Output Unit (Pad.Call.Reply (pads (setting F n N C κ))) Bool :=
  vault F n N C rel Table'.law (fun z => table (.top z)) (fun _ κ' => waiting (setting F n N C κ) κ' (fun x _ => (·, ()) <$> call (Sum.inl x))
    (Toss.host coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))) (.start () (.start _))
    fun s => ¬ s.seals.clash ∧ ¬ s.coins.bad
variable (T : Tab Table'.Ans)
def from' (s : Waiting Unit (Toss.Record coins)) := started (boxed F n N C rel κ) T (κ.handed C) (κ, .start, s)
/-- The tables of a game with its own pads, among those of the layer and a box. -/
def padPart (s₀ : π) (good pad) (i s) :
    Up.Part (started (padded F n N C rel s₀ good pad) T i s) (laws Table'.law fun _ : Edge => unif Pads) where
  e | .pad z => .inr z | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
variable {T} (hT : ∀ z, T (.pad z) = none)
include hT in
theorem real_le {s : Waiting (Book (Input E)) (Toss.Record coins)} {s'} (e : s.Same s' ∧ s.coins = s'.coins ∧ s.pads = .start) :
    Game.chance (started (realPads F n N C rel) T (κ.handed C) (κ, .start, s)) B ≤ (Pad.real _).chance ((from' F n N C rel κ T s').run B) := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (padPart F n N C rel T _ _ _ _ _) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g =>
    ((fix_bottom ..).trans ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans ((started_worth ..).trans (avg_pure ..))).symm)
  refine vault_val F n N C rel bottom _ _ _ (fun _ s s' w => s.Same s' ∧ s.coins = s'.coins ∧ s.pads = w.2) ?_ ?_ κ ?_ _ _ _ _ _ _ ?_
  · exact fun _ _ _ z => side_same (Falls.Wide.Table'.top z) rfl
  rotate_right; · exact e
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
    exact Judge.mono _ (Still.toss (j := simJudge _ _) (T := fun _ (w : _ × _) => p = w.2) (fun _ _ _ _ r => r) (fun z => side_same (Falls.Wide.Table'.coin z) (congrArg (T (.coin z)).getD rfl))
      (fun a u => side_same (Falls.Wide.Table'.fresh (a, u)) (congrArg (T (.fresh (a, u))).getD rfl)) x c k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
abbrev unfolded (s : Ideal E) : Pad.State (pads (setting F n N C κ)) := ⟨s.1, s.2.1, s.2.2⟩
include hT in
theorem ideal_le {s} {s' : Waiting (Ideal E) (Toss.Record coins)} (e : s.Same s' ∧ s.coins = s'.coins ∧ s'.pads = (.start, fun _ => none, 0)) :
    (Pad.ideal _).chance ((from' F n N C rel κ T s).run B) ≤ Game.chance (started (idealPads F n N C rel) T (κ.handed C) (κ, .start, s')) B := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (ν := laws Table'.law fun _ : Edge => unif Pads) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ (padPart F n N C rel T _ _ _ _ _) B B fun g =>
    ((congrArg (·.worth B) ((Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans
      ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((fix_bottom ..).trans ((started_worth ..).trans (avg_pure ..))).symm)
  refine vault_val F n N C rel _ bottom _ _ (fun _ s s' w => s.Same s' ∧ s.coins = s'.coins ∧ w.1 = unfolded F n N C κ s'.pads)
    ?_ ?_ κ ?_ _ _ _ _ _ _ ?_
  · exact fun _ _ _ z => side_same (Falls.Wide.Table'.top z) rfl
  rotate_right; · exact ⟨e.1, e.2.1, (congrArg (unfolded F n N C κ) e.2.2).symm⟩
  · refine fun _ s s' t _ b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, show t = _ from r.2.2]; tauto
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a (a' : Ideal E × _) (w : _ × _) => a.2 = a'.2 ∧ w.1 = unfolded F n N C κ a'.1)
    (o := 0) (fun _ _ _ _ _ _ r => r) (fun _ _ z h => side_same z (by cases z <;> first | rfl | cases h)) ?_ ?_
  · rintro x k _ c p _ ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.map _ (sim_left (post := fun a b w => a = b.1 ∧ w.1 = b.2) (Judge.mono _
      (Still.padIdeal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) x _ k _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    exact still_pure (g (.inr z)) (fun _ => lawWith_call ..) fun _ => (lawWith_call ..).trans (by simp only [Up.beside, cover, hT]; rfl)
  · rintro x k _ c p _ w ⟨rfl, r⟩
    exact Judge.mono _ (Still.toss (j := simJudge _ _) (T := fun _ (w : _ × _) => w.1 = unfolded F n N C κ p) (fun _ _ _ _ r => r)
      (fun z => side_same (Falls.Wide.Table'.coin z) (congrArg (T (.coin z)).getD rfl)) (fun a u => side_same (Falls.Wide.Table'.fresh (a, u)) (congrArg (T (.fresh (a, u))).getD rfl)) x c k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
include hT in
/-- The hop from states that agree and have used no pad. -/
theorem pads_from (box : Pad.Uniform) {s : Waiting (Book (Input E)) (Toss.Record coins)} {s' : Waiting (Ideal E) (Toss.Record coins)}
    (e : s.Same s' ∧ s.coins = s'.coins ∧ s.pads = .start ∧ s'.pads = (.start, fun _ => none, 0)) :
    Game.chance (started (realPads F n N C rel) T (κ.handed C) (κ, .start, s)) B ≤
      Game.chance (started (idealPads F n N C rel) T (κ.handed C) (κ, .start, s')) B :=
  (real_le F n N C rel B κ hT (s' := ⟨s.seals, s.body, s.stream, s.gate, s.kept, (), s.coins⟩) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, e.2.2.1⟩).trans
    ((box _ _).trans (ideal_le F n N C rel B κ hT ⟨e.1, e.2.1, e.2.2.2⟩))
theorem pads' (box : Pad.Uniform) : Pads' := fun _ F n N C rel B _ _ _ => by
  beta_reduce
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), realPads, idealPads, padded_chance, padded_chance]
  refine avg_le_avg fun y h => ENNReal.ofReal_le_ofReal ?_
  have hT (z) : y.2 (.pad z) = none := lazyT_untouched _ (dealt_calls n) _ y h _ rfl
  exact pads_from F n N C rel B y.1 hT box ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
end Graupel.Resets.Wide
