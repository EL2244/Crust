import Graupel.Adaptive.Quantum.Proof.Strong.KeysTools
/-! # Pads show nothing but sums, for any verdict -/
noncomputable section
namespace Graupel.Falls.Wide.Steady.Ended
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open Common (Game Layer Nothing)
open Graupel.Adaptive.Strong (Verdict Asker)
open SealHop (goes_pure)
open PadHop (code_follows reads_agree after_goes real_step ideal_step edge_same)
open scoped ENNReal
variable {α π : Type} {E : Evaluator} (F : Primitives E) (n N : ℕ) (fin : Verdict E α) (B : Asker E α)
/-- The game with fresh coins and the given routines on pads, with the verdict fin. -/
def padded (s₀ : π) (good : π → Prop)
    (pad : (P : Setting E) → (x : Pad.Call (pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π))
    (peek : Setting E → Edge → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) Pads) : Game (Public engine) (Call.Reply (E := E)) α :=
  closing F n N fin Table'.law (fun z => table (.top z)) (fun P κ => waiting P κ (pad P) fresh)
    (fun P => waitingExtra P fresh (fun p _ => table (.coin p)) (peek P) (fun _ _ => pure) fun _ => pure)
    (.start s₀ ()) fun s => ¬ s.seals.clash ∧ good s.pads
def realPads := padded F n N fin (.start : Book (Input E)) (¬ ·.bad) (fun P => Pad.realHost (pads P) fun z => table (.pad z))
  fun P z b => if Readable P b z then table (.pad z) else pure 0
def idealPads := padded F n N fin ((.start, fun _ => none, 0) : Ideal E) (¬ ·.1.bad) (fun P x s =>
    (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩)
  fun P z s => if Readable P s.1 z then (s.2.1 z).elim (table (.pad z)) pure else pure 0
theorem real_eq : Strong.realPads F n N fin = realPads F n N fin := by
  unfold Strong.realPads Steady.realPads Steady.padded realPads padded; rfl
theorem ideal_eq : Strong.idealPads F n N fin = idealPads F n N fin := by
  unfold Strong.idealPads Steady.idealPads Steady.padded idealPads padded; rfl
theorem padded_chance (s₀ : π) (good pad peek) : ENNReal.ofReal ((padded F n N fin s₀ good pad peek).chance B) =
    avg (lazyT Table'.law (dealing n) fun _ => none) fun y => .ofReal (Game.chance (started (padded F n N fin s₀ good pad peek) y.2
      y.1.1.table.toPublic (y.1, .start, .start s₀ (), 0)) B) := by
  have : ∀ z, Countable ((padded F n N fin s₀ good pad peek).V z) := table_countable
  have e : raise ((padded F n N fin s₀ good pad peek).first ()) =
      (fun κ => (κ.1.table.toPublic, κ, .start, .start s₀ (), 0)) <$> dealing n := by
    simp only [padded, closing, Strong.ended, Release.relast, vault, Wide.vault, dealing, raise, Common.via_bind, via_via, via_sample, Common.via_pure, _root_.map_bind, map_pure,
      table, via_call]
  refine Eq.trans ?_ (congrArg _ (funext fun y => (started_chance ..).symm))
  rw [ofReal_chance, Game.play, play, e]
  exact (congrArg (· true) (lazy_bind ..)).trans ((bind_true ..).trans ((congrArg (avg · _) (lazyT_map ..)).trans (avg_map ..)))
variable (κ : Dealt)
/-- The same steps over the games on pads. The layer keeps a copy of the record, and it reads a pad at an oracle call only
if the record allows the read. -/
def boxed : Layer (Public engine) (Call.Reply (E := E)) α Unit (Pad.Call.Reply (pads (setting F n N κ))) Bool :=
  closing F n N fin Table'.law (fun z => table (.top z))
    (fun _ κ' => waiting (setting F n N κ) κ' (fun x b => (·, x.step _ b) <$> call (Sum.inl x)) fresh)
    (fun _ => waitingExtra (setting F n N κ) fresh (fun p _ => table (.coin p)) (fun z b => if Readable (setting F n N κ) b z then
      call (Sum.inl (Pad.Call.edge (S := pads (setting F n N κ)) z.1 z.2.1 z.2.2)) else pure 0) (fun _ _ => pure) fun _ => pure)
    (.start .start ()) fun s => ¬ s.seals.clash
variable (T : Tab Table'.Ans)
def from' := started (boxed F n N fin κ) T κ.1.table.toPublic (κ, .start, .start .start (), 0)
/-- The tables of a game with its own pads, among those of the layer and a box. -/
def padPart (s₀ : π) (good pad peek) (i s) :
    Up.Part (started (padded F n N fin s₀ good pad peek) T i s) (laws Table'.law fun _ : Edge => unif Pads) where
  e | .pad z => .inr z | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
variable {T} (hT : ∀ z, T (.pad z) = none)
include hT in
theorem pad_cell {s₀ : π} {good pad peek i s} (g) (z : Edge) (t) :
    lawWith (Up.beside (cover T ((padPart F n N fin T s₀ good pad peek i s).pull g)) bottom.host) (table (.pad z)) t = .pure (g (.inr z), t) :=
  (lawWith_call ..).trans (by simp only [Up.beside, cover, hT]; rfl)
include hT in
theorem real_le : Game.chance (started (realPads F n N fin) T κ.1.table.toPublic (κ, .start, .start .start (), 0)) B ≤
    (Pad.real _).chance ((from' F n N fin κ T).run B) := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (padPart F n N fin T _ _ _ _ _ _) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g =>
    ((fix_bottom ..).trans ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans ((started_worth ..).trans (avg_pure ..))).symm)
  refine vault_val F n N fin bottom _ _ _ (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ s.pads = w.2) ?_ ?_ κ
    (code_follows _ (j := simJudge _ _) (Low := fun p p' (w : _ × _) => p = p' ∧ p = w.2) ?cells κ ?_)
    (reads_agree _ (j := simJudge _ _) (Low := fun p p' (w : _ × _) => p = p' ∧ p = w.2) ?cells ?_) (fun _ _ => goes_pure)
    (after_goes _ (j := simJudge _ _) (Low := fun p p' (w : _ × _) => p = p' ∧ p = w.2) ?cells) _ _ _ _ _ _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  case cells => exact fun _ _ z h => side_same z (by cases z <;> first | rfl | exact absurd rfl (h _))
  · exact fun _ z => side_same (Table'.top z) rfl
  · refine fun _ s s' _ t b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← show _ = t from r.2.2]; tauto
  · rintro x p _ ⟨u, t⟩ ⟨rfl, rfl⟩
    refine Judge.mapR _ (sim_right (post := fun a b w => a.1 = b ∧ a.2 = x.step _ p ∧ a.2 = w.2) (Judge.mono _ (leaves_post
      (Still.padReal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) x p 0 _ trivial) (real_step _ x p))
      fun _ _ _ e => ⟨e.2.1 ▸ rfl, e.1, e.2.1 ▸ rfl⟩)) fun _ _ _ e => e
    exact still_pure (g (.inr z)) (pad_cell F n N fin hT g z) fun _ => lawWith_call ..
  · rintro p _ z k ⟨u, t⟩ ⟨rfl, rfl⟩
    beta_reduce
    split_ifs with c; swap; · exact Judge.ret _ ⟨rfl, rfl, rfl⟩
    refine sim_of (.pure (g (.inr z))) (·, u) (·, p) ((pad_cell F n N fin hT g z u).trans (PMF.pure_map (·, u) _).symm)
      ((lawWith_call ..).trans (Eq.trans ?_ (PMF.pure_map (·, p) _).symm)) fun _ => ⟨rfl, rfl, rfl⟩
    exact congrArg (fun b => PMF.pure (g (.inr z), b)) (edge_same c)
include hT in
theorem ideal_le : (Pad.ideal _).chance ((from' F n N fin κ T).run B) ≤
    Game.chance (started (idealPads F n N fin) T κ.1.table.toPublic (κ, .start, .start (.start, fun _ => none, 0) (), 0)) B := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (ν := laws Table'.law fun _ : Edge => unif Pads) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    (padPart F n N fin T _ _ _ _ _ _) B B fun g =>
    ((congrArg (·.worth B) ((Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans
      ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((fix_bottom ..).trans ((started_worth ..).trans (avg_pure ..))).symm)
  refine vault_val F n N fin _ bottom _ _ (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads.1 ∧ w.1 = unfolded F n N κ s'.pads) ?_ ?_ κ
    (code_follows _ (j := simJudge _ _) (Low := fun p (p' : Ideal E) (w : _ × _) => p = p'.1 ∧ w.1 = unfolded F n N κ p') ?cells κ ?_)
    (reads_agree _ (j := simJudge _ _) (Low := fun p (p' : Ideal E) (w : _ × _) => p = p'.1 ∧ w.1 = unfolded F n N κ p') ?cells ?_)
    (fun _ _ => goes_pure)
    (after_goes _ (j := simJudge _ _) (Low := fun p (p' : Ideal E) (w : _ × _) => p = p'.1 ∧ w.1 = unfolded F n N κ p') ?cells) _ _ _ _ _ _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  case cells => exact fun _ _ z h => side_same z (by cases z <;> first | rfl | exact absurd rfl (h _))
  · exact fun _ z => side_same (Table'.top z) rfl
  · refine fun _ s s' t _ b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, show t = _ from r.2.2]; tauto
  · rintro x _ p ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.map _ (sim_left (post := fun a b w => a = b.1 ∧ b.2.book = x.step _ p.1 ∧ w.1 = b.2) (Judge.mono _ (leaves_post
      (Still.padIdeal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) x _ 0 _ trivial) (ideal_step _ x _))
      fun _ _ _ e => ⟨e.2.1 ▸ rfl, e.2.1 ▸ e.1, e.2.1 ▸ rfl⟩)) fun _ _ _ e => ⟨e.1, e.2.1.symm, e.2.2⟩
    exact still_pure (g (.inr z)) (fun _ => lawWith_call ..) (pad_cell F n N fin hT g z)
  · rintro _ p z k ⟨t, u⟩ ⟨rfl, rfl⟩
    beta_reduce
    split_ifs with c; swap; · exact Judge.ret _ ⟨rfl, rfl, rfl⟩
    have same : (unfolded F n N κ p) = { unfolded F n N κ p with book := p.1.edge (Input.name (setting F n N κ)) Input.set z.1 z.2.1 z.2.2 } := by
      rw [edge_same c]
    refine sim_of (.pure ((p.2.1 z).getD (g (.inr z)))) (·, unfolded F n N κ p) (·, u)
      ((lawWith_call ..).trans (Eq.trans ?_ (PMF.pure_map (·, unfolded F n N κ p) _).symm))
      (Eq.trans ?_ (PMF.pure_map (·, u) _).symm) fun _ => ⟨rfl, rfl, rfl⟩
    · show fixed _ (_ <$> (p.2.1 z).elim _ _) = _
      cases p.2.1 z <;> exact congrArg (fun s => PMF.pure (_, s)) same.symm
    · cases p.2.1 z; exacts [pad_cell F n N fin hT g z u, rfl]
end Graupel.Falls.Wide.Steady.Ended
namespace Graupel.Adaptive.Strong
open Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
theorem padding : Padding := fun _ F n N _ fin B _ _ _ _ => by
  beta_reduce
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), Wide.Steady.Ended.real_eq, Wide.Steady.Ended.ideal_eq,
    Wide.Steady.Ended.realPads, Wide.Steady.Ended.idealPads,
    Wide.Steady.Ended.padded_chance, Wide.Steady.Ended.padded_chance]
  refine avg_le_avg fun y h => ENNReal.ofReal_le_ofReal ?_
  have hT (z) : y.2 (.pad z) = none := lazyT_untouched _ (dealing_calls n) _ y h _ rfl
  exact (Wide.Steady.Ended.real_le F n N fin B y.1 hT).trans ((Pad.uniform _ _).trans (Wide.Steady.Ended.ideal_le F n N fin B y.1 hT))
end Graupel.Adaptive.Strong
