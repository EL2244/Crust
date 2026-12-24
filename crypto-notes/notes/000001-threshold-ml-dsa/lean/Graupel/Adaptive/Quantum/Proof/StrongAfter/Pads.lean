import Graupel.Adaptive.Quantum.Proof.Strong.Pads
import Graupel.Adaptive.Quantum.Proof.StrongAfter.KeysTools
/-! # After influenced keys: pads show nothing but sums, for any verdict -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Adaptive.Strong (Verdict)
open Graupel.Falls.Wide (Setting Memory Dealt Table' Edge Pads Waiting pads side_countable table_countable unfolded)
open Graupel.Falls.Wide.Steady (Cache Readable waitingExtra setting)
open Graupel.Falls.Wide.Steady.Ended (closing vault_val)
open Graupel.Falls.Wide.Steady.SealHop (goes_pure)
open Graupel.Falls.Wide.Steady.PadHop (code_follows reads_agree after_goes real_step ideal_step edge_same)
open scoped ENNReal
variable {α π : Type} {E : Evaluator} (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
namespace Upper
section
variable (S : Source)
/-- The game with fresh coins and the given routines on pads, as a layer in stages. -/
def padded (s₀ : π) (good : π → Prop)
    (pad : (P : Setting E) → (x : Pad.Call (pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π))
    (peek : Setting E → Edge → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) Pads) : Game (Public engine) (Asked S E) α :=
  laden S F n N fin (fun z => Wide.table (.top z)) (fun P κ => Wide.waiting P κ (pad P) Wide.Steady.fresh)
    (fun P => waitingExtra P Wide.Steady.fresh (fun p _ => Wide.table (.coin p)) (peek P) (fun _ _ => pure) fun _ => pure)
    (.start s₀ ()) (fun s => ¬ s.seals.clash ∧ good s.pads) fun v s => pure { s with gate := { s.gate with value := v } }
def realLaden := padded F n N fin S (.start : Book (Wide.Input E)) (¬ ·.bad) (fun P => Pad.realHost (pads P) fun z => Wide.table (.pad z))
  fun P z b => if Readable P b z then Wide.table (.pad z) else pure 0
def idealLaden := padded F n N fin S ((.start, fun _ => none, 0) : Wide.Ideal E) (¬ ·.1.bad) (fun P x s =>
    (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => Wide.table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩)
  fun P z s => if Readable P s.1 z then (s.2.1 z).elim (Wide.table (.pad z)) pure else pure 0
theorem real_eq : realPads S F n N fin = realLaden F n N fin S := by
  unfold realPads Steady.realPads Steady.padded realLaden padded; exact loaded_eq ..
theorem ideal_eq : idealPads S F n N fin = idealLaden F n N fin S := by
  unfold idealPads Steady.idealPads Steady.padded idealLaden padded; exact loaded_eq ..
end
variable (W : Edge → Option Pads) (s₀ : π) (good : π → Prop)
  (pad : (P : Setting E) → (x : Pad.Call (pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π))
  (peek : Setting E → Edge → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) Pads)
/-- The last stage of the game padded. -/
def ending : Game (Public engine) (Wide.Call.Reply (E := E)) α :=
  closing F n N fin Table'.law (fun z => Wide.table (.top z))
    (fun P κ => (Wide.waiting P κ (pad P) Wide.Steady.fresh).via (ahead (written W)))
    (fun P => (waitingExtra P Wide.Steady.fresh (fun p _ => Wide.table (.coin p)) (peek P) (fun _ _ => pure) fun _ => pure).via (ahead (written W)))
    (.start s₀ ()) fun s => ¬ s.seals.clash ∧ good s.pads
/-- Its tables, among those of the layer and a box. -/
def endPart (T i s) : Up.Part (started (ending F n N fin W s₀ good pad peek) T i s) (laws Table'.law fun _ : Edge => unif Pads) where
  e | .pad z => .inr z | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
/-- The last stages of the two games. -/
abbrev realEnd := ending F n N fin W (.start : Book (Wide.Input E)) (¬ ·.bad) (fun P => Pad.realHost (pads P) fun z => Wide.table (.pad z))
  fun P z b => if Readable P b z then Wide.table (.pad z) else pure 0
abbrev idealEnd := ending F n N fin W ((.start, fun _ => none, 0) : Wide.Ideal E) (¬ ·.1.bad) (fun P x s =>
    (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => Wide.table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩)
  fun P z s => if Readable P s.1 z then (s.2.1 z).elim (Wide.table (.pad z)) pure else pure 0
variable (κ : Dealt) {T : Tab Table'.Ans} (hT : ∀ z, T (.pad z) = none) (i : Public engine) (m : Memory E) (v : Cache) (B : Adaptive.Strong.Asker E α)
include hT
theorem pad_cell {i s} (g) (z : Edge) (t) :
    lawWith (Up.beside (cover (written W) (cover T ((endPart F n N fin W s₀ good pad peek T i s).pull g))) bottom.host) (Wide.table (.pad z)) t =
      .pure ((W z).getD (g (.inr z)), t) := (lawWith_call ..).trans (by simp only [Up.beside, cover, hT, written]; rfl)
theorem real_le (s : Waiting (Book (Wide.Input E)) Unit) : Game.chance (started (realEnd F n N fin W) T i (κ, m, s, v)) B ≤
    Game.chance (started (Pad.real (pads (setting F n N κ))) W () s.pads)
      ((started (Wide.Steady.Ended.boxed F n N fin κ) T i (κ, m, s, v)).run B) := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (endPart F n N fin W _ _ _ _ T _ _) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g =>
    ((fix_bottom ..).trans ((started_worth ..).trans ((avg_pure ..).trans (Wide.Steady.Ended.under_ahead F n N fin _ _ (fun _ => rfl) ..)))).trans_le
    (le_of_le_of_eq ?_ ((congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (started_box ..)))).trans ((started_worth ..).trans (avg_pure ..))).symm)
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
    exact still_pure ((W z).getD (g (.inr z))) (pad_cell F n N fin W _ _ _ _ hT g z) fun _ => lawWith_call ..
  · rintro p _ z k ⟨u, t⟩ ⟨rfl, rfl⟩
    beta_reduce
    split_ifs with c; swap; · exact Judge.ret _ ⟨rfl, rfl, rfl⟩
    refine sim_of (.pure ((W z).getD (g (.inr z)))) (·, u) (·, p) ((pad_cell F n N fin W _ _ _ _ hT g z u).trans (PMF.pure_map (·, u) _).symm)
      ((lawWith_call ..).trans (Eq.trans ?_ (PMF.pure_map (·, p) _).symm)) fun _ => ⟨rfl, rfl, rfl⟩
    exact congrArg (fun b => PMF.pure ((W z).getD (g (.inr z)), b)) (edge_same c)
theorem ideal_le (s : Waiting (Book (Wide.Input E)) Unit) (s' : Waiting (Wide.Ideal E) Unit) (e : s.Same s' ∧ s.pads = s'.pads.1) :
    Game.chance (started (Pad.ideal (pads (setting F n N κ))) W () (unfolded F n N κ s'.pads))
      ((started (Wide.Steady.Ended.boxed F n N fin κ) T i (κ, m, s, v)).run B) ≤
      Game.chance (started (idealEnd F n N fin W) T i (κ, m, s', v)) B := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (ν := laws Table'.law fun _ : Edge => unif Pads) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    (endPart F n N fin W _ _ _ _ T _ _) B B fun g =>
    ((congrArg (·.worth B) ((Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (started_box ..)))).trans
      ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((fix_bottom ..).trans ((started_worth ..).trans
        ((avg_pure ..).trans (Wide.Steady.Ended.under_ahead F n N fin _ _ (fun _ => rfl) ..)))).symm)
  refine vault_val F n N fin _ bottom _ _ (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads.1 ∧ w.1 = unfolded F n N κ s'.pads) ?_ ?_ κ
    (code_follows _ (j := simJudge _ _) (Low := fun p (p' : Wide.Ideal E) (w : _ × _) => p = p'.1 ∧ w.1 = unfolded F n N κ p') ?cells κ ?_)
    (reads_agree _ (j := simJudge _ _) (Low := fun p (p' : Wide.Ideal E) (w : _ × _) => p = p'.1 ∧ w.1 = unfolded F n N κ p') ?cells ?_)
    (fun _ _ => goes_pure)
    (after_goes _ (j := simJudge _ _) (Low := fun p (p' : Wide.Ideal E) (w : _ × _) => p = p'.1 ∧ w.1 = unfolded F n N κ p') ?cells)
    _ _ _ _ _ _ _ ⟨e.1, e.2, rfl⟩
  case cells => exact fun _ _ z h => side_same z (by cases z <;> first | rfl | exact absurd rfl (h _))
  · exact fun _ z => side_same (Table'.top z) rfl
  · refine fun _ s s' t _ b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, show t = _ from r.2.2]; tauto
  · rintro x _ p ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.map _ (sim_left (post := fun a b w => a = b.1 ∧ b.2.book = x.step _ p.1 ∧ w.1 = b.2) (Judge.mono _ (leaves_post
      (Still.padIdeal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) x _ 0 _ trivial) (ideal_step _ x _))
      fun _ _ _ e => ⟨e.2.1 ▸ rfl, e.2.1 ▸ e.1, e.2.1 ▸ rfl⟩)) fun _ _ _ e => ⟨e.1, e.2.1.symm, e.2.2⟩
    exact still_pure ((W z).getD (g (.inr z))) (fun _ => lawWith_call ..) (pad_cell F n N fin W _ _ _ _ hT g z)
  · rintro _ p z k ⟨t, u⟩ ⟨rfl, rfl⟩
    beta_reduce
    split_ifs with c; swap; · exact Judge.ret _ ⟨rfl, rfl, rfl⟩
    have same : (unfolded F n N κ p) = { unfolded F n N κ p with
        book := p.1.edge (Wide.Input.name (setting F n N κ)) Wide.Input.set z.1 z.2.1 z.2.2 } := by rw [edge_same c]
    refine sim_of (.pure ((p.2.1 z).getD ((W z).getD (g (.inr z))))) (·, unfolded F n N κ p) (·, u)
      ((lawWith_call ..).trans (Eq.trans ?_ (PMF.pure_map (·, unfolded F n N κ p) _).symm))
      (Eq.trans ?_ (PMF.pure_map (·, u) _).symm) fun _ => ⟨rfl, rfl, rfl⟩
    · show fixed _ (_ <$> (p.2.1 z).elim _ _) = _
      cases p.2.1 z <;> exact congrArg (fun s => PMF.pure (_, s)) same.symm
    · cases p.2.1 z; exacts [pad_cell F n N fin W _ _ _ _ hT g z u, rfl]
omit i v B in
theorem ending_le (v : Cache) {C : Finset Party} (sup : ∀ z, (W z).isSome → z.2.1 ∈ C ∨ z.2.2 ∈ C) {s : Waiting (Book (Wide.Input E)) Unit}
    {s' : Waiting (Wide.Ideal E) Unit} (e : s.Same s' ∧ s.pads = (fresh C).book ∧ s'.pads = ((fresh C).book, fun _ => none, 0)) (p) :
    let L := realEnd F n N fin W; let L' := idealEnd F n N fin W
    rest (drawing Table'.law) (fun b _ => indB b) L.host L.last p (κ, m, s, v) T ≤
      rest (drawing Table'.law) (fun b _ => indB b) L'.host L'.last p (κ, m, s', v) T := by
  let i := κ.1.table.toPublic
  have ends {π : Type} (s₀ : π) (good pad peek) (s) : rest (drawing Table'.law) (fun b _ => indB b) (ending F n N fin W s₀ good pad peek).host
      (ending F n N fin W s₀ good pad peek).last p (κ, m, s, v) T =
      .ofReal (Game.chance (started (ending F n N fin W s₀ good pad peek) T i (κ, m, s, v)) fun _ => p) :=
    have : ∀ z, Countable ((ending F n N fin W s₀ good pad peek).V z) := table_countable
    ((started_chance (ending F n N fin W s₀ good pad peek) T i (κ, m, s, v) fun _ => p).trans (lazy_rest Table'.law
      (ending F n N fin W s₀ good pad peek).host (ending F n N fin W s₀ good pad peek).last p (κ, m, s, v) T)).symm
  refine (ends ..).trans_le (le_of_le_of_eq (ENNReal.ofReal_le_ofReal ?_) (ends ..).symm)
  refine (real_le F n N fin W κ hT i m v _ s).trans (le_trans ?_ (ideal_le F n N fin W κ hT i m v _ s s' ⟨e.1, by rw [e.2.1, e.2.2]⟩))
  have := uniform_from (pads (setting F n N κ)) C W sup ((started (Wide.Steady.Ended.boxed F n N fin κ) T i (κ, m, s, v)).run fun _ => p)
  rw [e.2.2]; nth_rewrite 1 [e.2.1]
  exact this
omit hT
theorem rest_ending (h : Digest × (Edge → Option Pads)) (p) (s : Dealt × Memory E × Waiting π Unit × Cache) (T) :
    let L (h : Digest × (Edge → Option Pads)) := ending (named F h.1) n N fin h.2 s₀ good pad peek
    rest (σ := (Digest × (Edge → Option Pads)) × Dealt × Memory E × Waiting π Unit × Cache) (drawing Table'.law) (fun b _ => indB b)
      (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2) (fun o s => (L s.1).last o s.2) p (h, s) T =
      rest (drawing Table'.law) (fun b _ => indB b) (L h).host (L h).last p s T :=
  rest_kept (σ := Dealt × Memory E × Waiting π Unit × Cache) _ _
    (fun h : Digest × (Edge → Option Pads) => (ending (named F h.1) n N fin h.2 s₀ good pad peek).host)
    (fun h : Digest × (Edge → Option Pads) => (ending (named F h.1) n N fin h.2 s₀ good pad peek).last) h p s T
end Upper
open Steady.PadHop (Blank) in
attribute [local irreducible] Tamper.Change.passes padsAt valuesAt in
theorem padding : Padding := fun S E F n N α fin B n1 _ _ _ => by
  beta_reduce
  rw [Upper.real_eq, Upper.ideal_eq]
  let H := drawing Table'.law; let j := simJudge H H
  have ls : ∀ (k k' : ℕ) (w : j.W), k ≤ k' → Level w → Level w := fun _ _ _ _ r => r
  let L := Upper.realLaden F n N fin S; let L' := Upper.idealLaden F n N fin S
  let Pre (a : Dealt × Memory E × Waiting (Book (Wide.Input E)) Unit) (b : Dealt × Memory E × Waiting (Wide.Ideal E) Unit) (w : j.W) :=
    ∃ κ C s s', #C < n ∧ a = (κ, fresh C, s) ∧ b = (κ, fresh C, s') ∧ s.Same s' ∧ Blank (E := E) C s.pads s'.pads w
  have form (Γ : Game (Public engine) (Asked S E) α) : ENNReal.ofReal (Γ.chance B) = avg (lawWith (drawing Γ.ν) (Γ.first ()) fun _ => none)
      fun r => rest (drawing Γ.ν) (fun b _ => indB b) Γ.host Γ.last (B r.1.1) r.1.2 r.2 := by
    rw [ofReal_chance, Game.play, play, lazy_bind, bind_true, lawWith_drawing]
    exact congrArg _ (funext fun r => lazy_rest ..)
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), form, form]
  have first : j.J (fun _ => none, fun _ => none) (L.first ()) (L'.first ()) fun a b w =>
      ∃ t t', a = (b.1, .inl (false, t)) ∧ b.2 = .inl (false, t') ∧ Pre t t' w := by
    have s := Still.start (j := j) ls (fun z => still_cell (.top z) rfl) 0 (fun _ => none, fun _ => none) ⟨rfl, fun _ => rfl⟩
    refine j.map (j.map (j.bind s (post := fun a b w => a.1 = b.1 ∧ Pre a.2 b.2 w) ?_) (post := fun a b w => a.1 = b.1 ∧ Pre a.2 b.2 w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j.draw _ fun a _ => j.ret ⟨rfl, _, ∅, _, _, n1, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, r⟩
    · exact fun _ _ _ r => ⟨congrArg blank r.1, r.2⟩
    · rintro ⟨_, t⟩ ⟨_, t'⟩ w ⟨rfl, r⟩; exact ⟨t, t', rfl, rfl, r⟩
  refine first _ _ ?_
  rintro ⟨_, T⟩ ⟨⟨i, _⟩, T'⟩ ⟨t, t', rfl, rfl, r⟩
  refine rest_staged H _ Pre (fun _ => rfl) ?_ ?_ ?_ _ _ _ _ _ _ r
  · rintro x _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    refine j.map ((Steady.PadHop.early κ ⟨F, n, N, .above κ.1.table⟩).serve _ (k := 0) x few r) ?_
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ w ⟨u, C', few, rfl, rfl, r⟩
    exact ⟨u, κ, C', _, _, few, rfl, rfl, r⟩
  · rintro c _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    exact j.draw _ fun y _ => j.ret ⟨rfl, _, C, s, s', few, rfl, rfl, r⟩
  rintro d _ _ w ⟨κ, C, s, s', few, rfl, rfl, same, p1, p2, r⟩
  refine j.map (j.bind (sim_leaves (leaves_padsAt (picked d C)) (still_padsAt (picked d C) 0 w r))
    (post := fun a a' w => a.1 = a'.1 ∧ a.2.2 = a'.2.2 ∧ (∀ z, (a.1 z).isSome → (picked d C z.2).isSome) ∧
    a.2.1.Same a'.2.1 ∧ Blank C a.2.1.pads a'.2.1.pads w) ?_) ?_
  · rintro W _ w ⟨sup, rfl, r⟩
    refine j.bind (still_valuesAt (picked d C) 0 w r) ?_
    rintro v _ w ⟨rfl, r⟩
    exact j.ret ⟨rfl, rfl, sup, ⟨same.1, same.2.1, same.2.2.1, by rw [same.2.2.2.1], same.2.2.2.2⟩, p1, p2, r⟩
  rintro ⟨W, s, v⟩ ⟨W', s', v'⟩ ⟨T, T'⟩ ⟨e, e'', sup, same, p1, p2, e', hT⟩ u
  obtain rfl : W = W' := e
  obtain rfl : v = v' := e''
  obtain rfl : T = T' := e'
  refine ⟨u, fun p => ?_⟩
  let h := handle F n N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares); let m : Memory E := fresh C (picked d C)
  have sup' (z) (u : (W z).isSome) : z.2.1 ∈ C ∨ z.2.2 ∈ C := by
    have := sup z u
    unfold picked at this; split_ifs at this with e
    · cases this
    · tauto
  have key := Upper.ending_le (named F h) n N fin W κ' hT m v sup' ⟨same, p1, p2⟩ p
  have key := ((Upper.rest_ending F n N fin _ _ _ _ (h, W) p (κ', m, s, v) T).trans_le key).trans_eq
    (Upper.rest_ending F n N fin _ _ _ _ (h, W) p (κ', m, s', v) T).symm
  exact key
end Graupel.Adaptive.After.Strong
