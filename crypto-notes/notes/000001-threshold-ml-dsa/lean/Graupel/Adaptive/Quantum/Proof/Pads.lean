import Graupel.Adaptive.Quantum.Proof.Seals
/-! # Pads show nothing but sums, under the rules with steady oracle calls -/
noncomputable section
namespace Graupel.Falls.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open scoped ENNReal
open SealHop (goes_pure)
variable {Q Q' σ σ' π π' : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}
namespace PadHop

/-! ## Two layers from a later start -/
section
open Proof.Up
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (F : Primitives E) (n N : ℕ) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code : Setting E → Dealt → Code (Two R V) E σ}
  {extra : Setting E → Extra (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)} {code' : Setting E → Dealt → Code (Two R' V') E σ'}
  {extra' : Setting E → Extra (Two R' V') E σ'} {s₀' : σ'} {ok' : σ' → Prop}
theorem vault_val (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
    (Rel : View → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ (T : M.σ × M'.σ → Prop) z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => T) 0 (up z) (up' z))
    (fin : ∀ v s s' t t' (b : Bool) (p : Prop), Rel v s s' (t, t') → M.fin (b && decide (p ∧ ok s)) t ≤ M'.fin (b && decide (p ∧ ok' s')) t')
    (κ : Dealt) (follows : Follows (simJudge (beside g M.host) (beside g' M'.host)) (code (setting F n N κ) κ) (code' (setting F n N κ) κ)
      (fun _ => Rel) .zero)
    (reads : ∀ (m : Memory E) s s' v, Agree (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel m.view s s') 0
      ((extra (setting F n N κ)).reads m s v) ((extra' (setting F n N κ)).reads m s' v) m.keys)
    (before : ∀ x m, Goes (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel) (Memory.view m) 0
      ((extra (setting F n N κ)).before x m) ((extra' (setting F n N κ)).before x m))
    (after : ∀ x m, Goes (simJudge (beside g M.host) (beside g' M'.host)) (fun _ => Rel) (Memory.view m) 0
      ((extra (setting F n N κ)).after x m) ((extra' (setting F n N κ)).after x m))
    (p) (m : Memory E) (s s' v t t') (r : Rel m.view s s' (t, t')) :
    val (M.under (vault F n N rel ν up code extra s₀ ok) g).host (M.under (vault F n N rel ν up code extra s₀ ok) g).fin p ((κ, m, s, v), t) ≤
    val (M'.under (vault F n N rel ν' up' code' extra' s₀' ok') g').host (M'.under (vault F n N rel ν' up' code' extra' s₀' ok') g').fin p
      ((κ, m, s', v), t') := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault F n N rel ν up code extra s₀ ok; let L' := vault F n N rel ν' up' code' extra' s₀' ok'
  let Both (a : L.σ) (b : L'.σ) (w : M.σ × M'.σ) : Prop := ∃ m s s' v, a = (κ, m, s, v) ∧ b = (κ, m, s', v) ∧ Rel m.view s s' w
  have last (o a b w) (r : Both a b w) : j.J w (L.last o a) (L'.last o b) fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2 := by
    obtain ⟨m, s, s', v, rfl, rfl, r⟩ := r
    have u := Judge.Still.forges (j := j) (T := fun _ => Rel m.view s s') (fun _ _ _ _ r => r) (ups _) κ.1.table o
      (if rel then m.freed else m.mus) 0 w r
    refine j.map u ?_
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    simpa only [and_assoc] using fin _ s s' t t' b (¬ m.bad ∧ ¬ m.book.bad) r
  have host (x a b w) (r : Both a b w) : j.J w (L.host x a) (L'.host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨m, s, s', v, rfl, rfl, r⟩ := r
    refine j.map (mid := Next (fun _ => Rel) 0) ?_ fun a b _ r =>
      ⟨r.1, a.2.1, a.2.2.1, b.2.2.1, a.2.2.2, rfl, by rw [r.2.1, r.2.2.1], r.2.2.2⟩
    by_cases hx : x.isOra
    · cases x <;> try cases hx
      exact j.map ((reads m s s' v).oracle _ m (fun _ _ _ _ r => r) _ 0 w r) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
    · rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
      exact message_follows follows follows.value x (before x) (after x) m 0 s s' v w r
  exact val_le_rel (h := (M.under L g).host) (fin := (M.under L g).fin) (h' := (M'.under L' g').host) (fin' := (M'.under L' g').fin)
    (fun a b => Both a.1 b.1 (a.2, b.2)) (fun o a b r => last o a.1 b.1 _ r (fun a => M.fin a.1 a.2) (fun a => M'.fin a.1 a.2) fun _ _ l => l)
    (fun x a b G G' r l => (avg_under M L g ..).trans_le (le_of_le_of_eq (host x a.1 b.1 _ r (fun a => G (a.1.1, a.1.2, a.2))
      (fun a => G' (a.1.1, a.1.2, a.2)) fun a b r => by rw [← r.1]; exact l _ _ _ r.2) (avg_under M' L' g' ..).symm)) p _ _
    ⟨m, s, s', v, rfl, rfl, r⟩
end

/-! ## The additions to the code with waiting values, over two routines on pads -/
section
variable {j : Judge (Two R Table'.Ans) (Two R' Table'.Ans)} (P : Setting E) {Low : π → π' → j.W → Prop}
  (cells : ∀ p p' (z : Table'), (∀ y, z ≠ .pad y) → j.Still (fun _ => Low p p') 0 (table z) (table z))
  {peek : Edge → π → Prog (Q ⊕ Table') (Two R Table'.Ans) Pads} {peek' : Edge → π' → Prog (Q' ⊕ Table') (Two R' Table'.Ans) Pads}
/-- The states agree beside the routines on pads. -/
abbrev Like (Low : π → π' → j.W → Prop) (_ : ℕ) (_ : View) (s : Waiting π Unit) (s' : Waiting π' Unit) (w : j.W) : Prop :=
  s.Same s' ∧ Low s.pads s'.pads w
include cells
theorem fresh_still (p p' x) : j.Still (fun _ => Low p p') 0 (fresh x ()) (fresh x ()) := by
  rcases x with ⟨y, _ | _⟩ | _
  exacts [.map _ (cells _ _ _ nofun), .map _ ((Still.sample (c := 0) (fun _ _ _ _ r => r) _).bind (c' := 0) fun _ => cells _ _ _ nofun),
    .map _ (.sample (fun _ _ _ _ r => r) _)]
theorem claim_goes (m : Memory E) (y) : Goes j (Like Low) m.view 0 (claim P fresh m y) (claim P fresh m y) := by
  rintro k ⟨s1, s2, s3, s4, s5, p, _⟩ ⟨_, _, _, _, _, p', _⟩ w ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, r⟩
  unfold claim; split_ifs; swap; · exact j.ret ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, r⟩
  have ls : ∀ k k' : ℕ, ∀ w, k ≤ k' → Low p p' w → Low p p' w := fun _ _ _ _ r => r
  refine j.bind (Still.map _ (Still.each0 ls fun _ => .ite (Still.behind ls (fun z => cells p p' (.own (.inr z)) nofun) s1 _ _) (.pure ls _)) k w r) ?_
  rintro a _ w ⟨rfl, r⟩
  refine j.bind (fresh_still cells p p' _ k w r) ?_
  rintro c _ w ⟨rfl, r⟩
  exact j.ret ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, r⟩
theorem claims_go (m : Memory E) : ∀ l : List (Task × ByParty Digest), Goes j (Like Low) m.view 0
    (fun s => l.foldlM (fun s y => claim P fresh m y s) s) fun s => l.foldlM (fun s y => claim P fresh m y s) s
  | [], _, _, _, _, r => j.ret r
  | y :: l, k, s, s', w, r => j.bind (claim_goes P cells m y k s s' w r) fun a b w r => claims_go m l k a b w r
theorem after_goes (x : Call E) (m : Memory E) : Goes j (Like Low) m.view 0
    ((waitingExtra P fresh (fun p _ => table (.coin p)) peek (fun _ _ => pure) fun _ => pure).after x m)
    ((waitingExtra P fresh (fun p _ => table (.coin p)) peek' (fun _ _ => pure) fun _ => pure).after x m) := by
  cases x
  case reveal => exact fun k s s' w r => j.bind (claims_go P cells m _ k s s' w r) fun _ _ _ r => j.ret r
  case bare => exact fun k s s' w r => j.bind (claims_go P cells m _ k s s' w r) fun _ _ _ r => j.ret r
  all_goals exact goes_pure
theorem reads_agree (hp : ∀ p p' z, j.Still (fun _ => Low p p') 0 (peek z p) (peek' z p')) (m : Memory E) (s s' v) :
    Agree j (fun k => Like Low k m.view s s') 0
      ((waitingExtra P fresh (fun p _ => table (.coin p)) peek (fun _ _ => pure) fun _ => pure).reads m s v)
      ((waitingExtra P fresh (fun p _ => table (.coin p)) peek' (fun _ _ => pure) fun _ => pure).reads m s' v) m.keys := by
  obtain ⟨s1, s2, s3, s4, s5, p, _⟩ := s; obtain ⟨t1, t2, t3, t4, t5, p', _⟩ := s'
  have ls : ∀ k k' : ℕ, ∀ w, k ≤ k' → Low p p' w → Low p p' w := fun _ _ _ _ r => r
  have still {α : Type} {a : Prog _ _ α} {b} (u : s1 = t1 → s4 = t4 → s5 = t5 → j.Still (fun _ => Low p p') 0 a b) :
      j.Still (fun k => Like Low k m.view ⟨s1, s2, s3, s4, s5, p, ()⟩ ⟨t1, t2, t3, t4, t5, p', ()⟩) 0 a b := fun k w r =>
    j.mono (u r.1.1 r.1.2.2.2.1 r.1.2.2.2.2 k w r.2) fun _ _ _ e => ⟨e.1, r.1, e.2⟩
  refine ⟨fun _ => still fun _ _ _ => cells _ _ _ nofun, fun _ _ => still ?_, fun _ => still ?_, fun _ _ _ _ => still ?_,
    fun _ _ _ => still fun _ _ _ => cells _ _ _ nofun, fun _ x _ => still fun _ _ _ => ?_⟩
  · rintro rfl - -; exact Still.read ls s1 (fun z => Still.via ls (fun y => cells p p' (.own y) nofun) (Commit.factored _ z)) _ _
  · rintro - - rfl; exact .elim (cells _ _ _ nofun) fun _ => .pure ls _
  · rintro - rfl -; exact Still.ask ls (fun z => cells p p' (.gate z) nofun) s4 _ _ _ _
  · cases x; exacts [.map _ (hp _ _ _), .pure ls _, cells _ _ _ nofun]
omit peek peek'
theorem code_follows (κ : Dealt) {pad : (x : Pad.Call (pads P)) → π → Prog (Q ⊕ Table') (Two R Table'.Ans) (x.Reply × π)}
    {pad' : (x : Pad.Call (pads P)) → π' → Prog (Q' ⊕ Table') (Two R' Table'.Ans) (x.Reply × π')}
    (hp : ∀ x p p' w, Low p p' w → j.J w (pad x p) (pad' x p') fun a b w' => a.1 = b.1 ∧ Low a.2 b.2 w') :
    Follows j (waiting P κ pad fresh) (waiting P κ pad' fresh) (Like Low) .zero :=
  waiting_follows κ (Low := fun _ a a' w => Low a.1 a'.1 w) (o := 0) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z h => cells _ _ z (by rintro y rfl; cases h)) (fun x _ p _ p' _ w r => hp x p p' w r)
    fun x k p _ p' _ w r => j.mono (fresh_still cells p p' x k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
end

/-! ## The record of the games on pads -/
theorem edge_same {P : Setting E} {b : Book (Input E)} {z : Edge} (h : Readable P b z) :
    b.edge (Input.name P) Input.set z.1 z.2.1 z.2.2 = b := by
  have : (b.edge (Input.name P) Input.set z.1 z.2.1 z.2.2).bad = b.bad :=
    (congrArg (b.bad || ·) (@decide_eq_false _ (_) (not_not.2 h))).trans (Bool.or_false _)
  exact congrArg (fun v => { b with bad := v }) this
section
variable {Z : Type} {V : Z → Type} {S : Pad.Setup} (cell : Pad.Cell S → Prog Z V S.G) (x : Pad.Call S)
theorem real_step (b) : Leaves (·.2 = x.step S b) (Pad.realHost S cell x b) := by
  cases x; exacts [leaves_map _ fun _ => rfl, leaves_map _ fun _ => rfl, leaves_map _ fun _ => rfl, rfl, rfl]
theorem ideal_step (s) : Leaves (·.2.book = x.step S s.book) (Pad.idealHost S cell x s) := by
  cases x
  · simp only [Pad.idealHost]; split_ifs <;> exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl
  · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
  · exact leaves_map _ fun _ => rfl
  · rfl
  · simp only [Pad.idealHost]; split_ifs <;> exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl
end

/-! ## The hop -/
variable (F : Primitives E) (n N : ℕ) (rel : Bool) (B : Caller E)
theorem padded_chance (s₀ : π) (good pad peek) : ENNReal.ofReal ((padded F n N rel s₀ good pad peek).chance B) =
    avg (lazyT Table'.law (dealing n) fun _ => none) fun y => .ofReal (Game.chance (started (padded F n N rel s₀ good pad peek) y.2
      y.1.1.table.toPublic (y.1, .start, .start s₀ (), 0)) B) := by
  have : ∀ z, Countable ((padded F n N rel s₀ good pad peek).V z) := table_countable
  have e : raise ((padded F n N rel s₀ good pad peek).first ()) =
      (fun κ => (κ.1.table.toPublic, κ, .start, .start s₀ (), 0)) <$> dealing n := by
    simp only [padded, vault, Wide.vault, dealing, raise, Common.via_bind, via_via, via_sample, Common.via_pure, _root_.map_bind, map_pure,
      table, via_call]
  refine Eq.trans ?_ (congrArg _ (funext fun y => (started_chance ..).symm))
  rw [ofReal_chance, Game.play, play, e]
  exact (congrArg (· true) (lazy_bind ..)).trans ((bind_true ..).trans ((congrArg (avg · _) (lazyT_map ..)).trans (avg_map ..)))
variable (κ : Dealt)
/-- The same steps over the games on pads. The layer keeps a copy of the record, and it reads a pad at an oracle call only
if the record allows the read. -/
def boxed : Layer (Public engine) (Call.Reply (E := E)) Output Unit (Pad.Call.Reply (pads (setting F n N κ))) Bool :=
  vault F n N rel Table'.law (fun z => table (.top z))
    (fun _ κ' => waiting (setting F n N κ) κ' (fun x b => (·, x.step _ b) <$> call (Sum.inl x)) fresh)
    (fun _ => waitingExtra (setting F n N κ) fresh (fun p _ => table (.coin p)) (fun z b => if Readable (setting F n N κ) b z then
      call (Sum.inl (Pad.Call.edge (S := pads (setting F n N κ)) z.1 z.2.1 z.2.2)) else pure 0) (fun _ _ => pure) fun _ => pure)
    (.start .start ()) fun s => ¬ s.seals.clash
variable (T : Tab Table'.Ans)
def from' := started (boxed F n N rel κ) T κ.1.table.toPublic (κ, .start, .start .start (), 0)
/-- The tables of a game with its own pads, among those of the layer and a box. -/
def padPart (s₀ : π) (good pad peek) (i s) :
    Up.Part (started (padded F n N rel s₀ good pad peek) T i s) (laws Table'.law fun _ : Edge => unif Pads) where
  e | .pad z => .inr z | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
variable {T} (hT : ∀ z, T (.pad z) = none)
include hT in
theorem pad_cell {s₀ : π} {good pad peek i s} (g) (z : Edge) (t) :
    lawWith (Up.beside (cover T ((padPart F n N rel T s₀ good pad peek i s).pull g)) bottom.host) (table (.pad z)) t = .pure (g (.inr z), t) :=
  (lawWith_call ..).trans (by simp only [Up.beside, cover, hT]; rfl)
include hT in
theorem real_le : Game.chance (started (realPads F n N rel) T κ.1.table.toPublic (κ, .start, .start .start (), 0)) B ≤
    (Pad.real _).chance ((from' F n N rel κ T).run B) := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (padPart F n N rel T _ _ _ _ _ _) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g =>
    ((fix_bottom ..).trans ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans ((started_worth ..).trans (avg_pure ..))).symm)
  refine vault_val F n N rel bottom _ _ _ (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ s.pads = w.2) ?_ ?_ κ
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
    exact still_pure (g (.inr z)) (pad_cell F n N rel hT g z) fun _ => lawWith_call ..
  · rintro p _ z k ⟨u, t⟩ ⟨rfl, rfl⟩
    beta_reduce
    split_ifs with c; swap; · exact Judge.ret _ ⟨rfl, rfl, rfl⟩
    refine sim_of (.pure (g (.inr z))) (·, u) (·, p) ((pad_cell F n N rel hT g z u).trans (PMF.pure_map (·, u) _).symm)
      ((lawWith_call ..).trans (Eq.trans ?_ (PMF.pure_map (·, p) _).symm)) fun _ => ⟨rfl, rfl, rfl⟩
    exact congrArg (fun b => PMF.pure (g (.inr z), b)) (edge_same c)
include hT in
theorem ideal_le : (Pad.ideal _).chance ((from' F n N rel κ T).run B) ≤
    Game.chance (started (idealPads F n N rel) T κ.1.table.toPublic (κ, .start, .start (.start, fun _ => none, 0) (), 0)) B := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (ν := laws Table'.law fun _ : Edge => unif Pads) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    (padPart F n N rel T _ _ _ _ _ _) B B fun g =>
    ((congrArg (·.worth B) ((Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans
      ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((fix_bottom ..).trans ((started_worth ..).trans (avg_pure ..))).symm)
  refine vault_val F n N rel _ bottom _ _ (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads.1 ∧ w.1 = unfolded F n N κ s'.pads) ?_ ?_ κ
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
    exact still_pure (g (.inr z)) (fun _ => lawWith_call ..) (pad_cell F n N rel hT g z)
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
    · cases p.2.1 z; exacts [pad_cell F n N rel hT g z u, rfl]
end PadHop
theorem padding : Padding := fun _ F n N rel B _ _ _ => by
  beta_reduce
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), realPads, idealPads, PadHop.padded_chance, PadHop.padded_chance]
  refine avg_le_avg fun y h => ENNReal.ofReal_le_ofReal ?_
  have hT (z) : y.2 (.pad z) = none := lazyT_untouched _ (dealing_calls n) _ y h _ rfl
  exact (PadHop.real_le F n N rel B y.1 hT).trans ((Pad.uniform _ _).trans (PadHop.ideal_le F n N rel B y.1 hT))
end Graupel.Falls.Wide.Steady
