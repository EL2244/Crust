import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Adaptive.Whole.Proof.BoxPad
import Graupel.Adaptive.Whole.Proof.HopPads
/-! # After influenced keys: pads show nothing but sums -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal
variable {I I' Q Q' Q'' α α' α'' β C D Z Z' σ σ' τ τ' μ μ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V' : Z' → Type}

/-! ## Runs on tables that are drawn as they are read -/
/-- The oracles of a game as a host on their table. -/
def drawing (ν : (z : Z) → PMF (V z)) : (y : Empty ⊕ Z) → Tab V → PMF (Two Nothing V y × Tab V)
  | .inl e, _ => e.elim
  | .inr z, T => lazyT ν (call z) T
theorem lawWith_drawing (ν : (z : Z) → PMF (V z)) (p : Prog (Empty ⊕ Z) (Two Nothing V) α) (T) :
    lawWith (drawing ν) p T = lazyT ν (raise p) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with e | z; · exact e.elim
    exact (congrArg _ (funext fun (r : V z × Tab V) => ih r.1 r.2)).trans (lazyT_bind (call z) (fun v => raise (k v)) T).symm
theorem lazy_rest (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog (Empty ⊕ Z) (Two Nothing V) (R x × σ))
    (l : α → σ → Prog (Empty ⊕ Z) (Two Nothing V) Bool) (p s T) :
    lazy ν (p.serve (fun x s => raise (h x s)) s >>= fun r => raise (l r.1 r.2)) T true = rest (drawing ν) (fun b _ => indB b) h l p s T := by
  refine (lazy_run ν (fun x s => raise (h x s)) (fun a s => raise (l a s)) p s T).trans ?_
  unfold rest
  simp only [lawWith_drawing]
  congr 1; funext a s
  rw [← avg_true, lazy_eq_map, avg_map, ← lawWith_drawing]; rfl
theorem sim_leaves {H : (x : Q) → μ → PMF (R x × μ)} {H' : (x : Q') → μ' → PMF (R' x × μ')} {p : Prog Q R α} {p' : Prog Q' R' β} {q w post}
    (l : Leaves q p) (h : (simJudge H H').J w p p' post) : (simJudge H H').J w p p' fun a b w => q a ∧ post a b w := fun F F' k =>
  (avg_le_avg fun a ha => (if_pos (lawWith_leaves l _ a ha)).ge).trans
    (h (fun a => if q a.1 then F a else 0) F' fun a b r => by split_ifs with u; exacts [k a b ⟨u, r⟩, zero_le])
section
variable {ν : (z : Z) → PMF (V z)} {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α'}
  {lost : α'} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)}
  {choose : C → τ → Prog (Q' ⊕ Z) (Two R' V) (Bodies × τ)} {move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)}
  (H : (y : Q' ⊕ Z) → μ → PMF (Two R' V y × μ)) (fin : α' → μ → ℝ≥0∞)
theorem rest_after (p : Prog _ (Staged R D C) α) (b : Bool) (s t) : let L := staged ν host last lost first early choose move
    rest H fin L.host L.last p (.inr (b, s)) t = rest H fin host (fun a s => if b then last a s else pure lost) (drop p) s t := by
  intro L
  refine (val_after (H := fun x (s : L.σ × μ) => (lawWith H (L.host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (H₁ := fun x (s : σ × μ) => (lawWith H (host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (fun (s : σ × μ) => (.inr (b, s.1), s.2)) (fun x s => ?_) (fun d s => ?_) (fun c s => ?_) _ p (s, t)).trans ?_
  · refine (congrArg (PMF.map _) (lawWith_map ..)).trans ((PMF.map_comp ..).trans (Eq.symm ?_))
    exact PMF.map_comp ..
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · cases b <;> rfl
variable {host' : (x : Q) → σ' → Prog (Q' ⊕ Z) (Two R' V) (R x × σ')} {last' : α → σ' → Prog (Q' ⊕ Z) (Two R' V) α'}
  {first' : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ')} {early' : (x : Q) → τ' → Prog (Q' ⊕ Z) (Two R' V) (R x × τ')}
  {choose' : C → τ' → Prog (Q' ⊕ Z) (Two R' V) (Bodies × τ')} {move' : D → τ' → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ')}
/-- Two layers in three stages over one host, from related states before the change. -/
theorem rest_staged (Pre : τ → τ' → μ × μ → Prop) (zero : ∀ t, fin lost t = 0)
    (e : ∀ x t t' w, Pre t t' w → (simJudge H H).J w (early x t) (early' x t') fun a a' w => a.1 = a'.1 ∧ Pre a.2 a'.2 w)
    (c : ∀ y t t' w, Pre t t' w → (simJudge H H).J w (choose y t) (choose' y t') fun a a' w => a.1 = a'.1 ∧ Pre a.2 a'.2 w)
    (m : ∀ d t t' w, Pre t t' w → (simJudge H H).J w (move d t) (move' d t')
      fun a a' w => a.1 → a'.1 ∧ ∀ p, rest H fin host last p a.2 w.1 ≤ rest H fin host' last' p a'.2 w.2) (p) (b t t' u u')
    (h : Pre t t' (u, u')) : let L := staged ν host last lost first early choose move; let L' := staged ν host' last' lost first' early' choose' move'
    rest H fin L.host L.last p (.inl (b, t)) u ≤ rest H fin L'.host L'.last p (.inl (b, t')) u' := by
  intro L L'
  refine val_le_rest (fun (s : L.σ × μ) (s' : L'.σ × μ) => ∃ b t t', s.1 = .inl (b, t) ∧ s'.1 = .inl (b, t') ∧ Pre t t' (s.2, s'.2))
    ?_ ?_ p _ _ ⟨b, t, t', rfl, rfl, h⟩
  · rintro a ⟨_, u⟩ ⟨_, u'⟩ ⟨b, t, t', rfl, rfl, -⟩
    exact ((val_ret ..).trans (zero u)).trans_le zero_le
  rintro x ⟨_, u⟩ ⟨_, u'⟩ k ⟨b, t, t', rfl, rfl, h⟩ ih
  rw [avg_map, avg_map]
  have use {p p'} (j : (simJudge H H).J (u, u') p p' fun (a : Staged R D C x × L.σ) (a' : Staged R D C x × L'.σ) w =>
      rest H fin L.host L.last (k a.1) a.2 w.1 ≤ rest H fin L'.host L'.last (k a'.1) a'.2 w.2) := j (fun a => rest H fin L.host L.last (k a.1.1) a.1.2 a.2)
    (fun a => rest H fin L'.host L'.last (k a.1.1) a.1.2 a.2) fun _ _ l => l
  refine use ?_
  have same {r} : rest H fin L.host L.last (k r) (.inl (b, t)) u ≤ rest H fin L'.host L'.last (k r) (.inl (b, t')) u' :=
    ih r _ _ ⟨b, t, t', rfl, rfl, h⟩
  rcases x with (x | d) | y
  · refine Judge.map _ (e x t t' _ h) fun a a' w r => ?_
    rw [← r.1]; exact ih _ (_, w.1) (_, w.2) ⟨b, _, _, rfl, rfl, r.2⟩
  · cases b
    · exact (simJudge H H).ret same
    refine Judge.map _ (m d t t' _ h) fun ⟨b, s⟩ ⟨b', s'⟩ w r => ?_
    refine (rest_after H fin _ b s w.1).trans_le (le_of_le_of_eq ?_ (rest_after H fin _ b' s' w.2).symm)
    cases b
    · exact (rest_lost zero ..).trans_le zero_le
    · obtain ⟨rfl, l⟩ := r rfl; exact l _
  · cases b
    swap; · exact (simJudge H H).ret same
    refine Judge.map _ (c y t t' _ h) fun a a' w r => ?_
    rw [← r.1]; exact ih _ (_, w.1) (_, w.2) ⟨true, _, _, rfl, rfl, r.2⟩
end

/-! ## The games on pads from a later start -/
theorem fixed_ahead (T : Tab V) (g : (z : Z) → V z) (p : Prog (Empty ⊕ Z) (Two Nothing V) α) :
    fixed g (raise (p.via (ahead T))) = fixed (cover T g) (raise p) := by
  have e := (lawWith_bottom g _).symm.trans ((lawWith_ahead T g bottom.host p ()).trans (lawWith_bottom ..))
  have u := congrArg (PMF.map Prod.fst) e
  rw [PMF.map_comp, PMF.map_comp] at u
  exact (PMF.map_id _).symm.trans (u.trans (PMF.map_id _))
theorem started_box (ν : (z : Z) → PMF (V z)) (s s' : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (T : Tab V) (g) :
    Game.fix (started (box ν s h ok) T () s') g =
      ⟨σ, .pure ((), s'), fun x t => fixed (cover T g) (h x t), fun b t => indB (b && decide (ok t))⟩ := by
  unfold Game.fix Up.Fix.on
  congr 1
  · funext x t; exact (fixed_ahead ..).trans (congrArg _ (raise_lower _))
  · funext b t; exact (avg_true _).symm.trans (avg_pure ..)
/-- Pads show nothing but a sum of 0 also if some parties are corrupted at the start and some of their pads are given. -/
theorem uniform_from (S : Pad.Setup) (C : Finset Party) (W : Pad.Written S) (h : ∀ z, (W z).isSome → z.2.1 ∈ C ∨ z.2.2 ∈ C) (B) :
    Game.chance (started (Pad.real S) W () { Book.start with marked := C }) B ≤
      Game.chance (started (Pad.ideal S) W () ⟨{ Book.start with marked := C }, fun _ => none, 0⟩) B := by
  have : ∀ z, Countable ((Pad.real S).V z) := fun _ => inferInstanceAs (Countable S.G)
  have : ∀ z, Countable ((Pad.ideal S).V z) := fun _ => inferInstanceAs (Countable S.G)
  refine (ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..)).1 ((started_chance ..).trans_le (le_of_le_of_eq ?_ (started_chance ..).symm))
  simp only [Pad.real, Pad.ideal, Hop.box, Game.on, raise_lower]
  refine (Pad.early_le (B ()) { Book.start with marked := C } (fun _ => none) W W (fun _ => rfl) fun z u => .inr (h z u)).trans ?_
  let : MeasurableSpace S.G := ⊤
  have : DiscreteMeasurableSpace S.G := ⟨fun _ => trivial⟩
  rw [← avg_true, ← avg_true, lazy_eq_integral, lazy_eq_integral]
  refine MeasureTheory.lintegral_mono fun g => ?_
  simp only [avg_true]
  refine (fixed_run _ Pad.drawnHost (fun b s => pure (b && @decide (¬ s.1.bad) (propDecidable _))) (B ()) _).trans_le (le_of_le_of_eq ?_
    (fixed_run _ (Pad.idealHost S call) (fun b s => pure (b && @decide (¬ s.book.bad) (propDecidable _))) (B ()) _).symm)
  exact Pad.run_le _ (B ()) ⟨{ Book.start with marked := C }, fun _ => none, 0⟩
    ⟨.nil, fun _ _ => rfl, fun _ => ⟨empty_subset _, empty_subset _⟩⟩
open Wide
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool) {π : Type}
/-- A code that reads the table T first runs as the code on the table that T covers. -/
theorem under_ahead (M : Fix Unit R Bool) {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)}
    {code : Setting E → Dealt → Wide.Code (Two R V) E σ} {s₀ : σ} {ok : σ → Prop} (T : Tab V) (e : ∀ z, (up z).via (ahead T) = up z)
    (g : (z : Z) → V z) (p s) :
    let L := M.under (Wide.vault F n N rel ν up (fun P κ => (code P κ).via (ahead T)) s₀ ok) g
    let L' := M.under (Wide.vault F n N rel ν up code s₀ ok) (cover T g)
    val L.host L.fin p s = val L'.host L'.fin p s := by
  intro L L'
  have a (x) (s : (Dealt × Memory E × σ) × M.σ) : L.host x s = L'.host x s := by
    let P : Setting E := ⟨F, n, N, .above s.1.1.1.table⟩
    have u : ((code P s.1.1).via (ahead T)).serve P x s.1.2 = ((code P s.1.1).serve P x s.1.2).via (ahead T) :=
      (Wide.Code.serve_via ..).symm
    show PMF.map _ (lawWith (beside g M.host) (_ <$> ((code P s.1.1).via (ahead T)).serve P x s.1.2) _) =
      PMF.map _ (lawWith (beside (cover T g) M.host) (_ <$> (code P s.1.1).serve P x s.1.2) _)
    rw [u]
    refine congrArg _ ((lawWith_map ..).trans ((congrArg _ (lawWith_ahead ..)).trans (Eq.symm ?_)))
    exact lawWith_map ..
  have b (o) (s : (Dealt × Memory E × σ) × M.σ) : L.fin o s = L'.fin o s := by
    have u (t o l) : Up.forges t up o l = (Up.forges t up o l).via (ahead T) := by rw [via_forges, funext e]
    show avg (lawWith (beside g M.host) (_ <$> Up.forges _ up o _) _) _ =
      avg (lawWith (beside (cover T g) M.host) (_ <$> Up.forges _ up o _) _) _
    rw [lawWith_map, lawWith_map, ← lawWith_ahead, ← u]
  exact congrArg₂ (val · · p s) (funext₂ a) (funext₂ b)
variable (W : Edge → Option Pads) (s₀ : π) (good : π → Prop)
  (pad : (P : Setting E) → (x : Pad.Call (pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π))
/-- The last stage of the game padded. -/
def ending : Game (Public engine) (Wide.Call.Reply (E := E)) Sign.Output :=
  Wide.vault F n N rel Table'.law (fun z => table (.top z)) (fun P κ => (Wide.waiting P κ (pad P)
      (Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))).via (ahead (written W)))
    (.start s₀ (.start _)) fun s => ¬ s.seals.clash ∧ good s.pads ∧ ¬ s.coins.bad
/-- Its tables, among those of the layer and a box. -/
def endPart (T i s) : Up.Part (started (ending F n N rel W s₀ good pad) T i s) (laws Table'.law fun _ : Edge => unif Pads) where
  e | .pad z => .inr z | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
variable (κ : Dealt) {T : Tab Table'.Ans} (hT : ∀ z, T (.pad z) = none) (i : Public engine) (m : Memory E) (B : Wide.Caller E)
include hT
theorem real_le (s : Waiting (Book (Wide.Input E)) (Toss.Record Wide.coins)) (s' : Waiting Unit (Toss.Record Wide.coins)) (e : s.Same s' ∧ s.coins = s'.coins) :
    Game.chance (started (ending F n N rel W .start (¬ ·.bad) fun P => Pad.realHost (pads P) fun z => table (.pad z)) T i (κ, m, s)) B ≤
      Game.chance (started (Pad.real (pads (setting F n N κ))) W () s.pads) ((started (boxed F n N rel κ) T i (κ, m, s')).run B) := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (endPart F n N rel W _ _ _ T _ _) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g =>
    ((fix_bottom ..).trans ((started_worth ..).trans ((avg_pure ..).trans (under_ahead F n N rel _ _ (fun _ => rfl) ..)))).trans_le
    (le_of_le_of_eq ?_ ((congrArg (·.worth B) ((Up.fix_comp ..).trans
      (congrArg (Up.Fix.under · _ _) (started_box ..)))).trans ((started_worth ..).trans (avg_pure ..))).symm)
  refine vault_val F n N rel bottom _ _ _ (fun _ s s' w => s.Same s' ∧ s.coins = s'.coins ∧ s.pads = w.2) ?_ ?_ κ ?_ _ _ _ _ _ _ ?_
  · exact fun _ _ _ z => side_same (Table'.top z) rfl
  rotate_right; · exact ⟨e.1, e.2, rfl⟩
  · refine fun _ s s' _ t b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, ← show _ = t from r.2.2]; tauto
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a a' (w : _ × _) => a.2 = a'.2 ∧ a.1 = w.2) (o := 0) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z h => side_same z (by cases z <;> first | rfl | cases h)) ?_ ?_
  · rintro x k p c _ _ ⟨u, t⟩ ⟨rfl, rfl⟩
    refine Judge.mapR _ (sim_right (post := fun a b w => a.1 = b ∧ a.2 = w.2) (Judge.mono _
      (Still.padReal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) x p k _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    exact still_pure ((W z).getD (g (.inr z))) (fun _ => (lawWith_call ..).trans (by simp only [Up.beside, cover, hT, written]; rfl))
      fun _ => lawWith_call ..
  · rintro x k p c _ _ w ⟨rfl, r⟩
    exact Judge.mono _ (Still.toss (j := simJudge _ _) (T := fun _ (w : _ × _) => p = w.2) (fun _ _ _ _ r => r)
      (fun z => side_same (Table'.coin z) (congrArg (T (.coin z)).getD rfl))
      (fun a u => side_same (Table'.fresh (a, u)) (congrArg (T (.fresh (a, u))).getD rfl)) x c k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
theorem ideal_le (s : Waiting Unit (Toss.Record Wide.coins)) (s' : Waiting (Ideal E) (Toss.Record Wide.coins)) (e : s.Same s' ∧ s.coins = s'.coins) :
    Game.chance (started (Pad.ideal (pads (setting F n N κ))) W () (unfolded F n N κ s'.pads)) ((started (boxed F n N rel κ) T i (κ, m, s)).run B) ≤
      Game.chance (started (ending F n N rel W ((.start, fun _ => none, 0) : Ideal E) (¬ ·.1.bad) fun P x s =>
        (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩)
        T i (κ, m, s')) B := by
  have := side_countable
  rw [← chance_comp]
  refine Up.compare' (ν := laws Table'.law fun _ : Edge => unif Pads) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    (endPart F n N rel W _ _ _ T _ _) B B fun g =>
    ((congrArg (·.worth B) ((Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (started_box ..)))).trans
      ((started_worth ..).trans (avg_pure ..))).trans_le (le_of_le_of_eq ?_ ((fix_bottom ..).trans ((started_worth ..).trans
        ((avg_pure ..).trans (under_ahead F n N rel _ _ (fun _ => rfl) ..)))).symm)
  refine vault_val F n N rel _ bottom _ _ (fun _ s s' w => s.Same s' ∧ s.coins = s'.coins ∧ w.1 = unfolded F n N κ s'.pads)
    ?_ ?_ κ ?_ _ _ _ _ _ _ ?_
  · exact fun _ _ _ z => side_same (Table'.top z) rfl
  rotate_right; · exact ⟨e.1, e.2, rfl⟩
  · refine fun _ s s' t _ b p r => indB_le ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, show t = _ from r.2.2]; tauto
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a (a' : Ideal E × _) (w : _ × _) => a.2 = a'.2 ∧ w.1 = unfolded F n N κ a'.1)
    (o := 0) (fun _ _ _ _ _ _ r => r) (fun _ _ z h => side_same z (by cases z <;> first | rfl | cases h)) ?_ ?_
  · rintro x k _ c p _ ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.map _ (sim_left (post := fun a b w => a = b.1 ∧ w.1 = b.2) (Judge.mono _
      (Still.padIdeal (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) x _ k _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    exact still_pure ((W z).getD (g (.inr z))) (fun _ => lawWith_call ..)
      fun _ => (lawWith_call ..).trans (by simp only [Up.beside, cover, hT, written]; rfl)
  · rintro x k _ c p _ w ⟨rfl, r⟩
    exact Judge.mono _ (Still.toss (j := simJudge _ _) (T := fun _ (w : _ × _) => w.1 = unfolded F n N κ p) (fun _ _ _ _ r => r)
      (fun z => side_same (Table'.coin z) (congrArg (T (.coin z)).getD rfl))
      (fun a u => side_same (Table'.fresh (a, u)) (congrArg (T (.fresh (a, u))).getD rfl)) x c k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
omit hT

/-! ## The hop -/
/-- Both runs have drawn the same table, and no pad. -/
def Level (w : Tab Table'.Ans × Tab Table'.Ans) : Prop := w.1 = w.2 ∧ ∀ z, w.1 (.pad z) = none
def isPad : Table' → Bool | .pad _ => true | _ => false
theorem still_cell (z : Table') (h : isPad z = false) :
    (simJudge (drawing Table'.law) (drawing Table'.law)).Still (fun _ => Level) 0 (table z) (table z) := by
  rintro _ ⟨T, T'⟩ ⟨e, u⟩ G G' l
  obtain rfl : T = T' := e
  refine avg_le_avg fun r m => l r r ⟨rfl, rfl, fun y => Eq.trans ?_ (u y)⟩
  rw [lawWith_drawing] at m
  refine lazyT_untouched _ (b := isPad) ?_ T r m _ rfl
  exact ⟨by rw [h]; rfl, fun _ => trivial⟩
theorem leaves_padsAt (K : Picked) : Leaves (fun W => ∀ z, (W z).isSome → (K z.2).isSome) (padsAt (R := R) K) := by
  refine leaves_bind (leaves_each (q := fun k v => v.isSome → (K ((Finite.equivFin Edge).symm k).2).isSome) fun k => ?_) fun v h z u => ?_
  · dsimp only
    cases K ((Finite.equivFin Edge).symm k).2
    exacts [fun u => (nomatch u), leaves_map _ fun _ _ => rfl]
  · simpa only [Equiv.symm_apply_apply] using h _ u
/-- The two states before the change, with the parties of C corrupted. -/
def Kept (C : Finset Party) (s : Waiting (Book (Wide.Input E)) (Toss.Record Wide.coins)) (s' : Waiting (Ideal E) (Toss.Record Wide.coins))
    (w : Tab Table'.Ans × Tab Table'.Ans) : Prop :=
  s.Same s' ∧ s.coins = s'.coins ∧ s.pads = (fresh C).book ∧ s'.pads = ((fresh C).book, fun _ => none, 0) ∧ Level w
theorem before_pads (P : Setting E) (κ : Dealt) : let toss := Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))
    Before (Wide.waiting P κ (Pad.realHost (pads P) fun z => table (.pad z)) toss) (simJudge (drawing Table'.law) (drawing Table'.law))
      (Wide.waiting (π := Ideal E) P κ (fun x s => (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$>
        Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩) toss) (fun _ => Kept) 0 0 := by
  intro toss
  let j := simJudge (drawing Table'.law) (drawing Table'.law)
  have ls : ∀ (k k' : ℕ) (w : j.W), k ≤ k' → Level w → Level w := fun _ _ _ _ r => r
  let idle {π : Type} (x : Pad.Call (pads P)) (p : π) : Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π) :=
    pure (match x with | .pad .. => 0 | .all _ => 0 | .edge .. => 0 | .mark _ => () | .drop .. => (), p)
  have coin (x c) : j.Still (fun _ => Level) 0 (toss x c) (toss x c) :=
    Still.toss (S := Wide.coins) (base := fun z => table (.coin z)) (base' := fun z => table (.coin z)) (f := fun k u => table (.fresh (k, u)))
      (f' := fun k u => table (.fresh (k, u))) ls (fun z => still_cell (.coin z) rfl) (fun a u => still_cell (.fresh (a, u)) rfl) x c
  clear_value toss
  have f (C : Finset Party) := Before.of (waiting_follows (P := P) κ (j := j) (o := 0) (pad := idle) (pad' := idle) (toss := toss) (toss' := toss)
    (Low := fun _ (a : Book (Wide.Input E) × Toss.Record Wide.coins) (a' : Ideal E × Toss.Record Wide.coins) w =>
      a.2 = a'.2 ∧ a.1 = (fresh C).book ∧ a'.1 = ((fresh C).book, fun _ => none, 0) ∧ Level w) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z h k w r => j.mono (still_cell z (by cases z <;> first | rfl | cases h) k w r.2.2.2) fun _ _ _ e => ⟨e.1, r.1, r.2.1, r.2.2.1, e.2⟩)
    (fun _ _ _ _ _ _ _ r => j.ret ⟨rfl, r⟩) (by
      rintro x k p c p' c' w ⟨e, r⟩
      obtain rfl : c = c' := e
      exact j.mono (coin x c k w r.2.2) fun _ _ _ e => ⟨congrArg Prod.fst e.1, congrArg Prod.snd e.1, r.1, r.2.1, e.2⟩))
  refine ⟨fun _ _ _ _ _ _ _ r => r, fun C => (f C).up C, fun C => (f C).commit C, fun C => (f C).coin C, fun C => (f C).gate C,
    fun C => (f C).other C, ?_⟩
  rintro C i k s s' w - ⟨a, b, c, d, e⟩
  exact j.ret ⟨rfl, a, b, congrArg (Book.mark · i) c, by dsimp only; rw [d]; rfl, e⟩
theorem rest_ending (h : Digest × (Edge → Option Pads)) (p) (s : Dealt × Memory E × Waiting π (Toss.Record Wide.coins)) (T) :
    let L (h : Digest × (Edge → Option Pads)) := ending (named F h.1) n N rel h.2 s₀ good pad
    rest (σ := (Digest × (Edge → Option Pads)) × Dealt × Memory E × Waiting π (Toss.Record Wide.coins)) (drawing Table'.law) (fun b _ => indB b)
      (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2) (fun o s => (L s.1).last o s.2) p (h, s) T =
      rest (drawing Table'.law) (fun b _ => indB b) (L h).host (L h).last p s T :=
  rest_kept (σ := Dealt × Memory E × Waiting π (Toss.Record Wide.coins)) _ _
    (fun h : Digest × (Edge → Option Pads) => (ending (named F h.1) n N rel h.2 s₀ good pad).host)
    (fun h : Digest × (Edge → Option Pads) => (ending (named F h.1) n N rel h.2 s₀ good pad).last) h p s T
include hT in
theorem ending_le {C : Finset Party} (sup : ∀ z, (W z).isSome → z.2.1 ∈ C ∨ z.2.2 ∈ C) {s : Waiting (Book (Wide.Input E)) (Toss.Record Wide.coins)}
    {s' : Waiting (Ideal E) (Toss.Record Wide.coins)}
    (e : s.Same s' ∧ s.coins = s'.coins ∧ s.pads = (fresh C).book ∧ s'.pads = ((fresh C).book, fun _ => none, 0)) (p) :
    let L := ending F n N rel W .start (¬ ·.bad) fun P => Pad.realHost (pads P) fun z => table (.pad z)
    let L' := ending F n N rel W ((.start, fun _ => none, 0) : Ideal E) (¬ ·.1.bad) fun P x s =>
      (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩
    rest (drawing Table'.law) (fun b _ => indB b) L.host L.last p (κ, m, s) T ≤
      rest (drawing Table'.law) (fun b _ => indB b) L'.host L'.last p (κ, m, s') T := by
  let i := κ.1.table.toPublic
  have ends {π : Type} (s₀ : π) (good pad) (s) : rest (drawing Table'.law) (fun b _ => indB b) (ending F n N rel W s₀ good pad).host
      (ending F n N rel W s₀ good pad).last p (κ, m, s) T =
      .ofReal (Game.chance (started (ending F n N rel W s₀ good pad) T i (κ, m, s)) fun _ => p) :=
    have : ∀ z, Countable ((ending F n N rel W s₀ good pad).V z) := table_countable
    ((started_chance (ending F n N rel W s₀ good pad) T i (κ, m, s) fun _ => p).trans
      (lazy_rest Table'.law (ending F n N rel W s₀ good pad).host (ending F n N rel W s₀ good pad).last p (κ, m, s) T)).symm
  refine (ends ..).trans_le (le_of_le_of_eq (ENNReal.ofReal_le_ofReal ?_) (ends ..).symm)
  let s₁ : Waiting Unit (Toss.Record Wide.coins) := ⟨s.seals, s.body, s.stream, s.gate, s.kept, (), s.coins⟩
  refine (real_le F n N rel W κ hT i m _ s s₁ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩).trans
    (le_trans ?_ (ideal_le F n N rel W κ hT i m _ s₁ s' ⟨e.1, e.2.1⟩))
  rw [e.2.2.1, e.2.2.2]
  exact uniform_from (pads (setting F n N κ)) C W sup _
theorem still_padsAt (K : Picked) : (simJudge (drawing Table'.law) (drawing Table'.law)).Still (fun _ => Level) 0 (padsAt K) (padsAt K) :=
  still_everywhere (fun _ _ _ _ r => r) fun _ => .elim (.pure (fun _ _ _ _ r => r) _) fun _ => .map _ (still_cell _ rfl)
theorem still_valuesAt (K : Picked) : (simJudge (drawing Table'.law) (drawing Table'.law)).Still (fun _ => Level) 0 (valuesAt K) (valuesAt K) :=
  still_everywhere (fun _ _ _ _ r => r) fun _ => .elim (.pure (fun _ _ _ _ r => r) _) fun _ => .map _ (still_cell _ rfl)
attribute [local irreducible] Tamper.Change.passes padsAt valuesAt in
theorem padding : Padding := fun S E F n N rel B n1 _ _ => by
  beta_reduce
  let H := drawing Table'.law; let j := simJudge H H
  have ls : ∀ (k k' : ℕ) (w : j.W), k ≤ k' → Level w → Level w := fun _ _ _ _ r => r
  let L := realPads S F n N rel; let L' := idealPads S F n N rel
  let Pre (a : Dealt × Memory E × _) (b : Dealt × Memory E × _) (w : j.W) :=
    ∃ κ C s s', #C < n ∧ a = (κ, fresh C, s) ∧ b = (κ, fresh C, s') ∧ Kept (E := E) C s s' w
  have form (Γ : Game (Public engine) (Asked S E) Sign.Output) : ENNReal.ofReal (Γ.chance B) = avg (lawWith (drawing Γ.ν) (Γ.first ()) fun _ => none)
      fun r => rest (drawing Γ.ν) (fun b _ => indB b) Γ.host Γ.last (B r.1.1) r.1.2 r.2 := by
    rw [ofReal_chance, Game.play, play, lazy_bind, bind_true, lawWith_drawing]
    exact congrArg _ (funext fun r => lazy_rest ..)
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), form, form]
  have first : j.J (fun _ => none, fun _ => none) (L.first ()) (L'.first ()) fun a b w =>
      ∃ t t', a = (b.1, .inl (false, t)) ∧ b.2 = .inl (false, t') ∧ Pre t t' w := by
    have s := Still.start (j := j) ls (fun z => still_cell (.top z) rfl) 0 (fun _ => none, fun _ => none) ⟨rfl, fun _ => rfl⟩
    refine j.map (j.map (j.bind s (post := fun a b w => a.1 = b.1 ∧ Pre a.2 b.2 w) ?_) (post := fun a b w => a.1 = b.1 ∧ Pre a.2 b.2 w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j.draw _ fun a _ => j.ret ⟨rfl, _, ∅, _, _, n1, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, r⟩
    · exact fun _ _ _ r => ⟨congrArg blank r.1, r.2⟩
    · rintro ⟨_, t⟩ ⟨_, t'⟩ w ⟨rfl, r⟩; exact ⟨t, t', rfl, rfl, r⟩
  refine first _ _ ?_
  rintro ⟨_, T⟩ ⟨⟨i, _⟩, T'⟩ ⟨t, t', rfl, rfl, r⟩
  refine rest_staged H _ Pre (fun _ => rfl) ?_ ?_ ?_ _ _ _ _ _ _ r
  · rintro x _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    refine j.map ((before_pads ⟨F, n, N, .above κ.1.table⟩ κ).serve _ (k := 0) rfl x few r) ?_
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ w ⟨u, C', few, rfl, rfl, r⟩
    exact ⟨u, κ, C', _, _, few, rfl, rfl, r⟩
  · rintro c _ _ w ⟨κ, C, s, s', few, rfl, rfl, r⟩
    exact j.draw _ fun y _ => j.ret ⟨rfl, _, C, s, s', few, rfl, rfl, r⟩
  rintro d _ _ w ⟨κ, C, s, s', few, rfl, rfl, same, cs, p1, p2, r⟩
  refine j.map (j.bind (sim_leaves (leaves_padsAt (picked d C)) (still_padsAt (picked d C) 0 w r))
    (post := fun a a' w => a.1 = a'.1 ∧ (∀ z, (a.1 z).isSome → (picked d C z.2).isSome) ∧
    Kept C a.2 a'.2 w) ?_) ?_
  · rintro W _ w ⟨sup, rfl, r⟩
    refine j.bind (still_valuesAt (picked d C) 0 w r) ?_
    rintro v _ w ⟨rfl, r⟩
    exact j.ret ⟨rfl, sup, ⟨same.1, same.2.1, same.2.2.1, by rw [same.2.2.2.1], same.2.2.2.2⟩, cs, p1, p2, r⟩
  rintro ⟨W, s⟩ ⟨W', s'⟩ ⟨T, T'⟩ ⟨e, sup, same, cs, p1, p2, e', hT⟩ u
  obtain rfl : W = W' := e
  obtain rfl : T = T' := e'
  refine ⟨u, fun p => ?_⟩
  let h := handle F n N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares); let m : Memory E := fresh C (picked d C)
  have sup' (z) (u : (W z).isSome) : z.2.1 ∈ C ∨ z.2.2 ∈ C := by
    have := sup z u
    unfold picked at this; split_ifs at this with e
    · cases this
    · tauto
  have key := ending_le (named F h) n N rel W κ' hT m sup' ⟨same, cs, p1, p2⟩ p
  have key := ((rest_ending F n N rel _ _ _ (h, W) p (κ', m, s) T).trans_le key).trans_eq
    (rest_ending F n N rel _ _ _ (h, W) p (κ', m, s') T).symm
  exact key
end Graupel.Adaptive.After
