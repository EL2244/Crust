import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Adaptive.Whole.Proof.GatesTop
import Graupel.Adaptive.Whole.Proof.WaitBase
import Graupel.Proof.Tamper.SignTools
/-! # After influenced keys: the gate's keys are drawn late, and commitments become a box -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Falls.Wide.Entry Graupel.Proof
open Graupel.Proof.Whole (Pays sided costs_map costs_add costs_call costs_via costs_serve costs_each costs_elim)
open scoped ENNReal
variable {Q Q' Q'' Z α β γ τ τ' τ'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {E : Evaluator}
namespace Entry

/-! ## Simulations in a row, and tables with a written part -/
theorem chain {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')} {H'' : (x : Q'') → τ'' → PMF (R'' x × τ'')}
    {t t' t''} {p : Prog Q R α} {p' : Prog Q' R' β} {p'' : Prog Q'' R'' γ} {post post'} {post'' : α → γ → τ × τ'' → Prop}
    (h : (simJudge H H').J (t, t') p p' post) (h' : (simJudge H' H'').J (t', t'') p' p'' post')
    (k : ∀ a b c u u' u'', post a b (u, u') → post' b c (u', u'') → post'' a c (u, u'')) : (simJudge H H'').J (t, t'') p p'' post'' :=
  fun F F'' l => (h F (fun b => ⨅ c : γ × τ'', ⨅ _ : post' b.1 c.1 (b.2, c.2), F'' c)
    fun a _ r => le_iInf₂ fun c r' => l a c (k _ _ _ _ _ _ r r')).trans (h' _ F'' fun _ c r => iInf₂_le c r)
/-- The table T is the table T' under the written part W. -/
def Over (W T T' : Tab V) : Prop := ∀ z, T z = (W z).or (T' z)
theorem read_over (ν : (z : Z) → PMF (V z)) {W T T' : Tab V} (e : Over W T T') (z) : ∃ (d : PMF (V z)) (f f' : V z → Tab V),
    (∀ v, Over W (f v) (f' v)) ∧ lz ν z T = d.map (fun v => (v, f v)) ∧
      (W z).elim (lz ν z T') (fun v => .pure (v, T')) = d.map fun v => (v, f' v) := by
  have u := e z
  rw [lz_eq, lz_eq, u]
  cases w : W z with
  | some v => exact ⟨.pure v, fun _ => T, fun _ => T', fun _ => e, Eq.symm (PMF.pure_map ..), Eq.symm (PMF.pure_map ..)⟩
  | none =>
    cases t : T' z with
    | some v => exact ⟨.pure v, fun _ => T, fun _ => T', fun _ => e, Eq.symm (PMF.pure_map ..), Eq.symm (PMF.pure_map ..)⟩
    | none =>
      refine ⟨ν z, Falls.put T z, Falls.put T' z, fun v y => ?_, rfl, rfl⟩
      by_cases c : y = z
      · subst c; rw [Falls.put_self, Falls.put_self, w]; rfl
      · rw [Falls.put_ne c, Falls.put_ne c, e]
theorem law_ahead {Z₀ : Type} {V₀ : Z₀ → Type} (ν₀ : (z : Z₀) → PMF (V₀ z)) (ν : (z : Z) → PMF (V z)) (h : (x : Q) → τ → Prog Z V (R x × τ))
    (W : Tab V₀) (z u) : lawWith (joint ν₀ ν h) (ahead W (.inr z)) u =
      ((W z).elim (lz ν₀ z u.1) fun v => .pure (v, u.1)).map fun r => (r.1, r.2, u.2) := by
  simp only [ahead]; cases W z
  exacts [lawWith_call .., (PMF.pure_map (fun r => (r.1, r.2, u.2)) (_, u.1)).symm]

/-! ## The world with the gate that takes given values -/
abbrev WL' := Tab Table'.Ans × (Option Bool × Falls.Gate.State) × Tab fun _ : Falls.Gate.Cell => Opener
abbrev RL' := Two (Named Falls.Gate.Call.Reply Gate.Values) Table'.Ans
def giving := Tamper.hostL (Falls.Gate.lateHost (V := fun _ : Falls.Gate.Cell => Opener) call) Falls.Gate.Call.isAsk Tamper.any
  fun (v : Gate.Values) s => { s with value := v }
def HL' : (y : (Falls.Gate.Call ⊕ Gate.Values) ⊕ Table') → WL' → PMF (RL' y × WL') := joint Table'.law (fun _ => unif Opener) giving
abbrev j' : Judge RL' RR := simJudge HL' HR
/-- The base world, with the mark o on the gate. -/
def marked (o : Option Bool) (w : WL) : WL' := (w.1, (o, w.2.1), w.2.2)
theorem law_box (o x) (c : o.isSome ∨ x.isAsk) (w : WL') (e : w.2.1.1 = o) : HL' (.inl (.inl x)) w =
    (lawWith (lz fun _ => unif Opener) (Falls.Gate.lateHost call x w.2.1.2) w.2.2).map fun r => (r.1.1, w.1, (o, r.1.2), r.2) := by
  subst e
  rw [HL', joint, giving, Tamper.hostL, if_pos c, lawWith_map, PMF.map_comp]; rfl
/-- The routines of the layer gated. -/
def tools' : Tools RL' Unit :=
  { up z := table (.top z), «seal» z := table (.seal z), toss z := table (.coin z)
    prf := fun | .pad i j k x => part k <$> table (.pad ((k, x), i, j)) | .gate .. => pure 0 | .coins i s u x => table (.place ⟨i, s, u, x⟩)
    other k x := table (.prf k x), key _ := sample (unif Key), gate x _ := (·, ()) <$> call (Sum.inl (Sum.inl x)) }
theorem plain_eq (P : Setting E) (κ : Dealt) : plain P κ tools' = (plain P κ tools).via Tamper.widen := by
  have prf (x) : (tools.prf x).via (Tamper.widen (D' := Gate.Values)) = tools'.prf x := by rcases x with _ | _ | _ <;> rfl
  have read : (fun z => (tools.read z).via (Tamper.widen (D' := Gate.Values))) = tools'.read := funext fun z => prf _
  have up : (fun z => (tools.up z).via (Tamper.widen (D' := Gate.Values))) = tools'.up := rfl
  have pad (k x S i) : (tools.pad k x S i).via (Tamper.widen (D' := Gate.Values)) = tools'.pad k x S i := by
    simp only [Tools.pad, Common.via_map, via_each, via_ite, prf, Common.via_pure]
  unfold plain Code.via
  congr 1 <;> funext <;>
    simp only [Common.via_bind, Common.via_map, Common.via_pure, via_each, via_ite, via_nonce, via_value, via_lock, via_response, read, up, pad] <;>
    rfl

/-! ## Before the change -/
variable {P₁ : Setting E} {s : Falls.Gate.State}
variable (P₁ s) in
def Early (w : WL' × WR) : Prop := ∃ u, w.1 = marked none u ∧ Link P₁ .start s (u, w.2)
theorem early {p' : Prog _ RL' α} {p : Prog _ RL α} {q : Prog _ RR α}
    (m : ∀ u, lawWith HL' p' (marked none u) = (lawWith HL p u).map fun r => (r.1, marked none r.2)) (h : St P₁ .start s p q) :
    j'.Still (fun _ => Early P₁ s) 0 p' q := by
  rintro _ ⟨_, v⟩ ⟨u, rfl, l⟩ F F' le
  rw [m, avg_map]
  exact h 0 (u, v) l _ F' fun a b r => le _ b ⟨r.1, a.2, rfl, r.2⟩
theorem early_table {z} {q : Prog _ RR _} (h : St P₁ .start s (table z) q) : j'.Still (fun _ => Early P₁ s) 0 (table z) q :=
  early (fun u => (lawWith_call ..).trans (Eq.symm ((congrArg (PMF.map _) (lawWith_call HL _ u)).trans (PMF.map_comp ..)))) h
theorem before (P : Setting E) (κ) : Before (plain P κ tools') j' (sealing P κ) (fun _ _ _ s => Early P₁ s) 0 0 := by
  refine ⟨fun _ _ _ _ _ _ _ => id, fun _ _ _ z => early_table (st_up z), fun _ _ _ _ _ => early_table (st_seal _),
    fun _ _ _ _ k _ _ w r => j'.map (early_table (st_coin _) k w r) fun _ _ _ e => e, fun _ _ s d i k a => early (p := Prod.fst <$>
      tools.gate (.ask d i k a) ()) (fun u => ?_) fun _ w l => ?_, fun _ _ _ _ _ => early_table (st_prf _ _), fun _ _ _ _ _ _ _ r => j'.ret ⟨rfl, r⟩⟩
  · simp only [plain, tools', tools, lawWith_map, lawWith_call, PMF.map_comp]
    rw [law_box none _ (.inr rfl) _ rfl, HL, joint, PMF.map_comp, PMF.map_comp]; rfl
  · exact j.map (leaves_right (L := fun b => b.2 = s) (j_gate (.ask d i k a) l) (leaves_map _ fun _ => rfl)) fun _ _ _ e => ⟨e.2.1, e.1 ▸ e.2.2⟩

/-! ## After the change -/
variable {P : Setting E} {m : Memory E} (W : Tab Table'.Ans)
def LeftOver (w : WL' × WL) : Prop := w.1.2.1 = (some true, w.2.2.1) ∧ w.1.2.2 = w.2.2.2 ∧ Over W w.2.1 w.1.1
def RightOver (w : WR × WR) : Prop := w.1.2 = w.2.2 ∧ Over W w.1.1 w.2.1
theorem left_step (y) : (simJudge HL' HL).Still (fun _ => LeftOver W) 0 ((Tamper.widen y).via (ahead W)) (call y) := by
  rintro _ ⟨⟨T', _, G⟩, T, s, _⟩ ⟨e1, e2, e⟩
  dsimp only at e1 e2 e; subst e1 e2
  rcases y with x | z
  · exact sim_of _ _ _ ((lawWith_call ..).trans (law_box _ x (.inl rfl) _ rfl)) (lawWith_call ..) fun _ => ⟨rfl, rfl, rfl, e⟩
  · obtain ⟨d, f, f', o, a, b⟩ := read_over Table'.law e z
    refine sim_of d (fun v => (v, f' v, (some true, s), G)) (fun v => (v, f v, s, G)) ?_ ?_ fun v => ⟨rfl, rfl, rfl, o v⟩
    · exact (congrArg (lawWith HL' · _) (Common.via_call ..)).trans ((law_ahead ..).trans ((congrArg _ b).trans (PMF.map_comp ..)))
    · exact (lawWith_call ..).trans ((congrArg (PMF.map _) a).trans (PMF.map_comp ..))
theorem right_step (y) : (simJudge HR HR).Still (fun _ => RightOver W) 0 (call y) (ahead W y) := by
  rintro _ ⟨⟨T, u⟩, T', _⟩ ⟨e1, e⟩
  dsimp only at e1 e; subst e1
  rcases y with x | z
  · exact sim_of _ _ _ (lawWith_call ..) (lawWith_call ..) fun _ => ⟨rfl, rfl, e⟩
  · obtain ⟨d, f, f', o, a, b⟩ := read_over Table'.law e z
    refine sim_of d (fun v => (v, f v, u)) (fun v => (v, f' v, u)) ?_ ?_ fun v => ⟨rfl, rfl, o v⟩
    · exact (lawWith_call ..).trans ((congrArg (PMF.map _) a).trans (PMF.map_comp ..))
    · exact (law_ahead ..).trans ((congrArg _ b).trans (PMF.map_comp ..))
omit W in
/-- The base relation, on the tables with the written part. -/
def Late (P : Setting E) (m : Memory E) (s : Falls.Gate.State) (W : Tab Table'.Ans) (w : WL' × WR) : Prop := ∃ u v, LeftOver W (w.1, u) ∧ RightOver W (v, w.2) ∧ Link P m s (u, v)
variable {W} in
theorem late {p : Prog _ RL α} {q : Prog _ RR β} {w u v} {post} (a : LeftOver W (w.1, u)) (b : RightOver W (v, w.2))
    (h : j.J (u, v) p q post) :
    j'.J w ((p.via Tamper.widen).via (ahead W)) (q.via (ahead W))
      fun x y w => ∃ u v, LeftOver W (w.1, u) ∧ RightOver W (v, w.2) ∧ post x y (u, v) := by
  have l := Judge.Still.routed (left_step W) p 0 _ a
  have r := Judge.Still.routed (right_step W) q 0 _ b
  rw [via_self] at l r
  rw [via_via]
  exact chain (chain l h (post'' := fun x y w => ∃ u, LeftOver W (w.1, u) ∧ post x y (u, w.2)) fun _ _ _ _ u _ c d => ⟨u, c.2, c.1 ▸ d⟩) r
    fun _ _ _ _ v _ ⟨u, c, d⟩ e => ⟨u, v, c, e.2, e.1 ▸ d⟩
theorem late_up (W : Edge → Option Pads) (z) : j'.Still (fun _ => Late P m s (written W)) 0 (table (.top z)) (box (.ora (.inl z))) :=
  fun _ _ ⟨_, _, a, b, l⟩ => j'.mono (late a b (st_up z 0 _ l)) fun _ _ _ ⟨u, v, a, b, l⟩ => ⟨l.1, u, v, a, b, l.2⟩
theorem loads {C : Finset Party} (few : #C < P.n) (d : Change) {w} (r : Early P₁ s w) :
    j'.J w (padsAt (picked d C) >>= fun W => valuesAt (picked d C) >>= fun v => (W, ·) <$> call (Sum.inl (Sum.inr v)))
      (padsAt (picked d C) >>= fun W => valuesAt (picked d C) >>= fun v => (W, ·) <$> pure { s with value := v })
      fun a b w => a.1 = b.1 ∧ Late P (fresh C (picked d C)) b.2 (written a.1) w := by
  have less : ∀ (k k' : ℕ) w, k ≤ k' → Early P₁ s w → Early P₁ s w := fun _ _ _ _ => id
  refine j'.bind (still_everywhere (j := j') (T := fun _ => Early P₁ s) less (fun z => ?_) 0 w r) ?_
  · exact .elim (.pure less _) fun _ => .map _ (early_table (st_prf _ _))
  rintro W _ w ⟨rfl, r⟩
  refine j'.bind (still_everywhere (j := j') (T := fun _ => Early P₁ s) less (fun z => ?_) 0 w r) ?_
  · exact .elim (.pure less _) fun _ => .map _ (early_table (st_prf _ _))
  rintro v _ ⟨_, T', k, G'⟩ ⟨rfl, ⟨T, s, G⟩, rfl, -, e, l⟩
  dsimp only at e l; subst e
  refine sim_of (.pure ()) (fun _ => ((W, ()), T, (some true, { s with value := v }), G)) (fun _ => ((W, { s with value := v }), T', k, G')) ?_
    (Eq.symm (PMF.pure_map ..)) fun _ => ?_
  · exact (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.map_comp ..).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..)))))
  have none {P : Setting E} {C K p h} : ¬ Owner P (fresh C K) p h := by
    rintro (⟨_, _, _, a, _⟩ | ⟨_, _, _, _, a, _⟩) <;> cases a
  refine ⟨rfl, (fun z => (written W z).or (T z), _, G), (fun z => (written W z).or (T' z), k, G'), ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, fun _ => rfl⟩,
    (good_fresh P few d).2, rfl, fun z _ => ?_, fun _ _ o => (none o).elim, l.fresh, fun p a _ _ => l.unread p a nofun fun _ => none (C := ∅)⟩
  have := l.cells z fun _ _ o => (none (C := ∅) o).elim
  cases z <;> first | exact this | exact congrArg (Option.or _) this

variable (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool)
attribute [local irreducible] Tamper.Change.passes in
theorem entry (h : 1 ≤ n) (B : Asker S E) :
    Game.chance Gate.late ((gated S F n N rel).run B) ≤ (Commit.real _).chance ((committed S F n N rel).run B) := by
  let fin (b : Bool) (s : Option Bool × Falls.Gate.State) : Bool := b && s.1 == some true
  have e0 : Game.chance Gate.late ((gated S F n N rel).run B) = (Game.on (fun _ : Falls.Gate.Cell => unif Opener) (pure ((), none, .start)) giving
      fun b s => pure (fin b s)).chance ((gated S F n N rel).run B) := by
    refine Tamper.late_on.trans ?_
    unfold Tamper.lateOn
    congr 2
    funext b ⟨o, s⟩
    rcases o with _ | _ | _ <;> cases b <;> simp [Tamper.lastL, fin]
  have e1 := chance_joint (fun _ : Falls.Gate.Cell => unif Opener) (gated S F n N rel) giving (none, .start) fin B
  have e2 := chance_joint (laws Wide.Entry.S.νO fun _ => unif (Commit.Value Wide.Entry.S)) (committed S F n N rel) (Commit.realHost Wide.Entry.S)
    (fun _ => .new) (fun b _ => b) B
  rw [e0, e1, Commit.real, e2]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans
    (Hops.Tool.Hyb.avg_const _ 1).le)) ?_
  let P₁ : Setting E := ⟨F, n, N, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩⟩
  let Both (a : (gated S F n N rel).σ) (b : (committed S F n N rel).σ) (w : WL' × WR) : Prop :=
    (∃ c κ C s, #C < n ∧ a = .inl (c, κ, fresh C, ()) ∧ b = .inl (c, κ, fresh C, s) ∧ Early P₁ s w) ∨
    ∃ c h W κ m s, a = .inr (c, (h, W), κ, m, ()) ∧ b = .inr (c, (h, W), κ, m, s) ∧
      Late ⟨named F h, n, N, .above κ.1.table⟩ m s (written W) w
  have first : j'.J (marked none (fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ((gated S F n N rel).first ())
      ((committed S F n N rel).first ()) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    have s := Judge.Still.start (j := j') (T := fun _ => Early P₁ .start) (fun _ _ _ _ r => r) (fun z => early_table (st_up z)) 0
      (marked none (fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ⟨_, rfl, link_start h⟩
    refine j'.map (j'.map (j'.bind s (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, ()) ∧ b.2 = (κ, fresh ∅, .start) ∧ Early P₁ .start w) ?_)
      (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, ()) ∧ b.2 = (κ, fresh ∅, .start) ∧ Early P₁ .start w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j'.draw _ fun a _ => j'.ret ⟨_, rfl, rfl, r⟩
    · rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨κ, rfl, rfl, r⟩
    · rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨rfl, .inl ⟨_, κ, ∅, _, h, rfl, rfl, r⟩⟩
  have host (x a b w) (r : Both a b w) :
      j'.J w ((gated S F n N rel).host x a) ((committed S F n N rel).host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨c, κ, C, s, few, rfl, rfl, u⟩ | ⟨c, g, W, κ, m, s, rfl, rfl, u, v, a, b, l⟩ := id r
    · rcases x with (x | d) | y
      · refine j'.map (j'.map ((before (P₁ := P₁) _ κ).serve ⟨F, n, N, .above κ.1.table⟩ (k := 0) rfl x few u) (post := fun a b w => a.1 = b.1 ∧
          ∃ C s, #C < n ∧ a.2 = (κ, fresh C, ()) ∧ b.2 = (κ, fresh C, s) ∧ Early P₁ s w) ?_) ?_
        · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ w ⟨e, C, few, rfl, rfl, u⟩; exact ⟨e, C, _, few, rfl, rfl, u⟩
        · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, C, s, few, rfl, rfl, u⟩; exact ⟨e, .inl ⟨c, κ, C, s, few, rfl, rfl, u⟩⟩
      · cases c
        · exact j'.ret ⟨rfl, r⟩
        let g := handle F n N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
        refine j'.map (j'.map (loads (P := ⟨named F g, n, N, .above κ'.1.table⟩) few d u) (post := fun a b w => ∃ W s,
          a = (d.passes κ.1, (g, W), κ', fresh C (picked d C), ()) ∧ b = (d.passes κ.1, (g, W), κ', fresh C (picked d C), s) ∧
            Late ⟨named F g, n, N, .above κ'.1.table⟩ (fresh C (picked d C)) s (written W) w) ?_) ?_
        · rintro ⟨W, _⟩ ⟨_, s⟩ w ⟨rfl, u⟩; exact ⟨W, s, rfl, rfl, u⟩
        · rintro _ _ w ⟨W, s, rfl, rfl, u⟩; exact ⟨rfl, .inr ⟨_, g, W, κ', _, s, rfl, rfl, u⟩⟩
      · cases c
        exacts [j'.draw _ fun y _ => j'.ret ⟨rfl, .inl ⟨true, _, C, s, few, rfl, rfl, u⟩⟩, j'.ret ⟨rfl, r⟩]
    · rcases x with (x | d) | y
      swap; · exact j'.ret ⟨rfl, r⟩
      swap; · exact j'.ret ⟨rfl, r⟩
      let P : Setting E := ⟨named F g, n, N, .above κ.1.table⟩
      have t := late a b (leaves_post (j_serve κ x l) (serve_step _ _ x m ()))
      rw [Code.serve_via, Code.serve_via, Code.serve_via, ← plain_eq] at t
      refine j'.map (j'.map (j'.map t (post := fun a b w => a.1 = b.1 ∧ ∃ m s, a.2 = (κ, m, ()) ∧ b.2 = (κ, m, s) ∧ Late P m s (written W) w) ?_)
        (post := fun a b w => a.1 = b.1 ∧ ∃ m s, a.2 = ((g, W), κ, m, ()) ∧ b.2 = ((g, W), κ, m, s) ∧ Late P m s (written W) w) ?_) ?_
      · rintro ⟨_, m, _⟩ ⟨_, _, s⟩ w ⟨u, v, a, b, st, e, rfl, l⟩; exact ⟨e, m, s, rfl, rfl, u, v, a, b, l st⟩
      · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, m, s, rfl, rfl, l⟩; exact ⟨e, m, s, rfl, rfl, l⟩
      · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, m, s, rfl, rfl, l⟩; exact ⟨e, .inr ⟨c, g, W, κ, m, s, rfl, rfl, l⟩⟩
  have last (o a b w) (r : Both a b w) : j'.J w ((gated S F n N rel).last o a) ((committed S F n N rel).last o b) fun b b' _ => b = b' := by
    obtain ⟨c, κ, C, s, few, rfl, rfl, u⟩ | ⟨_ | _, g, W, κ, m, s, rfl, rfl, l⟩ := r
    exacts [j'.ret rfl, j'.ret rfl, j'.map (Judge.Still.forges (fun _ _ _ _ => id) (late_up W) _ o _ 0 w l) fun _ _ _ r => r.1 ▸ rfl]
  refine j'.bind (post := fun b b' _ => b = b') first (fun a b w r => ?_) _ _ fun a b e => ?_
  · rw [← r.1]
    exact j'.bind (Judge.serve host (B a.1) a.2 b.2 w r.2) fun a b w r => by rw [← r.1]; exact last a.1 a.2 b.2 w r.2
  · exact indB_le fun c => (show a.1 = b.1 from e) ▸ (Bool.and_eq_true_iff.1 c).1

/-! ## Counts -/
/-- The weight of the calls of the gate, where an oracle call costs at most o and a message at most b. -/
theorem costs {w : Falls.Gate.Call → ℕ} {o b : ℕ} (ask : ∀ d i k a, w (.ask d i k a) ≤ o) (edge : ∀ e, w (.edge e) = 0)
    (free : ∀ d i a o, w (.free d i a o) = 0) (send : ∀ d i P I r, w (.send d i P I r) ≤ b) {B : Asker S E} {q m : ℕ}
    (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B m) :
    Whole.Costs (Sum.elim w fun _ => 0) ((gated S F n N rel).run B ()) (o * q + b * m) := by
  let w' : Falls.Gate.Call ⊕ Gate.Values → ℕ := Sum.elim w fun _ => 0
  let ρ : Rates := ⟨0, o, 0, 0, b, 0, 0⟩
  have wide {α : Type} {p : Prog _ RL α} {k} (c : Whole.Costs (sided w 0) p k) : Whole.Costs (sided w' 0) (p.via Tamper.widen) k :=
    costs_via (fun | .inl _ => costs_call _ le_rfl | .inr _ => costs_call _ le_rfl) c
  have read (W) {α : Type} {p : Prog _ RL' α} {k} (c : Whole.Costs (sided w' 0) p k) : Whole.Costs (sided w' 0) (p.via (ahead W)) k :=
    costs_via (fun | .inl _ => costs_call _ le_rfl | .inr _ => costs_elim (costs_call _ le_rfl) fun _ => trivial) c
  have serve (P : Setting E) (κ x m) : Whole.Costs (sided w' 0) ((plain P κ tools').serve P x (m, ())) (ρ.of x) := by
    rw [plain_eq, ← Code.serve_via]
    exact wide (Spent.costs ((follows P κ (plain P κ tools).gate (fun _ _ _ _ _ => costs_map (costs_map (costs_call _ (ask ..)))) edge free send).serve
      x m 0 () () _ (zero_add _).le))
  have up (z) : (countJudge (sided w' 0)).Still (0 + · ≤ ·) 0 (table (R := Named Falls.Gate.Call.Reply Gate.Values) (.top z)) (table (.top z)) :=
    still_count (costs_call _ le_rfl)
  have less : ∀ k k' n : ℕ, k ≤ k' → 0 + k' ≤ n → 0 + k ≤ n := fun _ _ _ => by omega
  have all {ι β : Type} [Finite ι] {f : ι → Prog _ RL' β} (c : ∀ i, Whole.Costs (sided w' 0) (f i) 0) : Whole.Costs (sided w' 0) (everywhere f) 0 :=
    costs_map (costs_each (n := 0) fun _ => c _)
  have pays : Pays (gated S F n N rel) w' 0 (rate ρ.of 0) 0 0 := by
    unfold gated loaded vault
    refine pays_staged (fun _ => ?_) (fun x s => ?_) (fun x s => ?_) (fun _ _ => ?_) (fun d s => ?_) fun o s => ?_
    · exact costs_map (costs_add (m := 0) (Spent.costs (Judge.Still.start less up 0 (0 : ℕ) le_rfl)) fun _ _ _ => trivial)
    · refine costs_map (costs_map ?_)
      rw [← Code.serve_via]; exact read _ (serve ..)
    · refine costs_map ?_
      cases x
      case ora z => exact serve _ s.1 (.ora z) s.2.1
      case mark i => exact costs_map (serve _ s.1 (.mark i) s.2.1)
      all_goals trivial
    · exact fun _ _ => trivial
    · exact costs_map (costs_add (m := 0) (all fun _ => costs_elim trivial fun _ => costs_map (costs_call _ le_rfl)) fun _ =>
        costs_add (m := 0) (all fun _ => costs_elim trivial fun _ => costs_map (costs_call _ le_rfl)) fun _ => costs_map (costs_call _ le_rfl))
    · exact costs_map (Spent.costs (Judge.Still.forges less up _ o _ 0 (0 : ℕ) le_rfl))
  have c (i) : Whole.Costs (rate ρ.of 0) (B i) (o * q + b * m) := (costs_of_two (a := o) (b := b) (h i) (h' i)).weaken (by
    rintro ((x | _) | _)
    exacts [by cases e : x.isOra <;> simp [rate, Rates.of, onBelow, ρ, e], zero_le, zero_le]) le_rfl
  exact costs_aside _ (Whole.costs_le (pays.first _) (fun y => costs_add (costs_serve pays.host (c y.1) y.2) fun r => pays.last r.1 r.2) (by omega))
end Entry
theorem gates_of (bound : Gate.Bound) : Gates := fun S _ F n N rel B h _ _ q m a b => by
  have asks := Entry.costs S F n N rel (w := fun x => x.isAsk.toNat) (o := 1) (b := 0) (fun _ _ _ _ => le_rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => le_rfl) a b
  have sends := Entry.costs S F n N rel (w := fun x => x.isSend.toNat) (o := 0) (b := 1) (fun _ _ _ _ => le_rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => le_rfl) a b
  exact (bound _ q m (Law.calls_mono (asks.calls (by rintro (_ | _) <;> exact le_rfl)) (by omega))
    (Law.calls_mono (sends.calls (by rintro (_ | _) <;> exact le_rfl)) (by omega))).trans (add_le_add_left (Entry.entry S F n N rel h B) _)
end Graupel.Adaptive.After
