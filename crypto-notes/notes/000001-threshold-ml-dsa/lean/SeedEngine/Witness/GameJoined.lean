import SeedEngine.Witness.GameJoinedTools
/-! # Control in the game: joined products that lose a term

Three honest holders prepare a batch that draws a residue `a`, keeps `a · a + 1 · 1` and folds once. The check lists one joined product,
which takes the first term alone. The program meets all rules but `Shape.joins`. The coordinator takes 1 off the reply at the kept place
and adds all other messages as it should. Unless the coin of the level meets a node, two holders pass with points of `a²`. In each use of
the functionality their points give `a² + 1`. -/
noncomputable section
namespace SeedEngine.Witness.NoLevel.Lossy
open Common Finset Function Classical Setting Proof.Promise Witness.Small
open scoped ENNReal

/-- The constant 1. -/
def one : D.Wire res := wire 0 fun _ => 1

/-- The joined product that takes the first product alone. -/
def first' : JoinedProduct Z := ⟨fun i => if i = 0 then 1 else 0, fun i => if i = 0 then 1 else 0⟩

/-- The program. It keeps `a · a + 1 · 1`, and its check lists the first product. -/
@[reducible] def lossy : D.Program :=
  { square with
    role := fun _ => .kept {1, 2, 3} ⟨[(given true, given true), (one, one)], []⟩
    joins := fun c _ => match c with
      | .odd _ => some [first']
      | _ => none }

/-- The profile. -/
@[reducible] def Y : D.Profile where
  parse x := some ⟨lossy, x.salt, fun _ _ => x.source⟩
  read _ _ e := some (unpack e)
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

/-! ## The rules -/

theorem wire_one (o) (h : D.Hand) (e : D.Replies) : lossy.wire one o h e = 1 := by
  cases o <;> simp [Program.wire, one, wire, Points.at, Points.point]

theorem not_linked : ¬ lossy.Linked := NoLevel.not_linked

theorem row_none (c o W v l) (h : l ≠ .place ()) : lossy.row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | place p => exact absurd rfl h
  | claim n => exact n.elim
  | _ => exact NoLevel.row_none c o W v _ h

theorem entries_place (a c o W v s) : Program.entries { lossy with scale := a } c o W v s =
    (lossy.row c o W v (.place ())).prods.map fun t => (Program.omega { lossy with scale := a } c v (.place ()) * t.2.1, t.2.2) := by
  refine List.flatMap_cons.trans ((congrArg _ (List.flatMap_eq_nil_iff.2 fun l hl => ?_)).trans ?_)
  · erw [row_none _ _ _ _ _ (ne_of_mem_erase (mem_toList.1 hl))]
    rfl
  · rw [List.append_nil, List.filter_eq_self.2 fun _ _ => by simp]
    rfl

theorem shape : (muted lossy).Shape Y :=
  { NoLevel.shape with
    places := fun p => by
      simp [muted, relaid, Program.Fitted, Program.Panel, Form.All, Program.Checks, Program.Placed, Program.span, given, wire, one]
      exact ⟨.odd (), rfl⟩
    folds := fun c o W v s => by
      rcases c with _ | _ | r
      · exact (if_neg fun f => f rfl).mpr (.inl (entries_place ..))
      · exact (if_pos (List.cons_ne_nil _ _)).mpr fun i hi => ⟨i, ⟨Nat.lt_succ_of_le hi, rfl⟩, fun _ h => Option.some.inj h.2⟩
      · exact r.elim
    packs := nofun
    late := fun _ a b => absurd b a.not_ge
    joins := muted_joins _ }

theorem separates : lossy.Separates := fun c W v _ a h l e => by
  by_cases k : l = .place ()
  · subst k
    rw [sum_eq_single (.place ()) (fun l _ k => by simp [row_none _ _ _ _ _ k, Row.value])
      (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
    simpa using h
  · simp [row_none _ _ _ _ _ k, Row.value]

theorem truth_eq (h : D.Hand) (x e) : lossy.truth h x e () = drawn h.t * drawn h.t + 1 - ∑ U, (h.t U).2 := by
  have a (e) : lossy.wire (given true) none h e = drawn h.t := (NoLevel.wire_none ..).trans (add_zero _)
  show 1 * (lossy.wire (given true) none h _ * lossy.wire (given true) none h _) +
    (1 * (lossy.wire one none h _ * lossy.wire one none h _) + 0) + 0 - ∑ U, (h.t U).2 = _
  rw [a, wire_one]
  ring

theorem output_eq (h : D.Hand) (x named r b) : lossy.wire (given b) none h (lossy.run h x named (r + 1)) =
    if b then drawn h.t else drawn h.t * drawn h.t + 1 := by
  have run : lossy.run h x named (r + 1) () = drawn h.t * drawn h.t + 1 - ∑ U, (h.t U).2 := by
    induction r with
    | zero =>
      have f : lossy.Formed () := trivial
      rw [Program.run.eq_2]
      beta_reduce
      rw [if_pos rfl, if_pos f, truth_eq]
    | succ r ih =>
      rw [← ih, Program.run.eq_2 _ _ _ _ (r + 1)]
      exact if_neg (show 1 ≠ r + 1 + 1 by omega)
  cases b
  · exact (NoLevel.wire_none ..).trans ((congrArg _ run).trans (add_sub_cancel ..))
  · exact (NoLevel.wire_none ..).trans (add_zero _)

theorem good : GoodButJoins lossy (matching lossy) Y := by
  have yes : lossy.Matched () := trivial
  have sealed : lossy.Sealed := fun _ => trivial
  have same : ∀ {h h' : D.Hand}, (matching lossy).Alike h h' → drawn h.t = drawn h'.t := fun k => (sum_plus k.1 _).2 k.2.1
  refine ⟨shape, separates, fun _ _ _ c => c.elim, fun t => ?_, fun h h' x e p _ k _ _ _ => ?_, ⟨fun h h' _ k => ?_,
    fun _ _ => sealed⟩, fun h h' x named r _ k _ _ => ?_, fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · exact ⟨fun a k k' => Prod.ext (by simpa [pick, matching] using k) (by simpa [pick, matching] using k' () yes),
      fun m => ⟨((t D.plus).1, m ()), by simp [pick, matching], fun _ _ => by simp [pick, matching]⟩⟩
  · rw [truth_eq, truth_eq, same k, sub_right_inj]
    exact sum_plus k.1 _
  · exact ⟨fun _ _ _ _ _ ⟨_, _, k⟩ => (by cases k), fun _ _ _ _ _ _ _ k => (by cases k), fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ k => (by cases k), fun _ => rfl⟩
  · refine ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => (by cases k), rfl⟩, fun d => ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun _ => rfl,
      fun _ s o u e => ?_⟩⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' d
    cases e
    rw [output_eq, output_eq, same k]

/-! ## The check is that of the square -/

theorem products_eq (o W v s) : lossy.products (.odd ()) o W v s = square.products (.odd ()) o W v s := by
  rw [Program.products_alone (P := square) rfl, NoLevel.entries_place]
  refine (congrArg (fun L => [first'.on L]) (entries_place ..)).trans ?_
  simp [JoinedProduct.on, first', Program.row, Program.formRow, sum_range_succ]
  exact ⟨rfl, rfl⟩

theorem not_joins : ¬ lossy.Joins := fun h => by
  have := h (.odd ()) none ⟨⟨0, fun _ _ => none, 0, 0⟩, fun _ => Classical.arbitrary _⟩ [⟨0, 1, 0, 0⟩] ()
  rw [products_eq, Program.products_alone rfl, NoLevel.entries_place] at this
  replace this := this.trans (congrArg (fun L => (List.map _ L).sum) (entries_place ..))
  replace this : (0 : Z) = 1 * (1 * 1) * (1 * lossy.wire one none _ _) * lossy.wire one none _ _ + 0 := add_left_cancel this
  rw [wire_one] at this
  exact zero_ne_one (this.trans (by ring))

theorem batch_eq (o W v) : lossy.batch (.odd ()) o W v = square.batch (.odd ()) o W v := by
  have e : lossy.products (.odd ()) o W v = square.products (.odd ()) o W v := funext (products_eq o W v)
  unfold Program.batch
  rw [e]
  exact congrArg (Triple.mk _ _) (funext fun s => congrArg (fun L : List Z => -L.sum) (List.map_congr_left fun l _ => by cases l <;> rfl))

theorem folded_eq (o W v) : ∀ i, lossy.folded (.odd ()) o W v i = square.folded (.odd ()) o W v i
  | 0 => batch_eq o W v
  | i + 1 => by
    simp only [Program.folded, folded_eq o W v i]
    rfl

theorem blinded_eq (o W v b) : lossy.blinded (.odd ()) o W v b = square.blinded (.odd ()) o W v b := by
  have f : square.Folds (.odd ()) := List.cons_ne_nil _ _
  have same (i s) : lossy.tested (.odd ()) o W v i s = square.tested (.odd ()) o W v i s := by
    cases i
    · exact (if_neg not_linked).trans (if_neg not_linked).symm
    · rw [Program.tested, Program.tested, if_pos f, if_pos (by exact f), folded_eq]
      rfl
  simp only [Program.blinded, same]

/-! ## The environment -/

/-- The replies: the sum less 1 at the kept place, and the sums at the level. -/
def lowered (o : Fin 4 → D.Sent) : D.Str := (added o (.prog ()) - 1, 0, 0)
@[inherit_doc lowered] def second (o : Fin 4 → D.Sent) : D.Str := (0, 0, fun m => added o (.level (.odd ()) 0 m))

/-- The steps from Join to Verdict. -/
def middle (m₁ m₂ m₃ : Started) : Prog D.Call (Call.Ans D) Unit := do
  let a ← ask (.join 1 1 (mac m₂ 1 + mac m₃ 1) fun _ => ())
  let b ← ask (.join 2 1 (mac m₁ 2 + mac m₃ 2) fun _ => ())
  let c ← ask (.join 3 1 (mac m₁ 3 + mac m₂ 3) fun _ => ())
  let o₁ ← round (lowered ![.stop, a, b, c])
  let o₂ ← round (second o₁)
  let o₃ ← round (third o₂)
  let _ ← ask (.verdict 1 1 (toward (o₃ 2) 1 + toward (o₃ 3) 1))
  ask (.verdict 2 1 (toward (o₃ 1) 2 + toward (o₃ 3) 2))

/-- The event: all formed one name, holders 1 and 2 passed, and their points of the kept wire do not give the square plus 1. -/
def attack : Prog D.Call (Call.Ans D) Prop := do
  let _ ← ask (.fix fun _ => zero)
  let a ← ask (.draw 1)
  let b ← ask (.draw 2)
  let c ← ask (.draw 3)
  let m₁ ← ask (.start 1 (name a b c) 0)
  let m₂ ← ask (.start 2 (name a b c) 0)
  let m₃ ← ask (.start 3 (name a b c) 0)
  let _ ← middle m₁ m₂ m₃
  let r₁ ← ask (.result 1 1)
  let r₂ ← ask (.result 2 1)
  pure (∃ rid o₁ o₂, m₁.map Prod.fst = some rid ∧ m₂.map Prod.fst = some rid ∧ m₃.map Prod.fst = some rid ∧
    r₁ = some o₁ ∧ r₂ = some o₂ ∧ value o₁ o₂ false ≠ value o₁ o₂ true * value o₁ o₂ true + 1)

/-! ## Sums of honest messages -/

theorem last_eq : lossy.last = 3 := NoLevel.last_eq

theorem no_owner (x : D.Spot) : lossy.owner x = none := by
  cases x with
  | nbit j t _ => exact t.2.elim0
  | note j t => exact t.2.elim0
  | kbit j t _ => exact t.2.elim0
  | part j i => exact i.elim0
  | _ => rfl

/-- A run with the salts `ν`, after Join. -/
def run (ν : Fin 4 → Dg) (v : D.View) (sent : D.Msg) : D.Live :=
  ⟨⟨lossy, ν, fun _ _ => default⟩, 0, fun _ _ => none, 0, 0, v, sent, fun _ => none⟩

/-- What a holder sends after the view `v`. -/
def spoken (t : D.Table) (ν : Fin 4 → Dg) (v : D.View) (j : D.H) : D.Sent := (sending Y (run ν v 0) t j ()).1

variable {s : D.Real} {T : Tb D} {i : D.H} {ν : Fin 4 → Dg} {rid : D.Dg} {t : D.Table} {v : D.View}

/-- The pads cancel in the sum of the messages at a place. -/
theorem added_eq {o : Fin 4 → D.Sent} (ho : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), o j = spoken t ν v j) (lt : v.len < 3) {y : D.Spot}
    (hy : lossy.when y = v.len + 1) (hs : lossy.senders y = {1, 2, 3}) :
    added o y = ∑ j ∈ lossy.senders y, lossy.term (some j) (world t v.rid) v.seen y := by
  have nb : ¬ y.IsBundle := fun ⟨b, _⟩ => b.elim
  rw [hs, added, ← add_zero (∑ j ∈ _, lossy.term _ _ _ _),
    ← Proof.Pad.sum_signed {1, 2, 3} fun a => t.pad (v.len + 1 : ℕ) v.now a y, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have w : lossy.when y = v.len + 1 ∧ j ∈ lossy.senders y := ⟨hy, hs ▸ hj⟩
  rw [ho j hj, spoken, sending, if_pos (by exact last_eq ▸ lt)]
  refine (if_neg fun k => Option.some_ne_none _ (k.2.symm.trans (no_owner y))).trans ((if_pos w).trans ?_)
  have cut (d) : lossy.cut y d = d := by cases y <;> rfl
  refine (cut _).trans ((if_pos w).trans ?_)
  refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (if_neg nb)) (by cases y <;> rfl)) ((add_zero _).trans ?_)
  rw [filter_true, show (run ν v 0).req.prog.senders y = {1, 2, 3} from hs]
  rfl

theorem place_sum (u) : ∑ j ∈ lossy.senders (.prog ()), lossy.term (some j) (world t rid) u (.prog ()) =
    drawn (t.src rid) * drawn (t.src rid) + 1 - ∑ U, (t.src rid U).2 := by
  refine (Proof.Game.sum_terms (P := muted lossy) (y := .prog ()) (D := fun _ => world t rid) (S := Set.univ) ok shape
    (Proof.Game.Errors.spread_self ⟨fun _ _ => ⟨trivial, rfl⟩, fun _ l => l.elim⟩) one_ne_zero rfl nofun (fun ⟨_, _, _, k⟩ => nomatch k)
    (Set.subset_univ _) (fun _ _ l => l.elim) u).trans (Eq.trans ?_ (truth_eq (world t rid).toHand 0 (lossy.replies u)))
  exact congrArg₂ (fun a b : Z => a - b) rfl (one_mul _)

theorem check_sum (u) {y : D.Spot} (hy : (∃ m, y = .level (.odd ()) 0 m) ∨ y = .opened (.odd ()) ()) (w : square.when y ≠ 0) :
    ∑ j ∈ lossy.senders y, lossy.term (some j) (world t rid) u y = square.term none (world t rid) u y := by
  rw [← Proof.Game.sum_terms ok NoLevel.shape (spread t rid) w (NoLevel.no_owner y) (fun ⟨b, _⟩ => b.elim)
    (fun ⟨_, _, _, k⟩ => nomatch k) (Set.subset_univ _) (fun _ _ l => l.elim) u]
  rcases hy with ⟨m, rfl⟩ | rfl
  · exact sum_congr rfl fun j _ => by rw [Program.term, Program.term, folded_eq]
  · exact sum_congr rfl fun j _ => by rw [Program.term, Program.term, folded_eq]

theorem toward_sum (h : ∀ k, ∑ s, square.tested (.odd ()) none (world t v.rid) v.seen k s = 0) {w : Fin 4}
    (hw : w ∈ ({1, 2, 3} : Finset (Fin 4))) :
    ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), (run ν v 0).toward Y t w j (.odd ()) = 0 := by
  have b := Proof.Game.sum_blinded ok NoLevel.shape (spread t v.rid) (fun _ l => l.elim) (Set.subset_univ _) (.odd ()) v.seen
    (fun _ U => t.blind v.rid U w (.odd ())) _ fun _ _ _ _ => rfl
  simp only [h, mul_zero, sum_const_zero] at b
  refine Eq.trans ?_ (sum_add_distrib.trans ((congrArg₂ (· + ·) b
    (Proof.Pad.sum_signed {1, 2, 3} fun a => t.verdict v.now w a (.odd ()))).trans (add_zero _)))
  refine sum_congr rfl fun j hj => (if_pos (mem_singleton_self _)).trans (congrArg₂ (· + ·) ((if_pos hj).trans (blinded_eq ..)) ?_)
  exact congrArg (Finset.sum · _) ((if_pos hj).trans (congrArg (erase · j) (insert_eq_of_mem hw)))

/-- The view after one more reply. -/
def next (v : D.View) (e : D.Str) (d : D.Dg × D.Coins × D.Tail) : D.View := v.snoc (lossy.keep (v.len + 1) (unpack e)) (d.1, d.2.1)

/-- **The replies are true for the square,** so all tested wires are zero. -/
theorem tested_zero {e₁ e₂ e₃ : D.Str} {a b c} (h₁ : e₁.1 = drawn (t.src rid) * drawn (t.src rid) - ∑ U, (t.src rid U).2)
    (h₂ : ∀ m : Fin 14, m.val < 2 → e₂.2.2 m = square.term none (world t rid) (next ⟨rid, []⟩ e₁ a).seen (.level (.odd ()) 0 m))
    (h₃ : e₃.2.1 = square.term none (world t rid) (next (next ⟨rid, []⟩ e₁ a) e₂ b).seen (.opened (.odd ()) ())) (k) :
    ∑ s, square.tested (.odd ()) none (world t rid) (next (next (next ⟨rid, []⟩ e₁ a) e₂ b) e₃ c).seen k s = 0 := by
  have f : square.Folds (.odd ()) := List.cons_ne_nil _ _
  rcases k with _ | k
  · exact sum_eq_zero fun _ _ => if_neg not_linked
  replace h₁ : e₁.1 = drawn (world t rid).t * drawn (world t rid).t - ∑ U, ((world t rid).t U).2 := h₁
  generalize hW : world t rid = W at *
  generalize h1 : (next ⟨rid, []⟩ e₁ a).seen = u₁ at *
  generalize h2 : (next (next ⟨rid, []⟩ e₁ a) e₂ b).seen = u₂ at *
  generalize h3 : (next (next (next ⟨rid, []⟩ e₁ a) e₂ b) e₃ c).seen = u₃
  have s₁ : ∀ k ≤ 1, u₃.step k = u₁.step k := fun k hk => by subst h1 h3; interval_cases k <;> rfl
  have s₂ : ∀ k ≤ 2, u₃.step k = u₂.step k := fun k hk => by subst h2 h3; interval_cases k <;> rfl
  have keep (r e y) (hy : lossy.when y = r + 1) (np : ¬ y.IsBundle) : lossy.keep (r + 1) (unpack e) y = unpack e y :=
    if_pos ⟨hy, r.succ_ne_zero, np, fun _ _ => rfl⟩
  have opens : square.when (.opened (.odd ()) ()) = 2 + 1 := (if_pos f).trans closing_eq
  have r₁ : square.replies u₃ () = e₁.1 := by subst h3; exact keep 0 e₁ (.prog ()) rfl nofun
  have r₃ : square.reply u₃ (.opened (.odd ()) ()) = e₃.2.1 := by
    rw [Program.reply, opens]
    subst h3
    exact keep 2 e₃ _ opens nofun
  have r₂ (m : Fin 14) (hm : m.val < 2) : square.reply u₃ (.level (.odd ()) 0 m) = e₂.2.2 m := by
    have w : square.when (.level (.odd ()) 0 m) = 1 + 1 := if_pos ⟨Nat.zero_lt_one, hm⟩
    rw [Program.reply, w]
    subst h3
    exact keep 1 e₂ _ w nofun
  simp only [Program.tested, if_pos f]
  refine (Proof.Check.tested_eq_zero_iff _ _).2 ⟨?_, fun s => ?_⟩ k
  · have err : (square.batch (.odd ()) none W u₃).error (2 * 1) = 0 := by
      refine (Proof.Game.Errors.batch_error NoLevel.shape f none).trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      refine mul_eq_zero_of_right _ ?_
      by_cases e : l = .place ()
      · subst e
        have one (x) : square.wire (given true) none W.toHand x = drawn W.t := (NoLevel.wire_none ..).trans (add_zero _)
        simp [Program.row, Program.formRow, Row.value, Program.linear, only, r₁, h₁, one, Program.masked, Points.at]
      · simp [NoLevel.row_none _ _ _ _ _ e, Row.value]
    have gap (m : Fin 14) (hm : m.val < 2) : ∑ s, (square.batch (.odd ()) none W u₃).part ringF.node 2 1 (ringF.node (m + 1)) s -
        square.levelWire (.odd ()) none W u₃ 0 (m + 1) = 0 := by
      rw [Program.levelWire, dif_pos ⟨Nat.zero_lt_one, m.2⟩, Proof.Game.ChainLuck.batch_congr NoLevel.shape s₁]
      erw [r₂ m hm, h₂ m hm]
      simp [Program.term, weights, Program.folded]
    have all := Proof.levelError Unit Z ringF.node ringF.nodes 2 1 one_le_two (by norm_num) (square.batch (.odd ()) none W u₃) ()
      (square.levelWire (.odd ()) none W u₃ 0) ((u₃.step 2).coins (.odd ())).2
    have g₁ : ∑ s, (square.batch (.odd ()) none W u₃).part ringF.node 2 1 (ringF.node 1) s -
        square.levelWire (.odd ()) none W u₃ 0 1 = 0 := gap 0 (by decide)
    have g₂ : ∑ s, (square.batch (.odd ()) none W u₃).part ringF.node 2 1 (ringF.node 2) s -
        square.levelWire (.odd ()) none W u₃ 0 2 = 0 := gap 1 (by decide)
    refine Eq.trans rfl (all.trans ?_)
    rw [err, show Ico 1 2 = {1} from rfl, show Ico 1 (2 * 2 - 1) = {1, 2} from rfl, sum_pair (by decide), sum_singleton]
    beta_reduce
    rw [g₁, g₂]
    ring
  · rw [r₃, h₃, show (square.blocks (.odd ())).length = 1 from rfl, Proof.Game.ChainLuck.folded_congr NoLevel.shape (i := 1) s₂]
    exact one_mul _

/-! ## The engine -/

/-- A coin of round 2 meets a node. -/
def Near : (z : D.Hash) → Hash.Ans D z → Prop
  | .chain r .., a => r = 2 ∧ Meets ringF.node (a.2.1 (.odd ())).2
  | _, _ => False

/-- The holders in `S` have the view `v`, on the streams `t`. -/
def At (s : D.Real) (t : D.Table) (ν : Fin 4 → Dg) (v : D.View) (S : Finset (Fin 4)) : Prop :=
  s.table lossy = t ∧ ∀ j ∈ S, ∃ m, s.runs j 1 = .live (run ν v m)

theorem sending_run (m j) : (sending Y (run ν v m) t j ()).1 = spoken t ν v j ∧ ∃ m', (sending Y (run ν v m) t j ()).2 = run ν v m' := by
  unfold spoken sending
  by_cases h : v.len < lossy.last
  · rw [if_pos (by exact h), if_pos (by exact h)]
    exact ⟨rfl, _, rfl⟩
  · rw [if_neg (by exact h), if_neg (by exact h)]
    exact ⟨rfl, _, rfl⟩

theorem step_join {y Q} (ht : s.table lossy = t) (hL : s.runs i 1 = .joining (run ν ⟨rid, []⟩ 0))
    (hy : y = ∑ j ∈ lossy.targets.erase i, t.join rid j i)
    (h : ∀ s' m, s'.runs i 1 = .live (run ν ⟨rid, []⟩ m) → Next s s' i → Q (spoken t ν ⟨rid, []⟩ i, s') T) :
    Ends (engine Y (.join i 1 y fun _ => ()) s) T Q := by
  subst ht
  obtain ⟨a, m, b⟩ := sending_run (t := s.table lossy) (ν := ν) (v := ⟨rid, []⟩) 0 i
  exact ends_join (X := Y) hL rfl hy (h _ m ((put_self ..).trans (congrArg _ b)) (next_put s i _ rfl rfl))

theorem step_reply {e m Q} (ht : s.table lossy = t) (hL : s.runs i 1 = .live (run ν v m)) (lt : v.len < 3)
    (bad : ∀ r T', Bad Near T' → Q r T')
    (h : ∀ d T' s' m', T' (.chain (v.len + 1) v.now e) = some d → Grows T T' → s'.runs i 1 = .live (run ν (next v e d) m') →
      Next s s' i → Q (spoken t ν (next v e d) i, s') T') :
    Ends (engine Y (.reply i 1 e ()) s) T Q := by
  subst ht
  refine ends_reply_bad (X := Y) (W := Near) hL rfl (by exact last_eq ▸ lt) rfl
    (fun x k => Option.some_ne_none _ (k.symm.trans (no_owner x))) (fun _ _ => trivial) (fun a c k hk r z => ?_) bad fun d T' k g => ?_
  · rcases c with _ | _ | c
    · exact absurd hk (Nat.not_lt_zero _)
    · obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      exact ⟨r, z⟩
    · exact c.elim
  · obtain ⟨a, m', b⟩ := sending_run (t := s.table lossy) (ν := ν) (v := next v e d) m i
    have := h d T' { s with runs := put s.runs i 1 (.live (sending Y (run ν (next v e d) m) (s.table lossy) i ()).2) } m' k g
      ((put_self ..).trans (congrArg _ b)) (next_put s i _ rfl rfl)
    rw [← a] at this
    exact this

theorem round_run {e} (h : At s t ν v {1, 2, 3}) (lt : v.len < 3) : Runs (engine Y) (round e) s T fun o s' T' => Bad Near T' ∨
    ∃ d, At s' t ν (next v e d) {1, 2, 3} ∧ ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), o j = spoken t ν (next v e d) j := by
  obtain ⟨m₁, h₁⟩ := h.2 1 (by decide)
  obtain ⟨m₂, h₂⟩ := h.2 2 (by decide)
  obtain ⟨m₃, h₃⟩ := h.2 3 (by decide)
  refine runs_call.2 (step_reply h.1 h₁ lt (fun _ _ b => runs_bad b fun _ _ _ => .inl) fun d T₁ s₁ _ k₁ g₁ o₁ n₁ => runs_call.2 ?_)
  have t₁ := (congrFun n₁.table _).trans h.1
  refine step_reply t₁ ((n₁.other 2 (by decide)).trans h₂) lt (fun _ _ b => runs_bad b fun _ _ _ => .inl)
    fun d' T₂ s₂ _ k₂ g₂ o₂ n₂ => runs_call.2 ?_
  obtain rfl := g₂.eq k₁ k₂
  have t₂ := (congrFun n₂.table _).trans t₁
  refine step_reply t₂ ((n₂.other 3 (by decide)).trans ((n₁.other 3 (by decide)).trans h₃)) lt (fun _ _ b => .inl b)
    fun d T₃ s₃ _ k₃ g₃ o₃ n₃ => ?_
  obtain rfl := g₃.eq k₂ k₃
  refine .inr ⟨d, ⟨(congrFun n₃.table _).trans t₂, fun j hj => ?_⟩, fun j hj => ?_⟩ <;>
    simp only [mem_insert, mem_singleton] at hj <;> rcases hj with rfl | rfl | rfl
  exacts [⟨_, (n₃.other 1 (by decide)).trans ((n₂.other 1 (by decide)).trans o₁)⟩, ⟨_, (n₃.other 2 (by decide)).trans o₂⟩, ⟨_, o₃⟩,
    rfl, rfl, rfl]

theorem step_verdict {y m Q} (ht : s.table lossy = t) (hL : s.runs i 1 = .live (run ν v m)) (len : v.len = 3)
    (hy : y (.odd ()) + (run ν v 0).toward Y t i i (.odd ()) = 0)
    (h : ∀ s', s'.runs i 1 = .passed v.rid ((run ν v 0).result t i) → Next s s' i → Q ((), s') T) :
    Ends (engine Y (.verdict i 1 y) s) T Q := by
  subst ht
  exact ends_verdict (X := Y) hL (len.trans last_eq.symm) (fun _ k => by cases k)
    (fun c hc => by rw [mem_singleton.1 hc]; exact hy) (h _ (put_self ..) (next_put s i _ rfl rfl))

theorem toward_eq (len : v.len = 3) {j w : Fin 4} (h : j ∈ lossy.preparers ∧ w ∈ lossy.targets ∧ w ≠ j) :
    toward (spoken t ν v j) w = (run ν v 0).toward Y t w j := by
  rw [spoken, sending, if_neg (by exact (len.trans last_eq.symm).not_lt)]
  exact if_pos h

theorem middle_run {a b c : D.H → D.Mac} (ht : s.table lossy = t)
    (h : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), s.runs j 1 = .joining (run ν ⟨rid, []⟩ 0))
    (h₁ : b 1 + c 1 = ∑ j ∈ lossy.targets.erase 1, t.join rid j 1) (h₂ : a 2 + c 2 = ∑ j ∈ lossy.targets.erase 2, t.join rid j 2)
    (h₃ : a 3 + b 3 = ∑ j ∈ lossy.targets.erase 3, t.join rid j 3) :
    Runs (engine Y) (middle (some (rid, a)) (some (rid, b)) (some (rid, c))) s T fun _ s' T' => Bad Near T' ∨ ∃ o₁ o₂,
      s'.runs 1 1 = .passed rid o₁ ∧ s'.runs 2 1 = .passed rid o₂ ∧ value o₁ o₂ false ≠ value o₁ o₂ true * value o₁ o₂ true + 1 := by
  refine runs_call.2 (step_join ht (h 1 (by decide)) h₁ fun s₁ _ o₁ n₁ => runs_call.2 ?_)
  have t₁ := (congrFun n₁.table _).trans ht
  refine step_join t₁ ((n₁.other 2 (by decide)).trans (h 2 (by decide))) h₂ fun s₂ _ o₂ n₂ => runs_call.2 ?_
  have t₂ := (congrFun n₂.table _).trans t₁
  refine step_join t₂ ((n₂.other 3 (by decide)).trans ((n₁.other 3 (by decide)).trans (h 3 (by decide)))) h₃ fun s₃ _ o₃ n₃ => ?_
  have a₀ : At s₃ t ν ⟨rid, []⟩ {1, 2, 3} := ⟨(congrFun n₃.table _).trans t₂, fun j hj => by
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    exacts [⟨_, (n₃.other 1 (by decide)).trans ((n₂.other 1 (by decide)).trans o₁)⟩, ⟨_, (n₃.other 2 (by decide)).trans o₂⟩, ⟨_, o₃⟩]⟩
  dsimp only
  generalize he : lowered ![.stop, spoken t ν ⟨rid, []⟩ 1, spoken t ν ⟨rid, []⟩ 2, spoken t ν ⟨rid, []⟩ 3] = e₁
  have k₁ : e₁.1 = drawn (t.src rid) * drawn (t.src rid) - ∑ U, (t.src rid U).2 := by
    subst he
    refine (congrArg (fun x : Z => x - 1) ((added_eq (ν := ν) (v := ⟨rid, []⟩) (fun j hj => ?_) (by decide : 0 < 3) rfl rfl).trans
      (place_sum _))).trans (by ring)
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> rfl
  refine ((round_run a₀ (by decide : 0 < 3)).mono fun p₁ s₄ T₄ k => k.elim (runs_bad · fun _ _ _ => .inl) fun ⟨d₁, a₁, b₁⟩ => ?_).bind
  refine ((round_run a₁ (by decide : 1 < 3)).mono fun p₂ s₅ T₅ k => k.elim (runs_bad · fun _ _ _ => .inl) fun ⟨d₂, a₂, b₂⟩ => ?_).bind
  refine ((round_run a₂ (by decide : 2 < 3)).mono fun p₃ s₆ T₆ k => k.elim (runs_bad · fun _ _ _ => .inl) fun ⟨d₃, a₃, b₃⟩ => ?_).bind
  have opens : square.when (.opened (.odd ()) ()) = 2 + 1 := (if_pos (List.cons_ne_nil _ _)).trans closing_eq
  have zero := tested_zero (a := d₁) (c := d₃) k₁ (e₂ := second p₁) (b := d₂) (e₃ := third p₂)
    (fun m hm => have w : square.when (.level (.odd ()) 0 m) = 1 + 1 := if_pos ⟨Nat.zero_lt_one, hm⟩
      (added_eq (y := .level (.odd ()) 0 m) b₁ (by decide : 1 < 3) w rfl).trans (check_sum _ (.inl ⟨m, rfl⟩) (w.trans_ne (by decide))))
    ((added_eq (y := .opened (.odd ()) ()) b₂ (by decide : 2 < 3) opens rfl).trans (check_sum _ (.inr rfl) (opens.trans_ne (by decide))))
  generalize hv : next (next (next ⟨rid, []⟩ e₁ d₁) (second p₁) d₂) (third p₂) d₃ = v at a₃ b₃ zero
  have len : v.len = 3 := by subst hv; rfl
  obtain rfl : v.rid = rid := by subst hv; rfl
  have r₁ : square.replies v.seen () = e₁.1 := by
    rw [← hv]
    exact if_pos ⟨rfl, one_ne_zero, nofun, fun _ _ => rfl⟩
  have all (w hw) := toward_sum (ν := ν) zero (w := w) hw
  simp only [sum_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide), sum_pair (show (2 : Fin 4) ≠ 3 by decide)] at all
  obtain ⟨m₁, l₁⟩ := a₃.2 1 (by decide)
  obtain ⟨m₂, l₂⟩ := a₃.2 2 (by decide)
  refine runs_call.2 (step_verdict a₃.1 l₁ len ?_ fun s₇ q₁ n₇ => ?_)
  · rw [Pi.add_apply, b₃ 2 (by decide), b₃ 3 (by decide), toward_eq len (by decide), toward_eq len (by decide), ← all 1 (by decide)]
    ring
  refine step_verdict ((congrFun n₇.table _).trans a₃.1) ((n₇.other 2 (by decide)).trans l₂) len ?_ fun s₈ q₂ n₈ =>
    .inr ⟨_, _, (n₈.other 1 (by decide)).trans q₁, q₂, ?_⟩
  · rw [Pi.add_apply, b₃ 1 (by decide), b₃ 3 (by decide), toward_eq len (by decide), toward_eq len (by decide), ← all 2 (by decide)]
    ring
  have val (b) : value ((run ν v 0).result t 1) ((run ν v 0).result t 2) b = _ := NoLevel.value_eq (ν := ν) (v := v) (t := t) b
  rw [val, val, r₁, k₁, if_neg Bool.false_ne_true, if_pos rfl]
  exact fun k => one_ne_zero (α := Z) (by linear_combination -k)

theorem fits {x : Name} (hi : i ∈ lossy.targets) (priv address t) :
    Request.Fits (G := D) ⟨lossy, x.salt, fun _ _ => x.source⟩ i (some (x.salt i)) priv address t :=
  ⟨hi, rfl, trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩

theorem real (t : D.Table) : Runs (engine Y) attack (begin t) (fun _ => none) fun a _ T => Bad Near T ∨ a := by
  refine runs_call.2 (ends_fix (X := Y) (runs_call.2 ?_))
  refine ends_draw (X := Y) (by decide) rfl fun a => runs_call.2 ?_
  refine ends_draw (X := Y) (by decide) rfl fun b => runs_call.2 ?_
  refine ends_draw (X := Y) (by decide) rfl fun c => runs_call.2 ?_
  dsimp only [begin]
  refine ends_start (X := Y) rfl (fits (x := name (some a) (some b) (some c)) (by decide) _ _ _) fun rid T₁ k₁ _ => runs_call.2 ?_
  dsimp only
  refine ends_start (X := Y) rfl (fits (x := name (some a) (some b) (some c)) (by decide) _ _ _) fun rid' T₂ k₂ g₂ => runs_call.2 ?_
  obtain rfl := g₂.eq k₁ k₂
  dsimp only
  refine ends_start (X := Y) rfl (fits (x := name (some a) (some b) (some c)) (by decide) _ _ _) fun rid T₃ k₃ g₃ => ?_
  obtain rfl := g₃.eq k₂ k₃
  dsimp only
  refine ((middle_run (ν := (name (some a) (some b) (some c)).salt) (t := t.mix zero) rfl (fun j hj => ?_) ?_ ?_ ?_).mono
    fun _ s T k => k.elim (runs_bad · fun _ _ _ => .inl) fun ⟨o₁, o₂, e₁, e₂, ne⟩ =>
      runs_call.2 (ends_result (X := Y) (runs_call.2 (ends_result (X := Y) (runs_pure.2 (.inr ?_)))))).bind
  · simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> rfl
  · rw [if_pos (by decide), if_pos (by decide), show lossy.targets.erase 1 = {2, 3} by decide, sum_pair (by decide)]
    rfl
  · rw [if_pos (by decide), if_pos (by decide), show lossy.targets.erase 2 = {1, 3} by decide, sum_pair (by decide)]
    rfl
  · rw [if_pos (by decide), if_pos (by decide), show lossy.targets.erase 3 = {1, 2} by decide, sum_pair (by decide)]
    rfl
  · exact ⟨rid, o₁, o₂, rfl, rfl, rfl, congrArg Run.result e₁, congrArg Run.result e₂, ne⟩

theorem calls : attack.Calls (fun _ => true) 40 := by simp [attack, middle, round, Prog.Calls, call, bind, Prog.bind, pure]

theorem real_side : 1 ≤ (Setting.real Y).law attack True + (40 : ℕ) * (15 / q) := by
  refine mostly calls (fun z a h => by cases z <;> first | rfl | exact h.elim) (fun z => ?_) real
  cases z with
  | chain r g e =>
    have node := mean_node (G := D) NoLevel.shape.fair r g e (.odd ())
    rw [show residues (D.ring (.odd ())).Λ = q from residues_Z] at node
    exact (mean_ind_mono _ fun _ _ h => h.2).trans node
  | _ => exact ((mean_ind_eq_zero _ _).2 fun _ _ => id).trans_le zero_le

/-! ## The functionality -/

/-- Two results give the drawn residue and its square plus 1. -/
theorem squares {u : D.Func} (h : OneName Y rid u) {o₁ o₂} (e₁ : u.stand 1 1 = .passed o₁) (e₂ : u.stand 2 1 = .passed o₂) :
    value o₁ o₂ false = value o₁ o₂ true * value o₁ o₂ true + 1 := by
  obtain ⟨l, h₁, -, h₃, h₄⟩ := h
  have got : ∀ i o, u.stand i 1 = .passed o → ∃ C g z got p, Closed u rid C ∧ C.first = some (g, z) ∧
      o = C.result (u.streams C.req.prog rid) p rid i g got z := fun i o e => by
    obtain ⟨x, p, r, k⟩ := h₃ _ _ _ e
    obtain rfl := h₄ _ _ _ _ _ k
    obtain ⟨B, -, -, -, b⟩ := h₁.run _ _ _ _ _ k
    rw [e] at b
    obtain ⟨C, g, z, got, b⟩ := b
    exact ⟨C, g, z, got, p, b⟩
  obtain ⟨C, g, z, w, p, c, f, rfl⟩ := got _ _ e₁
  obtain ⟨C', g', z', w', p', c', f', rfl⟩ := got _ _ e₂
  obtain rfl := c.unique c'
  cases f.symm.trans f'
  obtain ⟨snd, par⟩ := h₁.sound c
  obtain ⟨n, ⟨P, salt, source⟩, car, las, priv, named, stage, given', terms, own, spoiled, first⟩ := C
  obtain rfl : lossy = P := congrArg Request.prog (Option.some.inj par)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ stage from snd.2.1)
  have one (b) : value (Record.result ⟨n, ⟨lossy, salt, source⟩, car, las, priv, named, r + 1, given', terms, own,
        spoiled, first⟩ (u.streams lossy rid) p rid 1 g w z) (Record.result ⟨n, ⟨lossy, salt, source⟩, car, las, priv,
        named, r + 1, given', terms, own, spoiled, first⟩ (u.streams lossy rid) p' rid 2 g w' z) b =
      if b then drawn (u.streams lossy rid) else drawn (u.streams lossy rid) * drawn (u.streams lossy rid) + 1 := by
    rw [value, sum_pair (by decide), if_pos rfl, if_neg (by decide)]
    refine Eq.trans ?_ ((sum_pair (by decide)).symm.trans ((Points.shares_fill (res.isSlot ()) Set.univ {0} _ (z () b)).interpolate
      (P := {1, 2}) (Set.subset_univ _) (by decide)))
    exact congrArg₂ (· + ·) (congrArg (fun v => _ * res.pts.fill _ _ v _ _) (output_eq ..))
      (congrArg (fun v => _ * res.pts.fill _ _ v _ _) (output_eq ..))
  rw [one, one]
  rfl

theorem ideal (t) : Always Y matching attack (first t, fun _ => none) fun a _ => ¬ a := by
  intro _ s₁ h₁ a s₂ h₂ b s₃ h₃ c s₄ h₄ m₁ s₅ h₅ m₂ s₆ h₆ m₃ s₇ h₇
  have st : ∀ {rid} {m : Started}, m.map Prod.fst = some rid → ∃ b, HEq m (some (rid, b) : Started) := fun k => by
    obtain ⟨⟨_, b⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨b, .rfl⟩
  refine ((always_inv (p := middle m₁ m₂ m₃) (o := fun | .start .. => true | _ => false) (J := fun u => ∀ rid, m₁.map Prod.fst = some rid →
    m₂.map Prod.fst = some rid → m₃.map Prod.fst = some rid → OneName Y rid u)
    (fun c a s s' hc k m rid n₁ n₂ n₃ => (k rid n₁ n₂ n₃).step m fun i x p e => by subst e; cases hc)
    (by simp [middle, round, Prog.Calls, call, bind, Prog.bind, pure]) fun rid n₁ n₂ n₃ => ?_).mono fun _ s k => ?_).bind
  · have i₀ : OneName Y rid (first t) := ⟨[], inv_first t, fun _ _ _ _ e => (by cases e), nofun, nofun⟩
    have i₄ := (((OneName.step (s := (first t, fun _ => none)) i₀ h₁ nofun).step h₂ nofun).step h₃ nofun).step h₄ nofun
    exact ((i₄.step h₅ fun _ _ _ _ => st n₁).step h₆ fun _ _ _ _ => st n₂).step h₇ fun _ _ _ _ => st n₃
  intro r₁ s₁₆ h₁₆ r₂ s₁₇ h₁₇
  rintro ⟨rid, o₁, o₂, n₁, n₂, n₃, rfl, rfl, ne⟩
  obtain ⟨k₁, rfl⟩ := h₁₆
  obtain ⟨k₂, -⟩ := h₁₇
  have out : ∀ {y : D.Stand} {o}, some o = outcome y → y = .passed o := fun {y o} k => by cases y <;> cases k; rfl
  exact ne (squares (k rid n₁ n₂ n₃) (out k₁) (out k₂))

theorem small : ∃ N : Counts, N.Bound attack ∧ bound Y N q 0 < 1 / 2 := by
  refine ⟨⟨40, 40, 40, 40, 40⟩, by refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact calls.of_le fun _ _ => rfl, ?_⟩
  simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
  rw [show residues (D.ring (.odd ())).Λ = q from residues_Z]
  norm_num

/-- **Joined products must keep the sum of the rows.** The program folds once and meets all rules but this one. In the engine two holders
pass on a false reply but for chance `600 / q`, and in each use of the functionality they never do, at counts for which the bound is under
one half. -/
theorem control : D.Ok ∧ GoodButJoins lossy (matching lossy) Y ∧ ¬ lossy.Joins ∧ lossy.blocks (.odd ()) = [2] ∧
    1 ≤ (Setting.real Y).law attack True + 600 / q ∧ (∀ S : Use D, (idealWith Y matching S).law attack True = 0) ∧
    ∃ N : Counts, N.Bound attack ∧ bound Y N q 0 < 1 / 2 :=
  ⟨ok, good, not_joins, rfl, real_side.trans_eq (congrArg _ (by rw [← mul_div_assoc]; norm_num)), never ideal, small⟩

/-- The theorem fails without the rule. -/
theorem fails : ¬ RealizesUnjoined := fun k => by
  obtain ⟨-, -, -, -, re, id, N, b, lt⟩ := control
  have a := k D ok Y matching (fun x y e => by
      obtain rfl := Option.some.inj e
      refine ⟨good, (card_union_le _ _).trans (add_le_add (a := _) (b := 4) (d := 1) (card_image_le.trans (card_le_univ _))
        (card_le_one.2 fun a ha b hb => ?_))⟩
      obtain ⟨_, _, k, -⟩ := (mem_filter.1 ha).2
      cases k) (show 2 ≤ 5 by decide) (singleton_nonempty _) (Subset.refl _) q 0 (by decide)
    (fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge) (.inr fun x y e => by obtain rfl := Option.some.inj e; exact not_linked)
    _ attack N b
  have c := (le_abs_self _).trans (abs_apply_sub_le ((Setting.real Y).law attack) ((Setting.ideal Y matching).law attack) True)
  rw [← idealWith_own, id, idealWith_own] at c
  have half : (600 / q : ℝ≥0∞) ≤ 1 / 2 := by
    rw [ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have e := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, by simp⟩) (re.trans (add_le_add le_rfl half))
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (by simp)] at e
  have := (c.trans a).trans_lt lt
  norm_num at e this
  linarith

end SeedEngine.Witness.NoLevel.Lossy
