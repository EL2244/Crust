import SeedEngine.Witness.GameNoMask
/-! # Control in the game: the last mask of the check

The small setting with one lasting wire. A sealed program keeps the square of this wire and folds once. If parties leave out the
last mask `x₀`, the messages of Open add up to the lasting value times a known factor, which is a unit unless the weight of the row is
zero or the coin meets a node. The functionality hides this value, so no use of it finds the value more often than a guess. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal

section General
variable {G : Setting} [G.Chosen] {X : G.Profile}

/-- The environment `A` wins against the code `eng` but for chance `δ`, and with chance at most `ε` in each use of the functionality. -/
structure FindsMostly (X : G.Profile) (M : G.Program → G.Matching) (eng : Engine G) (A : Prog G.Call (Call.Ans G) Prop)
    (δ ε : ℝ≥0∞) : Prop where
  setting : G.Ok
  profile : X.Ok M
  unlinked : ∀ x y, X.parse x = some y → ¬ y.prog.Linked
  small : ∃ (N : Counts) (k : ℕ), N.Bound A ∧ 1 ≤ k ∧ (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) ∧ bound X N k 0 < 1 / 2
  real : 1 ≤ (realWith X eng).law A True + δ
  ideal : ∀ S : Use G, (idealWith X M S).law A True ≤ ε

/-- If both chances add up to at most one half, the theorem fails for the variant. -/
theorem FindsMostly.not_realizes {V : (G : Setting) → [G.Chosen] → G.Profile → Engine G} {M : G.Program → G.Matching}
    {A : Prog G.Call (Call.Ans G) Prop} {δ ε : ℝ≥0∞} (h : FindsMostly X M (V G X) A δ ε) (half : δ + ε ≤ 1 / 2) :
    ¬ RealizesWith V := fun k => by
  obtain ⟨N, n, b, one, res, lt⟩ := h.small
  have a := k G h.setting X M h.profile n 0 one res (.inr h.unlinked) _ A N b
  have c := ((le_abs_self _).trans ((abs_apply_sub_le ((realWith X (V G X)).law A) ((Setting.ideal X M).law A) True).trans a)).trans_lt lt
  have d : (Setting.ideal X M).law A True + 1 ≤ (realWith X (V G X)).law A True + 1 / 2 := by
    rw [← idealWith_own]
    calc _ ≤ ε + ((realWith X (V G X)).law A True + δ) := add_le_add (h.ideal _) h.real
      _ = (realWith X (V G X)).law A True + (δ + ε) := by ring
      _ ≤ _ := add_le_add le_rfl half
  have e := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, by simp⟩) d
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (by simp), ENNReal.toReal_add (PMF.apply_ne_top _ _) (by simp)] at e
  norm_num at e c
  linarith

/-- The streams with no piece of `x₀`. -/
def unmasked (t : G.Table) : G.Table := { t with side := fun n U => { t.side n U with last := 0 } }

/-- **No last mask.** The entry `x₀` of the check is zero. -/
def noLast (G : Setting) [G.Chosen] : G.Profile → Engine G := relabel fun _ t => unmasked t

variable {s : G.Real} {T : Tb G}

theorem put_here {β : Type} (r : G.H → ℕ → β) (i n b) : put r i n b i n = b := by simp [put]

theorem sending_round {L : G.Live} {t j y} (h : L.view.len < L.req.prog.last) :
    sending X L t j y = (.round (L.message t j y 0), { L with sent := L.message t j y 0 }) := if_pos h

theorem last_other {c Q} (e : runOf s c = none) (h : Ends (engine X c s) T Q) : Ends (noLast G X c s) T Q := by
  simp only [noLast, relabel, e]
  exact h

theorem last_join {i n y entry L Q} (hL : s.runs i n = .joining L) (hd : L.req.prog.dealers = ∅)
    (hy : y = ∑ j ∈ L.req.prog.targets.erase i, (s.table L.req.prog).join L.view.rid j i)
    (h : ∀ e, let o := sending X L (unmasked (s.table L.req.prog)) i e
      Q (o.1, { s with runs := put s.runs i n (.live o.2), joined := put s.joined i n (some (L.req.prog, L.view.rid)) }) T) :
    Ends (noLast G X (.join i n y entry) s) T Q := by
  refine ends_relabel (L := L) (by simp only [runOf, hL]) (ends_join hL hd ?_ ?_)
  · rw [hy, Real.table, Real.table, Option.getD_some, mix_self]
    rfl
  · simp only [Real.table, Option.getD_some, mix_self]
    exact h _

/-- A reply in a program with no dealer, where the table holds the coins and no coin meets a node. -/
theorem last_reply {i n e entry L m a Q} (hL : s.runs i n = .live L) (hd : L.req.prog.dealers = ∅)
    (lt : L.view.len < L.req.prog.last) (hm : X.read L.req.prog (L.view.len + 1) e = some m)
    (own : ∀ x, L.req.prog.owner x ≠ some i) (test : ∀ r e, L.req.prog.test r e)
    (ha : T (.chain (L.view.len + 1) L.view.now e) = some a)
    (far : ∀ c, ∀ k < (L.req.prog.blocks c).length, L.view.len + 1 = L.req.prog.depth + k + 1 →
      ¬ Meets (G.ring c).node (L.req.prog.coins (L.view.len + 1) a.2 c).2)
    (h : ∀ T', Grows T T' →
      let v := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2)
      let o := sending X { L with view := v } (unmasked (s.table L.req.prog)) i entry
      Q (o.1, { s with runs := put s.runs i n (.live o.2) }) T') :
    Ends (noLast G X (.reply i n e entry) s) T Q := by
  have step : Ends (advance call X L.req.prog i L.view L.sent e) T fun o T' =>
      o = some (L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2)) ∧ Grows T T' := by
    have nl : ¬ L.req.prog.Linked := by simp [Program.Linked, hd]
    simp only [advance, hm]
    rw [if_neg (fun ⟨x, _, b, _⟩ => own x b)]
    simp only [nl, false_and, if_false, hd, toList_empty, trees, ite_self, test, not_true, and_false, false_or]
    intro a' T' k g
    obtain rfl := g.eq ha k
    exact ⟨if_neg fun ⟨_, c, k, b, d, z⟩ => far c k b d z, g⟩
  refine ends_relabel (L := L) (by simp only [runOf, hL]) ?_
  simp only [engine, hL, if_pos lt, Real.table, Option.getD_some, mix_self]
  refine ends_bind.2 (step.mono fun o T' ⟨e, g⟩ => ?_)
  subst e
  dsimp only
  rw [send_eq (L := { L with
    view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }) hd]
  exact h T' g

/-- The tuple of coins in an answer of the chain is uniform. -/
theorem mean_tuple (r g e) (f : G.Coins → ℝ≥0∞) : mean (Hash.law G (.chain r g e)) (fun a => f a.2.1) = mean (unif G.Coins) f := by
  refine (mean_unif_prod _).trans ((mean_congr _ fun _ _ => ?_).trans (mean_const _ _))
  exact (mean_unif_prod _).trans (mean_congr _ fun k _ => mean_const _ (f k))

/-- A weight of the check is uniform. -/
theorem mean_weight (r g e) (c : G.Rg) (x : G.A) :
    mean (Hash.law G (.chain r g e)) (fun a => ind ((a.2.1 c).1.1 x = 0)) = (Fintype.card (G.ring c).Λ : ℝ≥0∞)⁻¹ := by
  refine (mean_tuple r g e fun k => ind ((k c).1.1 x = 0)).trans ?_
  have e := Proof.Check.unif_map_onto (A := G.Coins) (B := (G.ring c).Λ) ⟨⟨fun k => (k c).1.1 x, rfl⟩, fun _ _ => rfl⟩
    fun y => ⟨update 0 c ((fun _ => y, 0), 0), by simp⟩
  refine ((mean_map _ _ fun y : (G.ring c).Λ => ind (y = 0)).symm.trans (congrArg (mean · _) e)).trans ?_
  rw [mean_ind_eq, unif_apply]

theorem mean_node {P : G.Program} (h : P.Fair) (r g e) (c : G.Rg) :
    mean (Hash.law G (.chain r g e)) (fun a => ind (Meets (G.ring c).node (P.coins r a.2 c).2)) ≤ 15 / residues (G.ring c).Λ :=
  Proof.Honest.mean_meets h r c
end General

namespace NoLast
open Small
open NoMask (points points_share points_zero request)

/-- The setting, with room for one level. A string holds replies for the place, for Open and for the level. -/
@[reducible] def D : Setting :=
  { G with Las := fun _ => Unit, lass := fun _ => inferInstance, lasSlot := fun _ _ => (), top := 1, Str := Z × Z × (Fin 14 → Z) }

instance : D.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem ok : D.Ok := { Small.ok with }

/-- The wire with the pieces `a t`, the lasting wire if `las` holds, and the constant `k`. -/
def wire (a : Z → Z) (las : Bool) (k : D.Replies → Z) : D.Wire res where
  slot := ()
  piece _ t _ _ := a t
  carried _ _ _ := none
  lasting _ _ _ := if las then some ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => trivial⟩ else none
  const := k
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The rows, with that of the place first. -/
def rows : List D.Line := .place () :: (univ.erase (.place ())).toList

/-- The program. Its one place keeps the square of the lasting wire, and the ring of residues folds once by two. -/
@[reducible] def prog : D.Program where
  preparers := {0, 1, 2}
  targets := {0, 1, 2}
  round _ := 1
  role _ := .kept {0, 1, 2} ⟨[(wire 0 true 0, wire 0 true 0)], []⟩
  mask _ t := t
  maskSlot _ := ()
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := none
  needs _ _ := True
  out _ _ := some ⟨wire id false fun e => e (), none, ∅⟩
  early _ _ := ()
  late _ _ := ()
  dealers := ∅
  numbers _ := ∅
  weight _ l := l.elim
  bit _ l := l.elim
  factor _ l := l.elim
  side ι := ι.2.elim
  tied := 0
  layers _ := 0
  leafAt _ _ := none
  wide := {0, 1, 2}
  narrow := {1, 2}
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := rows
  pair _ := ((), none)
  scale _ _ := 1
  blocks c := match c with
    | .odd _ => [2]
    | _ => []
  layout _ _ n := some n

/-- The profile. -/
@[reducible] def profile : D.Profile where
  parse x := some ⟨prog, x.salt, fun _ _ => x.source⟩
  read _ _ e := some fun | .prog _ => e.1 | .opened (.odd _) _ => e.2.1 | .level (.odd _) _ m => e.2.2 m | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

/-- The hidden stream is the matched piece. -/
def matching : D.Matching := ⟨fun t _ => t D.plus, 0, 0, 0⟩

theorem not_linked : ¬ prog.Linked := by simp [Program.Linked]

theorem sealed : prog.Sealed := fun _ => trivial

theorem closing_eq : prog.closing = 3 := by
  have : prog.height = 1 := le_antisymm (Finset.sup_le fun c _ => by rcases c with _ | _ | r; exacts [by simp, by simp, r.elim])
    (le_sup (f := fun c => (prog.blocks c).length) (mem_univ (Ring3.odd () : D.Rg)))
  simp [Program.closing, this]

theorem last_eq : prog.last = 3 := by
  simp [Program.last, closing_eq, Program.span]

theorem wire_eq (a las k o) (h : D.Hand) (e : D.Replies) : prog.wire (wire a las k) o h e =
    res.pts.at (res.slot ()) o (fun U => a (h.t U)) + (if las then h.las () () else 0) + k e := by
  cases las <;> simp [Program.wire, wire]

theorem lasting_eq (o) (h : D.Hand) (e : D.Replies) : prog.wire (wire 0 true 0) o h e = h.las () () := by
  rw [wire_eq]
  cases o <;> simp [Points.at, Points.point]

theorem row_none (c o W v l) (h : l ≠ .place ()) : prog.row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => exact absurd rfl h
  | coin b => rcases c with _ | _ | r; exacts [congrArg (Row.mk []) (if_neg not_linked), rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [congrArg (Row.mk []) (if_neg (notMem_empty j)), rfl, r.elim]

theorem entries_place (c o W v s) : prog.entries c o W v s =
    (prog.row c o W v (.place ())).prods.map fun t => (prog.omega c v (.place ()) * t.2.1, t.2.2) := by
  refine List.flatMap_cons.trans ((congrArg _ (List.flatMap_eq_nil_iff.2 fun l hl => ?_)).trans ?_)
  · rw [row_none _ _ _ _ _ (ne_of_mem_erase (mem_toList.1 hl))]
    rfl
  · rw [List.append_nil, List.filter_eq_self.2 fun _ _ => by simp]

/-- The one product, with the weight of its row. -/
theorem entries_eq (o W v s) : prog.entries (.odd ()) o W v s =
    [(((v.step 1).coins (.odd ())).1.1 () * W.las () (), W.las () ())] := by
  rw [entries_place]
  simp [Program.row, Program.formRow, Program.omega, lasting_eq]

theorem shape : prog.Shape profile where
  preparers := ⟨Subset.refl _, three⟩
  places p := by
    simp [Program.Fitted, Program.Panel, Form.All, Program.Checks, Program.Placed, Program.Opens, Program.span, wire, sealed]
    exact ⟨.odd (), rfl⟩
  depth := le_rfl
  claims c := c.elim
  outputs _ _ _ k := by cases k; simp [Program.Placed, wire]
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, three⟩
  narrow := ⟨by decide, by decide⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨List.nodup_cons.2 ⟨by simp, nodup_toList _⟩, fun l => by simp [rows, eq_or_ne]⟩
  blocks c := by rcases c with _ | _ | r; exacts [by simp [Program.Folds], by simp, r.elim]
  folds c o W v s := by
    rcases c with _ | _ | r
    · rw [if_neg (by simp [Program.Folds]), entries_place]
      exact .inl rfl
    · rw [if_pos (by simp [Program.Folds]), Program.products_alone rfl, entries_eq]
      exact fun i hi => ⟨i, ⟨Nat.lt_succ_of_le hi, rfl⟩, fun _ h => Option.some.inj h.2⟩
    · exact r.elim

theorem separates : prog.Separates := fun c W v _ a h l e => by
  by_cases k : l = .place ()
  · subst k
    rw [sum_eq_single (.place ()) (fun l _ k => by simp [row_none _ _ _ _ _ k, Row.value])
      (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
    simpa using h
  · simp [row_none _ _ _ _ _ k, Row.value]

/-- The true reply is the square less the mask. -/
theorem truth_eq (h : D.Hand) (x e) : prog.truth h x e () = h.las () () * h.las () () - ∑ U, h.t U := by
  simp [Program.truth, Program.form, Program.linear, Program.masked, Points.at, lasting_eq]

theorem output_eq (h : D.Hand) (x named r) :
    prog.wire (wire id false fun e => e ()) none h (prog.run h x named (r + 1)) = h.las () () * h.las () () := by
  have run : prog.run h x named (r + 1) () = h.las () () * h.las () () - ∑ U, h.t U := by
    induction r with
    | zero =>
      have f : prog.Formed () := trivial
      simp only [Program.run, if_pos f, truth_eq, if_true]
    | succ r ih =>
      rw [← ih, Program.run.eq_2 _ _ _ _ (r + 1)]
      exact if_neg (show 1 ≠ r + 1 + 1 by omega)
  rw [wire_eq, run]
  simp [Points.at]

theorem good : prog.Good matching profile := by
  have yes : prog.Matched () := trivial
  refine ⟨shape, separates, fun _ _ _ c => c.elim, fun t => ?_, fun h h' x e p _ k l _ _ => ?_, ⟨fun h h' _ k => ?_,
    fun _ _ => sealed⟩, fun h h' x named r _ k l _ => ?_, fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · exact ⟨fun a _ k => by simpa [pick, matching] using k () yes, fun m => ⟨m (), rfl, fun _ _ => by simp [pick, matching]⟩⟩
  · rw [truth_eq, truth_eq, l, sub_right_inj, ← add_sum_erase _ _ (mem_univ D.plus), ← add_sum_erase _ _ (mem_univ D.plus),
      sum_congr rfl fun U hU => show _ = h'.t U by simpa [known, ne_of_mem_erase hU] using congrFun k.1 U, add_left_inj]
    rfl
  · refine ⟨fun _ _ _ _ _ ⟨_, _, k⟩ => ?_, fun _ _ _ _ _ _ _ k => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ k => ?_, fun _ => rfl⟩
    all_goals first | rfl | cases k
  · refine ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => (by cases k), rfl⟩, fun d => ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun _ => rfl,
      fun _ s o u k => ?_⟩⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' d
    cases k
    rw [output_eq, output_eq, l]

theorem shields : prog.Shields matching := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ => rfl, fun _ _ _ k t => by cases k; cases t⟩

theorem profile_ok : profile.Ok fun _ => matching where
  good x y e := by
    obtain rfl := Option.some.inj e
    refine ⟨good, (card_union_le _ _).trans (add_le_add (a := _) (b := 4) (d := 1) (card_image_le.trans (card_le_univ _))
      (card_le_one.2 fun a ha b hb => ?_))⟩
    obtain ⟨_, _, -, rfl⟩ := (mem_filter.1 ha).2
    obtain ⟨_, _, -, rfl⟩ := (mem_filter.1 hb).2
    rfl
  two := show 2 ≤ 5 by decide
  used := singleton_nonempty _
  rowed := Subset.refl _

/-! ## The environment -/

/-- The known streams that are zero. -/
def zero : D.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

/-- Holders 1 and 2 draw their salts. -/
def salts : Prog D.Call (Call.Ans D) Name := do
  let _ ← call (Call.fix fun _ => zero)
  let a : Option Dg ← call (Call.draw (G := D) 1)
  let b : Option Dg ← call (Call.draw (G := D) 2)
  pure (request a b)

/-- What a party sends at Open. -/
def term : D.Sent → Z
  | .round m => m (.opened (.odd ()) ())
  | _ => 0

/-- A party passes Join, takes two replies of zero and sends Open. -/
def party (i : Fin 4) (y : D.Mac) : Prog D.Call (Call.Ans D) Z := do
  let _ ← call (Call.join (G := D) i 1 y fun _ => ())
  let _ ← call (Call.reply (G := D) i 1 0 ())
  let s : D.Sent ← call (Call.reply (G := D) i 1 0 ())
  pure (term s)

/-- Both holders run up to Open. The result is the sum of their messages. -/
def both (x : Name) : Prog D.Call (Call.Ans D) Z := do
  let o : Option (Dg × (Fin 4 → D.Mac)) ← call (Call.start (G := D) 1 x 0)
  let u : Option (Dg × (Fin 4 → D.Mac)) ← call (Call.start (G := D) 2 x 0)
  let m ← party 1 ((u.map fun r => r.2 1).getD 0)
  let m' ← party 2 ((o.map fun r => r.2 2).getD 0)
  pure (m + m')

/-- The weight of node 0 at the coin of the level, times the weight of the row. -/
def factor (a b : Dg × D.Coins × D.Tail) : Z := lag ringF.node 2 0 (b.2.1 (.odd ())).2 * (a.2.1 (.odd ())).1.1 ()

/-- The environment hashes the chain ahead, and divides the sum by the factor. -/
def guess (x : Name) : Prog D.Call (Call.Ans D) Z := do
  let rid : Dg ← call (Call.hash (G := D) (.name x))
  let a : Dg × D.Coins × D.Tail ← call (Call.hash (G := D) (.chain 1 rid 0))
  let b : Dg × D.Coins × D.Tail ← call (Call.hash (G := D) (.chain 2 a.1 0))
  (fun m => (factor a b)⁻¹ * m) <$> both x

/-- All steps after the value is stored. -/
def listen : Prog D.Call (Call.Ans D) Z := salts >>= guess

/-- The value `v` is stored first. -/
def probe (v : Z) : Prog D.Call (Call.Ans D) Z := do
  let _ ← call (Call.store (G := D) () () v (points v))
  listen

/-- A uniform value is stored. The event: the environment finds it. -/
def attack : Prog D.Call (Call.Ans D) Prop := do
  let v ← sample (unif Z)
  (· = v) <$> probe v

/-! ## The variant -/

theorem no_owner (x : D.Spot) (i : Fin 4) : prog.owner x ≠ some i := by
  cases x with
  | nbit j t _ => exact t.2.elim0
  | note j t => exact t.2.elim0
  | kbit j t _ => exact t.2.elim0
  | part j i => exact i.elim0
  | _ => simp [Program.owner]

/-- The message at Open is the weighted point of the lasting wire times the factor, and a pad. -/
theorem open_eq {K : D.Live} {rid m m'} {a b : Dg × D.Coins × D.Tail} (hr : K.req.prog = prog)
    (hv : K.view = (View.snoc ⟨rid, []⟩ m (a.1, a.2.1)).snoc m' (b.1, b.2.1)) (t : D.Table) {i : Fin 4} (hi : i ∈ ({1, 2} : Finset (Fin 4))) :
    term (sending profile K (unmasked t) i ()).1 = res.pts.weight (res.slot ()) {1, 2} i * (factor a b * K.las () ()) +
      ∑ l ∈ ({1, 2} : Finset (Fin 4)).erase i, signed i l (t.pad 3 b.1 s(i, l) (.opened (.odd ()) ())) := by
  have len : K.view.len = 2 := by rw [hv]; rfl
  have w : prog.when (.opened (.odd ()) ()) = K.view.len + 1 ∧ i ∈ prog.senders (.opened (.odd ()) ()) :=
    ⟨by rw [len]; exact (if_pos (by simp [Program.Folds])).trans closing_eq, hi⟩
  rw [sending, if_pos (by rw [hr, len, last_eq]; decide)]
  simp only [term, Live.message, Live.padded, hr, if_pos w, Program.cut, add_zero]
  rw [if_neg fun z => no_owner _ _ z.2]
  refine congrArg₂ (fun x y : Z => x + y) ?_ ?_
  · simp [Program.term, weights, Program.folded, Triple.next, fold, Program.batch, sum_range_succ, hv, View.snoc, View.seen,
      Seen.step, factor, Live.world, unmasked, Points.at, Points.point, mul_assoc]
    left
    erw [Program.products_alone rfl, entries_eq]
    simp [Seen.step]
  · simp [padding, Spot.IsBundle, hv, View.snoc, View.len, View.now, unmasked, Program.senders]

theorem party_run {i : Fin 4} (hi : i ∈ ({1, 2} : Finset (Fin 4))) {s : D.Real} {T : Tb D} {K : D.Live} {rid a b y}
    (hK : s.runs i 1 = .joining K) (hr : K.req.prog = prog) (hv : K.view = ⟨rid, []⟩) (ha : T (.chain 1 rid 0) = some a)
    (hb : T (.chain 2 a.1 0) = some b) (far : ¬ Meets ringF.node (b.2.1 (.odd ())).2)
    (hy : y = ∑ j ∈ prog.targets.erase i, (s.table prog).join rid j i) :
    Runs (noLast D profile) (party i y) s T fun m s' T' =>
      m = res.pts.weight (res.slot ()) {1, 2} i * (factor a b * K.las () ()) +
        ∑ l ∈ ({1, 2} : Finset (Fin 4)).erase i, signed i l ((s.table prog).pad 3 b.1 s(i, l) (.opened (.odd ()) ())) ∧
      s'.table = s.table ∧ (∀ j ≠ i, s'.runs j = s.runs j) ∧ Grows T T' := by
  obtain ⟨⟨P, salt, source⟩, priv, vals, car, las, view, sent, got⟩ := K
  dsimp only at hr hv
  subst hv hr
  have lt {n : ℕ} (h : n < 3) : n < prog.last := by rwa [last_eq]
  have own : ∀ x, prog.owner x ≠ some i := fun x => no_owner x i
  have test : ∀ r e, prog.test r e := fun _ _ => trivial
  refine runs_call.2 (last_join hK rfl hy fun e => ?_)
  dsimp only
  rw [sending_round (by exact lt (n := 0) (by decide))]
  refine runs_call.2 (last_reply (L := ⟨⟨prog, salt, source⟩, priv, vals, car, las, ⟨rid, []⟩, _, got⟩) (put_here (G := D) ..) rfl
    (lt (n := 0) (by decide)) rfl own test ha (fun c k _ z => ?_) fun T₁ g₁ => ?_)
  · exact absurd z (by show 0 + 1 ≠ 1 + k + 1; omega)
  dsimp only
  rw [sending_round (by exact lt (n := 1) (by decide))]
  refine runs_call.2 (last_reply (L := ⟨⟨prog, salt, source⟩, priv, vals, car, las, View.snoc ⟨rid, []⟩ _ (a.1, a.2.1), _, got⟩)
    (put_here (G := D) ..) rfl (lt (n := 1) (by decide)) rfl own test (g₁ _ _ hb) (fun c k lt _ => ?_)
    fun T₂ g₂ => ⟨open_eq (a := a) (b := b) rfl rfl _ hi, rfl, fun j hj => by simp [put, hj], g₁.trans g₂⟩)
  rcases c with _ | _ | r
  exacts [absurd lt (Nat.not_lt_zero _), far, r.elim]

/-- The state after the value is stored and the salts are drawn. -/
def Ready (t : D.Table) (v : Z) (x : Name) (s : D.Real) : Prop :=
  s.table prog = t.mix zero ∧ s.store = (fun _ _ => some (v, points v)) ∧ ∀ i ∈ ({1, 2} : Finset (Fin 4)),
    s.salt i = some (x.salt i) ∧ s.count i = 1 ∧ s.stood i = s.store

theorem salts_run (t : D.Table) (v : Z) : Runs (noLast D profile) (call (Call.store (G := D) () () v (points v)) >>= fun _ => salts)
    (begin t) (fun _ => none) fun x s T => T = (fun _ => none) ∧ Ready t v x s := by
  have stored : Store.put (G := D) (fun _ _ => none) () () v (points v) = fun _ _ => some (v, points v) := by
    rw [Store.put, if_pos ⟨rfl, trivial, points_share v⟩]
    funext _ _
    simp
  refine runs_call.2 (last_other rfl (ends_pure.2 ?_))
  dsimp only [begin]
  rw [stored]
  refine runs_call.2 (last_other rfl (ends_fix ?_))
  dsimp only [Option.getD]
  refine runs_call.2 (last_other rfl (ends_draw (by decide) rfl fun a => ?_))
  dsimp only
  refine runs_call.2 (last_other rfl (ends_draw (by decide) rfl fun b => ?_))
  exact ⟨rfl, rfl, rfl, fun i hi => by fin_cases i <;> simp [request] at hi ⊢⟩

/-- The sum of both messages is the factor times the lasting value. -/
theorem both_run {t v x s T rid a b} (hs : Ready t v x s) (hx : T (.name x) = some rid) (ha : T (.chain 1 rid 0) = some a)
    (hb : T (.chain 2 a.1 0) = some b) (far : ¬ Meets ringF.node (b.2.1 (.odd ())).2) :
    Runs (noLast D profile) (both x) s T fun m _ _ => m = factor a b * v := by
  obtain ⟨tb, st, h⟩ := hs
  obtain ⟨s₁, c₁, d₁⟩ := h 1 (by decide)
  obtain ⟨s₂, c₂, d₂⟩ := h 2 (by decide)
  have z (i : Fin 4) : (s.table prog).join rid 0 i = 0 := by rw [tb]; exact if_neg fun k => k 0 (by simp) (by simp)
  refine runs_call.2 (last_other rfl (ends_start rfl ⟨by simp, s₁, trivial, fun _ _ _ => by rw [d₁, st]; rfl, nofun,
    fun _ _ _ _ _ _ => rfl⟩ fun r₁ T₁ k₁ g₁ => ?_))
  dsimp only
  refine runs_call.2 (last_other rfl (ends_start rfl ⟨by simp, by simpa using s₂, trivial, fun _ _ _ => by rw [d₂, st]; rfl, nofun,
    fun _ _ _ _ _ _ => rfl⟩ fun r₂ T₂ k₂ g₂ => ?_))
  dsimp only
  obtain rfl := g₁.eq hx k₁
  obtain rfl := g₂.eq k₁ k₂
  have g := g₁.trans g₂
  refine ((party_run (i := 1) (K := opening s 1 ⟨prog, x.salt, fun _ _ => x.source⟩ 0 r₂) (by decide) (by simp [put, c₁]) rfl rfl (g _ _ ha)
    (g _ _ hb) far ?_).mono fun m s' T' ⟨e, tb', same, g'⟩ => ?_).bind
  · rw [show prog.targets.erase 1 = {0, 2} by decide, sum_pair (by decide)]
    exact (zero_add _).symm.trans (congrArg (· + _) (z 1).symm)
  refine ((party_run (i := 2) (K := opening s 2 ⟨prog, x.salt, fun _ _ => x.source⟩ 0 r₂) (by decide)
    (by rw [same 2 (by decide)]; simp [put, c₂]; rfl) rfl rfl (g' _ _ (g _ _ ha))
    (g' _ _ (g _ _ hb)) far ?_).mono fun m' _ _ ⟨e', _⟩ => ?_).bind
  · rw [show prog.targets.erase 2 = {0, 1} by decide, sum_pair (by decide), tb']
    exact (zero_add _).symm.trans (congrArg (· + _) (z 2).symm)
  have all := Proof.interpolates _ _ res.pts (res.slot ()) {1, 2} 1 _ v (by decide) ((points_share v).subset (Set.subset_univ _))
  rw [sum_pair (by decide)] at all
  show m + m' = _
  rw [e, e', tb', show ({1, 2} : Finset (Fin 4)).erase 1 = {2} by decide, show ({1, 2} : Finset (Fin 4)).erase 2 = {1} by decide,
    sum_singleton, sum_singleton, Sym2.eq_swap (a := 2), ← all]
  simp [signed, opening, Store.at, st, Real.table]
  ring

theorem mean_hash {α : Type} {z : D.Hash} {f : Hash.Ans D z → Prog D.Call (Call.Ans D) α} {s : D.Real} {T : Tb D} (h : T z = none) (φ) :
    mean (lawWith (under (ro (Hash.law D)) (noLast D profile)) (call (Call.hash z) >>= f) (s, T)) φ =
      mean (Hash.law D z) fun a => mean (lawWith (under (ro (Hash.law D)) (noLast D profile)) (f a) (s, update T z (some a))) φ := by
  rw [mean_lawWith_call_seq, under, mean_map]
  simp only [noLast, relabel, runOf, engine, mean_lawWith_map, lawWith_call]
  rw [ro_none _ h, mean_map]

theorem guess_misses {t v x s} (k : Ready t v x s) :
    mean (lawWith (under (ro (Hash.law D)) (noLast D profile)) (guess x) (s, fun _ => none)) (fun r => ind (¬ r.1 = v)) ≤ 16 / q := by
  rw [guess, mean_hash rfl]
  refine mean_le _ fun rid _ => ?_
  have sum : (16 : ℝ≥0∞) / q = mean (Hash.law D (.chain 1 rid 0)) fun a => ind ((a.2.1 (.odd ())).1.1 () = 0) + 15 / q := by
    rw [mean_add_const, mean_weight, show Fintype.card (D.ring (.odd ())).Λ = q from ZMod.card q, ← one_div, ← ENNReal.add_div]
    norm_num
  rw [mean_hash (by rw [update_of_ne (by simp)]), sum]
  refine mean_mono _ fun a _ => ?_
  have node := mean_node (G := D) shape.fair 2 a.1 0 (.odd ())
  rw [show residues (D.ring (.odd ())).Λ = q from residues_Z] at node
  rw [mean_hash (by rw [update_of_ne (by simp), update_of_ne (by simp)])]
  refine le_trans (mean_mono _ fun b _ => ?_) ((mean_add _ (fun _ => ind ((a.2.1 (.odd ())).1.1 () = 0)) _).trans_le
    (add_le_add (mean_const _ _).le node))
  refine le_trans ?_ (ind_or_le _ _)
  rw [mean_lawWith_map]
  refine mean_le _ fun r hr => ind_mono fun miss => by_contra fun good => miss ?_
  obtain ⟨w, far⟩ := not_or.1 good
  have := (both_run k (by rw [update_of_ne (by simp), update_of_ne (by simp), update_self])
    (by rw [update_of_ne (by simp), update_self]) (update_self ..) far).support r hr
  exact (congrArg _ this).trans
    (inv_mul_cancel_left₀ (mul_ne_zero (Proof.Check.isUnit_lag ringF.nodes (by norm_num) two_pos far).ne_zero w) v)

theorem misses (t : D.Table) : mean (lawWith (under (ro (Hash.law D)) (noLast D profile)) attack (begin t, fun _ => none))
    (fun r => ind (¬ r.1)) ≤ 16 / q := by
  rw [attack, mean_lawWith_sample_seq]
  refine mean_le _ fun v _ => ?_
  rw [mean_lawWith_map, probe, listen, ← bind_assoc, mean_lawWith_seq]
  refine mean_le _ fun ⟨x, s, T⟩ hr => ?_
  obtain ⟨rfl, k⟩ := (salts_run t v).support _ hr
  exact guess_misses k

theorem real_side : 1 ≤ (realWith profile (noLast D profile)).law attack True + 16 / q := by
  rw [Env.law_true, ← mean_add_const]
  refine le_mean _ fun u hu => ?_
  obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
  exact (mean_ind_add_not _ _).ge.trans (add_le_add le_rfl (misses t))

/-! ## The functionality -/

/-- In each use the guess has one distribution for all stored values. -/
theorem probe_law (S : Use D) (v : Z) :
    (idealWith profile (fun _ => matching) S).law (probe v) = (idealWith profile (fun _ => matching) S).law (probe 0) := by
  let o : D.Offer := ⟨(), (), fun b => if b then 0 else v, fun b => points (if b then 0 else v)⟩
  have fair : o.Fair := ⟨fun b => ⟨trivial, points_share _⟩, fun j hj => by
    obtain rfl := mem_singleton.1 hj
    exact (points_zero _).trans (points_zero _).symm⟩
  let B := Prod.fst <$> listen.serve (frontWith S) S.first
  let A : D.Offering Z := call (.inr o) >>= fun _ => B.via fun c => call (.inl c)
  have e (b : Bool) : A.via (choosing b) = Prod.fst <$> (probe (if b then 0 else v)).serve (frontWith S) S.first := by
    simp only [A, via_bind, via_call, via_via, choosing, if_pos fair, via_self, probe, serve_seq, serve_call, frontWith, map_bind,
      bind_map_left]
    rfl
  have := Proof.Game.hides_of Proof.Game.paperForm D ok.within profile (fun _ => matching)
    (fun x y k => by obtain rfl := Option.some.inj k; exact ⟨good, shields⟩) Z A
    (.bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => Prog.Calls.via (k := 1)
      (fun c => by rcases c with (_ | _ | _ | _ | _ | _) | c <;> exact .call _)
      (front_unread S (by simp [listen, salts, guess, both, party, Prog.Calls, call, bind, Prog.bind, pure, Functor.map]) _).map)
  rw [e, e, Env.law_serve, Env.law_serve] at this
  exact this

theorem ideal_side (S : Use D) : (idealWith profile (fun _ => matching) S).law attack True ≤ 1 / q := by
  rw [← mean_ind_true, attack, Env.law_sample_seq, mean_bind]
  simp only [Env.law_map, mean_map, probe_law S]
  rw [mean_comm]
  refine mean_le _ fun g _ => ?_
  simp only [eq_comm (a := g), mean_ind_eq, unif_apply, ZMod.card, one_div, le_refl]

/-- **Without the last mask,** the messages of Open show a lasting value but for chance `16 / q`, and each use of the functionality
finds it with chance at most `1 / q`. -/
theorem control : FindsMostly profile (fun _ => matching) (noLast D profile) attack (16 / q) (1 / q) where
  setting := ok
  profile := profile_ok
  unlinked x y e := by obtain rfl := Option.some.inj e; exact not_linked
  small := by
    have calls : attack.Calls (fun _ => true) 40 := by
      simp [attack, probe, listen, salts, guess, both, party, Prog.Calls, call, sample, bind, Prog.bind, pure, Functor.map]
    refine ⟨⟨40, 40, 40, 40, 40⟩, q, by refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact calls.of_le fun _ _ => rfl, by decide,
      fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge, ?_⟩
    simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
    rw [show residues (D.ring (.odd ())).Λ = q from residues_Z]
    norm_num
  real := real_side
  ideal := ideal_side

/-- The theorem fails for this variant. -/
theorem fails : ¬ RealizesWith noLast := control.not_realizes (by
  rw [← ENNReal.add_div, ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  norm_num)

/-! ## Honest batches -/

/-- The plan that stores the value `v`, with any known streams. -/
def plan (known : D.Table) (v : Z) : D.Plan where
  prog := prog
  known := known
  lasting _ _ := some (v, points v)
  priv := 0
  salt _ := default
  name ν := ⟨false, ν, default, default, false⟩
  source _ _ := (default, false)
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := (m (.prog ()), m (.opened (.odd ()) ()), fun k => m (.level (.odd ()) 0 k))
  lead := 0

theorem plan_fits (known v) : (plan known v).Fits profile where
  parse _ _ := rfl
  fresh _ _ := rfl
  allowed _ _ := trivial
  needs _ _ _ := rfl
  shared _ _ _ _ k := by cases k; exact ⟨trivial, points_share v⟩
  read r m _ _ := fun ⟨k, _⟩ => congrArg some (funext fun y => by
    have idle (y : D.Spot) (h : prog.when y = 0) : 0 = m y := by
      rw [← k]
      exact (if_neg fun c => c.2.1 (c.1.symm.trans h)).symm
    cases y with
    | prog p => rfl
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | bundle b => exact b.elim
    | coin b => exact idle _ (if_neg not_linked)
    | level c i n =>
      rcases c with _ | _ | r
      exacts [idle _ (by simp [Program.when]), by rw [Subsingleton.elim i 0]; rfl, r.elim]
    | opened c s =>
      rcases c with _ | _ | r
      exacts [idle _ (if_neg fun f => f rfl), rfl, r.elim])

/-- **The program runs.** Under the true code and an honest coordinator, both honest holders get a result but for chance `15 / q`. -/
theorem passes (known : D.Table) (v : Z) : mean ((real profile).law ((plan known v).run profile))
    (fun r => ind (¬ ∀ j ∈ ({1, 2} : Finset (Fin 4)), (r.2.2 j).isSome)) ≤ 15 / q := by
  have := Proof.Honest.passesAlways D ok _ _ (plan known v) good (plan_fits known v) fun t a => by
    rintro (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
    exacts [k trivial, not_linked k]
  refine le_trans (mean_ind_mono _ fun r _ => mt fun b j hj => ?_) (this.trans_eq ?_)
  · exact b j (by revert hj; fin_cases j <;> simp [Plan.Honest, plan])
  · rw [Program.nodeChance, sum_eq_single (.odd ()) (fun c _ ne => ?_) (by simp), show residues (D.ring (.odd ())).Λ = q from residues_Z]
    · simp [plan]
    · rcases c with _ | _ | r
      exacts [by simp [plan], absurd rfl ne, r.elim]

end NoLast
end SeedEngine.Witness
