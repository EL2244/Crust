import SeedEngine.Witness.GameUnfair
import SeedEngine.Proof.Game.ChainLuckViews
import SeedEngine.Proof.Game.ErrorsBatch
import SeedEngine.Proof.Game.SumsShare
import SeedEngine.Proof.Pads
/-! # Control in the game: the coin of a level

Three honest holders prepare a batch that draws a residue, keeps its square and folds once. The program reads its weights from the
hash, and the coin of its level is a fixed value that meets no node. The coordinator adds 1 to the reply at the kept place, reads the
weight, and shifts one kept value of the level so that the error vanishes at this coin. Two holders then pass with points of the
square plus 1. In each use of the functionality their points give the square. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise

section General
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- A reply in a program with no dealer and no list, where no coin meets a node. -/
theorem ends_reply_far {s : G.Real} {T : Tb G} {i n e entry L m Q} (hL : s.runs i n = .live L) (hd : L.req.prog.dealers = ∅)
    (lt : L.view.len < L.req.prog.last) (hm : X.read L.req.prog (L.view.len + 1) e = some m)
    (own : ∀ x, L.req.prog.owner x ≠ some i) (test : ∀ r e, L.req.prog.test r e)
    (far : ∀ a c, ∀ k < (L.req.prog.blocks c).length, L.view.len + 1 = L.req.prog.depth + k + 1 →
      ¬ Meets (G.ring c).node (L.req.prog.coins (L.view.len + 1) a c).2)
    (h : ∀ a T', T' (.chain (L.view.len + 1) L.view.now e) = some a → Grows T T' →
      let o := sending X
        { L with view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }
        (s.table L.req.prog) i entry
      Q (o.1, { s with runs := put s.runs i n (.live o.2) }) T') :
    Ends (engine X (.reply i n e entry) s) T Q := by
  have nl : ¬ L.req.prog.Linked := by simp [Program.Linked, hd]
  simp only [engine, hL, if_pos lt, advance, hm]
  rw [if_neg (fun ⟨x, _, b, _⟩ => own x b)]
  simp only [nl, false_and, if_false, hd, toList_empty, trees, ite_self, test, not_true, and_false, false_or]
  intro a T' k g
  have stop : ¬ (i ∈ L.req.prog.preparers ∧ ∃ c, ∃ k < (L.req.prog.blocks c).length, L.view.len + 1 = L.req.prog.depth + k + 1 ∧
      Meets (G.ring c).node (L.req.prog.coins (L.view.len + 1) a.2 c).2) := fun ⟨_, c, k, b, d, z⟩ => far _ c k b d z
  refine ends_bind.2 (ends_pure.2 ?_)
  simp only [if_neg stop]
  show Ends (Live.send X
    { L with view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }
    (s.table L.req.prog) i entry >>= _) T' Q
  rw [send_eq (L := { L with
    view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }) hd]
  exact h a T' k g

/-- The program with another way to read coins. -/
@[reducible] def recoined (P : G.Program) (k : ℕ → G.Coins × G.Tail → G.Coins) : G.Program := { P with coins := k }

theorem folded_recoined (P : G.Program) (k c o W v i) : (recoined P k).folded c o W v i = P.folded c o W v i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Program.folded, ih]; rfl

theorem term_recoined (P : G.Program) (k o W v y) : (recoined P k).term o W v y = P.term o W v y := by
  cases y <;> simp only [Program.term, folded_recoined] <;> rfl

theorem blinded_recoined (P : G.Program) (k c o W v b) : (recoined P k).blinded c o W v b = P.blinded c o W v b := by
  have same (i s) : (recoined P k).tested c o W v i s = P.tested c o W v i s := by
    cases i <;> simp only [Program.tested, folded_recoined] <;> rfl
  simp only [Program.blinded, same]

variable (X) in
/-- All starts so far gave the name `rid`, and each pass belongs to one of them. -/
def OneName (rid : G.Dg) (u : G.Func) : Prop := ∃ l : G.Log, Inv X l u ∧ Stood u ∧
  (∀ i n out, u.stand i n = .passed out → ∃ x a r, l.Started i n x a r) ∧ ∀ i n x a r, l.Started i n x a r → r = rid

theorem OneName.move {rid} {u u' : G.Func} {T c a} (h : OneName X rid u) (m : Move X M u T c a u')
    (hc : ∀ i x p r n, (⟨c, a⟩ : (c : G.Both) × Both.Ans G c) = ⟨.inl (.start i x p), some (r, n)⟩ → r = rid) : OneName X rid u' := by
  obtain ⟨l, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨_, h₁.move h₂ m, h₂.move m, fun i n out k => ?_, fun i n x p r k => ?_⟩
  · suffices ∃ x p r, l.Started i n x p r from this.imp fun _ k => k.imp fun _ k => k.imp fun _ k => List.mem_cons_of_mem _ k
    have st : ∀ j m y, (∀ o, y = .passed o → ∃ x p r, l.Started j m x p r) → put u.stand j m y i n = .passed out →
        ∃ x p r, l.Started i n x p r := fun j m y a b => by
      rcases put_cases u.stand j m y i n with ⟨rfl, rfl, e⟩ | ⟨-, e⟩
      exacts [a _ (e.symm.trans b), h₃ _ _ _ (e.symm.trans b)]
    cases m with
    | start => exact st _ _ _ (fun _ k => by cases k) k
    | go => exact st _ _ _ (fun _ k => by cases k) k
    | enter => exact st _ _ _ (fun _ k => by cases k) k
    | fail => exact st _ _ _ (fun _ k => by cases k) k
    | pass j m g e got y r t B x e₁ =>
      exact st _ _ _ (fun _ _ => let ⟨x, p, k⟩ := h₁.back j m r (.inr ⟨t, e₁⟩); ⟨x, p, r, k⟩) k
    | _ => exact h₃ _ _ _ k
  · exact (List.mem_cons.1 k).elim (fun e => hc _ _ _ _ _ e.symm) (h₄ _ _ _ _ _)

theorem OneName.step {rid s s' c a} (h : OneName X rid s.1) (m : Step X M s s' c a)
    (hc : ∀ i x p, c = .start i x p → ∃ b, HEq a (some (rid, b) : Option (G.Dg × (G.H → G.Mac)))) : OneName X rid s'.1 := by
  have mv : ∀ {u}, OneName X rid u.1 → Moves X M u s' → OneName X rid s'.1 :=
    fun hu k => k.inv (fun _ _ _ _ _ h m => h.move m nofun) hu
  cases c with
  | store => exact h.move m.1 nofun
  | draw => exact h.move m.1 nofun
  | start i x p =>
    obtain ⟨b, _, m, -, k, e⟩ := m
    obtain ⟨y, hy⟩ := hc i x p rfl
    obtain rfl := eq_of_heq hy
    refine mv (h.move m fun _ _ _ r n k => ?_) k
    cases k
    exact (Option.some.inj e).symm
  | result => exact m.2 ▸ h
  | peek => exact m.2 ▸ h
  | join i n y f => exact mv (h.move (M := M) (T := s.2) (.give i n f) fun _ _ _ _ _ k => by cases k) m
  | reply i n e y => exact mv (h.move (M := M) (T := s.2) (.give i n fun _ => y) fun _ _ _ _ _ k => by cases k) m
  | _ => exact mv h m
end General

namespace NoLevel
open Witness.Small

/-- The small setting, with a source and a mask in each stream and room for one level. A string holds replies for the place, for Open
and for the level. -/
@[reducible] def D : Setting :=
  { G with Stream := Z × Z, stream := inferInstance, stream' := inferInstance, top := 1, Str := Z × Z × (Fin 14 → Z) }

instance : D.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem ok : D.Ok := { Small.ok with }

/-- The wire with the pieces `a t` and the constant `k`. -/
def wire (a : Z × Z → Z) (k : D.Replies → Z) : D.Wire res where
  slot := ()
  piece _ t _ _ := a t
  carried _ _ _ := none
  lasting _ l := l.elim
  const := k
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The drawn residue, and the wire of the kept place. -/
def given : Bool → D.Wire res
  | true => wire Prod.fst 0
  | false => wire Prod.snd fun e => e ()

/-- The rows, with that of the place first. -/
def rows : List D.Line := .place () :: (univ.erase (.place ())).toList

/-- The program with the tuples of the hash as its coins. The ring of residues folds once by two. -/
@[reducible] def square : D.Program where
  preparers := {1, 2, 3}
  targets := {1, 2, 3}
  round _ := 1
  role _ := .kept {1, 2, 3} ⟨[(given true, given true)], []⟩
  mask _ t := t.2
  maskSlot _ := ()
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := none
  needs _ l := l.elim
  out _ b := some ⟨given b, none, ∅⟩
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
  wide := {1, 2, 3}
  narrow := {1, 2, 3}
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

theorem exists_far : ∃ z : Z, ¬ Meets ringF.node z := by
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card (s := (range 15).image ringF.node) (t := univ)
    (card_image_le.trans_lt (by rw [card_range, card_univ]; exact (by norm_num : 15 < q).trans_eq (ZMod.card q).symm))
  exact ⟨z, fun ⟨m, hm, k⟩ => k (sub_ne_zero.2 fun e => hz (mem_image.2 ⟨m, mem_range.2 hm, e.symm⟩)).isUnit⟩

/-- A coin that meets no node. -/
def coin : D.Ver
  | .odd _ => exists_far.choose
  | _ => 0

/-- The program whose level takes this coin. -/
@[reducible] def fixed : D.Program := recoined square fun r a => if r = 2 then fun c => ((a.1 c).1, coin c) else a.1

/-- The reply that a string holds. -/
def unpack (e : D.Str) : D.Msg := fun | .prog _ => e.1 | .opened (.odd _) _ => e.2.1 | .level (.odd _) _ m => e.2.2 m | _ => 0

/-- The profile. -/
@[reducible] def Y : D.Profile where
  parse x := some ⟨fixed, x.salt, fun _ _ => x.source⟩
  read _ _ e := some (unpack e)
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

/-- The mask is the matched piece, and the source is the rest. -/
def matching (_ : D.Program) : D.Matching := ⟨fun t _ => (t D.plus).2, fun t => (t D.plus).1, 0, 0⟩

/-! ## The rules -/

theorem wire_none (a k) (h : D.Hand) (e : D.Replies) : square.wire (wire a k) none h e = ∑ U, a (h.t U) + k e := by
  simp [Program.wire, wire, Points.at]

theorem not_linked : ¬ square.Linked := by simp [Program.Linked]

theorem sealed : square.Sealed := fun _ => trivial

theorem row_none (c o W v l) (h : l ≠ .place ()) : square.row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => exact absurd rfl h
  | coin b => rcases c with _ | _ | r; exacts [congrArg (Row.mk []) (if_neg not_linked), rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [congrArg (Row.mk []) (if_neg (notMem_empty j)), rfl, r.elim]

theorem entries_place (c o W v s) : square.entries c o W v s =
    (square.row c o W v (.place ())).prods.map fun t => (square.omega c v (.place ()) * t.2.1, t.2.2) := by
  refine List.flatMap_cons.trans ((congrArg _ (List.flatMap_eq_nil_iff.2 fun l hl => ?_)).trans ?_)
  · rw [row_none _ _ _ _ _ (ne_of_mem_erase (mem_toList.1 hl))]
    rfl
  · rw [List.append_nil, List.filter_eq_self.2 fun _ _ => by simp]

theorem shape : square.Shape Y where
  preparers := ⟨Subset.refl _, by decide⟩
  places p := by
    simp [Program.Fitted, Program.Panel, Form.All, Program.Checks, Program.Placed, Program.span, given, wire]
    exact ⟨.odd (), rfl⟩
  depth := le_rfl
  claims c := c.elim
  outputs _ b _ k := by cases k; cases b <;> simp [Program.Placed, given, wire]
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, by decide⟩
  narrow := ⟨Subset.refl _, by decide⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨List.nodup_cons.2 ⟨by simp, nodup_toList _⟩, fun l => by simp [rows, eq_or_ne]⟩
  blocks c := by rcases c with _ | _ | r; exacts [by simp [Program.Folds], by simp, r.elim]
  folds c o W v s := by
    rcases c with _ | _ | r
    · rw [if_neg (by simp [Program.Folds]), entries_place]
      exact .inl rfl
    · rw [if_pos (by simp [Program.Folds]), Program.products_alone rfl, entries_place]
      exact fun i hi => ⟨i, ⟨Nat.lt_succ_of_le hi, rfl⟩, fun _ h => Option.some.inj h.2⟩
    · exact r.elim

theorem separates : square.Separates := fun c W v _ a h l e => by
  by_cases k : l = .place ()
  · subst k
    rw [sum_eq_single (.place ()) (fun l _ k => by simp [row_none _ _ _ _ _ k, Row.value])
      (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
    simpa using h
  · simp [row_none _ _ _ _ _ k, Row.value]

/-- The drawn residue under the streams `t`. -/
def drawn (t : D.Sets → Z × Z) : Z := ∑ U, (t U).1

theorem truth_eq (h : D.Hand) (x e) : square.truth h x e () = drawn h.t * drawn h.t - ∑ U, (h.t U).2 := by
  simp [Program.truth, Program.form, Program.linear, Program.masked, Points.at, given, drawn]
  erw [wire_none]
  simp

theorem output_eq (h : D.Hand) (x named r b) : square.wire (given b) none h (square.run h x named (r + 1)) =
    if b then drawn h.t else drawn h.t * drawn h.t := by
  have run : square.run h x named (r + 1) () = drawn h.t * drawn h.t - ∑ U, (h.t U).2 := by
    induction r with
    | zero =>
      have f : square.Formed () := trivial
      simp only [Program.run, if_pos f, truth_eq, if_true]
    | succ r ih =>
      rw [← ih, Program.run.eq_2 _ _ _ _ (r + 1)]
      exact if_neg (show 1 ≠ r + 1 + 1 by omega)
  cases b
  · rw [given, wire_none, run]; simp
  · rw [given, wire_none]; simp [drawn]

theorem sum_plus {t t' : D.Sets → Z × Z} (k : known t = known t') (f : Z × Z → Z) :
    ∑ U, f (t U) = ∑ U, f (t' U) ↔ f (t D.plus) = f (t' D.plus) := by
  rw [← add_sum_erase _ _ (mem_univ D.plus), ← add_sum_erase _ _ (mem_univ D.plus),
    sum_congr rfl fun U hU => show _ = f (t' U) by
      rw [show t U = t' U by simpa [known, ne_of_mem_erase hU] using congrFun k U], add_left_inj]

theorem good : square.Good (matching square) Y := by
  have yes : square.Matched () := trivial
  have same : ∀ {h h' : D.Hand}, (matching square).Alike h h' → drawn h.t = drawn h'.t := fun k => (sum_plus k.1 _).2 k.2.1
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

/-! ## The environment -/

/-- One call. -/
abbrev ask (c : D.Call) : Prog D.Call (Call.Ans D) (Call.Ans D c) := call c

/-- The known streams that are zero. -/
def zero : D.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

/-- The answer to a start. -/
abbrev Started := Option (D.Dg × (D.H → D.Mac))

/-- The MAC toward `j` in the answer to a start. -/
def mac (a : Started) (j : D.H) : D.Mac := (a.map (·.2 j)).getD 0

/-- The message of a round in an answer. -/
def msg : D.Sent → D.Msg
  | .round m => m
  | _ => 0

/-- The value of Verdict toward `j` in an answer. -/
def toward : D.Sent → D.H → D.Ver
  | .verdict m, j => m j
  | _, _ => 0

/-- The name with the salts of the honest holders. -/
def name (a b c : Option D.Dg) : Name := ⟨false, ![default, a.getD default, b.getD default, c.getD default], default, default⟩

/-- The value that the points of holders 1 and 2 give for an output. -/
def value (o₁ o₂ : D.Result) (b : Bool) : Z :=
  ∑ j ∈ {1, 2}, res.pts.weight (res.slot ()) {1, 2} j * ((if j = 1 then o₁ else o₂).held () b).elim 0 (·.point)

/-- The sum of the messages at a place. -/
def added (o : Fin 4 → D.Sent) (y : D.Spot) : Spot.V D y := ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), msg (o j) y

/-- The shift at node 2 that clears the error `-ω` at the coin. -/
def shift (ω : Z) : Z := -(lag ringF.node 3 0 (coin (.odd ())) * ω) / lag ringF.node 3 2 (coin (.odd ()))

/-- The replies: the sum plus 1 at the kept place, the sums with the shift at the level, and the sum at Open. -/
def raised (o : Fin 4 → D.Sent) : D.Str := (added o (.prog ()) + 1, 0, 0)
@[inherit_doc raised] def second (o : Fin 4 → D.Sent) (ω : Z) : D.Str :=
  (0, 0, fun m => added o (.level (.odd ()) 0 m) + if m = 1 then shift ω else 0)
@[inherit_doc raised] def third (o : Fin 4 → D.Sent) : D.Str := (0, added o (.opened (.odd ()) ()), 0)

/-- All three holders get one reply. -/
def round (e : D.Str) : Prog D.Call (Call.Ans D) (Fin 4 → D.Sent) := do
  let a ← ask (.reply 1 1 e ())
  let b ← ask (.reply 2 1 e ())
  let c ← ask (.reply 3 1 e ())
  pure ![.stop, a, b, c]

/-- The steps from Join to Verdict. -/
def middle (m₁ m₂ m₃ : Started) : Prog D.Call (Call.Ans D) Unit := do
  let a ← ask (.join 1 1 (mac m₂ 1 + mac m₃ 1) fun _ => ())
  let b ← ask (.join 2 1 (mac m₁ 2 + mac m₃ 2) fun _ => ())
  let c ← ask (.join 3 1 (mac m₁ 3 + mac m₂ 3) fun _ => ())
  let o₁ ← round (raised ![.stop, a, b, c])
  let d : D.Dg × D.Coins × D.Tail ← ask (.hash (.chain 1 ((m₁.map Prod.fst).getD default) (raised ![.stop, a, b, c])))
  let o₂ ← round (second o₁ ((d.2.1 (.odd ())).1.1 ()))
  let o₃ ← round (third o₂)
  let _ ← ask (.verdict 1 1 (toward (o₃ 2) 1 + toward (o₃ 3) 1))
  ask (.verdict 2 1 (toward (o₃ 1) 2 + toward (o₃ 3) 2))

/-- The event: all formed one name, holders 1 and 2 passed, and their points of the kept wire do not give the square. -/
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
    r₁ = some o₁ ∧ r₂ = some o₂ ∧ value o₁ o₂ false ≠ value o₁ o₂ true * value o₁ o₂ true)

/-! ## Sums of honest messages -/

theorem closing_eq : square.closing = 3 := by
  have : square.height = 1 := le_antisymm (Finset.sup_le fun c _ => by rcases c with _ | _ | r; exacts [by simp, by simp, r.elim])
    (le_sup (f := fun c => (square.blocks c).length) (mem_univ (Ring3.odd () : D.Rg)))
  simp [Program.closing, this]

theorem last_eq : fixed.last = 3 := by
  show max square.closing square.span = 3
  simp [closing_eq, Program.span]

theorem far : ¬ Meets ringF.node (coin (.odd ())) := exists_far.choose_spec

theorem no_owner (x : D.Spot) : square.owner x = none := by
  cases x with
  | nbit j t _ => exact t.2.elim0
  | note j t => exact t.2.elim0
  | kbit j t _ => exact t.2.elim0
  | part j i => exact i.elim0
  | _ => rfl

/-- A run with the salts `ν`, after Join. -/
def run (ν : Fin 4 → Dg) (v : D.View) (sent : D.Msg) : D.Live :=
  ⟨⟨fixed, ν, fun _ _ => default⟩, 0, fun _ _ => none, 0, 0, v, sent, fun _ => none⟩

/-- The streams under a name. -/
def world (t : D.Table) (rid : D.Dg) : D.World := ⟨⟨t.src rid, fun _ _ => none, 0, 0⟩, t.side rid⟩

/-- What a holder sends after the view `v`. -/
def spoken (t : D.Table) (ν : Fin 4 → Dg) (v : D.View) (j : D.H) : D.Sent := (sending Y (run ν v 0) t j ()).1

variable {s : D.Real} {T : Tb D} {i : D.H} {ν : Fin 4 → Dg} {rid : D.Dg} {t : D.Table} {v : D.View}

theorem spread (t rid) : Proof.Game.Spread square (world t rid) (fun _ => world t rid) Set.univ :=
  Proof.Game.Errors.spread_self ⟨fun _ _ => ⟨trivial, rfl⟩, fun _ l => l.elim⟩

theorem added_eq {o : Fin 4 → D.Sent} (ho : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), o j = spoken t ν v j) (lt : v.len < 3) {y : D.Spot}
    (hy : square.when y = v.len + 1) (hs : square.senders y = {1, 2, 3}) : added o y = square.term none (world t v.rid) v.seen y := by
  have nb : ¬ y.IsBundle := fun ⟨b, _⟩ => b.elim
  rw [← Proof.Game.sum_terms ok shape (spread t v.rid) (by omega) (no_owner y) nb (fun ⟨_, _, _, k⟩ => nomatch k) (Set.subset_univ _)
    (fun _ _ l => l.elim), hs, added, ← add_zero (∑ j ∈ _, square.term _ _ _ _),
    ← Proof.Pad.sum_signed {1, 2, 3} fun a => t.pad (v.len + 1 : ℕ) v.now a y, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have w : fixed.when y = v.len + 1 ∧ j ∈ fixed.senders y := ⟨hy, (hs ▸ hj : j ∈ square.senders y)⟩
  rw [ho j hj, spoken, sending, if_pos (by exact last_eq ▸ lt)]
  refine (if_neg fun k => Option.some_ne_none _ (k.2.symm.trans (no_owner y))).trans ((if_pos w).trans ?_)
  have cut (d) : fixed.cut y d = d := by cases y <;> rfl
  refine (cut _).trans ((if_pos w).trans ?_)
  refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (term_recoined ..) (if_neg nb)) (by cases y <;> rfl)) ((add_zero _).trans ?_)
  rw [filter_true, show (run ν v 0).req.prog.senders y = {1, 2, 3} from hs]
  rfl

theorem toward_sum (h : ∀ k, ∑ s, square.tested (.odd ()) none (world t v.rid) v.seen k s = 0) {w : Fin 4}
    (hw : w ∈ ({1, 2, 3} : Finset (Fin 4))) :
    ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), (run ν v 0).toward Y t w j (.odd ()) = 0 := by
  have b := Proof.Game.sum_blinded ok shape (spread t v.rid) (fun _ l => l.elim) (Set.subset_univ _) (.odd ()) v.seen
    (fun _ U => t.blind v.rid U w (.odd ())) _ fun _ _ _ _ => rfl
  simp only [h, mul_zero, sum_const_zero] at b
  refine Eq.trans ?_ (sum_add_distrib.trans ((congrArg₂ (· + ·) b
    (Proof.Pad.sum_signed {1, 2, 3} fun a => t.verdict v.now w a (.odd ()))).trans (add_zero _)))
  refine sum_congr rfl fun j hj => (if_pos (mem_singleton_self _)).trans (congrArg₂ (· + ·) ((if_pos hj).trans (blinded_recoined ..)) ?_)
  exact congrArg (Finset.sum · _) ((if_pos hj).trans (congrArg (erase · j) (insert_eq_of_mem hw)))

/-- The view after one more reply. -/
def next (v : D.View) (e : D.Str) (d : D.Dg × D.Coins × D.Tail) : D.View :=
  v.snoc (fixed.keep (v.len + 1) (unpack e)) (d.1, fixed.coins (v.len + 1) d.2)

/-- **The shift clears the error.** -/
theorem tested_zero {e₁ e₂ e₃ : D.Str} {a b c} (h₁ : e₁.1 = square.term none (world t rid) [] (.prog ()) + 1)
    (h₂ : ∀ m : Fin 14, m.val < 2 → e₂.2.2 m = square.term none (world t rid) (next ⟨rid, []⟩ e₁ a).seen (.level (.odd ()) 0 m) +
      if m = 1 then shift ((a.2.1 (.odd ())).1.1 ()) else 0)
    (h₃ : e₃.2.1 = square.term none (world t rid) (next (next ⟨rid, []⟩ e₁ a) e₂ b).seen (.opened (.odd ()) ())) (k) :
    ∑ s, square.tested (.odd ()) none (world t rid) (next (next (next ⟨rid, []⟩ e₁ a) e₂ b) e₃ c).seen k s = 0 := by
  have f : square.Folds (.odd ()) := List.cons_ne_nil _ _
  rcases k with _ | k
  · exact sum_eq_zero fun _ _ => if_neg not_linked
  generalize hW : world t rid = W at *
  generalize h1 : (next ⟨rid, []⟩ e₁ a).seen = u₁ at *
  generalize h2 : (next (next ⟨rid, []⟩ e₁ a) e₂ b).seen = u₂ at *
  generalize h3 : (next (next (next ⟨rid, []⟩ e₁ a) e₂ b) e₃ c).seen = u₃
  have s₁ : ∀ k ≤ 1, u₃.step k = u₁.step k := fun k hk => by subst h1 h3; interval_cases k <;> rfl
  have s₂ : ∀ k ≤ 2, u₃.step k = u₂.step k := fun k hk => by subst h2 h3; interval_cases k <;> rfl
  have keep (r e y) (hy : square.when y = r + 1) (np : ¬ y.IsBundle) : fixed.keep (r + 1) (unpack e) y = unpack e y :=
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
  have z : ((u₃.step 2).coins (.odd ())).2 = coin (.odd ()) := by subst h3; rfl
  have ω : square.omega (.odd ()) u₃ (.place ()) = (a.2.1 (.odd ())).1.1 () := by
    subst h3
    exact (congrArg _ (mul_one _)).trans (mul_one _)
  simp only [Program.tested, if_pos f]
  refine (Proof.Check.tested_eq_zero_iff _ _).2 ⟨?_, fun s => ?_⟩ k
  · have err : (square.batch (.odd ()) none W u₃).error (2 * 1) = -(a.2.1 (.odd ())).1.1 () := by
      refine (Proof.Game.Errors.batch_error shape f none).trans (List.sum_cons.trans ?_)
      rw [List.sum_eq_zero fun x hx => ?_, add_zero]
      · beta_reduce
        rw [ω]
        have e := h₁
        simp [Program.term, weights, Program.form, Program.linear] at e
        simp [Program.row, Program.formRow, Row.value, Program.linear, only, r₁, e]
        have same (x y) : square.wire (given true) none W.toHand x = square.wire (given true) none W.toHand y :=
          (wire_none ..).trans (wire_none ..).symm
        rw [same _ (square.before 1 (square.replies []))]
        ring
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
        simp [row_none _ _ _ _ _ (ne_of_mem_erase (mem_toList.1 hl)), Row.value]
    have gap (m : Fin 14) (hm : m.val < 2) : ∑ s, (square.batch (.odd ()) none W u₃).part ringF.node 2 1 (ringF.node (m + 1)) s -
        square.levelWire (.odd ()) none W u₃ 0 (m + 1) = -if m = 1 then shift ((a.2.1 (.odd ())).1.1 ()) else 0 := by
      rw [Program.levelWire, dif_pos ⟨Nat.zero_lt_one, m.2⟩, Proof.Game.ChainLuck.batch_congr shape s₁]
      erw [r₂ m hm, h₂ m hm]
      simp [Program.term, weights, Program.folded]
      ring
    have all := Proof.levelError Unit Z ringF.node ringF.nodes 2 1 one_le_two (by norm_num) (square.batch (.odd ()) none W u₃) ()
      (square.levelWire (.odd ()) none W u₃ 0) (coin (.odd ()))
    have g₁ : ∑ s, (square.batch (.odd ()) none W u₃).part ringF.node 2 1 (ringF.node 1) s -
        square.levelWire (.odd ()) none W u₃ 0 1 = 0 := (gap 0 (by decide)).trans (by simp)
    have g₂ : ∑ s, (square.batch (.odd ()) none W u₃).part ringF.node 2 1 (ringF.node 2) s -
        square.levelWire (.odd ()) none W u₃ 0 2 = -shift ((a.2.1 (.odd ())).1.1 ()) := (gap 1 (by decide)).trans (by simp)
    have unit := (Proof.Check.isUnit_lag ringF.nodes (n := 3) (m := 2) (by norm_num) (by norm_num) far).ne_zero
    refine Eq.trans ?_ (all.trans ?_)
    · rw [← z]; rfl
    · rw [err, show Ico 1 2 = {1} from rfl, show Ico 1 (2 * 2 - 1) = {1, 2} from rfl, sum_pair (by decide), sum_singleton]
      beta_reduce
      rw [g₁, g₂, shift, show 2 * 2 - 1 = 3 from rfl]
      field_simp
      ring
  · rw [r₃, h₃, show (square.blocks (.odd ())).length = 1 from rfl, Proof.Game.ChainLuck.folded_congr shape (i := 1) s₂]
    exact one_mul _

/-! ## The engine -/

/-- The holders in `S` have the view `v`, on the streams `t`. -/
def At (s : D.Real) (t : D.Table) (ν : Fin 4 → Dg) (v : D.View) (S : Finset (Fin 4)) : Prop :=
  s.table fixed = t ∧ ∀ j ∈ S, ∃ m, s.runs j 1 = .live (run ν v m)

theorem sending_run (m j) : (sending Y (run ν v m) t j ()).1 = spoken t ν v j ∧ ∃ m', (sending Y (run ν v m) t j ()).2 = run ν v m' := by
  unfold spoken sending
  by_cases h : v.len < fixed.last
  · rw [if_pos (by exact h), if_pos (by exact h)]
    exact ⟨rfl, _, rfl⟩
  · rw [if_neg (by exact h), if_neg (by exact h)]
    exact ⟨rfl, _, rfl⟩

/-- The state `s'` has the streams of `s` and differs from it at the run of `i` only. -/
structure Next (s s' : D.Real) (i : D.H) : Prop where
  table : s'.table = s.table
  other : ∀ j, j ≠ i → s'.runs j 1 = s.runs j 1

theorem next_put (s : D.Real) (i R) {s' : D.Real} (t : s'.table = s.table) (e : s'.runs = put s.runs i 1 R) : Next s s' i :=
  ⟨t, fun j ne => by rw [e, put_ne _ _ fun k => ne k.1]⟩

theorem step_join {y Q} (ht : s.table fixed = t) (hL : s.runs i 1 = .joining (run ν ⟨rid, []⟩ 0))
    (hy : y = ∑ j ∈ fixed.targets.erase i, t.join rid j i)
    (h : ∀ s' m, s'.runs i 1 = .live (run ν ⟨rid, []⟩ m) → Next s s' i → Q (spoken t ν ⟨rid, []⟩ i, s') T) :
    Ends (engine Y (.join i 1 y fun _ => ()) s) T Q := by
  subst ht
  obtain ⟨a, m, b⟩ := sending_run (t := s.table fixed) (ν := ν) (v := ⟨rid, []⟩) 0 i
  exact ends_join (X := Y) hL rfl hy (h _ m ((put_self ..).trans (congrArg _ b)) (next_put s i _ rfl rfl))

theorem step_reply {e m Q} (ht : s.table fixed = t) (hL : s.runs i 1 = .live (run ν v m)) (lt : v.len < 3)
    (h : ∀ d T' s' m', T' (.chain (v.len + 1) v.now e) = some d → Grows T T' → s'.runs i 1 = .live (run ν (next v e d) m') →
      Next s s' i → Q (spoken t ν (next v e d) i, s') T') :
    Ends (engine Y (.reply i 1 e ()) s) T Q := by
  subst ht
  refine ends_reply_far (X := Y) hL rfl (by exact last_eq ▸ lt) rfl (fun x k => Option.some_ne_none _ (k.symm.trans (no_owner x)))
    (fun _ _ => trivial) (fun a c k hk r => ?_) fun d T' k g => ?_
  · rcases c with _ | _ | c
    · exact absurd hk (Nat.not_lt_zero _)
    · obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      rw [r]
      exact far
    · exact c.elim
  · obtain ⟨a, m', b⟩ := sending_run (t := s.table fixed) (ν := ν) (v := next v e d) m i
    have := h d T' { s with runs := put s.runs i 1 (.live (sending Y (run ν (next v e d) m) (s.table fixed) i ()).2) } m' k g
      ((put_self ..).trans (congrArg _ b)) (next_put s i _ rfl rfl)
    rw [← a] at this
    exact this

theorem round_run {e} (h : At s t ν v {1, 2, 3}) (lt : v.len < 3) : Runs (engine Y) (round e) s T fun o s' T' =>
    ∃ d, T' (.chain (v.len + 1) v.now e) = some d ∧ Grows T T' ∧ At s' t ν (next v e d) {1, 2, 3} ∧
      ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), o j = spoken t ν (next v e d) j := by
  obtain ⟨m₁, h₁⟩ := h.2 1 (by decide)
  obtain ⟨m₂, h₂⟩ := h.2 2 (by decide)
  obtain ⟨m₃, h₃⟩ := h.2 3 (by decide)
  refine runs_call.2 (step_reply h.1 h₁ lt fun d T₁ s₁ _ k₁ g₁ o₁ n₁ => runs_call.2 ?_)
  have t₁ := (congrFun n₁.table _).trans h.1
  refine step_reply t₁ ((n₁.other 2 (by decide)).trans h₂) lt fun d' T₂ s₂ _ k₂ g₂ o₂ n₂ => runs_call.2 ?_
  obtain rfl := g₂.eq k₁ k₂
  have t₂ := (congrFun n₂.table _).trans t₁
  refine step_reply t₂ ((n₂.other 3 (by decide)).trans ((n₁.other 3 (by decide)).trans h₃)) lt fun d T₃ s₃ _ k₃ g₃ o₃ n₃ => ?_
  obtain rfl := g₃.eq k₂ k₃
  refine ⟨d, k₃, g₁.trans (g₂.trans g₃), ⟨(congrFun n₃.table _).trans t₂, fun j hj => ?_⟩, fun j hj => ?_⟩ <;>
    simp only [mem_insert, mem_singleton] at hj <;> rcases hj with rfl | rfl | rfl
  exacts [⟨_, (n₃.other 1 (by decide)).trans ((n₂.other 1 (by decide)).trans o₁)⟩, ⟨_, (n₃.other 2 (by decide)).trans o₂⟩, ⟨_, o₃⟩,
    rfl, rfl, rfl]

theorem step_verdict {y m Q} (ht : s.table fixed = t) (hL : s.runs i 1 = .live (run ν v m)) (len : v.len = 3)
    (hy : y (.odd ()) + (run ν v 0).toward Y t i i (.odd ()) = 0)
    (h : ∀ s', s'.runs i 1 = .passed v.rid ((run ν v 0).result t i) → Next s s' i → Q ((), s') T) :
    Ends (engine Y (.verdict i 1 y) s) T Q := by
  subst ht
  exact ends_verdict (X := Y) hL (len.trans last_eq.symm) (fun _ k => by cases k)
    (fun c hc => by rw [mem_singleton.1 hc]; exact hy) (h _ (put_self ..) (next_put s i _ rfl rfl))

theorem toward_eq (len : v.len = 3) {j w : Fin 4} (h : j ∈ fixed.preparers ∧ w ∈ fixed.targets ∧ w ≠ j) :
    toward (spoken t ν v j) w = (run ν v 0).toward Y t w j := by
  rw [spoken, sending, if_neg (by exact (len.trans last_eq.symm).not_lt)]
  exact if_pos h

/-- The values that the points give at a pass. -/
theorem value_eq (b) : value ((run ν v 0).result t 1) ((run ν v 0).result t 2) b =
    if b then drawn (t.src v.rid) else ∑ U, (t.src v.rid U).2 + square.replies v.seen () := by
  have sh (f : Z × Z → Z) := Points.shares_point (res.isSlot ()) Set.univ fun U : D.Sets => f (t.src v.rid U)
  have one (a k j) (h : D.Hand) (e : D.Replies) :
      fixed.wire (wire a k) (some j) h e = res.pts.point (res.slot ()) (fun U => a (h.t U)) j + k e := by
    simp [Program.wire, wire, Points.at]
  have pt (j) : (((run ν v 0).result t j).held () b).elim 0 (·.point) =
      if b then res.pts.point (res.slot ()) (fun U => (t.src v.rid U).1) j
      else res.pts.point (res.slot ()) (fun U => (t.src v.rid U).2) j + square.replies v.seen () := by
    cases b
    · exact one ..
    · exact (one ..).trans (add_zero _)
  rw [value, sum_pair (by decide), if_pos rfl, if_neg (by decide), pt, pt]
  cases b
  · exact (sum_pair (by decide)).symm.trans
      (((sh Prod.snd).add_const _).interpolate (P := {1, 2}) (Set.subset_univ _) (by decide))
  · exact (sum_pair (by decide)).symm.trans ((sh Prod.fst).interpolate (P := {1, 2}) (Set.subset_univ _) (by decide))

theorem middle_run {a b c : D.H → D.Mac} (ht : s.table fixed = t)
    (h : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), s.runs j 1 = .joining (run ν ⟨rid, []⟩ 0))
    (h₁ : b 1 + c 1 = ∑ j ∈ fixed.targets.erase 1, t.join rid j 1) (h₂ : a 2 + c 2 = ∑ j ∈ fixed.targets.erase 2, t.join rid j 2)
    (h₃ : a 3 + b 3 = ∑ j ∈ fixed.targets.erase 3, t.join rid j 3) :
    Runs (engine Y) (middle (some (rid, a)) (some (rid, b)) (some (rid, c))) s T fun _ s' _ => ∃ o₁ o₂,
      s'.runs 1 1 = .passed rid o₁ ∧ s'.runs 2 1 = .passed rid o₂ ∧ value o₁ o₂ false ≠ value o₁ o₂ true * value o₁ o₂ true := by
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
  generalize he : raised ![.stop, spoken t ν ⟨rid, []⟩ 1, spoken t ν ⟨rid, []⟩ 2, spoken t ν ⟨rid, []⟩ 3] = e₁
  have k₁ : e₁.1 = square.term none (world t rid) [] (.prog ()) + 1 := by
    subst he
    refine congrArg (· + 1) (added_eq (ν := ν) (v := ⟨rid, []⟩) (fun j hj => ?_) (by decide : 0 < 3) rfl rfl)
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> rfl
  refine ((round_run a₀ (by decide : 0 < 3)).mono fun p₁ s₄ T₄ ⟨d₁, c₁, _, a₁, b₁⟩ => runs_call.2 fun d T₅ c g => ?_).bind
  obtain rfl := g.eq c₁ c
  refine ((round_run a₁ (by decide : 1 < 3)).mono fun p₂ s₅ T₆ ⟨d₂, _, _, a₂, b₂⟩ => ?_).bind
  refine ((round_run a₂ (by decide : 2 < 3)).mono fun p₃ s₆ T₇ ⟨d₃, _, _, a₃, b₃⟩ => ?_).bind
  have zero := tested_zero (c := d₃) k₁ (e₂ := second p₁ ((d.2.1 (.odd ())).1.1 ())) (b := d₂) (e₃ := third p₂)
    (fun m hm => congrArg (· + _) (added_eq b₁ (by decide : 1 < 3) (if_pos ⟨Nat.zero_lt_one, hm⟩) rfl))
    (added_eq b₂ (by decide : 2 < 3) ((if_pos (List.cons_ne_nil _ _)).trans closing_eq) rfl)
  generalize hv : next (next (next ⟨rid, []⟩ e₁ d) (second p₁ ((d.2.1 (.odd ())).1.1 ())) d₂) (third p₂) d₃ = v at a₃ b₃ zero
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
    ⟨_, _, (n₈.other 1 (by decide)).trans q₁, q₂, ?_⟩
  · rw [Pi.add_apply, b₃ 1 (by decide), b₃ 3 (by decide), toward_eq len (by decide), toward_eq len (by decide), ← all 2 (by decide)]
    ring
  rw [value_eq, value_eq, r₁, k₁, if_neg Bool.false_ne_true, if_pos rfl]
  have e : square.term none (world t v.rid) [] (.prog ()) = drawn (t.src v.rid) * drawn (t.src v.rid) - ∑ U, (t.src v.rid U).2 := by
    refine Eq.trans ?_ (truth_eq (world t v.rid).toHand 0 (square.replies []))
    simp [Program.term, Program.truth, weights]
  rw [e]
  exact fun k => one_ne_zero (α := Z) (by linear_combination k)

theorem fits {x : Name} (hi : i ∈ fixed.targets) (priv address t) :
    Request.Fits (G := D) ⟨fixed, x.salt, fun _ _ => x.source⟩ i (some (x.salt i)) priv address t :=
  ⟨hi, rfl, trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩

theorem real (t : D.Table) : Runs (engine Y) attack (begin t) (fun _ => none) fun a _ _ => a := by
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
    fun _ s T ⟨o₁, o₂, e₁, e₂, ne⟩ => runs_call.2 (ends_result (X := Y) (runs_call.2 (ends_result (X := Y) (runs_pure.2 ?_))))).bind
  · simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> rfl
  · rw [if_pos (by decide), if_pos (by decide), show fixed.targets.erase 1 = {2, 3} by decide, sum_pair (by decide)]
    rfl
  · rw [if_pos (by decide), if_pos (by decide), show fixed.targets.erase 2 = {1, 3} by decide, sum_pair (by decide)]
    rfl
  · rw [if_pos (by decide), if_pos (by decide), show fixed.targets.erase 3 = {1, 2} by decide, sum_pair (by decide)]
    rfl
  · exact ⟨rid, o₁, o₂, rfl, rfl, rfl, congrArg Run.result e₁, congrArg Run.result e₂, ne⟩

/-! ## The functionality -/

/-- Two results give the drawn residue and its square. -/
theorem squares {u : D.Func} (h : OneName Y rid u) {o₁ o₂} (e₁ : u.stand 1 1 = .passed o₁) (e₂ : u.stand 2 1 = .passed o₂) :
    value o₁ o₂ false = value o₁ o₂ true * value o₁ o₂ true := by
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
  obtain rfl : fixed = P := congrArg Request.prog (Option.some.inj par)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ stage from snd.2.1)
  have out (h : D.Hand) (x named r b) : fixed.wire (given b) none h (fixed.run h x named (r + 1)) =
      if b then drawn h.t else drawn h.t * drawn h.t := by
    have same : ∀ r, fixed.run h x named r = square.run h x named r := fun r => by
      induction r with
      | zero => rfl
      | succ r ih => funext p; simp only [Program.run, ih]; rfl
    rw [same]
    exact output_eq h x named r b
  have one (b) : value (Record.result ⟨n, ⟨fixed, salt, source⟩, car, las, priv, named, r + 1, given', terms, own,
        spoiled, first⟩ (u.streams fixed rid) p rid 1 g w z) (Record.result ⟨n, ⟨fixed, salt, source⟩, car, las, priv,
        named, r + 1, given', terms, own, spoiled, first⟩ (u.streams fixed rid) p' rid 2 g w' z) b =
      if b then drawn (u.streams fixed rid) else drawn (u.streams fixed rid) * drawn (u.streams fixed rid) := by
    rw [value, sum_pair (by decide), if_pos rfl, if_neg (by decide)]
    refine Eq.trans ?_ ((sum_pair (by decide)).symm.trans ((Points.shares_fill (res.isSlot ()) Set.univ {0} _ (z () b)).interpolate
      (P := {1, 2}) (Set.subset_univ _) (by decide)))
    exact congrArg₂ (· + ·) (congrArg (fun v => _ * res.pts.fill _ _ v _ _) (out ..))
      (congrArg (fun v => _ * res.pts.fill _ _ v _ _) (out ..))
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
  have calls : attack.Calls (fun _ => true) 40 := by simp [attack, middle, round, Prog.Calls, call, bind, Prog.bind, pure]
  refine ⟨⟨40, 40, 40, 40, 40⟩, by refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact calls.of_le fun _ _ => rfl, ?_⟩
  simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
  rw [show residues (D.ring (.odd ())).Λ = q from residues_Z]
  norm_num

/-- **The coin of a level must come after its kept values.** The program meets all rules once it takes the tuples, from which it
departs at the coin of round 2 only, and this coin meets no node. The event is sure in the engine and never comes in any use of the
functionality, at counts for which the bound is under one half. -/
theorem control : D.Ok ∧ (tupled fixed).Good (matching fixed) Y ∧ fixed.blocks (.odd ()) = [2] ∧
    (∀ r a c, (fixed.coins r a c).1 = (a.1 c).1 ∧ (r ≠ 2 → fixed.coins r a c = a.1 c)) ∧ fixed.expand = (fun _ => Prod.fst) ∧
    (∀ a, ¬ Meets ringF.node (fixed.coins 2 a (.odd ())).2) ∧ (Setting.real Y).law attack True = 1 ∧
    (∀ S : Use D, (idealWith Y matching S).law attack True = 0) ∧ ∃ N : Counts, N.Bound attack ∧ bound Y N q 0 < 1 / 2 := by
  refine ⟨ok, good, rfl, fun r a c => ⟨?_, fun k => congrFun (if_neg k) c⟩, rfl, fun _ => far, sure (X := Y) real, never ideal, small⟩
  by_cases k : r = 2
  exacts [by subst k; rfl, congrArg (fun x : D.Coins => (x c).1) (if_neg k)]

/-- The claim `Realizes` with no rule on the coins of levels: each program reads its weights and expansions from the tuples, and it
meets the rules once it takes the tuples whole. -/
def RealizesAnyLevel : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → (tupled y.prog).Good (M y.prog) X ∧ #y.fields ≤ X.width ∧
    (∀ r a c, (y.prog.coins r a c).1 = (a.1 c).1) ∧ y.prog.expand = fun _ => Prod.fst) → 2 ≤ X.width → X.used.Nonempty →
  X.rowed ⊆ X.used → ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((Setting.real X).law A) ((Setting.ideal X M).law A) ≤ bound X N k link

/-- The theorem fails with no rule on these coins. -/
theorem fails : ¬ RealizesAnyLevel := fun k => by
  obtain ⟨-, -, -, co, ex, -, re, id, N, b, lt⟩ := control
  have a := k D ok Y matching (fun x y e => by
      obtain rfl := Option.some.inj e
      refine ⟨good, (card_union_le _ _).trans (add_le_add (a := _) (b := 4) (d := 1) (card_image_le.trans (card_le_univ _))
        (card_le_one.2 fun a ha b hb => ?_)), fun r a c => (co r a c).1, ex⟩
      obtain ⟨_, _, k, -⟩ := (mem_filter.1 ha).2
      cases k) (show 2 ≤ 5 by decide) (singleton_nonempty _) (Subset.refl _) q 0 (by decide)
    (fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge) (.inr fun x y e => by obtain rfl := Option.some.inj e; exact not_linked)
    _ attack N b
  have c := abs_apply_sub_le ((Setting.real Y).law attack) ((Setting.ideal Y matching).law attack) True
  rw [re, ← idealWith_own, id, idealWith_own] at c
  have := (c.trans a).trans_lt lt
  norm_num at this

end NoLevel
end SeedEngine.Witness
