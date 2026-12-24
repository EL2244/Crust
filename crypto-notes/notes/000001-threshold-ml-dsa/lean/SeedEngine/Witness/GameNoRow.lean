import SeedEngine.Witness.GameSmall
import SeedEngine.Proof.HonestPromiseTop
/-! # Control in the game: the rows of kept places

Four holders prepare a batch that draws a residue and keeps its square. Both are outputs. If the check gives the rows of kept
places no weight, the coordinator adds 1 to the reply, all tested wires stay zero, and two honest holders pass with points of
the square plus 1. In each use of the functionality their points give the square. -/
noncomputable section
namespace SeedEngine.Witness

section Variant
open Setting Classical

/-- The program in which the rows of kept places have the weight zero. -/
@[reducible] def unweighed {G : Setting} (P : G.Program) : G.Program :=
  { P with scale := fun c l => if ∃ p S φ, l = .place p ∧ P.role p = .kept S φ then 0 else P.scale c l }

/-- The profile whose requests hold these programs. -/
@[reducible] def unrowed {G : Setting} (X : G.Profile) : G.Profile :=
  { X with parse := fun x => (X.parse x).map fun y => { y with prog := unweighed y.prog } }

/-- **No rows for kept places.** The check gives them the weight zero. -/
def noRow (G : Setting) [G.Chosen] (X : G.Profile) : Engine G := engine (unrowed X)
end Variant

namespace NoRow
open Common Finset Function Classical Setting Proof.Promise Witness.Small

/-- The small setting, with a source and a mask in each stream. -/
@[reducible] def D : Setting := { G with Stream := Z × Z, stream := inferInstance, stream' := inferInstance }

instance : D.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem plus_eq : D.plus = ⟨{0}, rfl⟩ := rfl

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

/-- The program. With four preparers it needs no fold. -/
@[reducible] def square : D.Program where
  preparers := univ
  targets := univ
  round _ := 1
  role _ := .kept {0, 1, 2} ⟨[(given true, given true)], []⟩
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
  wide := univ
  narrow := univ
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none

/-- The profile. A string is the reply at the one place. -/
@[reducible] def X : D.Profile where
  parse x := some ⟨square, x.salt, fun _ _ => x.source⟩
  read _ _ e := some fun | .prog _ => e | _ => 0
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
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem shape : square.Shape X where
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
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by rw [if_neg (by simp [Program.Folds])]; exact .inr (by decide)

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

theorem good : square.Good (matching square) X := by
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

theorem profile_ok : X.Ok matching where
  good x y e := by
    obtain rfl := Option.some.inj e
    refine ⟨good, (card_union_le _ _).trans (add_le_add (a := _) (b := 4) (d := 1) (card_image_le.trans (card_le_univ _))
      (card_le_one.2 fun a ha b hb => ?_))⟩
    obtain ⟨_, _, k, -⟩ := (mem_filter.1 ha).2
    cases k
  two := show 2 ≤ 5 by decide
  used := singleton_nonempty _
  rowed := Subset.refl _

/-! ## The environment -/

/-- One call. -/
abbrev ask (c : D.Call) : Prog D.Call (Call.Ans D) (Call.Ans D c) := call c

/-- The known streams that are zero. -/
def none₀ : D.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

/-- The MAC toward `j` in the answer to a start. -/
def mac (a : Option (D.Dg × (D.H → D.Mac))) (j : D.H) : D.Mac := (a.map (·.2 j)).getD 0

/-- The message at the kept place. -/
def term : D.Sent → Z
  | .round m => m (.prog ())
  | _ => 0

/-- The value of Verdict toward `j` in a message. -/
def toward : D.Sent → D.H → D.Ver
  | .verdict m, j => m j
  | _, _ => 0

/-- The name with the salts of the honest holders. -/
def name (a b c : Option D.Dg) : Name := ⟨false, ![default, a.getD default, b.getD default, c.getD default], default, default⟩

/-- The value that the points of holders 1 and 2 give for an output. -/
def value (o₁ o₂ : D.Result) (b : Bool) : Z :=
  ∑ j ∈ {1, 2}, res.pts.weight (res.slot ()) {1, 2} j * ((if j = 1 then o₁ else o₂).held () b).elim 0 (·.point)

/-- The coordinator adds messages as it should, but adds 1 at the kept place. The corrupt holder 0 has streams that are zero. The
event: all formed one name, holders 1 and 2 passed, and their points of the kept wire do not give the square. -/
def attack : Prog D.Call (Call.Ans D) Prop := do
  let _ ← ask (.fix fun _ => none₀)
  let a ← ask (.draw 1)
  let b ← ask (.draw 2)
  let c ← ask (.draw 3)
  let m₁ ← ask (.start 1 (name a b c) 0)
  let m₂ ← ask (.start 2 (name a b c) 0)
  let m₃ ← ask (.start 3 (name a b c) 0)
  let s₁ ← ask (.join 1 1 (mac m₂ 1 + mac m₃ 1) fun _ => ())
  let s₂ ← ask (.join 2 1 (mac m₁ 2 + mac m₃ 2) fun _ => ())
  let _ ← ask (.join 3 1 (mac m₁ 3 + mac m₂ 3) fun _ => ())
  let v₁ ← ask (.reply 1 1 (term s₁ + term s₂ + 1) ())
  let v₂ ← ask (.reply 2 1 (term s₁ + term s₂ + 1) ())
  let v₃ ← ask (.reply 3 1 (term s₁ + term s₂ + 1) ())
  let _ ← ask (.verdict 1 1 (toward v₂ 1 + toward v₃ 1))
  let _ ← ask (.verdict 2 1 (toward v₁ 2 + toward v₃ 2))
  let r₁ ← ask (.result 1 1)
  let r₂ ← ask (.result 2 1)
  pure (∃ rid o₁ o₂, m₁.map Prod.fst = some rid ∧ m₂.map Prod.fst = some rid ∧ m₃.map Prod.fst = some rid ∧
    r₁ = some o₁ ∧ r₂ = some o₂ ∧ value o₁ o₂ false ≠ value o₁ o₂ true * value o₁ o₂ true)

/-! ## The variant -/

/-- The program that the parties run. -/
abbrev lax : D.Program := unweighed square

theorem last_eq : lax.last = 1 := by simp [Program.last, Program.closing, Program.span, Program.height]

theorem blinded_zero (o W v b) : lax.blinded (.odd ()) o W v b = 0 := by
  have row : ∀ l, lax.omega (.odd ()) v l = 0 ∨ lax.row (.odd ()) o W v l = ⟨[], 0⟩ := fun l => by
    by_cases h : l = .place ()
    · exact .inl (by rw [Program.omega, show lax.scale (.odd ()) l = 0 from if_pos ⟨(), _, _, h, rfl⟩]; simp)
    · exact .inr (row_none _ _ _ _ _ h)
  have : ∀ i s, lax.tested (.odd ()) o W v i s = 0 := fun i s => by
    rcases i with _ | i
    · exact if_neg not_linked
    · rw [Program.tested, if_neg (by simp [Program.Folds])]
      split_ifs
      · rw [List.sum_eq_zero, show (lax.batch (.odd ()) o W v).Z s = 0 from neg_eq_zero.2 (List.sum_eq_zero ?_), sub_zero]
        · intro x hx
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
          rcases row l with k | k <;> simp [k]
        · intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
          obtain ⟨l, -, ha⟩ := List.mem_flatMap.1 ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
          rcases row l with k | k
          · simp [k]
          · simp [k] at hy
      · rfl
  simp [Program.blinded, this]

/-- A run with the salts `ν`, after Join. -/
def run (ν : Fin 4 → Dg) (v : D.View) (sent : D.Msg) : D.Live :=
  ⟨⟨lax, ν, fun _ _ => default⟩, 0, fun _ _ => none, 0, 0, v, sent, fun _ => none⟩

/-- The reply that the string `e` holds. -/
def reply (e : Z) : D.Msg := lax.keep 1 fun | .prog _ => e | _ => 0

/-- The state `s'` has the streams of `s` and differs from it at the run of `i` only, which is `R`. -/
structure Next (s s' : D.Real) (i : D.H) (R : D.Run) : Prop where
  table : s'.table = s.table
  own : s'.runs i 1 = R
  other : ∀ j, j ≠ i → s'.runs j 1 = s.runs j 1

theorem next_put (s : D.Real) (i R) {s' : D.Real} (t : s'.table = s.table) (e : s'.runs = put s.runs i 1 R) : Next s s' i R :=
  ⟨t, e ▸ put_self .., fun j ne => by rw [e, put_ne _ _ fun k => ne k.1]⟩

variable {s : D.Real} {T : Tb D} {i : D.H} {ν : Fin 4 → Dg} {rid : D.Dg}

theorem step_join {y Q tb} (ht : s.table lax = tb) (hL : s.runs i 1 = .joining (run ν ⟨rid, []⟩ 0))
    (hy : y = ∑ j ∈ univ.erase i, tb.join rid j i)
    (h : ∀ s' m, m = (run ν ⟨rid, []⟩ 0).message tb i () 0 → Next s s' i (.live (run ν ⟨rid, []⟩ m)) → Q (.round m, s') T) :
    Ends (noRow D X (.join i 1 y fun _ => ()) s) T Q := by
  subst ht
  refine ends_join (X := unrowed X) hL rfl hy ?_
  rw [sending, if_pos (by exact last_eq.ge)]
  exact h _ _ rfl (next_put s i _ rfl rfl)

theorem step_reply {e sent Q} (hL : s.runs i 1 = .live (run ν ⟨rid, []⟩ sent))
    (h : ∀ d T' s', T' (.chain 1 rid e) = some d → Grows T T' →
      let L := run ν (View.snoc ⟨rid, []⟩ (reply e) (d.1, d.2.1)) sent
      Next s s' i (.live L) → Q (.verdict fun w =>
        if i ∈ lax.preparers ∧ w ∈ lax.targets ∧ w ≠ i then L.toward (unrowed X) (s.table lax) w i else 0, s') T') :
    Ends (noRow D X (.reply i 1 e ()) s) T Q := by
  refine ends_reply (X := unrowed X) hL rfl (fun _ => rfl) (show 0 < lax.last from last_eq.ge) rfl (fun x a o => ?_)
    (fun _ _ => trivial) fun d T' k g => ?_
  · cases x with
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | _ => cases o
  · rw [sending, if_neg (by exact last_eq.not_gt)]
    exact h d T' _ k g (next_put s i _ rfl rfl)

theorem step_verdict {y e d sent Q} (hL : s.runs i 1 = .live (run ν (View.snoc ⟨rid, []⟩ (reply e) d) sent))
    (hy : y (.odd ()) + (run ν (View.snoc ⟨rid, []⟩ (reply e) d) sent).toward (unrowed X) (s.table lax) i i (.odd ()) = 0)
    (h : ∀ s', Next s s' i (.passed rid ((run ν (View.snoc ⟨rid, []⟩ (reply e) d) sent).result (s.table lax) i)) → Q ((), s') T) :
    Ends (noRow D X (.verdict i 1 y) s) T Q :=
  ends_verdict (X := unrowed X) hL (show 1 = lax.last from last_eq.symm) (fun _ k => by cases k)
    (fun c hc => by rw [mem_singleton.1 hc]; exact hy) (h _ (next_put s i _ rfl rfl))

theorem quiet {j l : Fin 4} : Quiet (G := D) s(j, l) ↔ j ≠ 0 ∧ l ≠ 0 := by simp [Quiet]

theorem cancel (f : Sym2 (Fin 4) → Z) (z : ∀ j, f s(j, 0) = 0) : ∑ l ∈ univ.erase 1, signed 1 l (f s(1, l)) +
    ∑ l ∈ univ.erase 2, signed 2 l (f s(2, l)) + ∑ l ∈ univ.erase 3, signed 3 l (f s(3, l)) = 0 := by
  rw [show (univ.erase 1 : Finset (Fin 4)) = {0, 2, 3} by decide, show (univ.erase 2 : Finset (Fin 4)) = {0, 1, 3} by decide,
    show (univ.erase 3 : Finset (Fin 4)) = {0, 1, 2} by decide]
  simp [signed, z, Sym2.eq_swap (a := (2 : Fin 4)) (b := 1), Sym2.eq_swap (a := (3 : Fin 4)) (b := 1),
    Sym2.eq_swap (a := (3 : Fin 4)) (b := 2)]
  ring

/-- The messages of Verdict are pads only, and those of the honest holders cancel. -/
theorem toward_sum (t : D.Table) (v : D.View) (m₁ m₂ m₃ : D.Msg) (w : Fin 4) :
    (run ν v m₁).toward (unrowed X) (t.mix none₀) w 1 (.odd ()) + (run ν v m₂).toward (unrowed X) (t.mix none₀) w 2 (.odd ()) +
      (run ν v m₃).toward (unrowed X) (t.mix none₀) w 3 (.odd ()) = 0 := by
  have e : ∀ j, lax.ends w j = univ.erase j := fun j => by simp [Program.ends]
  have z : ∀ j, (t.mix none₀).verdict v.now w s(j, 0) (.odd ()) = 0 := fun j => by
    simp only [Table.mix]; rw [if_neg fun k => (quiet.1 k).2 rfl]; rfl
  have one (j m) : (run ν v m).toward (unrowed X) (t.mix none₀) w j (.odd ()) =
      ∑ l ∈ univ.erase j, signed j l ((t.mix none₀).verdict v.now w s(j, l) (.odd ())) :=
    (if_pos (mem_singleton_self _)).trans ((congrArg₂ (· + ·) ((if_pos (mem_univ j)).trans (blinded_zero ..))
      (congrArg (Finset.sum · _) (e j))).trans (zero_add _))
  rw [one, one, one]
  exact cancel (fun a => (t.mix none₀).verdict v.now w a (.odd ())) z

/-- The point of a holder on the source or the mask. -/
def point (t : D.Sets → Z × Z) (f : Z × Z → Z) (j : Fin 4) : Z := res.pts.point (res.slot ()) (fun U => f (t U)) j

theorem wire_some (a k j) (h : D.Hand) (e : D.Replies) : lax.wire (wire a k) (some j) h e = point h.t a j + k e := by
  simp [Program.wire, wire, Points.at, point]

theorem message_eq (t : D.Table) {j : Fin 4} (hj : j ∈ ({0, 1, 2} : Finset (Fin 4))) :
    (run ν ⟨rid, []⟩ 0).message t j () 0 (.prog ()) =
      res.pts.weight (res.slot ()) {0, 1, 2} j *
        (point (t.src rid) Prod.fst j * point (t.src rid) Prod.fst j - point (t.src rid) Prod.snd j) +
      ∑ l ∈ ({0, 1, 2} : Finset (Fin 4)).erase j, signed j l (t.pad (1 : ℕ) rid s(j, l) (.prog ())) := by
  rw [Live.message, if_neg (fun k => by cases k.2), if_pos ⟨rfl, hj⟩]
  show (run ν ⟨rid, []⟩ 0).padded t j () (.prog ()) = _
  rw [Live.padded, if_pos ⟨rfl, hj⟩]
  simp only [run, Program.term, Program.form, Program.linear, Program.privately, given, List.map, List.sum_cons,
    List.sum_nil, weights, Program.masked, padding, Program.senders, filter_true, View.len, View.now, Live.world]
  erw [wire_some]
  simp [point, Points.at, mul_sub, wire, Spot.IsBundle]

/-- The two honest messages sum to the true reply. -/
theorem terms_sum (t : D.Table) : let u := t.mix none₀
    (run ν ⟨rid, []⟩ 0).message u 1 () 0 (.prog ()) + (run ν ⟨rid, []⟩ 0).message u 2 () 0 (.prog ()) =
      drawn (u.src rid) * drawn (u.src rid) - ∑ U, (u.src rid U).2 := by
  intro u
  have sh (f : Z × Z → Z) := Points.shares_point (res.isSlot ()) Set.univ fun U : D.Sets => f (u.src rid U)
  have all := (((sh Prod.fst).mul (sh Prod.fst)).sub ((sh Prod.snd).mono one_le_two)).interpolate (P := {0, 1, 2})
    (Set.subset_univ _) (by decide)
  have p0 (f : Z × Z → Z) (hf : f 0 = 0) : res.pts.point (res.slot ()) (fun U : D.Sets => f (u.src rid U)) 0 = 0 :=
    (res.pts.point_congr _ (p' := 0) fun U hU => (congrArg f (if_neg fun k => hU (by simp [k, plus_eq]))).trans hf).trans
      (by simp [Points.point])
  have z : ∀ j, u.pad (1 : ℕ) rid s(j, 0) (.prog ()) = 0 := fun j => by
    simp only [u, Table.mix]; rw [if_neg fun k => (quiet.1 k).2 rfl]; rfl
  rw [sum_insert (by decide), sum_pair (by decide), p0 _ rfl, p0 _ rfl] at all
  rw [message_eq _ (by decide), message_eq _ (by decide), show ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} by decide,
    show ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} by decide, sum_pair (by decide), sum_pair (by decide), z, z,
    Sym2.eq_swap (a := 2) (b := 1), drawn, ← all]
  simp [signed, point]
  ring

/-- The values that the points give at a pass. -/
theorem value_eq (u : D.Table) (e d m₁ m₂ b) :
    value ((run ν (View.snoc ⟨rid, []⟩ (reply e) d) m₁).result u 1) ((run ν (View.snoc ⟨rid, []⟩ (reply e) d) m₂).result u 2) b =
      if b then drawn (u.src rid) else ∑ U, (u.src rid U).2 + e := by
  have sh (f : Z × Z → Z) := Points.shares_point (res.isSlot ()) Set.univ fun U : D.Sets => f (u.src rid U)
  have r : lax.replies (View.snoc ⟨rid, []⟩ (reply e) d).seen () = e := by
    simp [Program.replies, Program.reply, Program.when, Program.keep, Program.target, View.snoc, View.seen, Seen.step, reply, Spot.IsBundle]
  have pt (j m) : (((run ν (View.snoc ⟨rid, []⟩ (reply e) d) m).result u j).held () b).elim 0 (·.point) =
      if b then point (u.src rid) Prod.fst j else point (u.src rid) Prod.snd j + e := by
    cases b
    · exact (wire_some ..).trans (congrArg _ r)
    · exact (wire_some ..).trans (add_zero _)
  rw [value, sum_pair (by decide), if_pos rfl, if_neg (by decide), pt, pt]
  cases b
  · exact (sum_pair (by decide)).symm.trans
      (((sh Prod.snd).add_const e).interpolate (P := {1, 2}) (Set.subset_univ _) (by decide))
  · exact (sum_pair (by decide)).symm.trans ((sh Prod.fst).interpolate (P := {1, 2}) (Set.subset_univ _) (by decide))

theorem fits {x : Name} (priv address t) :
    Request.Fits (G := D) ⟨lax, x.salt, fun _ _ => x.source⟩ i (some (x.salt i)) priv address t :=
  ⟨mem_univ _, rfl, trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩

theorem join_sum (t : D.Table) {i j l : Fin 4} (h : univ.erase i = {0, j, l}) (hj : j ≠ 0 ∧ l ≠ 0 ∧ j ≠ l) :
    (t.mix none₀).join rid j i + (t.mix none₀).join rid l i = ∑ k ∈ univ.erase i, (t.mix none₀).join rid k i := by
  have z : (t.mix none₀).join rid 0 i = 0 := by
    simp only [Table.mix]; rw [if_neg fun k => (quiet.1 k).1 rfl]; rfl
  rw [h, sum_insert (by simp [hj.1.symm, hj.2.1.symm]), sum_pair hj.2.2, z, zero_add]

theorem real (t : D.Table) : Runs (noRow D X) attack (begin t) (fun _ => none) fun a _ _ => a := by
  refine runs_call.2 (ends_fix (X := unrowed X) (runs_call.2 ?_))
  refine ends_draw (X := unrowed X) (by decide) rfl fun a => runs_call.2 ?_
  refine ends_draw (X := unrowed X) (by decide) rfl fun b => runs_call.2 ?_
  refine ends_draw (X := unrowed X) (by decide) rfl fun c => runs_call.2 ?_
  dsimp only [begin]
  refine ends_start (X := unrowed X) rfl (fits (x := name (some a) (some b) (some c)) _ _ _) fun rid T₁ k₁ _ => runs_call.2 ?_
  dsimp only
  refine ends_start (X := unrowed X) rfl (fits (x := name (some a) (some b) (some c)) _ _ _) fun rid' T₂ k₂ g₂ => runs_call.2 ?_
  obtain rfl := g₂.eq k₁ k₂
  dsimp only
  refine ends_start (X := unrowed X) rfl (fits (x := name (some a) (some b) (some c)) _ _ _) fun rid T₃ k₃ g₃ => runs_call.2 ?_
  obtain rfl := g₃.eq k₂ k₃
  dsimp only [mac, Option.map_some, Option.getD_some]
  rw [if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide)]
  refine step_join (ν := (name (some a) (some b) (some c)).salt) (rid := rid) (tb := t.mix none₀) rfl rfl
    (join_sum t (by decide) (by decide)) fun s₁ m₁ h₁ n₁ => runs_call.2 ?_
  have t₁ : s₁.table lax = t.mix none₀ := congrFun n₁.table _
  refine step_join (ν := (name (some a) (some b) (some c)).salt) (rid := rid) t₁ (n₁.other 2 (by decide))
    (join_sum t (by decide) (by decide)) fun s₂ m₂ h₂ n₂ => runs_call.2 ?_
  have t₂ : s₂.table lax = t.mix none₀ := (congrFun n₂.table _).trans t₁
  refine step_join (ν := (name (some a) (some b) (some c)).salt) (rid := rid) t₂
    ((n₂.other 3 (by decide)).trans (n₁.other 3 (by decide))) (join_sum t (by decide) (by decide))
    fun s₃ m₃ _ n₃ => runs_call.2 ?_
  have t₃ : s₃.table lax = t.mix none₀ := (congrFun n₃.table _).trans t₂
  have o₁ := (n₃.other 1 (by decide)).trans ((n₂.other 1 (by decide)).trans n₁.own)
  have o₂ := (n₃.other 2 (by decide)).trans n₂.own
  have he := (congrArg₂ (· + ·) (congrFun h₁ (.prog ())) (congrFun h₂ (.prog ()))).trans (terms_sum t)
  clear n₁ n₂ h₁ h₂
  dsimp only [term]
  generalize he' : m₁ (.prog ()) + m₂ (.prog ()) + 1 = e
  refine step_reply o₁ fun d T₄ s₄ k₄ _ n₄ => runs_call.2 ?_
  refine step_reply ((n₄.other 2 (by decide)).trans o₂) fun d' T₅ s₅ k₅ g₅ n₅ => runs_call.2 ?_
  obtain rfl := g₅.eq k₄ k₅
  refine step_reply ((n₅.other 3 (by decide)).trans ((n₄.other 3 (by decide)).trans n₃.own))
    fun d T₆ s₆ k₆ g₆ n₆ => runs_call.2 ?_
  obtain rfl := g₆.eq k₅ k₆
  have t₄ : s₄.table lax = t.mix none₀ := (congrFun n₄.table _).trans t₃
  have t₅ : s₅.table lax = t.mix none₀ := (congrFun n₅.table _).trans t₄
  have t₆ : s₆.table lax = t.mix none₀ := (congrFun n₆.table _).trans t₅
  dsimp only [toward]
  refine step_verdict ((n₆.other 1 (by decide)).trans ((n₅.other 1 (by decide)).trans n₄.own)) (by
    rw [Pi.add_apply, if_pos (by decide), if_pos (by decide), t₄, t₅, t₆, ← toward_sum t _ m₁ m₂ m₃ 1]; ring)
    fun s₇ n₇ => runs_call.2 ?_
  have t₇ : s₇.table lax = t.mix none₀ := (congrFun n₇.table _).trans t₆
  refine step_verdict ((n₇.other 2 (by decide)).trans ((n₆.other 2 (by decide)).trans n₅.own)) (by
    rw [Pi.add_apply, if_pos (by decide), if_pos (by decide), t₃, t₅, t₇, ← toward_sum t _ m₁ m₂ m₃ 2]; ring)
    fun s₈ n₈ => runs_call.2 ?_
  refine ends_result (X := unrowed X) (runs_call.2 (ends_result (X := unrowed X) (runs_pure.2 ?_)))
  dsimp only
  rw [n₈.own, n₈.other 1 (by decide), n₇.own, t₆, t₇]
  refine ⟨rid, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [value_eq, value_eq, ← he', he, if_neg Bool.false_ne_true, if_pos rfl]
  exact fun k => one_ne_zero (α := Z) (by linear_combination k)

/-! ## The functionality -/

/-- All starts so far gave the name `rid`, and each pass belongs to one of them. -/
def OnName (rid : D.Dg) (u : D.Func) : Prop := ∃ l : D.Log, Inv X l u ∧ Stood u ∧
  (∀ i n out, u.stand i n = .passed out → ∃ x a r, l.Started i n x a r) ∧ ∀ i n x a r, l.Started i n x a r → r = rid

theorem OnName.move {u u' : D.Func} {T c a} (h : OnName rid u) (m : Move X matching u T c a u')
    (hc : ∀ i x p r n, (⟨c, a⟩ : (c : D.Both) × Both.Ans D c) = ⟨.inl (.start i x p), some (r, n)⟩ → r = rid) : OnName rid u' := by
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

theorem OnName.step {s s' c a} (h : OnName rid s.1) (m : Step X matching s s' c a)
    (hc : ∀ i x p, c = .start i x p → ∃ b, HEq a (some (rid, b) : Option (D.Dg × (D.H → D.Mac)))) : OnName rid s'.1 := by
  have mv : ∀ {u}, OnName rid u.1 → Moves X matching u s' → OnName rid s'.1 :=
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
  | join i n y f => exact mv (h.move (T := s.2) (.give i n f) fun _ _ _ _ _ k => by cases k) m
  | reply i n e y => exact mv (h.move (T := s.2) (.give i n fun _ => y) fun _ _ _ _ _ k => by cases k) m
  | _ => exact mv h m

/-- Two results give the drawn residue and its square. -/
theorem OnName.squares {u : D.Func} (h : OnName rid u) {o₁ o₂} (e₁ : u.stand 1 1 = .passed o₁) (e₂ : u.stand 2 1 = .passed o₂) :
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
  obtain rfl : square = P := congrArg Request.prog (Option.some.inj par)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ stage from snd.2.1)
  have one (b) : value (Record.result ⟨n, ⟨square, salt, source⟩, car, las, priv, named, r + 1, given', terms, own,
        spoiled, first⟩ (u.streams square rid) p rid 1 g w z) (Record.result ⟨n, ⟨square, salt, source⟩, car, las, priv,
        named, r + 1, given', terms, own, spoiled, first⟩ (u.streams square rid) p' rid 2 g w' z) b =
      if b then drawn (u.streams square rid) else drawn (u.streams square rid) * drawn (u.streams square rid) := by
    rw [value, sum_pair (by decide), if_pos rfl, if_neg (by decide)]
    refine Eq.trans ?_ ((sum_pair (by decide)).symm.trans ((Points.shares_fill (res.isSlot ()) Set.univ {0} _ (z () b)).interpolate
      (P := {1, 2}) (Set.subset_univ _) (by decide)))
    exact congrArg₂ (· + ·) (congrArg (fun v => _ * res.pts.fill _ _ v _ _) (output_eq ..))
      (congrArg (fun v => _ * res.pts.fill _ _ v _ _) (output_eq ..))
  rw [one, one]
  rfl

theorem ideal (t) : Always X matching attack (first t, fun _ => none) fun a _ => ¬ a := by
  intro _ s₁ h₁ a s₂ h₂ b s₃ h₃ c s₄ h₄ m₁ s₅ h₅ m₂ s₆ h₆ m₃ s₇ h₇ _ s₈ h₈ _ s₉ h₉ _ s₁₀ h₁₀ _ s₁₁ h₁₁ _ s₁₂ h₁₂ _ s₁₃ h₁₃
    _ s₁₄ h₁₄ _ s₁₅ h₁₅ r₁ s₁₆ h₁₆ r₂ s₁₇ h₁₇
  rintro ⟨rid, o₁, o₂, n₁, n₂, n₃, rfl, rfl, ne⟩
  have i₀ : OnName rid (first t) := ⟨[], inv_first t, fun _ _ _ _ e => (by cases e), nofun, nofun⟩
  have st : ∀ {m : Option (D.Dg × (D.H → D.Mac))}, m.map Prod.fst = some rid →
      ∃ b, HEq m (some (rid, b) : Option (D.Dg × (D.H → D.Mac))) := fun k => by
    obtain ⟨⟨_, b⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨b, .rfl⟩
  have i₄ := (((OnName.step (s := (first t, fun _ => none)) i₀ h₁ nofun).step h₂ nofun).step h₃ nofun).step h₄ nofun
  have i₇ := ((i₄.step h₅ fun _ _ _ _ => st n₁).step h₆ fun _ _ _ _ => st n₂).step h₇ fun _ _ _ _ => st n₃
  have i₁₅ := (((((((i₇.step h₈ nofun).step h₉ nofun).step h₁₀ nofun).step h₁₁ nofun).step h₁₂ nofun).step h₁₃ nofun).step
    h₁₄ nofun).step h₁₅ nofun
  obtain ⟨k₁, rfl⟩ := h₁₆
  obtain ⟨k₂, -⟩ := h₁₇
  have out : ∀ {y : D.Stand} {o}, some o = outcome y → y = .passed o := fun {y o} k => by cases y <;> cases k; rfl
  exact ne (i₁₅.squares (out k₁) (out k₂))

/-- **The rows of kept places are needed.** -/
theorem control : Wins X matching (noRow D X) attack where
  setting := ok
  profile := profile_ok
  unlinked x y e := by obtain rfl := Option.some.inj e; exact not_linked
  small := by
    have calls : attack.Calls (fun _ => true) 40 := by
      iterate 17 refine ⟨by dsimp only; decide, fun _ => ?_⟩
      trivial
    refine ⟨⟨40, 40, 40, 40, 40⟩, q, by refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact calls.of_le fun _ _ => rfl, by decide,
      fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge, ?_⟩
    simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
    rw [show residues (D.ring (.odd ())).Λ = q from residues_Z]
    norm_num
  real := sure real
  ideal := never ideal

/-- The theorem fails for this variant. -/
theorem fails : ¬ RealizesWith noRow := control.not_realizes

end NoRow
end SeedEngine.Witness
