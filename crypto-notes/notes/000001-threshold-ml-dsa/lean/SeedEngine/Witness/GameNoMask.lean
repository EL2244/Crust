import SeedEngine.Witness.GameLasting
import SeedEngine.Proof.Game.MendHides
import SeedEngine.Proof.Game.MendPaper
/-! # Control in the game: the mask of a tag

The small setting with one lasting wire, which a loose place reads. If parties leave out the masks of loose places, the messages
of the honest parties add up to the lasting value. The functionality hides this value, so no use of it finds the value more often
than a guess. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal

/-- The environment `A` wins surely against the code `eng`, and with chance at most `ε` in each use of the functionality. -/
structure Finds {G : Setting} [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (eng : Engine G) (A : Prog G.Call (Call.Ans G) Prop)
    (ε : ℝ≥0∞) : Prop where
  setting : G.Ok
  profile : X.Ok M
  unlinked : ∀ x y, X.parse x = some y → ¬ y.prog.Linked
  small : ∃ (N : Counts) (k : ℕ), N.Bound A ∧ 1 ≤ k ∧ (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) ∧ bound X N k 0 < 1 / 2
  real : (realWith X eng).law A True = 1
  ideal : ∀ S : Use G, (idealWith X M S).law A True ≤ ε

/-- If `ε` is at most one half, the theorem fails for the variant. -/
theorem Finds.not_realizes {G : Setting} [G.Chosen] {V : (G : Setting) → [G.Chosen] → G.Profile → Engine G} {X : G.Profile} {M : G.Program → G.Matching}
    {A : Prog G.Call (Call.Ans G) Prop} {ε : ℝ≥0∞} (h : Finds X M (V G X) A ε) (half : ε ≤ 1 / 2) : ¬ RealizesWith V := fun k => by
  obtain ⟨N, n, b, one, res, lt⟩ := h.small
  have a := k G h.setting X M h.profile n 0 one res (.inr h.unlinked) _ A N b
  have c := abs_apply_sub_le ((realWith X (V G X)).law A) ((Setting.ideal X M).law A) True
  have d := ENNReal.toReal_mono (by simp) ((h.ideal (ownUse X M)).trans half)
  rw [idealWith_own] at d
  rw [h.real] at c
  have := ((le_abs_self _).trans (c.trans a)).trans_lt lt
  norm_num at this d
  linarith

/-- The program with no mask at loose places. -/
def bared {G : Setting} (P : G.Program) : G.Program := { P with mask := fun p t => if P.Loose p then 0 else P.mask p t }

/-- **No masks at loose places.** Parties run each program with these masks left out. -/
def noMask (G : Setting) [G.Chosen] (X : G.Profile) : Engine G :=
  engine { X with parse := fun x => (X.parse x).map fun y => { y with prog := bared y.prog } }

/-- In each use of the functionality, an environment that reads no result makes no call for one. -/
theorem front_unread {G : Setting} [G.Chosen] {α : Type} (S : Use G) {A : Prog G.Call (Call.Ans G) α}
    (h : A.Calls (fun | .result .. => true | _ => false) 0) (s : S.σ) :
    (A.serve (frontWith S) s).Calls (fun | .inl (.result ..) => true | _ => false) 0 := by
  have act {β : Type} (p : G.Acts β) : (acts p).Calls (fun | .inl (.result ..) => true | _ => false) 0 :=
    Prog.Calls.via (g := fun c => call (R := Both.Ans G) (Sum.inr c)) (k := 0) (fun _ => .call_zero rfl _) (.none p 0)
  refine Prog.Calls.serve (k := 1) (fun c s => ?_) h s
  cases c with
  | result i n => exact .map (.call_one _)
  | store | draw | peek => exact .map (.call_zero rfl _)
  | start i x priv =>
    refine .bind (a := 0) (b := 0) (.call_zero rfl _) fun a => ?_
    rcases a with _ | ⟨rid, n⟩
    exacts [trivial, .map (act _)]
  | join | reply => exact .bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => act _
  | _ => exact act _

namespace NoMask
open Small Lasting

/-- The program. Its one place is a tag on the lasting wire for holder 1, and its output is the mask. -/
@[reducible] def prog : L.Program where
  preparers := {0, 1, 2}
  targets := {0, 1, 2}
  round _ := 1
  role _ := .loose {0, 1, 2} ⟨[], [Lasting.wire 0 true 0]⟩ (some 1)
  mask _ t := t
  maskSlot _ := ()
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := none
  needs _ _ := True
  out _ _ := some ⟨Lasting.wire id false 0, none, ∅⟩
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
  narrow := {0, 1, 2}
  into _ _ := none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none

/-- The profile. A reply holds no public value. -/
@[reducible] def profile : L.Profile where
  parse x := some ⟨prog, x.salt, fun _ _ => x.source⟩
  read _ _ _ := some 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

theorem not_linked : ¬ prog.Linked := by simp [Program.Linked]

theorem sealed : prog.Sealed := fun _ => trivial

theorem row_none (c o W v l) : prog.row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => rfl
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem shape : prog.Shape profile where
  preparers := ⟨Subset.refl _, three⟩
  places p := by simp [Program.Fitted, Program.Panel, Form.All, Program.Placed, Program.span, Lasting.wire]
  depth := le_rfl
  claims c := c.elim
  outputs _ _ _ k := by cases k; simp [Program.Placed, Lasting.wire]
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, three⟩
  narrow := ⟨Subset.refl _, le_trans (by decide : 1 + 1 ≤ 2 * 1 + 1) three⟩
  rowed _ c h := by simp at h
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by rw [if_neg (by simp [Program.Folds])]; exact .inl (by simp [Program.entries, row_none])

/-- The true reply is the lasting value less the mask. -/
theorem truth_eq (h : L.Hand) (x e) : prog.truth h x e () = h.las () () - ∑ U, h.t U := by
  simp [Program.truth, Program.form, Program.linear, Program.masked, Points.at, Program.wire, Lasting.wire]

theorem mask_eq (h : L.Hand) (e) : prog.wire (Lasting.wire id false 0) none h e = ∑ U, h.t U := by
  simp [Program.wire, Lasting.wire, Points.at]

theorem good : prog.Good Lasting.matching profile := by
  have yes : prog.Matched () := trivial
  refine ⟨shape, fun c W v _ a h l e => by simp [row_none, Row.value], fun _ _ _ c => c.elim, fun t => ?_,
    fun h h' x e p _ k l _ _ => ?_, ⟨fun h h' _ k => ?_, fun _ _ => sealed⟩, fun h h' x named r _ k l _ => ?_,
    fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · exact ⟨fun a _ k => by simpa [pick, Lasting.matching] using k () yes,
      fun m => ⟨m (), rfl, fun _ _ => by simp [pick, Lasting.matching]⟩⟩
  · rw [truth_eq, truth_eq, l, sub_right_inj, ← add_sum_erase _ _ (mem_univ L.plus), ← add_sum_erase _ _ (mem_univ L.plus),
      sum_congr rfl fun U hU => show _ = h'.t U by simpa [known, ne_of_mem_erase hU] using congrFun k.1 U, add_left_inj]
    rfl
  · refine ⟨fun _ _ _ _ _ ⟨_, _, k⟩ => ?_, fun _ _ _ _ _ _ _ k => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ k => ?_, fun _ => rfl⟩
    all_goals first | rfl | cases k
  · refine ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => (by cases k), rfl⟩, fun d => ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun _ => rfl,
      fun a s o u k => ?_⟩⟩
    cases k
    have := a () ⟨_, _, _, rfl⟩
    rw [truth_eq, truth_eq, l, sub_right_inj] at this
    rw [mask_eq, mask_eq, this]

theorem shields : prog.Shields Lasting.matching := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ => rfl, fun _ _ _ k t => by cases k; cases t⟩

theorem profile_ok : profile.Ok fun _ => Lasting.matching where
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

/-- The known streams that are zero. -/
def zero : L.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

/-- The points of degree 1 with the value `v` and the point zero at holder 0. -/
def points (v : Z) : Fin 4 → Z := res.pts.fill (res.slot ()) {0} v 0

theorem points_share (v : Z) : res.pts.Shares (res.slot ()) Set.univ 1 (points v) v :=
  (Proof.fills _ _ res.pts _ (res.isSlot ()) {0} v 0).1

theorem points_zero (v : Z) : points v 0 = 0 := (Proof.fills _ _ res.pts _ (res.isSlot ()) {0} v 0).2.1 0 (mem_singleton_self _)

/-- The request with the salts of holders 1 and 2. -/
def request (a b : Option Dg) : Name := ⟨false, fun j => if j = 1 then a.getD default else b.getD default, default, default, false⟩

/-- What a party sends at the place. -/
def term : L.Sent → Z
  | .round m => m (.prog ())
  | _ => 0

/-- Holders 1 and 2 form a name and send their first round. The result is the sum of their messages. -/
def listen : Prog L.Call (Call.Ans L) Z := do
  let _ ← call (Call.fix fun _ => zero)
  let a : Option Dg ← call (Call.draw (G := L) 1)
  let b : Option Dg ← call (Call.draw (G := L) 2)
  let o : Option (Dg × (Fin 4 → L.Mac)) ← call (Call.start (G := L) 1 (request a b) 0)
  let u : Option (Dg × (Fin 4 → L.Mac)) ← call (Call.start (G := L) 2 (request a b) 0)
  let s : L.Sent ← call (Call.join (G := L) 1 1 ((u.map fun r => r.2 1).getD 0) fun _ => ())
  let s' : L.Sent ← call (Call.join (G := L) 2 1 ((o.map fun r => r.2 2).getD 0) fun _ => ())
  pure (term s + term s')

/-- The value `v` is stored first. -/
def probe (v : Z) : Prog L.Call (Call.Ans L) Z := do
  let _ ← call (Call.store (G := L) () () v (points v))
  listen

/-- A uniform value is stored. The event: the sum of the messages is this value. -/
def attack : Prog L.Call (Call.Ans L) Prop := do
  let v ← sample (unif Z)
  (· = v) <$> probe v

/-! ## The variant -/

/-- The profile that the parties follow in the variant. -/
abbrev variant : L.Profile := { profile with parse := fun x => (profile.parse x).map fun y => { y with prog := bared y.prog } }

/-- The request that a name holds in the variant. -/
abbrev req (n : Name) : L.Request := ⟨bared prog, n.salt, fun _ _ => n.source⟩

theorem quiet' {j l : Fin 4} : Quiet (G := L) s(j, l) ↔ j ≠ 0 ∧ l ≠ 0 := by simp [Quiet]

theorem sum_join (t : L.Table) (rid : Dg) (n : Name) {i j : Fin 4} (h : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) :
    (if i ∈ (req n).prog.targets ∧ i ≠ j then (t.mix zero).join rid j i else 0) =
      ∑ l ∈ (req n).prog.targets.erase i, (t.mix zero).join rid l i := by
  have z : (t.mix zero).join rid 0 i = 0 := if_neg fun k => (quiet'.1 k).1 rfl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos (by simp [bared]), show (req n).prog.targets.erase 1 = {0, 2} by ext j; fin_cases j <;> simp [bared],
      sum_pair (by decide), z, zero_add]
  · rw [if_pos (by simp [bared]), show (req n).prog.targets.erase 2 = {0, 1} by ext j; fin_cases j <;> simp [bared],
      sum_pair (by decide), z, zero_add]

/-- The message of a sender is its weighted point and its pads. -/
theorem term_eq (K : L.Live) (n : Name) (rid : Dg) (hr : K.req = req n) (hv : K.view = ⟨rid, []⟩) (t : L.Table) {j : Fin 4}
    (hj : j ≠ 3) : term (sending variant K t j ()).1 = res.pts.weight (res.slot ()) {0, 1, 2} j * K.las () () +
      ∑ l ∈ ({0, 1, 2} : Finset (Fin 4)).erase j, signed j l (t.pad 1 rid s(j, l) (.prog ())) := by
  have lt : K.view.len < K.req.prog.last := by rw [hr, hv]; simp [Program.last, Program.span, View.len, bared]
  have mem : j ∈ ({0, 1, 2} : Finset (Fin 4)) := by fin_cases j <;> simp at hj ⊢
  have loose : prog.Loose () := ⟨_, _, _, rfl⟩
  rw [sending, if_pos lt]
  obtain ⟨y, priv, vals, car, las, view, sent, got⟩ := K
  cases hr
  cases hv
  simp [term, Live.message, Live.padded, Program.when, Program.owner, Program.senders, View.len, View.now, bared, mem, loose,
    Program.cut, Program.term, Program.privately, padding, Program.form, Program.linear, Program.masked, Program.wire,
    Lasting.wire, Points.at, Points.point, weights, Live.world, Spot.IsBundle]

theorem real_side (t : L.Table) : Runs (noMask L profile) attack (begin t) (fun _ => none) fun a _ _ => a := by
  intro v
  have stored : Store.put (G := L) (fun _ _ => none) () () v (points v) = fun _ _ => some (v, points v) := by
    rw [Store.put, if_pos ⟨rfl, trivial, points_share v⟩]
    funext _ _
    simp
  refine Runs.bind (p := probe v) (f := fun g => pure (g = v)) (runs_call.2 (ends_pure.2 ?_))
  dsimp only [begin]
  rw [stored]
  refine runs_call.2 (ends_fix (X := variant) ?_)
  dsimp only [Option.getD]
  refine runs_call.2 (ends_draw (X := variant) (by decide) rfl fun a => ?_)
  dsimp only
  refine runs_call.2 (ends_draw (X := variant) (by decide) rfl fun b => ?_)
  dsimp only
  refine runs_call.2 (ends_start (X := variant) (y := req _) rfl
    ⟨by simp [bared], by simp [request], trivial, fun _ _ _ => by simp, nofun, fun _ _ _ _ _ _ => rfl⟩ fun rid T₁ k₁ _ => ?_)
  dsimp only
  refine runs_call.2 (ends_start (X := variant) (y := req _) rfl
    ⟨by simp [bared], by simp [request], trivial, fun _ _ _ => by simp, nofun, fun _ _ _ _ _ _ => rfl⟩ fun rid' T₂ k₂ g₂ => ?_)
  dsimp only
  obtain rfl := g₂.eq k₁ k₂
  refine runs_call.2 (ends_join (X := variant) (by simp [put]; rfl) rfl ?_ ?_)
  · dsimp only [Option.map, Real.table, Option.getD, opening]
    convert sum_join t rid' (request (some a) (some b)) (.inl ⟨rfl, rfl⟩)
  dsimp only
  refine runs_call.2 (ends_join (X := variant) (by simp [put]; rfl) rfl ?_ ?_)
  · dsimp only [Option.map, Real.table, Option.getD, opening]
    convert sum_join t rid' (request (some a) (some b)) (.inr ⟨rfl, rfl⟩)
  show term _ + term _ = v
  rw [term_eq _ _ rid' rfl rfl _ (by decide), term_eq _ _ rid' rfl rfl _ (by decide)]
  have all := Proof.interpolates _ _ res.pts (res.slot ()) {0, 1, 2} 1 _ v (by decide) ((points_share v).subset (Set.subset_univ _))
  rw [sum_insert (by decide), sum_pair (by decide), points_zero, mul_zero, zero_add] at all
  have z (l : Fin 4) : (t.mix zero).pad 1 rid' s(l, 0) = 0 := if_neg fun k => (quiet'.1 k).2 rfl
  rw [show ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} by decide, show ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} by decide,
    sum_pair (by decide), sum_pair (by decide)]
  dsimp only [Real.table, Option.getD]
  rw [z, z, Sym2.eq_swap (a := 2)]
  refine Eq.trans ?_ all
  simp [signed, opening, Store.at]
  ring

/-! ## The functionality -/

/-- In each use the sum has one distribution for all stored values. -/
theorem probe_law (S : Use L) (v : Z) :
    (idealWith profile (fun _ => Lasting.matching) S).law (probe v) = (idealWith profile (fun _ => Lasting.matching) S).law (probe 0) := by
  let o : L.Offer := ⟨(), (), fun b => if b then 0 else v, fun b => points (if b then 0 else v)⟩
  have fair : o.Fair := ⟨fun b => ⟨trivial, points_share _⟩, fun j hj => by
    obtain rfl := mem_singleton.1 hj
    exact (points_zero _).trans (points_zero _).symm⟩
  let B := Prod.fst <$> listen.serve (frontWith S) S.first
  let A : L.Offering Z := call (.inr o) >>= fun _ => B.via fun c => call (.inl c)
  have e (b : Bool) : A.via (choosing b) = Prod.fst <$> (probe (if b then 0 else v)).serve (frontWith S) S.first := by
    simp only [A, via_bind, via_call, via_via, choosing, if_pos fair, via_self, probe, serve_seq, serve_call, frontWith, map_bind,
      bind_map_left]
    rfl
  have := Proof.Game.hides_of Proof.Game.paperForm L Lasting.ok.within profile (fun _ => Lasting.matching)
    (fun x y k => by obtain rfl := Option.some.inj k; exact ⟨good, shields⟩) Z A
    (.bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => Prog.Calls.via (k := 1)
      (fun c => by rcases c with (_ | _ | _ | _ | _ | _) | c <;> exact .call _)
      (front_unread S (by simp [listen, Prog.Calls, call, bind, Prog.bind, pure]) _).map)
  rw [e, e, Env.law_serve, Env.law_serve] at this
  exact this

theorem ideal_side (S : Use L) : (idealWith profile (fun _ => Lasting.matching) S).law attack True ≤ 1 / q := by
  rw [← mean_ind_true, attack, Env.law_sample_seq, mean_bind]
  simp only [Env.law_map, mean_map, probe_law S]
  rw [mean_comm]
  refine mean_le _ fun g _ => ?_
  simp only [eq_comm (a := g), mean_ind_eq, unif_apply, ZMod.card, one_div, le_refl]

/-- **Without the masks of loose places,** the messages show a lasting value, which each use of the functionality finds with
chance at most `1 / q`. -/
theorem control : Finds profile (fun _ => Lasting.matching) (noMask L profile) attack (1 / q) where
  setting := Lasting.ok
  profile := profile_ok
  unlinked x y e := by obtain rfl := Option.some.inj e; exact not_linked
  small := by
    have calls : attack.Calls (fun _ => true) 40 := by simp [attack, probe, listen, Prog.Calls, call, sample, bind, Prog.bind, pure, Functor.map]
    refine ⟨⟨40, 40, 40, 40, 40⟩, q, by refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact calls.of_le fun _ _ => rfl, by decide,
      fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge, ?_⟩
    simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
    rw [show residues (L.ring (.odd ())).Λ = q from residues_Z]
    norm_num
  real := sure real_side
  ideal := ideal_side

/-- The theorem fails for this variant. -/
theorem fails : ¬ RealizesWith noMask := control.not_realizes (by gcongr; norm_num)

end NoMask
end SeedEngine.Witness
