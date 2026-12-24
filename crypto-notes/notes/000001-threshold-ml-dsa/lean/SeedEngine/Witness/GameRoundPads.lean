import SeedEngine.Witness.GameBareMasks
/-! # Control in the game: the digest in the pads of rounds

A corrupt holder names a factor in round 1. In round 2 a covered place opens a lasting wire plus a drawn value times this factor, or times 1 if the
factor is zero. The program is sealed and meets all rules. If the pads of rounds read the name in place of the digest, they cancel between parties
with unlike views. A coordinator then gives two honest senders factors under which their points of the drawn value cancel too, and the messages
add up to the lasting value. No copy of a party is needed. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal

/-- **No digest in the pads of rounds.** They read the round and the name. -/
def noRoundDigest (G : Setting) [G.Chosen] : G.Profile → Engine G := relabel fun rid t => { t with pad := fun r _ => t.pad r rid }

/-- A variant that shows a hidden value also fails the claim of `Realizes`. -/
theorem Tells.not_realizes {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
    {V : (G : Setting) → [G.Chosen] → G.Profile → Engine G} {A : G.Testing Prop} (h : Tells X M (V G X) A) : ¬ RealizesWith V := fun k => by
  obtain ⟨N, n, b, one, res, lt⟩ := h.small
  have v (c) := k G h.setting X M h.profile n 0 one res (.inr h.unlinked) _ _ N (b c)
  have r (c) := realizes G h.setting X M h.profile n 0 one res (.inr h.unlinked) _ _ N (b c)
  have e (c) := (abs_apply_sub_le _ _ True).trans (v c)
  have f (c) := (abs_apply_sub_le _ _ True).trans (r c)
  have g := (abs_apply_sub_le _ _ True).trans_lt h.true_code
  have e₀ := abs_le.1 (e false)
  have e₁ := abs_le.1 (e true)
  have f₀ := abs_le.1 (f false)
  have f₁ := abs_le.1 (f true)
  have g' := abs_lt.1 g
  rw [h.first] at e₀
  rw [h.second] at e₁
  norm_num at e₀ e₁
  linarith [e₀.1, e₀.2, e₁.1, e₁.2, f₀.1, f₀.2, f₁.1, f₁.2, g'.1, g'.2]

namespace RoundPads
open Small
open NoMask (points points_share points_zero request)

/-- The setting with one lasting wire and two places. -/
@[reducible] def D : Setting :=
  { G with
    Place := Bool, places := inferInstance, sort := fun _ => (), Las := fun _ => Unit, lass := fun _ => inferInstance, lasSlot := fun _ _ => () }

instance : D.Chosen := ⟨⟨{0}, rfl⟩⟩

/-- The factor, which is never zero. -/
def factor (e : Z) : Z := if e = 0 then 1 else e

theorem factor_ne (e : Z) : factor e ≠ 0 := by
  unfold factor
  split_ifs with h
  exacts [one_ne_zero, h]

/-- The lasting wire plus the drawn value times the factor. -/
def wire : D.Wire res where
  slot := ()
  piece _ t _ e := factor (e false) * t
  carried _ _ _ := none
  lasting _ _ _ := some ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => trivial⟩
  const := 0
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The places: a note of holder 0, and the covered place with the senders 1 and 2. -/
@[reducible] def role : Bool → D.Role res
  | false => .note 0 fun _ _ _ => 1
  | true => .opened {1, 2} ⟨[], [wire]⟩ .covered

/-- The program. -/
@[reducible] def prog : D.Program where
  preparers := {0, 1, 2}
  targets := {0, 1, 2}
  round p := if p then 2 else 1
  role := role
  mask _ _ := 0
  maskSlot _ := ()
  depth := 2
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := none
  needs _ _ := True
  out _ _ := none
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
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none

/-- The profile. A string is the reply at the place of the round. -/
@[reducible] def X : D.Profile where
  parse x := some ⟨prog, x.salt, fun _ _ => x.source⟩
  read _ _ e := some fun | .prog _ => e | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

/-- The hidden stream is the matched piece. -/
def matching : D.Matching := ⟨fun t _ => t D.plus, 0, 0, 0⟩

theorem not_linked : ¬ prog.Linked := by simp [Program.Linked]

theorem sealed : prog.Sealed := fun p => by cases p <;> trivial

theorem last_eq : prog.last = 2 := by simp [Program.last, Program.closing, Program.height, Program.span]

theorem row_none (c o W v l) (h : l ≠ .place true) : prog.row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => cases p; exacts [rfl, absurd rfl h]
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem shape : prog.Shape X where
  preparers := ⟨Subset.refl _, three⟩
  places p := by
    have := sealed
    cases p <;> simp [Program.Fitted, Program.Panel, Form.All, Program.Checks, Program.Placed, Program.Opens, Program.span, wire, this]
    exact ⟨.odd (), rfl⟩
  depth := one_le_two
  claims c := c.elim
  outputs := nofun
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, three⟩
  narrow := ⟨Subset.refl _, le_trans (by decide : 1 + 1 ≤ 2 * 1 + 1) three⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by
    have this (l : D.Line) : (prog.row c o W v l).prods = [] := by
      by_cases h : l = .place true
      · subst h
        rcases c with _ | _ | r
        exacts [rfl, rfl, r.elim]
      · rw [row_none _ _ _ _ _ h]
    rw [if_neg (by simp [Program.Folds])]
    exact .inl (by simp [Program.entries, this])

theorem truth_eq (h : D.Hand) (x e) : prog.truth h x e true = factor (e false) * ∑ U, h.t U + h.las () () := by
  simp [Program.truth, Program.form, Program.linear, Program.masked, Points.at, Program.wire, wire, Program.before, mul_sum]

theorem good : prog.Good matching X := by
  have yes : prog.Matched true := trivial
  refine ⟨shape, fun c W v _ a h l e => ?_, fun _ _ _ c => c.elim, fun t => ?_,
    fun h h' x e p _ k l m _ => ?_, ⟨fun h h' _ k => ?_, fun _ _ => sealed⟩, fun h h' x named r _ k l _ => ?_,
    fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · by_cases k : l = .place true
    · subst k
      rw [sum_eq_single (.place true) (fun l _ k => by simp [row_none _ _ _ _ _ k, Row.value])
        (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
      simpa using h
    · simp [row_none _ _ _ _ _ k, Row.value]
  · exact ⟨fun a _ k => by simpa [pick, matching] using k true yes, fun m => ⟨m true, rfl, fun p m => by
      cases p; exacts [m.elim, by simp [pick, matching]]⟩⟩
  · cases p
    · exact m.elim
    rw [truth_eq, truth_eq, l, add_left_inj, mul_right_inj' (factor_ne _), ← add_sum_erase _ _ (mem_univ D.plus),
      ← add_sum_erase _ _ (mem_univ D.plus),
      sum_congr rfl fun U hU => show _ = h'.t U by simpa [known, ne_of_mem_erase hU] using congrFun k.1 U, add_left_inj]
    rfl
  · refine ⟨fun _ _ _ _ p ⟨_, _, k⟩ => ?_, fun _ _ p _ _ _ _ k => ?_, fun _ _ _ _ p => ?_, fun p _ _ _ _ _ k => ?_, fun _ => rfl⟩
    all_goals cases p <;> first | rfl | (cases k <;> rfl)
  · refine ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => ?_, ?_⟩, fun d => ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun _ => rfl, fun _ => nofun⟩⟩
    · cases p <;> cases k
    · cases p <;> rfl

theorem profile_ok : X.Ok fun _ => matching where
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
def zero : D.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

/-- The weight of a sender, and the public factor of the hidden piece in its term. -/
def w (j : Fin 4) : Z := res.pts.weight (res.slot ()) {1, 2} j
def part (j : Fin 4) : Z := w j * res.pts.phi (res.slot ()) {0} (res.pts.x j)

theorem part_ne {j : Fin 4} (hj : j ≠ 0) : part j ≠ 0 := by
  have inv {a : Z} (h : IsUnit a) : Ring.inverse a ≠ 0 := h.ringInverse.ne_zero
  unfold part w Points.weight Points.phi
  refine mul_ne_zero (prod_ne_zero_iff.2 fun l hl => ?_) (prod_ne_zero_iff.2 fun l hl => ?_)
  · exact mul_ne_zero (res.isSlot () l).ne_zero (inv (res.pts.apart _ _ fun e => by simp [e] at hl))
  · exact mul_ne_zero (res.pts.apart _ _ (mem_singleton.1 hl ▸ hj)).ne_zero (inv (res.isSlot () l))

/-- A call that is handed on. -/
abbrev on' (c : D.Call) : D.Testing (Call.Ans D c) := call (R := Two (Call.Ans D) (Pick.Ans D)) (.inl c)

/-- The offer of the values 0 and 1. -/
def offer : D.Offer := ⟨(), (), fun c => c.toNat, fun c => points c.toNat⟩

theorem fair : offer.Fair := NoKeptMask.fair

/-- What a party sends at the covered place. -/
def term : D.Sent → Z
  | .round m => m (.prog true)
  | _ => 0

/-- One of the values is stored. Holders 1 and 2 form a name and get unlike factors. The event: their messages of round 2 add up to zero. -/
def attack : D.Testing Prop := do
  let _ ← call (R := Two (Call.Ans D) (Pick.Ans D)) (.inr (.inl offer))
  let _ ← on' (.fix fun _ => zero)
  let a : Option Dg ← on' (.draw 1)
  let b : Option Dg ← on' (.draw 2)
  let o : Option (Dg × (Fin 4 → D.Mac)) ← on' (.start 1 (request a b) 0)
  let u : Option (Dg × (Fin 4 → D.Mac)) ← on' (.start 2 (request a b) 0)
  let _ ← on' (.join 1 1 ((u.map fun r => r.2 1).getD 0) fun _ => ())
  let _ ← on' (.join 2 1 ((o.map fun r => r.2 2).getD 0) fun _ => ())
  let s : D.Sent ← on' (.reply 1 1 (part 2) ())
  let s' : D.Sent ← on' (.reply 2 1 (-part 1) ())
  pure (term s + term s' = 0)

variable {s : D.Real} {T : Tb D} {i : Fin 4} {K : D.Live}

theorem quiet' {j l : Fin 4} : Quiet (G := D) s(j, l) ↔ j ≠ 0 ∧ l ≠ 0 := by simp [Quiet]

theorem other {c Q} (h : runOf s c = none) (k : Ends (engine X c s) T Q) : Ends (noRoundDigest D X c s) T Q := by
  simp only [noRoundDigest, relabel, h]
  exact k

theorem table_eq (t : D.Table) {Q : D.Program} : ({ s with hid := t, known := some fun _ => t } : D.Real).table Q = t := mix_self t

theorem join_step {y f Q} (hL : s.runs i 1 = .joining K) (hP : K.req.prog = prog) (hv : K.view.len = 0)
    (hy : y = ∑ j ∈ K.req.prog.targets.erase i, (s.table K.req.prog).join K.view.rid j i)
    (h : ∀ o m J, Q (o, { s with runs := put s.runs i 1 (.live { K with sent := m }), joined := J }) T) :
    Ends (noRoundDigest D X (.join i 1 y f) s) T Q := by
  refine ends_relabel (L := K) (by simp only [runOf, hL]) (ends_join (L := K) hL (by rw [hP]) (by rw [table_eq]; exact hy) ?_)
  simp only [sending, if_pos (show K.view.len < K.req.prog.last by rw [hv, hP, last_eq]; exact Nat.two_pos)]
  exact h _ _ _

/-- The message of a sender in round 2: its weighted points, and a pad that reads the name. -/
theorem reply_step {rid e Q} {t : D.Table} (hL : s.runs i 1 = .live K) (hP : K.req.prog = prog) (hv : K.view = ⟨rid, []⟩)
    (ht : s.table prog = t.mix zero) (hi : i = 1 ∨ i = 2) (he : e ≠ 0)
    (h : ∀ o K' T', term o = e * part i * t.src rid D.plus + w i * K.las () () +
        ∑ l ∈ ({1, 2} : Finset (Fin 4)).erase i, signed i l ((t.mix zero).pad 2 rid s(i, l) (.prog true)) →
      Q (o, { s with runs := put s.runs i 1 (.live K') }) T') :
    Ends (noRoundDigest D X (.reply i 1 e ()) s) T Q := by
  obtain ⟨⟨_, salt, source⟩, priv, vals, car, las, _, sent, got⟩ := K
  dsimp only at hP hv
  subst hP hv
  refine ends_relabel (by simp only [runOf, hL]; rfl) (ends_reply hL rfl (fun _ => rfl) (Nat.two_pos.trans_eq last_eq.symm) rfl
    (fun x a b => ?_) (fun _ _ => trivial) fun d T' _ _ => ?_)
  · cases x with
    | prog p => cases p <;> rcases hi with rfl | rfl <;> cases b
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | _ => cases b
  rw [table_eq, ht]
  have mem : i ∈ ({1, 2} : Finset (Fin 4)) := by rcases hi with rfl | rfl <;> simp
  have ne : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  rw [sending, if_pos (by rw [last_eq]; exact Nat.one_lt_two)]
  refine h _ _ T' ?_
  have pt : res.pts.point (res.slot ()) (fun U : D.Sets => e * (t.mix zero).src rid U) i =
      e * t.src rid D.plus * res.pts.phi (res.slot ()) {0} (res.pts.x i) := by
    rw [Points.point, sum_eq_single D.plus (fun U _ hU => by simp [Table.mix, pick, hU, zero]) fun k => (k ((@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, notMem_singleton.2 ne⟩)).elim]
    simp only [Table.mix, pick, if_true]
    rfl
  simp [term, Live.message, Live.padded, Program.when, Program.owner, Program.senders, View.len, View.snoc, mem,
    Program.cut, Program.term, Program.privately, padding, Program.form, Program.linear, Program.masked, Program.wire,
    wire, Points.at, weights, Live.world, Spot.IsBundle, Program.before, Program.replies, Program.reply, Seen.step, View.seen, Program.keep,
    Program.target, factor, he, pt]
  simp only [Points.point, zero_mul, sum_const_zero, part, w]
  ring

theorem macs (t : D.Table) (rid : Dg) {i j : Fin 4} (h : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) :
    (if i ∈ prog.targets ∧ i ≠ j then (t.mix zero).join rid j i else 0) = ∑ l ∈ prog.targets.erase i, (t.mix zero).join rid l i := by
  have z : (t.mix zero).join rid 0 i = 0 := if_neg fun k => (quiet'.1 k).1 rfl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos (by decide), show prog.targets.erase 1 = {0, 2} by decide, sum_pair (by decide), z, zero_add]
  · rw [if_pos (by decide), show prog.targets.erase 2 = {0, 1} by decide, sum_pair (by decide), z, zero_add]

theorem plays (b : Bool) (t : D.Table) : Runs (noRoundDigest D X) (attack.via (taking X b)) (begin t) (fun _ => none)
    fun a _ _ => a ↔ (b.toNat : Z) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : Z, v = b.toNat := ⟨_, rfl⟩
  have stored : Store.put (G := D) (fun _ _ => none) () () v (points v) = fun _ _ => some (v, points v) := by
    rw [Store.put, if_pos ⟨rfl, trivial, points_share v⟩]
    funext _ _
    simp
  simp only [attack, on', via_bind, via_call, taking, if_pos fair]
  rw [← hv]
  refine runs_call.2 (other rfl (ends_pure.2 ?_))
  dsimp only [begin]
  rw [show Store.put (G := D) (fun _ _ => none) offer.s offer.l (offer.v b) (offer.y b) = fun _ _ => some (v, points v) by
    subst hv; exact stored]
  refine runs_call.2 (other rfl (ends_fix ?_))
  dsimp only [Option.getD]
  refine runs_call.2 (other rfl (ends_draw (by decide) rfl fun a => ?_))
  dsimp only
  refine runs_call.2 (other rfl (ends_draw (by decide) rfl fun a' => ?_))
  dsimp only
  refine runs_call.2 (other rfl (ends_start rfl
    ⟨by simp, by simp [request], trivial, fun _ _ _ => by simp, nofun, fun _ _ _ _ _ _ => rfl⟩ fun rid T₁ k₁ _ => ?_))
  dsimp only
  refine runs_call.2 (other rfl (ends_start rfl
    ⟨by simp, by simp [request], trivial, fun _ _ _ => by simp, nofun, fun _ _ _ _ _ _ => rfl⟩ fun rid' T₂ k₂ g₂ => ?_))
  dsimp only
  obtain rfl := g₂.eq k₁ k₂
  refine runs_call.2 (join_step rfl rfl rfl (macs t rid' (.inl ⟨rfl, rfl⟩)) fun _ _ _ => ?_)
  dsimp only
  refine runs_call.2 (join_step rfl rfl rfl (macs t rid' (.inr ⟨rfl, rfl⟩)) fun _ _ _ => ?_)
  dsimp only
  refine runs_call.2 (reply_step (t := t) rfl rfl rfl rfl (.inl rfl) (part_ne (by decide)) fun o₁ _ _ e₁ => ?_)
  dsimp only
  refine runs_call.2 (reply_step (t := t) rfl rfl rfl rfl (.inr rfl) (neg_ne_zero.2 (part_ne (by decide))) fun o₂ _ _ e₂ => ?_)
  dsimp only
  show term o₁ + term o₂ = 0 ↔ _
  have all := Proof.interpolates _ _ res.pts (res.slot ()) {1, 2} 1 _ v (by decide) ((points_share v).subset (Set.subset_univ _))
  rw [sum_pair (by decide)] at all
  rw [e₁, e₂, show ({1, 2} : Finset (Fin 4)).erase 1 = {2} by decide, show ({1, 2} : Finset (Fin 4)).erase 2 = {1} by decide,
    sum_singleton, sum_singleton, Sym2.eq_swap (a := 2)]
  refine Eq.congr_left (Eq.trans ?_ all)
  simp [signed, opening, Store.at, w]
  ring

/-- **Without the digest in the pads of rounds,** the messages of two parties with unlike views show which of two lasting values is stored. -/
theorem control : Tells X (fun _ => matching) (noRoundDigest D X) attack where
  setting := { Small.ok with }
  profile := profile_ok
  unlinked x y e := by obtain rfl := Option.some.inj e; exact not_linked
  careful := .inl (by simp [attack, on', Prog.Calls, call, bind, Prog.bind, pure])
  small := by
    have calls (b) : (attack.via (taking X b)).Calls (fun _ => true) 40 := by
      simp only [attack, on', via_bind, via_call, taking, if_pos fair]
      simp [Prog.Calls, call, bind, Prog.bind, pure, Prog.via]
    refine ⟨⟨40, 40, 40, 40, 40⟩, q, fun b => by
      refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact (calls b).of_le fun _ _ => rfl, by decide,
      fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge, ?_⟩
    simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
    rw [show residues (D.ring (.odd ())).Λ = q from residues_Z]
    norm_num
  first := sure fun t => (plays false t).mono fun _ _ _ k => k.2 (by simp)
  second := unsure fun t => (plays true t).mono fun _ _ _ k e => by simpa using k.1 e

/-- The claims on hidden values and on the functionality fail for this variant. -/
theorem fails : ¬ HidesRealWith noRoundDigest ∧ ¬ RealizesWith noRoundDigest := ⟨control.not_hides, control.not_realizes⟩

end RoundPads
end SeedEngine.Witness
