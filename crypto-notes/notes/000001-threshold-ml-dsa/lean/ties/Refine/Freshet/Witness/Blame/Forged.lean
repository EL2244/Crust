import Refine.Freshet.Witness.Blame.Clears
import Refine.Freshet.Witness.Honest.Ran
/-! # A dealing with one false point, and the rounds up to the count -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Refine.RangeKeys (append_get!)
open Refine.RangeKeys.Spec (Vals cut)
open Refine.Nilas (byteList)
open Check (set_get)
open Sharing Greet
variable {R : Run} {out : Deal}

/-- Seven parties join, and Sign of a one-time key ends on each message. -/
structure Seven (R : Run) : Prop extends R.Deals where
  (n : R.g.s = ⟨7⟩) (all : R.S = [1, 2, 3, 4, 5, 6, 7]) (signs : ∀ k m r, (R.O.sign 87 k m r).isSome)
theorem Seven.invites (h : Seven R) : R.Invites := Honest.invites h.toJoins (greets h.toFair)
theorem Seven.parties (h : Seven R) : R.g.s.parties = [1, 2, 3, 4, 5, 6, 7] := by rw [h.n]; rfl
theorem Seven.mem (h : Seven R) {l : ℕ} (a : 1 ≤ l) (b : l ≤ 7) : l ∈ R.S ∧ l ∈ R.g.s.parties := by
  rw [h.parties, h.all, and_self]; interval_cases l <;> decide
/-- The draw of dealer 7, with 1 added to the last mask in the row of party 1. -/
def bent (R : Run) : Drawn := let d := R.dealing 7; let row := d.low[1]!; let e := R.sh.low R.g - 1
  { R.drawn 7 with dealing := { d with low := d.low.set 1 (row.set e (row[e]! + 1)) } }
structure Forged (R : Run) (out : Deal) : Prop where
  (length : out.front.length = R.sh.frontLen R.g) (back : out.back = (R.dealing 7).back ∧ cut out.front 64 64 = backDig R.O out.back)
  (sealed : Sealed R.O R.g R.sid 7 (R.life 7) out.front) (parcel : out.parcels[0]!.length = R.sh.parcelLen R.g 7 1)
  named : Named R.O out.front 1 (keyDig R.O (R.ek 1 7)) out.parcels[0]!
  fails : ∃ e, receive R.O R.g R.sh R.sid 7 1 (out.front.take R.g.headerLen) out.parcels[0]! (R.seeds 1)[6]! = .error e
theorem mask_moves {row : Vals} {len : ℕ} (h : row.length = len + 16) (w : Vals) :
    (maskedScores (row.set (len + 15) (row[len + 15]! + 1)) 128 16 w)[15]! = (maskedScores row 128 16 w)[15]! + 1 := by
  rw [maskedScores_get ((List.length_set ..).trans h) _ _ (by omega), maskedScores_get h _ _ (by omega), set_get _ _ _ (by omega),
    if_pos rfl, add_right_comm]
  refine congrArg (_ + · + _) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k hk => ?_)
  rw [set_get _ _ _ (by omega), if_neg (by have := Finset.mem_range.1 hk; omega)]
theorem forged (h : Seven R) : ∃ out, Forged R out := by
  have hs := h.ok
  obtain ⟨m7, p7⟩ := h.mem (l := 7) (by omega) (by omega)
  obtain ⟨m1, p1⟩ := h.mem (l := 1) (by omega) (by omega)
  have r1 : 1 ∈ R.rest 7 := Run.mem_rest.2 ⟨m1, by decide⟩
  have f2 : R.g.s.f = 2 := by rw [h.n]; rfl
  have ok : (R.dealing 7).Ok R.g R.sh := (lots_of (drew h.toFair h.invites m7)).ok
  have low16 : 16 ≤ R.sh.low R.g := by unfold Shape.low; omega
  have row : (R.dealing 7).low[1]!.length = R.sh.low R.g := row_at ok.1 (by omega)
  have at1 : (bent R).dealing.low[1]! = ((R.dealing 7).low[1]!).set (R.sh.low R.g - 1) (((R.dealing 7).low[1]!)[R.sh.low R.g - 1]! + 1) :=
    (set_get _ _ _ (by rw [ok.1.1]; omega)).trans (if_pos rfl)
  have ok' : (bent R).dealing.Ok R.g R.sh := ⟨⟨by rw [← ok.1.1]; exact List.length_set .., fun r hr =>
    (List.mem_or_eq_of_mem_set hr).elim (ok.1.2 r) fun e => by rw [e, List.length_set, row]⟩, ok.2⟩
  have once : oneTime R.O (bent R).joined.once = .ok (R.once 7) := (once_eq 7).trans (if_pos (h.once 7 m7))
  obtain ⟨x, out, e⟩ : ∃ x out, (bent R).«seal» R.O R.g = .ok (x, out) := by
    unfold Drawn.«seal»
    dsimp only
    rw [show (bent R).joined.session.on R.g = .ok () from if_pos rfl, once]
    choose σ hσ using fun m r => Option.isSome_iff_exists.1 (h.signs (R.once 7).2 m r)
    simp only [bind, Except.bind, hσ]
    exact ⟨_, _, rfl⟩
  have F := (front_of h.std.lengths ok' e).2
  have ct : (bent R).keys.ciphertexts[1 - 1]! = (R.capsule 7 1).1 := (on_at (fun l => (R.capsule 7 l).1) _ p1).trans (if_pos r1)
  have len : (R.capsule 7 1).1.length = 1568 := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h.std.kem (R.seeds 1)[7 - 1]! (R.coin 7 1)).2
    rw [Run.capsule, Run.ek, hy]; exact (h.std.lengths.encaps _ _ y hy).1
  have st : R.g.Streams 7 1 := by rw [Group.Streams, h.n]; decide
  have pc : (bent R).parcel R.O R.g 1 = (R.capsule 7 1).1 := by
    rw [Drawn.parcel, ct, if_neg (not_or.2 ⟨List.ne_nil_of_length_pos (len ▸ by decide), by exact (by decide : ¬ 1 = 7)⟩),
      if_pos (by exact st)]
  obtain ⟨e1, e2⟩ := F.parcel 1 p1
  rw [pc] at e1 e2
  replace e1 : out.parcels[0]! = _ := e1
  refine ⟨out, F.length, F.back, F.sealed h.std _ once, by rw [e1, len, Shape.parcelLen, if_pos st], ?_, ?_⟩
  · rw [e1, ← show (bent R).keys.digests[1 - 1]! = _ from (on_at (fun l => keyDig R.O (R.ek l 7)) _ p1).trans (if_pos r1)]
    exact e2 (List.ne_nil_of_length_pos (by omega))
  rcases hr : receive R.O R.g R.sh R.sid 7 1 (out.front.take R.g.headerLen) out.parcels[0]! (R.seeds 1)[6]! with e | r
  · exact ⟨e, rfl⟩
  exfalso
  obtain ⟨top, tl, ht⟩ := F.top
  have same := false_points hs ok' tl ((F.header.trans ht) ▸ hr)
  obtain ⟨-, all, -, form, -, rfl, -⟩ := received hr
  rw [if_pos st, e1, List.take_of_length_le len.le, show R.O.decaps (R.seeds 1)[6]! _ = _ from h.decaps 7 m7 1 r1, ← secrets_at 7 p1]
    at form
  replace form := form.trans ((shared_run hs 7).streamed hs p7 p1 st).symm
  have base : (R.g.lowBase 7)[1]! = ((1 : ℕ) : Fq) := by rw [Group.lowBase, Group.followers, h.n]; rfl
  have point {d : Dealing} (k : d.Ok R.g R.sh) : d.lowAt R.g 7 1 = d.low[1]! := by
    have := blend_at (lowBase_facts hs 7).1 d.low (j := 1) (by rw [(lowBase_facts hs 7).2]; omega)
    rwa [base, row_at k.1 (by omega), ← row_at k.1 (j := 0) (by omega)] at this
  rw [List.take_append_drop, form] at same
  have := congrArg (·[15]!) (List.append_inj same (by rw [maskedScores_length, maskedScores_length])).1
  rw [List.take_left' (points_length ok ..).1, List.take_left' (points_length ok' ..).1, show (R.session 7).me = 7 from rfl, point ok,
    point ok', at1] at this
  simp only [show R.sh.low R.g - 1 = R.sh.low R.g - 16 + 15 by omega, mask_moves (len := R.sh.low R.g - 16) (row.trans (by omega))] at this
  exact one_ne_zero (α := Fq) (by linear_combination -this)

/-! ## Rounds 3 to 5 -/

/-- The honest parties. -/
abbrev five : List ℕ := [1, 2, 3, 4, 5]
def deals (R : Run) (out : Deal) (i : ℕ) : Deal := if i = 7 then out else R.deal i
def kept (R : Run) (out : Deal) : Checking := R.S.foldl (fun c i => (c.take R.O R.g i (deals R out i).front (deals R out i).back).2) R.opened
/-- The state of an honest party after it took its parcels. -/
def holds (R : Run) (out : Deal) (l : ℕ) : Dealt := let x := R.taken five l
  if l = 1 then { x with verdicts := x.verdicts.set 6 2, complaints := x.complaints.set 6 out.parcels[0]! } else x
theorem Seven.honest (h : Seven R) {l : ℕ} (hl : l ∈ five) : l ∈ R.S ∧ l ∈ R.g.s.parties ∧ l ≠ 6 ∧ l ≠ 7 := by
  rw [h.parties, h.all]; fin_cases hl <;> decide
theorem kept_fronts (h : Seven R) (F : Forged R out) : ∀ i ∈ R.g.s.parties, (kept R out).fronts[i - 1]! = (deals R out i).front := by
  have V := values h.toFair
  obtain ⟨m7, p7⟩ := h.mem (l := 7) (by omega) (by omega)
  have a := kept_fold h.toDeals h.invites V [1, 2, 3, 4, 5, 6] [] (by rw [h.all]; decide) (by decide)
  rw [show R.checkingOn [] = R.opened by simp only [Run.checkingOn, on_nil]; rfl] at a
  have e : kept R out = ((R.checkingOn [1, 2, 3, 4, 5, 6]).take R.O R.g 7 out.front out.back).2 := by
    rw [kept, h.all, show [1, 2, 3, 4, 5, 6, 7] = [1, 2, 3, 4, 5, 6] ++ [7] from rfl, List.foldl_append]
    exact congrArg (fun c : Checking => (c.take R.O R.g 7 out.front out.back).2) a
  intro i hi
  rw [e, Checking.take, if_pos ⟨p7, (all_mem h.toFair _ m7).trans_ne (keys_ne h.toFair 7), ⟨(on_at _ _ p7).trans (if_neg (by decide)), none_out ..⟩, F.length,
    F.back.1 ▸ (V.back 7).1, F.back.2, ((lives_eq h.toFair).2 7 m7).symm ▸ F.sealed⟩]
  refine (set_at (on_length ..) _ p7 hi).trans ?_
  unfold deals
  split
  · rfl
  · exact (on_at _ _ hi).trans (if_pos (by rw [h.parties] at hi; fin_cases hi <;> simp_all))
theorem facing_fold {O : Oracles} {g : Group} {y : Drawn} {o : Deal} {c : Checking} {L : List ℕ} {pc : ℕ → Bytes} {x x' : Dealt}
    (f : Facing O g y o c x) (e : L.foldlM (fun (x : Dealt) i => Prod.snd <$> x.take O g i c.fronts[i - 1]! (pc i)) x = .ok x') :
    Facing O g y o c x' := by
  induction L generalizing x with
  | nil => cases e; exact f
  | cons i L ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨w, e1, e2⟩ := Laying.bind_ok e
    rcases ht : x.take O g i c.fronts[i - 1]! (pc i) with _ | ⟨v, z⟩ <;> rw [ht] at e1 <;> cases e1
    exact ih (.takes i _ f ht) e2
theorem facing_kept (h : Seven R) {l : ℕ} (hl : l ∈ five) : Facing R.O R.g (R.drawn l) (R.deal l) (kept R out) (R.taken [l] l) := by
  obtain ⟨m, p, -, n⟩ := h.honest hl
  have start : Facing R.O R.g (R.drawn l) (R.deal l) R.opened (R.taken [l] l) :=
    .starts (z := R.greeted l) p (join_eq h.toFair m) (all_mem h.toFair _ m) h.invites.opens
      ((congrArg (Joined.draw R.O R.g _ · _ _) (all_mem h.toFair R.invite m)).trans (h.invites.draw l m))
      ((h.invites.seal l m).trans (if_pos (h.sealed l m)))
  have sub : ∀ i ∈ R.S, i ∈ R.g.s.parties := fun i => rising_mem h.rising
  unfold kept
  generalize R.S = L at sub
  generalize R.opened = c at start
  induction L generalizing c with
  | nil => exact start
  | cons i L ih =>
    refine ih (fun j hj => sub j (List.mem_cons_of_mem _ hj)) _ (.keeps i _ _ start fun e => ?_)
    rw [show i = l from e, deals, if_neg n]; exact ⟨rfl, rfl⟩
theorem takes_all (h : Seven R) (F : Forged R out) {l : ℕ} (hl : l ∈ five) : (five ++ if l = 1 then [7] else []).foldlM
    (fun (x : Dealt) i => Prod.snd <$> x.take R.O R.g i (kept R out).fronts[i - 1]! (deals R out i).parcels[l - 1]!) (R.taken [l] l) =
      .ok (holds R out l) := by
  obtain ⟨m, p, -⟩ := h.honest hl
  have a := take_fold h.toDeals h.invites (values h.toFair) m five [l] (fun i hi => (h.honest hi).1) List.mem_cons_self
  rw [taken_ext (T := [l] ++ five) (T' := five) fun j => by rw [List.mem_append, List.mem_singleton]; exact ⟨fun d => d.elim (· ▸ hl) id, .inr⟩,
    ← foldlM_congr (f := fun (x : Dealt) i => Prod.snd <$> x.take R.O R.g i (kept R out).fronts[i - 1]! (deals R out i).parcels[l - 1]!)
      fun i hi x => by
        rw [kept_fronts h F i (h.honest hi).2.1, deals, if_neg (h.honest hi).2.2.2, show (R.deal i).parcels[l - 1]! = _ from parties_at _ p]
        rfl] at a
  rw [List.foldlM_append, a, holds]
  split
  swap
  · rfl
  subst l
  have p7 := (h.mem (l := 7) (by omega) (by omega)).2
  have I := inv h.ok h.std.lengths (facing_fold (facing_kept h hl) a)
  have fr : (kept R out).fronts[7 - 1]! = out.front := kept_fronts h F 7 p7
  obtain ⟨e, he⟩ := F.fails
  have t := (I.takes p7 (pc := out.parcels[0]!)).2 ⟨(on_at (fun _ => 0) 1 p7).trans (if_neg (by decide)), p7, p, (by decide : 7 ≠ 1),
    fr.trans_ne (List.ne_nil_of_length_pos (by rw [F.length, Shape.frontLen]; omega)), I.seat.joined, I.seat.shape ▸ F.parcel, by
      rw [fr, I.seat.keys, show cut (R.drawn 1).joined.keys _ 64 = _ from (keys_eq 1).2 7 p7 (by decide)]; exact F.named⟩
  have := Dealings.take_bad I.on p7 t (e := e) (fr ▸ he)
  show (Prod.snd <$> (R.taken five 1).take R.O R.g 7 (kept R out).fronts[7 - 1]! out.parcels[0]!) >>= pure = _
  rw [this]; rfl
theorem facing_holds (h : Seven R) (F : Forged R out) {l : ℕ} (hl : l ∈ five) :
    Facing R.O R.g (R.drawn l) (R.deal l) (kept R out) (holds R out l) := facing_fold (facing_kept h hl) (takes_all h F hl)
theorem holds_verdicts (h : Seven R) (l : ℕ) : (holds R out l).verdicts = [0, 0, 0, 0, 0, 1, if l = 1 then 2 else 1] := by
  have : (R.taken five l).verdicts = [0, 0, 0, 0, 0, 1, 1] := by
    show R.g.s.parties.map _ = _
    rw [h.parties]; rfl
  unfold holds
  dsimp only
  split <;> simp only [this] <;> rfl
theorem holds_check (l : ℕ) : (holds R out l).check.1 = ⟨R.session l, R.heldOn five l⟩ := by
  unfold holds
  dsimp only
  split <;> rfl
/-- The coordinator after the verdicts. -/
def heard (R : Run) (out : Deal) : Checking := five.foldl (fun c l => c.judge R.O R.g l (holds R out l).check.2) (kept R out)
theorem heard_facts (h : Seven R) (F : Forged R out) : (∀ l ∈ five, Facing R.O R.g (R.drawn l) (R.deal l) (heard R out) (holds R out l)) ∧
    (∀ p ∈ R.g.s.parties, p ∈ (heard R out).named ↔ p ∈ [7]) ∧
    ∀ i ∈ R.g.s.parties, (heard R out).fronts[i - 1]! = if i = 7 then [] else R.front i := by
  have same : ∀ l ∈ [2, 3, 4, 5], ∀ c : Checking, c.judge R.O R.g l (holds R out l).check.2 = c := fun l hl c => by
    have v : (holds R out l).check.2 = [0, 0, 0, 0, 0, 1, 1] := by
      rw [Dealt.check, holds_verdicts h, if_neg (by fin_cases hl <;> decide)]; rfl
    unfold Checking.judge
    dsimp only
    rw [v, h.parties, show List.filter _ _ = [] from rfl]
    split <;> rfl
  have e : heard R out = (kept R out).judge R.O R.g 1 (holds R out 1).check.2 := by
    simp only [heard, List.foldl_cons, List.foldl_nil, same 2 (by decide), same 3 (by decide), same 4 (by decide), same 5 (by decide)]
  obtain ⟨-, a, b⟩ := (judged h.ok h.std.lengths 1 _).convicts _ _ _ (facing_holds h F (l := 1) (by decide)) rfl rfl
  have named : (kept R out).named = [] := by
    have : ∀ (L : List ℕ) (c : Checking), (L.foldl (fun c i => (c.take R.O R.g i (deals R out i).front (deals R out i).back).2) c).named =
        c.named := fun L => by
      induction L with
      | nil => exact fun _ => rfl
      | cons i L ih => exact fun c => (ih _).trans (by unfold Checking.take; dsimp only; split <;> rfl)
    exact this ..
  have v : ∀ i ∈ R.g.s.parties, (holds R out 1).verdicts[i - 1]! = (2 : Fin 256) ↔ i = 7 := fun i hi => by
    rw [holds_verdicts h]; rw [h.parties] at hi; fin_cases hi <;> decide
  rw [e]
  refine ⟨fun l hl => .hears _ _ (facing_holds h F hl), fun p hp => ?_, fun i hi => ?_⟩
  · rw [b, named, v p hp, List.mem_singleton]
    refine ⟨fun m => (m.resolve_left nofun).2.1, fun m => .inr ⟨hp, m, ?_⟩⟩
    rw [kept_fronts h F p hp, deals, if_pos m]
    exact List.ne_nil_of_length_pos (by rw [F.length, Shape.frontLen]; omega)
  · rw [a i hi, kept_fronts h F i hi, deals]
    simp only [v i hi]
    split <;> rfl

end Refine.Freshet.Prepare.Blame
