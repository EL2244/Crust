import Refine.RangeKeys.Proof.Signed.Joins
/-! # Rounds 3 and 4 of the run -/
noncomputable section
namespace Refine.RangeKeys.Signed
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label first)
open Witness (Reach start Calm τ0 update_all)
open Honest (Run fill facts got)
variable {P : Honest.Published} {grp : shape.Group} {s : State quad} {l : Fin 4}

theorem deal_alike {O : Oracles} {s' : ℕ → Bytes → Bytes → (Fin 32 → Fin 256) → Option Bytes} {x : Joined} {once : Identity}
    (e : oneTime O x.once = .ok once) (h : ∀ m r, s' once.set once.sec m r = O.sign once.set once.sec m r) (g req seed lasting rnd) :
    x.deal O g req seed lasting rnd = x.deal { O with sign := s' } g req seed lasting rnd := by
  have e' : oneTime { O with sign := s' } x.once = .ok once := e
  simp only [Joined.deal, e, e', Bind.bind, Except.bind, Identity.sign, h]
  rfl
section
variable (O : Oracles) (s' : ℕ → Bytes → Bytes → (Fin 32 → Fin 256) → Option Bytes) (g : Group)
theorem dealingOf_alike (x req seed lasting) : dealingOf O g x req seed lasting = dealingOf { O with sign := s' } g x req seed lasting := rfl
theorem admit_alike (x : Joined) (req) : x.admit O g req = x.admit { O with sign := s' } g req := rfl
theorem verdicts_alike (x : Dealt) (req i) : x.verdicts O g req i = x.verdicts { O with sign := s' } g req i := rfl
theorem check_alike (x : Dealt) (req) : x.check O g req = x.check { O with sign := s' } g req := rfl
theorem shown_alike (x d r m) : shownTo O g x d r m = shownTo { O with sign := s' } g x d r m := rfl
end
theorem cms_zero (S : Setup P) {i : ℕ} (hi : i ∈ (R P).S) : ((R P).dealing i).cms = zeros (64 * 65) := by
  have I := (facts (R P)).invites S.vouches.toJoins
  have cm : ∀ a, ((R P).lot i a).cm = zeros 64 := fun a => by
    unfold Run.lot form
    rw [S.sid, show (R P).O = O P from rfl]
    split <;> dsimp only
    · rw [(S.commits ..).1]
    · rw [(S.commits ..).2]
  rw [Dealing.cms, I.lots i hi, List.flatMap_map, show (R P).sh.lots (R P).g = 65 from
    (show Shape.lots ⟨1, 48, 15⟩ (g P) = 65 by simp [Shape.lots, Shape.kept, Shape.keyLots, Group.f, show (g P).n = 4 from rfl])]
  simp only [cm]
  generalize 65 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Witness.zeros_add, Nat.mul_succ]
theorem head_mem {i : ℕ} (hi : i ∈ (R P).S) : ("range-keys/header", zeros 64 ++ le 1 i ++ (R P).header i) ∈ strings P :=
  List.mem_append_left _ (List.mem_map_of_mem (f := fun i => ("range-keys/header", zeros 64 ++ le 1 i ++ (R P).header i)) hi)
theorem digests_mem : ("range-keys/digests", zeros (64 * 65)) ∈ strings P := List.mem_append_right _ (List.mem_cons_self ..)
theorem deals (S : Setup P) (hg : GroupIs grp (g P)) (q) (hq : Holds q (R P).invite) :
    Leads P grp (At P (fun l => .joined ((R P).joined l)) (Keyed P)) (fun l => .deal (q l)) (R P).dealMsg
      (At P (fun l => .dealt ((R P).dealt l)) (Sent P)) := by
  have G := (facts (R P)).greets S.vouches.toFair
  have I := (facts (R P)).invites S.vouches.toJoins
  refine (round_at hg (y := fun l => .dealt ((R P).dealt l)) (N' := fun l t => Keyed P l t ∧ Sent P l t) (G := Keyed P) (fun _ _ h => h) (fun _ _ h => h.1)
    fun s l hl b others hx own => ?_).mono (fun _ h => h) fun s h => ⟨h.1, fun j hj => ⟨(h.2 j hj).1, (h.2 j hj).2.2⟩⟩
  have hi := mem_S (P := P) hl
  have sid : (Local.joined ((R P).joined (l.val + 1))).sid = zeros 64 := S.sid
  have e := I.deal _ hi
  rw [if_pos (S.vouches.sealed _ hi), seed_eq, lasting_eq, rnd_eq] at e
  have of := I.of _ hi
  rw [seed_eq, lasting_eq] at of
  replace of : dealingOf (Q P (zeros 64)) (g P) ((R P).joined (l.val + 1)) ((R P).invite (l.val + 1)) (zeros 64) (zeros 32) = _ :=
    (dealingOf_alike _ marked.sign ..).trans of
  have ad : ((R P).joined (l.val + 1)).admit (Q P (zeros 64)) (g P) ((R P).invite (l.val + 1)) = _ :=
    (admit_alike _ marked.sign ..).trans (I.admits _ hi)
  have dg : ((R P).dealt (l.val + 1)).held.digests[((R P).joined (l.val + 1)).me - 1]! = zeros (64 * 65) :=
    ((get_set! _ _ _ _ (by rw [List.length_replicate]; exact l.isLt)).trans (if_pos rfl)).trans (cms_zero S hi)
  refine advance S hg b hl (c := .deal (q l)) trivial nofun nofun hx (y := .dealt ((R P).dealt (l.val + 1))) (r₀ := (R P).dealMsg (l.val + 1))
    (N := fun t => Keyed P (l.val + 1) t ∧ Sent P (l.val + 1) t)
    (by
      simp only [Ask.call, step, seed0, lasting0, rnd0, hq l hl, sid]
      exact congrArg (next .dealt) ((deal_alike (s' := marked.sign) (once := ⟨87, zeros 2592, [0]⟩) rfl
        (fun _ _ => by simp only [Q, tabled, based, List.length_singleton, Nat.reduceEqDiff, if_false]) ..).trans e))
    (fun L hL j hj hm => ?_) ?_ (fun m e he => ?_) (fun h => ⟨rfl, h⟩) ⟨own, fun m => ?_⟩
  · rw [hq l hl, sid, ad] at hL
    cases hL
    rw [hq l hl, others j (honest hj)]
    exact Honest.keyFor_eq S.vouches.toJoins G hm
  · simp only [noteAfter, Notes.after, Notes.add, List.cons_append, List.nil_append, List.cons_subset]
    refine ⟨?_, by rw [dg]; exact digests_mem, b.fine l⟩
    rw [show ((R P).dealMsg (l.val + 1)).take (g P).headerLen = _ from Honest.take_header S.vouches.toDeals I hi,
      show ((R P).joined (l.val + 1)).sid = zeros 64 from S.sid]
    exact head_mem hi
  · simp only [noteAfter, Notes.after, Notes.add, hq l hl, sid, of, Option.map_some, Option.mem_def, Option.some.injEq] at he
    subst he; exact ⟨S.secrets _ _, S.streams _ _⟩
  · simp only [noteAfter, Notes.after, Notes.add, hq l hl, sid, of, Option.map_some]
    exact ⟨_, rfl, S.sid, shown_alike _ marked.sign .., rfl⟩

theorem shown_in (S : Setup P) {i m : ℕ} (hm : m ∈ (R P).S) (c : i ∈ (R P).rest m) : shownIn (g P) ((R P).dealt m) ((R P).shows m) i =
    shownTo (O P) (g P) ((R P).joined i) ((R P).dealing i) ((R P).dealMsg i) m := by
  have h := S.vouches.toDeals
  have I := (facts (R P)).invites h.toJoins
  obtain ⟨s, ne⟩ := Run.mem_rest.1 c
  obtain ⟨a, b⟩ := Honest.mem_parties.1 (Honest.rising_mem h.rising s)
  have pc := Honest.Pieces.cut_piece (fun j => if j ∈ (R P).rest m then
    shownTo (R P).O (R P).g ((R P).joined j) ((R P).dealing j) ((R P).dealMsg j) m else []) a b
  simp only [if_pos c, Honest.shown_length h I s (Run.mem_rest.2 ⟨hm, ne.symm⟩)] at pc
  show cut _ (((R P).dealt m).place (R P).g _ i) _ = _
  rw [Honest.place_eq h I hm (by omega), Run.shows, Honest.Pieces.cut_right _ _ (by rw [List.length_map, Honest.parties_length])]
  exact pc
theorem checks (S : Setup P) (hg : GroupIs grp (g P)) (q) (hq : Holds q (R P).shows) :
    Leads P grp (At P (fun l => .dealt ((R P).dealt l)) (Sent P)) (fun l => .check (q l)) (fun _ => (R P).verdicts)
      (At P (fun l => .checked ⟨(R P).session l, (R P).held l⟩) fun _ _ => True) := by
  have h := S.vouches.toDeals
  have G := (facts (R P)).greets h.toFair
  have I := (facts (R P)).invites h.toJoins
  refine (round_at hg (y := fun l => .checked ⟨(R P).session l, (R P).held l⟩) (N' := Sent P) (G := Sent P) (fun _ _ h => h) (fun _ _ h => h)
    fun s l hl b others hx own => ?_).mono (fun _ h => h) fun s h => ⟨h.1, fun j hj => ⟨(h.2 j hj).1, trivial⟩⟩
  have hi := mem_S (P := P) hl
  have sid : (Local.dealt ((R P).dealt (l.val + 1))).sid = zeros 64 := S.sid
  have V : ∀ i ∈ (g P).parties, ((R P).dealt (l.val + 1)).verdicts (Q P (zeros 64)) (g P) ((R P).shows (l.val + 1)) i = _ :=
    fun i hp => (verdicts_alike _ marked.sign ..).trans (Honest.verdicts_eq h G I hp hi)
  have top : ∀ i ∈ (R P).rest (l.val + 1), ∃ p : Bytes, p.length = bodyAt (g P) (R P).sh 0 ∧ p.take (g P).headerLen = (R P).header i ∧
      shownIn (g P) ((R P).dealt (l.val + 1)) ((R P).shows (l.val + 1)) i =
        p ++ ((R P).dealing i).sent (O P) (g P) (R P).sid i (l.val + 1) := fun i c => by
    have s := (Run.mem_rest.1 c).1
    have len := Honest.msg_length h I s
    have b0 : (g P).headerLen ≤ bodyAt (g P) (R P).sh 0 := by rw [Honest.body_zero]; omega
    have b1 : bodyAt (g P) (R P).sh 0 ≤ ((R P).dealMsg i).length := by
      rw [len, Honest.body_zero]; simp only [bodyAt, cmsAt]; show _ ≤ (g P).headerLen + _ + 64 * (R P).sh.lots (g P) + _ + _; omega
    exact ⟨_, List.length_take_of_le b1, by rw [List.take_take, min_eq_left b0]; exact Honest.take_header h I s, shown_in S hi c⟩
  refine advance S hg b hl (c := .check (q l)) trivial nofun nofun hx (y := .checked ⟨(R P).session (l.val + 1), (R P).held (l.val + 1)⟩)
    (r₀ := (R P).verdicts) (N := Sent P (l.val + 1))
    (by
      simp only [Ask.call, step, hq l hl, sid]
      exact congrArg (next .checked) ((check_alike _ marked.sign ..).trans (((facts (R P)).checks h).check _ hi)))
    (fun i hc ne => ?_) ?_ (b.calm l) (fun h => ⟨rfl, h⟩) own
  · rw [hq l hl, sid, V _ (Honest.mem_parties.2 ⟨by omega, i.isLt⟩)] at ne
    have c : i.val + 1 ∈ (R P).rest (l.val + 1) := by by_contra c; exact ne (if_neg c)
    obtain ⟨e, k0, k1, k2, k3⟩ := others i (honest hc) (l.val + 1)
    have c' : l.val + 1 ∈ (R P).rest (i.val + 1) := Run.mem_rest.2 ⟨hi, (Run.mem_rest.1 c).2.symm⟩
    refine ⟨e, k0, S.sid.trans k1.symm, by rw [hq l hl, k2]; exact shown_in S hi c, ?_⟩
    obtain ⟨p, p1, -, p3⟩ := top _ c
    have kl := I.sealed _ (Run.mem_rest.1 c).1 _ (Honest.rising_mem h.rising hi)
    rw [if_pos c'] at kl
    have ct : cut (shownIn (g P) ((R P).dealt (l.val + 1)) ((R P).shows (l.val + 1)) (i.val + 1)) (bodyAt (g P) (R P).sh 0) 1568 =
        ((R P).dealing (i.val + 1)).keys[l.val + 1 - 1]!.1 := by
      rw [p3, cut, List.drop_left' p1, Dealing.sent, if_neg (fun e => by rw [e] at kl; cases kl.1), parcel]
      split
      · exact List.take_of_length_le kl.1.le
      · exact List.take_left' kl.1
    rw [hq l hl, k3]
    exact (congrArg _ ct).trans (h.decaps _ (Run.mem_rest.1 c).1 _ c')
  · simp only [noteAfter, Notes.after, Notes.add, List.append_subset, hq l hl, sid]
    refine ⟨fun e he => ?_, b.fine l⟩
    obtain ⟨i, hp, he⟩ := List.mem_flatMap.1 he
    rw [V i hp] at he
    by_cases c : i ∈ (R P).rest (l.val + 1)
    swap; · rw [if_neg c] at he; cases he
    obtain ⟨p, p1, p2, p3⟩ := top _ c
    have b0 : (g P).headerLen ≤ p.length := by rw [p1, Honest.body_zero]; omega
    rw [if_pos c, p3, List.take_append_of_le_length b0, p2, show ((R P).dealt (l.val + 1)).session.sid = zeros 64 from S.sid,
      cms_zero S (Run.mem_rest.1 c).1] at he
    rcases List.mem_pair.1 he with rfl | rfl
    exacts [head_mem (Run.mem_rest.1 c).1, digests_mem]

theorem early (_hw : Wide) (S : Setup P) (hg : GroupIs grp (g P)) : Early P grp :=
  ⟨hellos S hg, joins S hg, deals S hg, checks S hg⟩

end Refine.RangeKeys.Signed
