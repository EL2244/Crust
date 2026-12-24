import Refine.SeedEngineFirm.Proof.Honest.Gap.Dealer
/-! # The link along the course -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Whole (Keys Joint Sends Blind send_cases)
open Refine.SeedEngineFirm.Desk (shownAt)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P : Plan} {T : Table} {x y z u : ℕ → Member} {r n a : ℕ} {m : ℕ → Bytes} {id g : Bytes} {l : Link}

theorem at_link (hl : l ∈ P.link) {i r} : AtLink P i r ↔ r = l.after.val + i :=
  ⟨fun ⟨_, e, c⟩ => Option.mem_unique e hl ▸ c, fun c => ⟨l, hl, c⟩⟩
theorem link_step {x v : Party} {Y} (hl : l ∈ x.plan.link) (e : x.link = some Y) (s : x.linkStep = .ok (.ok (), v)) : let a := l.after.val
    (x.done = a + 1 → SumsNeeds x.plan x.me x.mem ∧ v.link = some Y ∧ v.mem = asDealer x.plan x.me (enterK x.plan Y) x.mem) ∧
    (x.done = a + 3 → let χ := chi (coinTape x.plan x.rid x.mem 1); ProveNeeds x.plan x.me Y x.mem ∧ v.link = some { Y with coin := some (x.g, χ) } ∧
      v.mem = asDealer x.plan x.me (enterList x.plan Y x.g χ) x.mem) ∧
    (x.done = a + 4 → RowsNeeds x.plan Y x.mem ∧ v.link = some { Y with coin := none } ∧ v.mem = (linkRows x.plan Y x.mem).2) ∧
    (x.done ≠ a + 3 → x.done ≠ a + 4 → v.link = some Y) := by
  simp only [Party.linkStep, e, at_link hl] at s
  split at s
  · obtain ⟨n, s⟩ := need_bind.1 s
    replace s := halts_pure.1 s
    unfold linkSums at s
    split at s <;> rename_i q <;> split at q <;> cases q <;> cases s
    exact ⟨fun _ => ⟨n, rfl, rfl⟩, by omega, by omega, fun _ _ => rfl⟩
  split at s
  · obtain ⟨n, s⟩ := need_bind.1 s
    obtain ⟨b, q, s⟩ := draws_bind.1 s
    cases halts_pure.1 s
    simp only [linkProve] at q
    split at q <;> cases q
    exact ⟨by omega, fun _ => ⟨n, rfl, rfl⟩, by omega, by omega⟩
  split at s
  · obtain ⟨n, s⟩ := need_bind.1 s
    cases halts_pure.1 s
    exact ⟨by omega, by omega, fun _ => ⟨n, rfl, rfl⟩, by omega⟩
  · cases halts_pure.1 s
    exact ⟨by omega, by omega, by omega, fun _ _ => e⟩
/-- The weights, the exponents, and the state of the link after n messages and replies. -/
def weighed (P : Plan) (T : Table) (id : Bytes) : Linked := (linkWeigh P id (.start P) T.mem).getD (.start P)
def expo (P : Plan) (T : Table) (id : Bytes) : ℕ → Expo := chi (coinTape P id T.mem 1)
def stateAt (P : Plan) (T : Table) (a : ℕ) (id g : Bytes) (n : ℕ) : Linked := if n < 2 * (a + 1) then .start P else
  { weighed P T id with coin := if 2 * (a + 3) < n ∧ n ≤ 2 * (a + 4) then some (g, expo P T id) else none }
theorem state_same {n'} (h1 : n < 2 * (a + 1) ↔ n' < 2 * (a + 1)) (h2 : 2 * (a + 3) < n ∧ n ≤ 2 * (a + 4) ↔ 2 * (a + 3) < n' ∧ n' ≤ 2 * (a + 4)) :
    stateAt P T a id g n = stateAt P T a id g n' := by simp only [stateAt, h1, h2]
theorem state_coin (h : 2 * (a + 3) < n ∧ n ≤ 2 * (a + 4)) : stateAt P T a id g n = { weighed P T id with coin := some (g, expo P T id) } := by
  rw [stateAt, if_neg (by omega), if_pos h]
theorem state_none (h1 : 2 * (a + 1) ≤ n) (h : ¬ (2 * (a + 3) < n ∧ n ≤ 2 * (a + 4))) : stateAt P T a id g n = { weighed P T id with coin := none } := by
  rw [stateAt, if_neg (by omega), if_neg h]
/-- What the table holds after n messages and replies. -/
structure Did (P : Plan) (T : Table) (a : ℕ) (id g : Bytes) (n : ℕ) : Prop where
  pre : ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, T.values u.nu_bits.val = bitsOfN T.mem u
  quot : 2 * (a + 1) < n → ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, T.values u.quotients.val = bitsOfK P (weighed P T id) T.mem d u
  note : 2 * (a + 2) ≤ n → ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, replyAt P T.mem u.gaps.val = Batch.noteOf P (weighed P T id) T.mem d u
  list : 2 * (a + 3) < n → ∀ d ∈ dealers P, T.values (listWire P d) = (enterList P (weighed P T id) g (expo P T id) T.mem d).values (listWire P d)
  reply : 2 * (a + 4) ≤ n → ∀ d ∈ dealers P, replyAt P T.mem d.list.val = (T.values (listWire P d)).sub (T.values (listMask P d))
  rows : 2 * (a + 4) < n → ∀ j ∈ members (preparers P), ∀ d ∈ dealers P, ∀ w ∈ [d.left.val, d.right.val, d.claims.val, d.last.val],
    T.points j w = (Batch.rowsOf P (weighed P T id) g (expo P T id) (pointsOf T j)).points w
def Links (P : Plan) (T : Table) (a : ℕ) (id g : Bytes) (x : ℕ → Member) (n : ℕ) : Prop :=
  (∀ j ∈ members (preparers P), (x j).rid = id ∧ (x j).link = some (stateAt P T a id g n)) ∧ Did P T a id g n
/-- The notes and lists in the messages m of round r + 1. -/
def Noted (P : Plan) (T : Table) (a : ℕ) (id : Bytes) (r : ℕ) (m : ℕ → Bytes) : Prop :=
  let Is (p : ℕ) (v : Vec) := decode (step P p).ring (step P p).count.val (shownAt P ((listed (preparers P)).map m) (r + 1) p) = some v
  ∀ d ∈ dealers P, (r = a + 1 → ∀ u ∈ d.sums.val, Is u.gaps.val (Batch.noteOf P (weighed P T id) T.mem d u)) ∧
    (r = a + 3 → Is d.list.val ((T.values (listWire P d)).sub (T.values (listMask P d))))
variable (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (K : Keys k P) (R : Slotted P) (hl : l ∈ P.link)
include W A L K R hl
theorem Links.sends (s : Paced aes k T P x r) (S : Sends aes k T P r x z y m) (c : ∀ j ∈ members (preparers P), T.Covers j (y j).mem)
    (h : Links P T l.after.val id g x (2 * r)) : ∃ g, Links P T l.after.val id g y (2 * r + 1) ∧ Noted P T l.after.val id r m := by
  have C := s.common
  have F := C.firm
  have B := batch_of F (in_batch F hl)
  have Lk := link_ok F hl
  obtain ⟨j0, h0⟩ := Whole.someone F
  have hr := (Whole.sent_is (C.good h0) (S.all.state j0 h0).2.2.1 (S.each j0 h0).1).1
  rw [(s.each j0 h0).1, (C.each j0 h0).2.1] at hr
  generalize ea : l.after.val = a at h
  obtain ⟨fl, -, -, -, flow⟩ := B.flow.link l hl
  rw [ea] at flow
  have one j (hj : j ∈ members (preparers P)) : ∃ b v : Mem, Cover T P j v ∧ (∀ w, (z j).mem.values w = v.values w) ∧
      (∀ p i, (step P p).kind = .Note i → (z j).mem.handed p = v.handed p) ∧ let Y := stateAt P T a id g (2 * r)
      (r = a + 1 → SumsNeeds P j b ∧ v = asDealer P j (enterK P Y) b) ∧
      (r = a + 3 → ProveNeeds P j Y b ∧ (y j).link = some { Y with coin := some ((x j0).g, expo P T id) } ∧
        v = asDealer P j (enterList P Y (x j0).g (expo P T id)) b) ∧
      (r = a + 4 → RowsNeeds P Y b ∧ (y j).link = some { Y with coin := none } ∧ v = (linkRows P Y b).2) ∧
      (r ≠ a + 3 → r ≠ a + 4 → (y j).link = some Y) := by
    obtain ⟨p, -, now, same⟩ := S.all.state j hj
    have pre := (S.all.sent j hj).1
    obtain ⟨v, e1, e2, e3, e4, e5, e6⟩ := prepare_link (C.good hj) now pre
    obtain ⟨-, z', pre', q⟩ := Whole.sent_is (C.good hj) now (S.each j hj).1
    obtain rfl : z j = z' := (Prod.mk.inj (Except.ok.inj (pre.symm.trans pre'))).2
    have cz := cover_before (C.good hj) now pre (S.each j hj).1 (c j hj)
    have st := link_step (x := (x j).toParty.form) (p.symm ▸ hl) (h.1 j hj).2 e1
    rw [show (x j).toParty.form.plan = P from p, show (x j).toParty.form.me = j from (C.each j hj).2.2, show (x j).toParty.form.done = r from (s.each j hj).1,
      show (x j).toParty.form.rid = id from (h.1 j hj).1, show (x j).toParty.form.g = (x j0).g from (same j0 h0).1, ← e2, ← q.same.2.1, ea] at st
    rw [p] at cz e6
    have cv : Cover T P j v.mem := ⟨e3 ▸ cz.points, e4 ▸ cz.values, e5 ▸ cz.publics⟩
    refine ⟨_, v.mem, cv, fun w => e4 ▸ rfl, e6, fun c => ⟨(st.1 c).1, (st.1 c).2.2⟩, fun c => ?_, st.2.2⟩
    obtain ⟨n, e⟩ := st.2.1 c
    have pub : v.mem.publics = (x j).toParty.form.mem.publics := e.2 ▸ Whole.fold_at (enterList P _ _ _) (·.publics) (fun _ _ _ => rfl) _
    have : replyAt P (x j).toParty.form.mem (coinPlace P 1) = replyAt P T.mem (coinPlace P 1) := by
      have := cv.shown (p := coinPlace P 1)
      simp only [replyAt, pub] at this
      exact this n.2.1
    simp only [coinTape, this] at e
    exact ⟨n, e⟩
  have : Nonempty Mem := ⟨T.mem⟩
  choose! b v cv val hand st using one
  have own {d} (hd : d ∈ dealers P) := owner_in F.toFramed (Lk.dealers d hd)
  have typed' j (hj : j ∈ members (preparers P)) : ∃ s, Stands P s (z j).mem := by
    obtain ⟨⟨_, r⟩, -⟩ := vector_length W A L (K.2 j hj) (C.each j hj).1 (S.all.state j hj).2.2.1 (S.all.sent j hj).1 (S.each j hj).1
    exact ⟨_, ((Round.prepare_same (S.all.sent j hj).1).1.trans (C.each j hj).2.1) ▸ r.store⟩
  have zp j (hj : j ∈ members (preparers P)) : (z j).plan = P := (Round.prepare_same (S.all.sent j hj).1).1.trans (C.each j hj).2.1
  have late (c : a + 1 ≤ r) := LinkRun.same (P := P) (y := stateAt P T a id g (2 * r)) (y' := weighed P T id)
    (by rw [stateAt, if_neg (by omega)]) (by rw [stateAt, if_neg (by omega)])
  have sums (c : r = a + 1) d (hd : d ∈ dealers P) := by
    have := (st _ (own hd)).1 c
    rw [as_owner B hd] at this
    have q := sums_at F hl R hd (this.2 ▸ (cv _ (own hd)).values) (this.1 d hd rfl)
    rw [← this.2, (late c.ge).1, (late c.ge).2.1] at q
    exact q
  have lists (c : r = a + 3) d (hd : d ∈ dealers P) := by
    have := (st _ (own hd)).2.1 c
    rw [as_owner B hd, (late (by omega)).2.2.1] at this
    have q := list_at F hl hd (this.2.2 ▸ (cv _ (own hd)).values) (this.1.2.2 d hd rfl)
    rw [← this.2.2] at q
    exact q
  refine ⟨if r = a + 3 then (x j0).g else g, ⟨fun j hj => ⟨(send_cases (C.good hj) (S.each j hj).1).1.2.2.2.2.trans (h.1 j hj).1, ?_⟩, h.2.pre, fun c => ?_,
    fun c => h.2.note (by omega), fun c => ?_, fun c => h.2.reply (by omega), fun c j hj d hd => ?_⟩, fun d hd => ⟨fun c u hu => ?_, fun c => ?_⟩⟩
  · by_cases c3 : r = a + 3
    · rw [((st j hj).2.1 c3).2.1, if_pos c3, state_none (by omega) (by omega), state_coin (by omega)]
    by_cases c4 : r = a + 4
    · rw [((st j hj).2.2.1 c4).2.1, state_coin (by omega), state_none (by omega) (by omega)]
    rw [(st j hj).2.2.2 c3 c4, if_neg c3, state_same (n' := 2 * r + 1) (by omega) (by omega)]
  · by_cases e : r = a + 1
    exacts [fun d hd u hu => (sums e d hd u hu).1, h.2.quot (by omega)]
  · split
    exacts [fun d hd => (lists ‹_› d hd).1, h.2.list (by omega)]
  · rw [if_neg (by omega)]
    by_cases e : r = a + 4
    swap
    · exact h.2.rows (by omega) j hj d hd
    obtain ⟨n, -, q⟩ := (st j hj).2.2.1 e
    have : (linkRows P (stateAt P T a id g (2 * r)) (b j)).2 = Batch.rowsOf P (weighed P T id) g (expo P T id) (b j) := by
      rw [state_coin (by omega)]
      rfl
    have cj := cv j hj
    rw [q, this] at cj
    exact rows_at F hl R hd cj (n.2.2 d hd)
  · have D := (Lk.dealers d hd).sums u hu
    obtain ⟨lp, kind, ring, count⟩ := D.2.1
    have ok := (F.steps _ lp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [kind] at ok
    have e : (z d.owner.val).part u.gaps.val = (z d.owner.val).mem.handed u.gaps.val := by simp only [Party.part, zp _ (own hd), kind]
    have e' := (hand _ (own hd) _ _ kind).trans (sums c d hd u hu).2
    obtain ⟨_, St⟩ := typed' _ (own hd)
    rw [← e', ← e]
    refine lone_shows W A L K C S ((F.mem_places (by omega) hr).2 ⟨lp, by rw [(flow d hd).2.2.2.2.1 u hu, c]⟩) lp (by simp [kind]) ok.1 ok.2.1 ?_
    rw [e]
    exact Round.values_of F.toFramed.degree (Pair.told_of_vec F.toFramed.degree (St.hand lp) (by
      rw [e', Batch.noteOf, ofResidues]; split <;> nofun))
  · have D := Lk.dealers d hd
    obtain ⟨wm, ww, -, -, o1, o2, part⟩ := list_facts F.toFramed D
    obtain ⟨lp, kind, ring, count⟩ := D.list
    obtain ⟨⟨t1, e1⟩, q⟩ := List.forall_mem_cons.1 (lists c d hd).2
    obtain ⟨t2, e2⟩ := q _ List.mem_cons_self
    rw [← val _ (own hd)] at t1 e1 t2 e2
    obtain ⟨_, St⟩ := typed' _ (own hd)
    have tell {w} (i : IsWire P w .K (d.depth.val * (d.depth.val + 1))) (t : ((z d.owner.val).mem.values w).There) :=
      i.2.1 ▸ i.2.2 ▸ Pair.told_of_vec F.toFramed.degree (St.value i.1) t
    rw [← e1, ← e2, ← part _ (zp _ (own hd))]
    refine lone_shows W A L K C S ((F.mem_places (by omega) hr).2 ⟨lp, by rw [(flow d hd).2.2.2.2.2, c]⟩) lp (by simp [kind]) o1 o2 ?_
    rw [part _ (zp _ (own hd)), ring, count]
    exact Round.values_of F.toFramed.degree ((tell ww t1).add F.toFramed.degree (tell wm t2).neg)
omit W A L K R in
theorem Links.gets (C : Joint aes k P y) (hr : r < rounds P) (e : ∀ j ∈ members (preparers P), (y j).done = r) (G : Gets aes k T P r y u m)
    (h : Links P T l.after.val id g y (2 * r + 1)) (N : Noted P T l.after.val id r m) : Links P T l.after.val id g u (2 * (r + 1)) := by
  have F := C.firm
  have Lk := link_ok F hl
  obtain ⟨j0, h0⟩ := Whole.someone F
  obtain ⟨-, -, -, -, flow⟩ := (batch_of F (in_batch F hl)).flow.link l hl
  have shows {p v} (lp : p < P.steps.val.length) (ro : (step P p).round.val = r + 1)
      (q : decode (step P p).ring (step P p).count.val (shownAt P ((listed (preparers P)).map m) (r + 1) p) = some v) : replyAt P T.mem p = v := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (Safe.has_public F lp)
    rw [replyAt, ha]
    exact Option.some.inj ((G.reply F hr h0 (C.each j0 h0).2.1 (e j0 h0) ((F.mem_places (by omega) hr).2 ⟨lp, ro⟩) a ha).symm.trans q)
  refine ⟨fun j hj => ?_, h.2.pre, fun c => h.2.quot (by omega), fun c => ?_, fun c => h.2.list (by omega), fun c => ?_, fun c => h.2.rows (by omega)⟩
  · obtain ⟨now, c, reply, t, -⟩ := G j hj
    obtain ⟨-, -, -, -, v, v1, v2, v3, v4, v5, v6⟩ := took now t
    refine ⟨(take_done now t).2.2.2.2.2.trans (h.1 j hj).1, ?_⟩
    rw [(C.each j hj).2.1] at v1
    rw [(h.1 j hj).1] at v2
    rw [(h.1 j hj).2] at v4
    simp only [Party.weigh, v1, v2, v3, v4, v5, e j hj, at_link hl] at v6
    split at v6
    · obtain ⟨n, q⟩ := need_bind.1 v6
      obtain ⟨Y, q, e⟩ := halts_map.1 q
      rw [stateAt, if_pos (by omega)] at q n
      replace q := draws_ok.1 q
      simp only [linkWeigh, weightTape, coinTape, Batch.Proof.Whole.replyAt_eq c n.2.2] at q
      have w : weighed P T id = Y := by simp only [weighed, linkWeigh, weightTape, coinTape, q, Option.getD_some]
      obtain ⟨_, -, q⟩ := Option.bind_eq_some_iff.1 q
      obtain ⟨_, -, q⟩ := Option.map_eq_some_iff.1 q
      rw [← e, state_none (by omega) (by omega), w, ← q]
      rfl
    · rw [← halts_pure.1 v6, state_same (n' := 2 * (r + 1)) (by omega) (by omega)]
  · by_cases q : r = l.after.val + 1
    exacts [fun d hd u hu => shows ((Lk.dealers d hd).sums u hu).2.1.1 (by rw [(flow d hd).2.2.2.2.1 u hu, q]) ((N d hd).1 q u hu), h.2.note (by omega)]
  · by_cases q : r = l.after.val + 3
    exacts [fun d hd => shows (Lk.dealers d hd).list.1 (by rw [(flow d hd).2.2.2.2.2, q]) ((N d hd).2 q), h.2.reply (by omega)]
theorem Paced.links (h : Paced aes k T P x r) : ∃ id g, Links P T l.after.val id g x (2 * r) := by
  induction h with
  | first x y C C' e =>
    have F := C.firm
    obtain ⟨j0, h0⟩ := Whole.someone F
    have pass j (hj : j ∈ members (preparers P)) := let ⟨now, _, n, _, _, t⟩ := e j hj; (join_pass now t).resolve_left fun c => n c.1
    have some : P.link.isSome := by rw [show P.link = some l from hl]; rfl
    refine ⟨(y j0).rid, [], fun j hj => ⟨(C'.same j hj j0 h0).2, ?_⟩, fun d hd => ?_, by omega, by omega, by omega, by omega, by omega⟩
    · rw [((pass j hj).2.2.2.2 ((C.each j hj).2.1 ▸ some)).2, (C.each j hj).2.1, stateAt, if_pos (by omega)]
    · have D := (link_ok F hl).dealers d hd
      have hj := owner_in F.toFramed D
      obtain ⟨-, -, -, ⟨hd', q⟩, n⟩ := pass _ hj
      have c := (e _ hj).2.2.2.1.values
      rw [(C.each _ hj).2.1, (C.each _ hj).2.2] at q n
      rw [q, if_pos some, linkStart, as_owner (batch_of F (in_batch F hl)) hd] at c
      exact start_at D c ((n some).1 d hd rfl)
  | round x d z y m w s S c G C ih =>
    obtain ⟨id, g, h⟩ := ih
    obtain ⟨g, h, N⟩ := h.sends W A L K R hl s S c
    obtain ⟨j0, h0⟩ := Whole.someone C.firm
    have hd := (Whole.sent_is (s.common.good h0) (S.all.state j0 h0).2.2.1 (S.each j0 h0).1).1
    rw [(s.each j0 h0).1, (s.common.each j0 h0).2.1] at hd
    have sc j hj := send_cases (s.common.good hj) (S.each j hj).1
    exact ⟨id, g, h.gets hl (s.common.keeps fun j hj => ⟨(S.each j hj).2.2, (sc j hj).1⟩) hd (fun j hj => (sc j hj).2.1.trans (s.each j hj).1) G N⟩
  | alone x d j y s hj a c C ih =>
    obtain ⟨id, g, h⟩ := ih
    refine ⟨id, g, fun i hi => ?_, h.2⟩
    by_cases q : i = j
    · subst q
      obtain ⟨a1, a2⟩ := Whole.alone_keeps (s.common.good hi).1.1 a
      rw [update_self, a1.2.2.2.2, a2.2.2.1]
      exact h.1 i hi
    · rw [update_of_ne q]; exact h.1 i hi

end Refine.SeedEngineFirm.Honest.Gap
