import Refine.SeedEngineFirm.Witness.Last.Party
import Refine.SeedEngineFirm.Witness.Whole
import Refine.SeedEngineFirm.Proof.Honest.Gap
import Refine.SeedEngineFirm.Proof.Honest.Desk
/-! # Four holders play this batch from Join to the commit of its check -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Last
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest
open Met.Plays (noteStep bundle1 m15 nothing IsEntry)
open Met.Whole (Mine zero asked)
open Honest.Whole (inv desk_round reply_reads rank_at decode_there kitB manned)
open Dispute (Noted)
open seed_engine.firm.crew (Crew)
variable {aes : Cipher} {k : ℕ → keys.Keys} {T : Table} {x y : ℕ → Member} {D D' : Desk} {m : ℕ → Bytes} {o : Option (ℕ → Bytes)}

/-! ## Steps -/
theorem beside {k H x o} (h : Noted aes k T H x D o) : Beside aes k x D o := by
  induction h with
  | start c s q held P coins x out a b l e => exact .start c s q held P coins x out a b l e
  | send x D out y _ e _ ih => exact .send _ _ _ _ ih e
  | reply x D out m b replies D' a _ p q e _ ih => exact .reply _ _ _ m b _ _ _ ih p q e
  | settle x D _ _ ih => exact .settle _ _ ih
  | gift x D y _ g _ l _ _ ih => exact .gift _ _ _ ih g l
  | given x D o i u _ g ih => exact .given _ _ _ _ _ ih g
/-- The four holders have come to the states x together, and each of them beside the coordinator. -/
def Play (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (x : ℕ → Member) (D : Desk) (o : Option (ℕ → Bytes)) : Prop :=
  (∃ z, (∀ j < 4, z j = x j) ∧ Course aes k T G z D o) ∧ ∀ j < 4, (x j).plan = G ∧ (x j).me = j ∧ Noted aes (k j) T noVecs (x j) D (o.map (· j))
theorem rank_is {x : Member} {j} (p : x.plan = G) (e : x.me = j) (hj : j < 4) : rank x = j := by
  rw [rank, p, e, c1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, l15]
  interval_cases j <;> rfl
theorem all_of (f : ℕ → Bytes) : (listed (preparers G)).map f = [f 0, f 1, f 2, f 3] := by simp [c1, l15]
theorem at_rank (f : ℕ → Bytes) {j} (hj : j < 4) : ((listed (preparers G)).map f)[j]! = f j := by rw [all_of]; interval_cases j <;> rfl
theorem Play.send (h : Play aes k T x D none) (e : ∀ j < 4, (x j).send aes (k j) = .ok (.ok (m j), y j) ∧ T.Covers j (y j).mem)
    (p : ∀ j, (y j).plan = G ∧ (y j).me = j) : Play aes k T y D (some m) := by
  obtain ⟨⟨z, ez, c⟩, n⟩ := h
  exact ⟨⟨y, fun _ _ => rfl, .send _ _ _ _ c fun j hj => ez j (mem15.1 hj) ▸ e j (mem15.1 hj)⟩,
    fun j hj => ⟨(p j).1, (p j).2, .send _ _ _ _ (n j hj).2.2 (e j hj).1 ((n j hj).2.1.symm ▸ (e j hj).2)⟩⟩
theorem Play.reply {replies} (h : Play aes k T x D (some m)) (a : coordinateFirm G D ((listed (preparers G)).map m) = (.ok replies, D'))
    (e : ∀ j < 4, (x j).take aes (k j) replies[j]! = .ok (.ok (), y j) ∧ T.Covers j (y j).mem) (p : ∀ j, (y j).plan = G ∧ (y j).me = j) :
    Play aes k T y D' none := by
  obtain ⟨⟨z, ez, c⟩, n⟩ := h
  have r j (hj : j < 4) := rank_is (n j hj).1 (n j hj).2.1 hj
  refine ⟨⟨y, fun _ _ => rfl, .reply _ _ _ [] _ _ _ c ((if_pos rfl).trans a) fun j hj => ?_⟩, fun j hj => ⟨(p j).1, (p j).2,
    .reply _ _ (m j) ((listed (preparers G)).map m) [] replies _ (.ok (), y j) (n j hj).2.2 ?_ ((if_pos rfl).trans ((n j hj).1.symm ▸ a)) ?_ ((n j hj).2.1.symm ▸ (e j hj).2)⟩⟩
  · rw [ez j (mem15.1 hj), r j (mem15.1 hj)]; exact e j (mem15.1 hj)
  · rw [r j hj]; exact at_rank m hj
  · rw [r j hj]; exact (e j hj).1
theorem Play.gifts {y : ℕ → Party} (h : Play aes k T x D none) (g : ∀ j < 4, Gift (x j).toParty (y j) ∧ T.Covers j (y j).mem ∧
    (y j).mem.handed = (x j).mem.handed ∧ (y j).plan = G ∧ (y j).me = j) : Play aes k T (fun j => (x j).on (y j)) D none := by
  obtain ⟨⟨z, ez, c⟩, n⟩ := h
  have few i (hi : i ≤ 4) : ∃ u, (∀ j < 4, u j = if j < i then (x j).on (y j) else x j) ∧ Course aes k T G u D none := by
    induction i with
    | zero => exact ⟨z, by simpa using ez, c⟩
    | succ i ih =>
      obtain ⟨u, eu, c⟩ := ih (by omega)
      have e : u i = x i := (eu i hi).trans (if_neg (lt_irrefl i))
      refine ⟨_, fun j hj => ?_, .alone _ _ i ((x i).on (y i)) c (mem15.2 hi) (by rw [e]; exact .gift _ (g i hi).1 fun p _ => congrFun (g i hi).2.2.1 p) (g i hi).2.1⟩
      by_cases q : j = i
      · simp [q]
      · rw [Function.update_of_ne q, eu j hj]
        exact if_congr (by omega) rfl rfl
  obtain ⟨u, eu, c⟩ := few 4 le_rfl
  refine ⟨⟨u, fun j hj => (eu j hj).trans (if_pos hj), c⟩, fun j hj => ⟨(g j hj).2.2.2.1, (g j hj).2.2.2.2, .gift _ _ _ (n j hj).2.2 (g j hj).1
    ((n j hj).2.1.symm ▸ (g j hj).2.1) (fun p _ => congrFun (g j hj).2.2.1 p) (by simp [(n j hj).1, sizes]) fun p s => ?_⟩⟩
  rw [(n j hj).1] at s
  by_cases lt : p < 5
  · interval_cases p <;> simp [c2, noteStep, keptStep] at s
  · rw [show step G p = default from getElem!_neg _ _ (by rw [sizes.2.2.1]; exact lt)] at s
    cases s

/-! ## The table -/
/-- All points, the values that they share, and the replies e. Holder 0 knows the source. -/
def table (aes : Cipher) (k : ℕ → keys.Keys) (id : Bytes) (e : ℕ → Vec) : Table :=
  ⟨fun j => pts aes (k j) id (e 4), fun w => if w = 1 then (base aes (k 0) id).values 0 else if 2 ≤ w ∧ w < 5 then
    epsilon (Shared G (node G w).ring 1 0 15 1 fun j => pts aes (k j) id (e 4) w) else (base aes (k 0) id).values w, e, noVecs⟩
theorem At.covers {id e gone u j} {a : Mem} (h : At aes (k j) id (e 4) gone u a) (M : Mine (k j) j) (hu : u = noVecs ∨ u = e) :
    (table aes k id e).Covers j a := by
  refine ⟨fun w t => ?_, fun w t => ?_, fun w t => ?_⟩
  · rw [h.1] at t ⊢
    exact if_neg fun c => t (if_pos c)
  · rw [h.2] at t ⊢
    have : j = 0 ∧ (w = 0 ∨ ¬ w < 5) := by
      by_cases lt : w < 5
      · interval_cases w <;> simp [base, Batch.drawn, drawnOn, c7, one, word_val, nothing, Owns, Vec.There, M.1] at t ⊢
        exact t.1
      · simp [base, Batch.drawn, drawnOn, far lt, c7, word_val, nothing, Owns, Vec.There, M.1] at t
        exact ⟨t.1, .inr lt⟩
    obtain ⟨rfl, c⟩ := this
    exact ((if_neg (by omega)).trans (if_neg (by omega))).symm
  · rw [h.3] at t ⊢
    rcases hu with rfl | rfl
    exacts [(t rfl).elim, rfl]

section
variable (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) {setup seed} {c : ℕ → Crew} (O : OneSetup G.terms setup seed (preparers G) k)
  (H : ∀ j < 4, Either (k j) ∧ Mine (k j) j ∧ (k j).«name» = (k 0).«name» ∧ IsCrew (k j) (bytes zero.val) 15 (c j))
include W A L H
theorem Play.round (h : Play aes k T x D (some m)) {j} (hj : j < 4) (n : (x j).now = .Working) : Member.Reached aes (x j) ∧ Pair.InRound (x j) D (m j) := by
  obtain ⟨R, -, -, p⟩ := inv W A L (H j hj).1 (beside (h.2 j hj).2.2)
  refine ⟨R, ?_⟩
  cases p with
  | round q => exact q
  | _ => simp_all
/-- The coordinator answers round 1, and each party reads its reply. -/
theorem Play.answers (h : Play aes k T x D (some m)) (n : D.next = some 1) (d : ∀ j, (x j).done = 0 ∧ (x j).now = .Working) :
    ∃ replies D', coordinateFirm G D ((listed (preparers G)).map m) = (.ok replies, D') ∧ D'.next = some 2 ∧
      ∀ j < 4, replies[j]!.length = repliedFirm G 1 j ∧ ∀ i < 5,
        ∃ e, decode (step G i).ring (step G i).count.val (Desk.shownAt G ((listed (preparers G)).map m) 1 i) = some e ∧
          (x j).openedAt replies[j]! i = some (e, .none) := by
  have I j (hj : j < 4) := h.round W A L H hj (d j).2
  have C j (hj : j < 4) := (Proof.Safe.reached_good (I j hj).1).1
  obtain ⟨u, o, q⟩ := desk_round (r := 1) firmG (fun j hj => have hj := mem15.1 hj; ⟨C j hj, (Proof.safeFirm_holds W X aes A L _ (I j hj).1).2.1.elim
    fun _ => Pair.logs_of, (h.2 j hj).1, (h.2 j hj).2.1, by rw [(d j).1], (I j hj).2⟩) n (b := []) (c4.2.2.2.2 1).symm
  rw [Proof.Desk.ending, show revealIn G 1 = none by simp [c5]] at q
  have each j (hj : j < 4) := reply_reads (C j hj) (I j hj).2 (rank_at (m := m) (C j hj) (h.2 j hj).1 (h.2 j hj).2.1) (by rw [(h.2 j hj).1]; exact q)
  refine ⟨_, _, (if_pos rfl).symm.trans q, ?_, fun j hj => ?_⟩
  · obtain ⟨-, -, a, b⟩ := each 0 (by decide)
    rw [(h.2 0 (by decide)).1, (d 0).1] at a
    rw [(d 0).1] at b
    exact b (by rw [a (by simp [c5])]; nofun)
  obtain ⟨a, b, -⟩ := each j hj
  rw [rank_is (h.2 j hj).1 (h.2 j hj).2.1 hj, (h.2 j hj).1, (d j).1] at a b
  rw [(h.2 j hj).2.1] at a
  refine ⟨a, fun i hi => ?_⟩
  have := b i (by rw [c1.2.1]; exact hi)
  have p : (places G 1)[i]'(by rw [c1.2.1]; exact hi) = i := by simp only [c1.2.1]; interval_cases i <;> rfl
  simpa only [p] using this
include O
/-- Join, the gifts and the messages of round 1. -/
theorem joins : ∃ id key D, ∃ (m own e o : ℕ → _), id.length = 64 ∧ D.next = some 1 ∧ (∀ j < 4, ∀ r, At aes (k j) id r [3, 4] noVecs (m j)) ∧ ∀ u,
    Play aes k (table aes k id u) (fun j => st j (k j) (c j) id key id .Sent 0 (m j) (own j) .Working [id] ([e j] ++ [o j]) [] none) D (some o) := by
  have M j (hj : j < 4) := (H j hj).2.1
  have U {j} : j ∈ listed (preparers G) ↔ j < 4 := by rw [← mem15, ← listed_toFinset, List.mem_toFinset]
  have : Nonempty Mem := ⟨nothing⟩
  let q := asked zero (k 0).«name»
  obtain ⟨id, hid⟩ : ∃ id, id = firmName q (bytes zero.to_slice.val) := ⟨_, rfl⟩
  let key := ((bytes zero.val).take 32, (bytes zero.val).drop 32)
  let label := tallyName id 0 joinNo
  choose! e0 ne h0 using fun j (hj : j < 4) => starts (aes := aes) (M j hj) zero (H j hj).2.2.2 (bytes zero.to_slice.val) (bytes zero.val)
  replace h0 j (hj : j < 4) : Member.start aes (k j) (c j) ⟨zero, (k j).«name», zero, none⟩ q (bytes zero.to_slice.val) G (bytes zero.val) =
      .ok (st j (k j) (c j) id key id .Joined 0 nothing [] .Joining [id] [[]] [] (some ⟨label, id, e0 j, none, false⟩), commitOf label id j (e0 j)) := by
    have := h0 j hj
    dsimp only at this
    rwa [show asked zero (k j).«name» = q by rw [(H j hj).2.2.1], ← hid] at this
  obtain ⟨root, D1, y, e1, lists, D2, d1, s1, d2, -, next, pass⟩ := Proof.joinPasses aes G setup seed k c _ q _ _ _ _ firmG O fun j hj => h0 j (U.1 hj)
  rw [← hid] at d1
  have lr : root.length = 64 := by
    by_contra n
    obtain ⟨z, a, -⟩ := s1 0 (U.2 (by decide))
    simp [Member.take, st, Party.On, on (M 0 (by decide)), Member.now, Member.joining, Member.takeRoot, n, Member.ends, pure, Except.pure,
      Functor.map, Except.map] at a
  have same j (hj : j < 4) : e1 j = e0 j ∧ y j = st j (k j) (c j) id key id .Joined 0 nothing [] .Joining [id] [e0 j] []
      (some ⟨label, id, e0 j, some root, true⟩) := by
    obtain ⟨z, a, b⟩ := s1 j (U.2 hj)
    cases (take_root (M j hj) lr).symm.trans a
    simpa [eq_comm] using (send_entry (M j hj)).symm.trans b
  choose! m1 j1 h1 using fun j (hj : j < 4) => take_list (aes := aes) (M j hj) (ne j hj) ((same j hj).2 ▸ pass j (U.2 hj))
  let m2 (j : ℕ) : Mem := { m1 j with points := Function.update (m1 j).points 1 ((m1 j).points 0) }
  choose! o1 own h2 using fun j (hj : j < 4) =>
    send1 (c := c j) (key := key) (g := id) (views := [id]) (sent := [e0 j]) (m := m2 j) (M j hj) ((j1 j hj).1 .none).give (j1 j hj).2
  have empty (T : Table) j : T.Covers j nothing := ⟨fun _ t => (t rfl).elim, fun _ t => (t rfl).elim, fun _ t => (t rfl).elim⟩
  refine ⟨id, key, D2, m2, own, e0, o1, hid ▸ Plays.digest_length .., next, fun j hj r => ((j1 j hj).1 r).give, fun e => ?_⟩
  have lq : q.body.val.length < 2 ^ 32 := by simp [q, asked, vec_val]
  have t0 : Play aes k (table aes k id e) _ (blank id 0) (some _) :=
    ⟨⟨_, fun _ _ => rfl, hid ▸ .start c _ q zero.to_slice (fun _ => zero) _ _ firmG lq fun j hj => ⟨(H j (mem15.1 hj)).2.2.2, hid ▸ h0 j (mem15.1 hj)⟩⟩,
      fun j hj => ⟨rfl, rfl, .start (c j) _ q zero.to_slice G zero _ _ firmG (manned firmG (M j hj).2.1 (H j hj).2.2.2) lq (h0 j hj)⟩⟩
  have t1 := t0.reply d1 (fun j hj => ⟨by rw [at_rank _ hj]; exact take_root (M j hj) lr, empty _ j⟩) fun _ => ⟨rfl, rfl⟩
  have t2 := t1.send (m := e1) (fun j hj => ⟨by rw [(same j hj).1]; exact send_entry (M j hj), empty _ j⟩) fun _ => ⟨rfl, rfl⟩
  have t3 := t2.reply d2 (fun j hj => ⟨by rw [at_rank _ hj]; exact h1 j hj, ((j1 j hj).1 _).covers (M j hj) (.inl rfl)⟩) fun _ => ⟨rfl, rfl⟩
  have cv j hj := ((j1 j hj).1 (e 4)).give.covers (M j hj) (.inl rfl)
  have t4 := t3.gifts (y := fun j => (st j (k j) (c j) id key id .Ready 0 (m1 j) [] .Working [id] [e0 j] [] none).toParty.give 1 ((m1 j).points 0))
    fun j hj => ⟨by
      obtain ⟨s, S⟩ := Gap.typed W A L (inv W A L (H j hj).1 (beside (t3.2 j hj).2.2)).1 rfl
      obtain ⟨a, ea⟩ := (base_is (aes := aes) (k := k j) (id := id)).1
      have ea : (m1 j).points 0 = .k [a] := by simp [((j1 j hj).1 .none).1, pts, ea]
      exact .give 1 .Bit 1 _ _ (by simp [Party.MayGive, IsWire, Party.Until, st, c7, one, sizes])
        (by simpa [st, c7, one] using S.points.2 0 (by rw [S.points.1]; simp [st, sizes])) (by simp [ea, Vec.There]) (by simp [ea]),
      cv j hj, rfl, rfl, rfl⟩
  exact t4.send (fun j hj => ⟨h2 j hj, cv j hj⟩) fun _ => ⟨rfl, rfl⟩
/-- Round 1, and the commits e of the check. -/
theorem commits : ∃ id key u, ∃ D : Desk, ∃ (m e : ℕ → _) (sent : ℕ → List Bytes), id.length = 64 ∧ D.g.length = 64 ∧ D.next = some 2 ∧ D.views = [id, D.g] ∧
    (∀ i < 5, (u i).There) ∧ (∀ j < 4, At aes (k j) id (u 4) [2] u (m j) ∧ (∃ a, IsEntry a (e j)) ∧ (sent j).length = 3) ∧
    Play aes k (table aes k id u) (fun j => st j (k j) (c j) id key D.g .Sent 1 (m j) [] .Working [id, D.g] (sent j) []
      (some ⟨tallyName id 0 0, D.g, e j, none, false⟩)) D (some fun j => commitOf (tallyName id 0 0) D.g j (e j)) := by
  have M j (hj : j < 4) := (H j hj).2.1
  obtain ⟨id, key, D2, m1, own, e0, o1, li, n2, j1, first⟩ := joins W A L O H
  obtain ⟨r1, D3, d3, n3, rd⟩ := (first noVecs).answers W A L H n2 fun _ => ⟨rfl, by simp [st, Member.now]⟩
  let e (p : ℕ) := if p < 5 then (decode (step G p).ring (step G p).count.val (Desk.shownAt G ((listed (preparers G)).map o1) 1 p)).getD .none else .none
  have got j (hj : j < 4) i (hi : i < 5) : decode (step G i).ring (step G i).count.val (Desk.shownAt G ((listed (preparers G)).map o1) 1 i) = some (e i) ∧
      (st j (k j) (c j) id key id .Sent 0 (m1 j) (own j) .Working [id] ([e0 j] ++ [o1 j]) [] none).openedAt r1[j]! i = some (e i, .none) := by
    obtain ⟨u, a, b⟩ := (rd j hj).2 i hi
    rw [b]
    simp [e, hi, a]
  choose! g1 l1 h3 using fun j (hj : j < 4) => take1 (aes := aes) (M j hj) (rd j hj).1 fun i hi => (got j hj i hi).2
  have a4 : ∃ a, e 4 = .k [a] := by
    obtain ⟨⟨a, b⟩, -⟩ := (kitB firmG.terms).values.1 (⟨_, by simpa [c2, keptStep] using (got 0 (by decide) 4 (by decide)).1⟩ : Values .Bit 1 (e 4))
    obtain ⟨u, c⟩ := List.length_eq_one_iff.1 b
    exact ⟨u, c ▸ a⟩
  have is j hj := (j1 j hj (e 4)).after fun u h => if_neg h
  choose! e2 hd en h4 using fun j (hj : j < 4) => send2 (aes := aes) (c := c j) (id := id) (key := key) (g := g1 j) (views := [id] ++ [g1 j])
    (sent := [e0 j] ++ [o1 j]) (own := own j) (M j hj) (is j hj) a4
  have t5 := ((first e).reply d3 (fun j hj => ⟨h3 j hj, (is j hj).covers (M j hj) (.inr rfl)⟩) fun _ => ⟨rfl, rfl⟩)
  have ev j (hj : j < 4) : D3.g = g1 j ∧ Pair.seen D3 = [id] ++ [g1 j] :=
    ((inv W A L (H j hj).1 (beside (t5.2 j hj).2.2)).2.2.working (by simp [st, Member.now])).1.2
  refine ⟨id, key, e, D3, _, e2, fun j => [e0 j] ++ [o1 j] ++ [commitOf (tallyName id 0 0) D3.g j (e2 j)], li, (ev 0 (by decide)).1 ▸ l1 0 (by decide), n3, ?_,
    fun i hi => decode_there firmG (sizes.2.2.1 ▸ hi) (got 0 (by decide) i hi).1, fun j hj => ⟨(is j hj).blind (hd j), en j hj, rfl⟩,
    t5.send (fun j hj => ⟨by rw [(ev j hj).1]; exact h4 j hj, ((is j hj).blind _).covers (M j hj) (.inr rfl)⟩) fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨a, b⟩ := ev 0 (by decide)
  unfold Pair.seen at b
  split at b
  · simp at b
  · rw [b, a]; rfl
end

end Refine.SeedEngineFirm.Met.Last
