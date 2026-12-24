import Refine.SeedEngineFirm.Witness.Last.Passes
import Refine.SeedEngineFirm.Witness.Last.Ends
/-! # Holder 3 commits to a false entry, and the others open the batch and answer the first question -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Last
open Aeneas Aeneas.Std Aeneas.Std.WP seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest Dispute
open Met.Plays (noteStep bundle1 m15 nothing IsEntry digest_length)
open Met.Whole (Mine zero asked)
open seed_engine.firm.crew (Crew)
variable {aes : Cipher} {k : ℕ → keys.Keys} {id setup g g' : Bytes} {seed : ℕ → Bytes} {u : ℕ → Vec} {D : Desk} {c : ℕ → Crew}

/-! ## The tally fails -/
theorem m7 : members 7 = {0, 1, 2} := by decide
theorem mem7 {j : ℕ} : j ∈ members 7 ↔ j < 3 := by rw [m7]; simp; omega
theorem desk3 {e : ℕ → Bytes} {a : ℕ → K} (n : D.next = some 3) (v : D.views = [id, g, g'])
    (t : D.commits = (listed (preparers G)).map fun j => commitOf (tallyName id 0 0) g j (e j)) (h : ∀ j < 4, IsEntry (a j) (e j))
    (ne : a 0 + a 1 + a 2 + a 3 ≠ 0) : ∃ lists D', coordinateFirm G D ((listed (preparers G)).map e) = (.ok lists, D') ∧ D'.passed = some false ∧
      D'.views.length = 4 ∧ ∀ j < 4, lists[j]!.length = 192 := by
  have h0 := (h 0 (by decide)).reads
  have h1 := (h 1 (by decide)).reads
  have h2 := (h 2 (by decide)).reads
  have h3 := (h 3 (by decide)).reads
  simp [coordinateFirm, n, v, t, Desk.round, Desk.listed, Desk.naming, c1, c3, c4, c5, c6, l15, holder, sentFirm, loadAt, h0, h1, h2, h3, Desk.others,
    List.range_succ, Cancel, Vec.add, Vec.zero, ne, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]
/-- Holder j takes the reply to its message. -/
theorem hears (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) {k T j out M replies D' o b} {x y : Member} (E : Either k) (hj : j < 4)
    (N : Noted aes k T noVecs x D (some out)) (p : x.plan = G) (q : x.me = j) (mine : M[j]! = out) (a : coordinateFirm G D M = (.ok replies, D'))
    (hb : replies[j]! = b) (t : x.take aes k b = .ok (o, y)) (cv : T.Covers j y.mem) :
    Noted aes k T noVecs y D' none ∧ (x.now = .Working → ∀ c ∈ revealIn G (x.done + 1), y.passed[c]? = D'.passed) := by
  subst hb
  rw [← rank_is p q hj] at mine t
  rw [← p] at a ⊢
  exact ⟨.reply _ _ _ _ [] _ _ (o, y) N mine ((if_pos rfl).trans a) t (q ▸ cv),
    fun n => (((Proof.partyFollows W X aes A L _ _ _ _ _ [] _ _ E (beside N) mine ((if_pos rfl).trans a)).1 _ t).2 n).2.2⟩
/-- Holders 0 to 2 stand beside the coordinator after the failed tally. -/
theorem fall (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (O : OneSetup G.terms setup seed (preparers G) k)
    (H : ∀ j < 4, Either (k j) ∧ Mine (k j) j ∧ (k j).«name» = (k 0).«name» ∧ IsCrew (k j) (bytes zero.val) 15 (c j)) :
    ∃ id key g u views, ∃ E : Desk, ∃ (m : ℕ → Mem) (sent : ℕ → List Bytes), (∀ i < 5, (u i).There) ∧ views.length = 4 ∧ (∀ v ∈ views, v.length = 64) ∧
      E.passed = some false ∧ E.views.length = 4 ∧ ∀ j < 3, At aes (k j) id (u 4) [2] u (m j) ∧ (sent j).getD 3 [] ≠ [] ∧
        Noted aes (k j) (table aes k id u) noVecs (st j (k j) (c j) id key g .Ready 3 (m j) [] .Closed views (sent j) [false] none) E none := by
  obtain ⟨id, key, u, D, m, e, sent, li, lg, n, v, th, h, -, play⟩ := commits W A L O H
  choose! a ha using fun j (hj : j < 4) => (h j hj).2.1
  let a' (j : ℕ) := if j < 3 then a j else a 0 + a 1 + a 2 + 1
  let e' (j : ℕ) := if j < 3 then e j else Search.entry (a' j)
  have he j (hj : j < 4) : IsEntry (a' j) (e' j) := by
    by_cases c : j < 3
    · simpa only [a', e', if_pos c] using ha j hj
    · simpa only [e', if_neg c] using Search.entry_is _
  have d2 := desk2 n v (fun j => commitOf (tallyName id 0 0) D.g j (e' j)) fun _ => digest_length ..
  dsimp only at d2
  generalize eD : Desk.mk .. = D4 at d2
  obtain ⟨lists, E, d3, no, lv, ll⟩ := desk3 (D := D4) (by rw [← eD]) (by rw [← eD]) (by rw [← eD]) he (by
    change a 0 + a 1 + a 2 + (a 0 + a 1 + a 2 + 1) ≠ 0
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    exact SeedEngine.Proof.unit_K.1 isUnit_one)
  let g2 := digest "seed-engine/chain" (le 2 2 ++ D.g)
  let g3 := digest "seed-engine/chain" (le 2 3 ++ g2)
  refine ⟨id, key, g3, u, [id, D.g] ++ [g2] ++ [g3], E, m, fun j => sent j ++ [e j], th, rfl, by simp [li, lg, g2, g3], no, lv,
    fun j hj => ⟨(h j (by omega)).1, ?_, ?_⟩⟩ <;> have h4 : j < 4 := by omega
  · rw [List.getD_append_right _ _ _ _ (h j h4).2.2.le, (h j h4).2.2]
    exact fun c => by simpa [show e j = [] from c] using (ha j h4).reads.1
  have M := (H j h4).2.1
  have cv := (h j h4).1.covers M (.inr rfl)
  have x1 := Noted.send _ _ _ _ (hears W A L (H j h4).1 h4 (play j h4).2.2 rfl rfl (by rw [at_rank _ h4]; simp [e', hj]) d2
    (at_rank _ h4) (take2 M (digest_length ..)) cv).1 (send3 M (h j h4).1.4) cv
  obtain ⟨o, good, t3⟩ := take3 (aes := aes) (c := c j) M (ll j h4)
  obtain ⟨N, f⟩ := hears W A L (H j h4).1 h4 x1 rfl rfl (by rw [at_rank _ h4]; simp [e', hj]) d3 rfl t3 cv
  obtain rfl : good = false := by simpa [st, no] using f (by simp [st, Member.now]) 0 (by simp [st, c5])
  exact N

/-! ## The duties of the callers -/
theorem small_one : small (deadK 4) 1 = 1 := by simp [small, deadK, inE, digits_one]
theorem masks : Dispute.maskOf G 0 = none ∧ Dispute.maskOf G 1 = none := by simp [Dispute.maskOf, given_is]
variable {v : View K}
theorem reads_hold {o : Own K} (p : v.P = G) (e : v.reads = reading) (one' : ∀ n, o.carried n = some 1) (same : v.x.points 1 = v.x.points 0) :
    ReadsHold (deadK 4) v o := by
  refine ⟨fun n _ => ⟨1, one' n, [1], rfl, by simp [deadK], small_one⟩, fun w hw g i S hS => ?_, nofun⟩
  rw [p] at hw g
  obtain rfl := only_given hw g
  simp [Dispute.sumOf, expand, p, e, c7, one, sizes, reading, IsWhole, small_one] at hS
  obtain ⟨rfl, -, -, rfl⟩ := hS
  simp [point, whole, Dispute.part, range', value, p, masks, one', same, c7, one, add_assoc, CharTwo.add_self_eq_zero]
theorem through_two (w : ℕ → K) (a b c : K) :
    (List.mapIdx (fun i j => w j * [a, b, c].getD i 0) (List.take (1 + 1) [0, 1, 2])).sum = w 0 * a + w 1 * b := by simp
theorem row_true {x : ℕ → Mem} (O : OneSetup G.terms setup seed (preparers G) k) (p : v.P = G)
    (h : ∀ j < 3, (x j).points 0 = (base aes (k j) id).points 0) : RowTrue (deadK 4) v 7 x 1 0 := by
  obtain ⟨b, eb⟩ := bit (aes := aes) (id := id) O
  have m3 : members 3 = {0, 1} := by decide
  have lt j (hj : j ∈ members 3) : j < G.terms.n.val := by simp [m3, c1, Plans.four] at hj ⊢; omega
  have c : Batch.OnCurve (pointE (deg G)) (slotE G.terms 0) 15 1 (fun j => ((base aes (k j) id).points 0).ks.getD 0 0)
      (((base aes (k 0) id).values 0).ks.getD 0 0) := (source O).2.2.2 0 one_pos
  have s := (c.subset (show members 3 ⊆ members 15 by simp [m3, m15])).interp (fun a ha b hb => apartE firmG.terms (lt a ha) (lt b hb)) (by simp [m3])
  have w : worth (deadK 4) v 7 x 0 0 0 = bitK b := by
    rw [m3, Finset.sum_pair (by decide), eb, c1.2.2.2.2.2.2.2.2.2.2.2.1] at s
    have q (j) : point (deadK 4) (v.of x j).toSeen 0 0 = ((x j).points 0).ks.getD 0 0 := by
      simp only [point, View.of, p, masks, c7, one, Dead.lane, IsWhole, if_false]
      rfl
    have f : G.terms.f.val = 1 := rfl
    simp only [worth, q, Dead.through, p, f, l7, List.map_cons, List.map_nil, h 0 (by decide), h 1 (by decide)]
    exact (through_two (fun j => (deadK 4).at' _ j _) ..).trans s
  simp +contextual [RowTrue, p, c1, c7, Plans.four, claimLine, bitForm, Dispute.reads, pairs, Dispute.linear, Dispute.partOf, PartIn, vec_val, word_val, Finset.sum_range_succ, w,
    square]

theorem unnamedMet : UnnamedMet := fun W => by
  obtain ⟨setup, seed, k, c, O, H⟩ := keys_exist
  obtain ⟨X, A, L⟩ : Lawful default := Witness.aligned _
  generalize (default : Cipher) = aes at A
  obtain ⟨id, key, g, u, views, E, m, sent, th, n, lv, no, le, h⟩ := fall W A L O H
  obtain ⟨vs, hv⟩ : ∃ s : Slice (Array U8 64#usize), s.val.map (bytes ·.val) = views := by
    have := @usize_big
    choose f hf using fun b : {b // b ∈ views} => Keys.exists_array 64#usize (lv b.1 b.2)
    exact ⟨.from (views.attach.map f) (by simp; omega), by simp [Function.comp_def, hf]⟩
  let y (j : ℕ) := st j (k j) (c j) id key g .Ready 3 (m j) [] .Closed views (sent j) [false] none
  let z (j : ℕ) : Member := { y j with phase := .Dead, key := Member.noKey, mem.values := fun _ => .none, asked := some 0 }
  have e j : (y j).openBatch = (.ok (), z j) := if_pos (by simp [y, st, c1, Member.now])
  let b : Seen := ⟨G, { nothing with publics := u }, id, Slots.view vs, reading, none⟩
  let d (j : ℕ) : Dying := ⟨z j, k j, bytes zero.val, vs, { b with x := (z j).mem }⟩
  let v := viewIn (deadK 4) b 0
  let said (j : ℕ) := answer (deadK 4) (v.of (fun j => (d j).x.mem) j) (ownIn (deadK 4) aes (d j) (fun _ => some 1) 0) (begin (deadK 4) v).2.ask
  have sub j (hj : j ∈ members 7) : j ∈ members (preparers G) := mem15.2 ((mem7.1 hj).trans (by decide))
  have t : v.t = T := by simp [v, b, View.t, viewIn, c4]
  have p : v.P = G := rfl
  let J : firm.dispute.Outer Unit := ⟨fun _ _ _ => .ok (vec [(.Lane (word 0) 0#usize, 1#u32), (.Carried 0#usize, 1#u32)], 1#u32)⟩
  have R : Rules b 3 := rules rfl rfl rfl le_rfl
  have ok : (begin (deadK 4) v).2.Ok (deadK 4) v :=
    ⟨by simp [begin, Dispute.put, ByRank, p, c1, l15, m15], by simp [begin, Dispute.put], by simp [begin, Dispute.put]⟩
  have bad : (deadK 4).takeAll [True, True, True] [] = none := by simp [Dead.takeAll, Dead.take, deadK, fieldK, Check.checkK, decode]
  obtain ⟨a, ea⟩ : ∃ a : ℕ → Bytes, ∀ j, said j = some (a j) := ⟨_, fun _ => rfl⟩
  have named log : ∃ V, (take (deadK 4) v (begin (deadK 4) v).2 log ⟨[], [], []⟩ setup 15 [said 0, said 1, said 2, some []]).1 = .named V ∧ V ≠ 0 := by
    simp only [ea]
    simp [take, begin, Dispute.put, p, t, facts, c1, m15, Plans.four, Dispute.start, Dispute.reading, List.reduceOption, naming]
    rw [if_neg (by simp [names, l15, List.zipIdx, List.filter_cons, bad]; split_ifs <;> simp)]
    exact ⟨_, rfl, by simp [names, l15, List.zipIdx, List.filter_cons, bad]; split_ifs <;> simp⟩
  obtain ⟨V, named, ne⟩ := named fun r j => (E.log.getD r []).getD j []
  refine ⟨aes, b, 7, d, E, table aes k id u, fun _ => noVecs, fun _ _ => some 1, _, setup, _, V, ⟨X, A, L⟩, ⟨0, by simp [m7], mixed⟩, readsBoth rfl rfl,
    by simp [m7], by simp [b, c1, m15], c5.1, ⟨firmG, ⟨ownWires, by simp [b, OwnLate, sizes], linesAt, ⟨G.lines.val, by simp [b, sizes]⟩, slotted, sited⟩,
      ⟨by simp [b, c1], by simp [b, Most, c1, m7, m15, Plans.four]; decide⟩, ⟨setup, seed, by simp [b, c1, Plans.four], fun j hj => O.2 j (sub j hj)⟩,
      ⟨no, le.trans (by simp [b, c1])⟩, ⟨Unit, J, (), fun w i hw _ g _ => ?_⟩, fun j hj => ?_⟩, ?_, fun j hj => ⟨(O.2 j (sub j hj)).2.2.2.1,
      reads_hold rfl rfl (fun _ => rfl) ?_, by simp [OwnTies, viewIn, b, sizes], fun i hi _ n hn => ?_⟩, .begin, ok, ⟨nofun, fun j hj => ?_⟩,
    named, ne⟩
  · simp [J, b, reading, only_given hw g, vec_val, word_val, atOf]
  · obtain ⟨a, s, N⟩ := h j (mem7.1 hj)
    obtain ⟨E, M, -, C⟩ := H j (mem15.1 (sub j hj))
    exact ⟨rfl, a.3, E, ⟨⟨rfl, rfl, rfl, hv, fun _ _ => rfl, rfl⟩, by rintro _ ⟨⟩; exact C, ⟨R.plan.2.2.2, nofun⟩, by simp [d, b, G, G8, vec_val],
      by simp [d, b, steps, keptLine, claimLine], R.reads⟩,
      ⟨rfl, by simp [d, z, y, st, Member.now], by simp [d, z, y, st, Party.On, on M], c1.1 ▸ s, fun i hi => a.3 ▸ th i (sizes.1 ▸ hi)⟩, y j, N, by rw [e]⟩
  · simp only [GivenFit, Fitted, b, c1, notLast, if_false, List.mem_singleton, forall_eq, c7, one]
    exact fun _ => ⟨_, Honest.Whole.shared_more (source O) (by simp [m7, m15]) le_rfl fun _ _ => rfl⟩
  · exact (congrFun (h j (mem7.1 hj)).1.1 1).trans (congrFun (h j (mem7.1 hj)).1.1 0).symm
  · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by simpa [b, sizes] using hi
    obtain rfl : n = 0 := by simpa [b, c7, claimLine] using hn
    exact row_true O rfl fun j hj => congrFun (h j hj).1.1 0
  · have := mem7.1 (Finset.mem_inter.1 hj).1
    exact ⟨a j, by interval_cases j <;> simp [b, c1, l15, ea], ea j⟩

end Refine.SeedEngineFirm.Met.Last
