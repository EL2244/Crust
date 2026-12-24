import Refine.SeedEngineFirm.Statement.MetWhole
import Refine.SeedEngineFirm.Witness.Whole.Party
import Refine.SeedEngineFirm.Proof.Honest.Whole
import Refine.SeedEngine.Witness.Run
/-! # Four holders play a batch from Join to the reveal of its check -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Whole
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Fit
open Met.Plans Honest Honest.Whole
open Met.Plays hiding st Mine
open seed_engine.firm.crew (Crew)
variable {aes : Cipher} {k : ℕ → keys.Keys} {x : ℕ → Member} {D : Desk} {m : ℕ → Bytes}

theorem mem15 {j : ℕ} : j ∈ members (preparers B) ↔ j < 4 := by rw [b1.2.2.2.2.2.1, m15]; simp; omega
theorem keys_exist : ∃ setup seed k, ∃ c : ℕ → Crew, OneSetup B.terms setup seed (preparers B) k ∧ ∀ j < 4, Either (k j) ∧ Mine (k j) j ∧
    (k j).«name» = (k 0).«name» ∧ IsCrew (k j) (bytes zero.val) 15 (c j) := by
  choose k hk using fun j : Fin 4 => Keys.exists_holder (j := j) valid (by simp [Plans.four])
  choose c hc using fun j : Fin 4 => Keys.exists_crew (k := k j) (P := 15) ((hk j).2.1 ▸ ⟨valid, rfl, rfl, by simp [Plans.four], by simp [Plans.four, m15]⟩) zero
  let i (j : ℕ) : Fin 4 := ⟨j % 4, Nat.mod_lt _ (by decide)⟩
  have e j (hj : j < 4) : (i j).val = j := Nat.mod_eq_of_lt hj
  refine ⟨.replicate 64 0, le 32, fun j => k (i j), fun j => c (i j), ⟨firmB.toFramed.preparers_lt, fun j hj => ?_⟩, fun j hj =>
    ⟨Keys.either_of (hk _).1, ⟨(hk _).2.2.1.trans (e j hj), (hk _).2.1, (hk _).1.plain, hj⟩, Aeneas.Std.Array.ext _ _ (by
      rw [← unbytes_bytes (k (i j)).«name».val, (hk _).2.2.2.1, ← (hk (i 0)).2.2.2.1, unbytes_bytes]), (hc _).1⟩⟩
  exact ⟨⟨keysServe_holds.1 _ (Keys.either_of (hk _).1), (hk _).1.sets⟩, (hk _).2.1, (hk _).2.2.1.trans (e j (mem15.1 hj)), (hk _).2.2.2⟩
theorem sited : Sited B := by
  refine ⟨by simp [B, A6, vec_val], by simp [b4, T, nats, vec_val], ?_⟩
  simp only [b4, List.mem_singleton, forall_eq, T]
  refine ⟨by simp [vec_val], fun l hl a b G H i n ha hb ea eb => ?_⟩
  have one {a} (h : some a ∈ l) : a = word 3 := by rcases List.mem_pair.1 hl with rfl | rfl <;> simp [vec_val] at h; exact h
  rw [one ha] at ea
  rw [one hb, ea] at eb
  cases eb
  exact ⟨rfl, rfl⟩
/-- The coordinator answers a round with no reveal, and each party reads its reply. -/
theorem answers (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) {T r} (K : Keys k B) (h : Together aes k T B x D (some m))
    (d : ∀ j < 4, (x j).done + 1 = r ∧ (x j).now = .Working) (no : revealIn B r = none) : ∃ replies D', answer B D ((listed (preparers B)).map m) [] = (.ok replies, D') ∧
      ∀ j < 4, replies[rank (x j)]!.length = repliedFirm B r j ∧ ∀ i (hi : i < (places B r).length), let p := (places B r)[i]
        ∃ e, decode (step B p).ring (step B p).count.val (Desk.shownAt B ((listed (preparers B)).map m) r p) = some e ∧
          (x j).openedAt replies[rank (x j)]! i = some (e, .none) := by
  obtain ⟨C, S, h⟩ := stands W A L h K
  have I j (hj : j ∈ members (preparers B)) : Pair.InRound (x j) D (m j) := by
    obtain ⟨-, -, -, p⟩ := inv W A L (K.2 j hj) (S j hj)
    have n := (d j (mem15.1 hj)).2
    cases p with
    | round q => exact q
    | _ => simp_all
  obtain ⟨n, e, -⟩ := h.resolve_left fun q => nomatch (d 0 (by decide)).2.symm.trans (q.2 0 (mem15.2 (by decide)))
  have := (I 0 (mem15.2 (by decide))).even.1 _ e
  obtain ⟨u, o, q⟩ := desk_round (r := r) firmB (fun j hj => ⟨(C.good hj).1, (Proof.safeFirm_holds W X aes A L _ (C.each j hj).1).2.1.elim fun _ => Pair.logs_of,
    (C.each j hj).2.1, (C.each j hj).2.2, (d j (mem15.1 hj)).1, I j hj⟩) (by rw [e, this, (d 0 (by decide)).1]) (b := []) (b4.2.2.2.2 r).symm
  rw [Proof.Desk.ending, no] at q
  refine ⟨_, _, q, fun j hj => ?_⟩
  have hj := mem15.2 hj
  obtain ⟨-, p, me⟩ := C.each j hj
  obtain ⟨a, b, -⟩ := reply_reads (C.good hj).1 (I j hj) (rank_at (m := m) (C.good hj).1 p me) (by rw [p]; exact q)
  rw [p, (d j (mem15.1 hj)).1] at a b
  rw [me] at a
  exact ⟨a, b⟩
theorem rank_is {x : Member} {j} (p : x.plan = B) (e : x.me = j) (hj : j < 4) (f : ℕ → Bytes) : ((listed (preparers B)).map f)[rank x]! = f j := by
  rw [rank, p, e, b1.2.2.2.2.2.1, l15]
  interval_cases j <;> rfl
/-- The table: the points after Join, the kept wire and the blind, and the replies of round 1. -/
def table (aes : Cipher) (k : ℕ → keys.Keys) (id : Bytes) (e v : ℕ → Vec) : Table :=
  ⟨fun j w => if w = 2 then (drawn1 aes (k j) id 1).add (e 4) else if w = 3 then drawnFor aes (k j) id B 3 else drawn1 aes (k j) id w,
    fun w => if w = 2 then (v 1).add (e 4) else v w, e, fun _ => .none⟩
/-- The memory after round 1. -/
def after1 (e : ℕ → Vec) (m : Mem) : Mem := shows B 4 (e 4) (shows B 3 (e 3) (shows B 2 (e 2) (shows B 1 (e 1) (shows B 0 (e 0) m))))
def After (aes : Cipher) (k : keys.Keys) (id : Bytes) (e : ℕ → Vec) (m : Mem) : Prop :=
  m.points = Function.update (Function.update (drawn1 aes k id) 1 .none) 2 ((drawn1 aes k id 1).add (e 4)) ∧ m.publics = e ∧ m.stars = []
theorem after1_is {k id j m e} (h : Joined aes k id j m) (he : ∀ u, ¬ u < 5 → e u = .none) : After aes k id e (after1 e m) := by
  obtain ⟨a, b, -, s⟩ := h
  refine ⟨by simp [after1, shows, b1, b2, noteStep, keptStep, word_val, vec_val, a], funext fun u => ?_, by simp [after1, shows, b2, noteStep, keptStep, vec_val, s]⟩
  by_cases lt : u < 5
  · interval_cases u <;> simp [after1, shows, b2, noteStep, keptStep, word_val, vec_val, put]
  · simp [after1, shows, b2, noteStep, keptStep, word_val, vec_val, put, he u lt, b, show u ≠ 0 by omega, show u ≠ 1 by omega,
      show u ≠ 2 by omega, show u ≠ 3 by omega, show u ≠ 4 by omega]
theorem covers {id e v j m} (h : After aes (k j) id e m) : Within m (pointsOf (table aes k id e v) j) ∧
    ∀ hd, Within { Batch.drawn aes B (k j) .Blind id m with handed := hd } (pointsOf (table aes k id e v) j) := by
  have cv : Within m (pointsOf (table aes k id e v) j) := ⟨fun w t => by
    rw [h.1] at t ⊢
    by_cases c2 : w = 2
    · subst c2; rw [Function.update_self]; rfl
    rw [Function.update_of_ne c2] at t ⊢
    have c1 : w ≠ 1 := fun c => t (c ▸ Function.update_self ..)
    rw [Function.update_of_ne c1] at t ⊢
    exact (if_neg c2).trans (if_neg fun c : w = 3 => t (c ▸ drawn1_is.2.2.2)), fun u _ => (congrFun h.2.1 u).symm⟩
  refine ⟨cv, fun hd => ⟨fun w t => ?_, cv.2⟩⟩
  by_cases c : w = 3
  · subst c
    exact (drawn_eq (D := fun r => (region B r).stream = .Blind) (m := m) b7.2.2.2.2.2.1 (by simp [b7, word_val])).symm
  have q : (Batch.drawn aes B (k j) .Blind id m).points w = m.points w := by
    by_cases lt : w < 4
    · interval_cases w <;> first | exact (c rfl).elim | simp [Batch.drawn, drawnOn, b7, word_val]
    · refine drawn_other fun G i a s => ?_
      rw [show node B w = default from getElem!_neg _ _ (by rw [b1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact lt)] at a
      rcases a with a | a <;> cases a
      exact nomatch b7.2.2.2.2.2.2.1.symm.trans s
  exact (cv.1 w (q ▸ t)).trans q.symm
theorem drawn1_eq {k id} : drawn1 aes k id 0 = drawnFor aes k id B 0 ∧ drawn1 aes k id 1 = drawnFor aes k id B 1 := by
  simp [drawn1, drawnFor, Batch.drawn, drawnOn, b7, word_val]

section
variable (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) {setup seed} {c : ℕ → Crew} (O : OneSetup B.terms setup seed (preparers B) k)
  (H : ∀ j < 4, Either (k j) ∧ Mine (k j) j ∧ (k j).«name» = (k 0).«name» ∧ IsCrew (k j) (bytes zero.val) 15 (c j))
include O H
/-- Join, and the messages of round 1. -/
theorem joins (aes : Cipher) : ∃ id key D, ∃ (m own e o : ℕ → _), (∀ j ∈ members (preparers B), Joined aes (k j) id j (m j)) ∧ ∀ u v,
    Together aes k (table aes k id u v) B (fun j => st j (k j) (c j) id key id .Sent 0 (m j) (own j) .Working [id] ([e j] ++ [o j]) none) D (some o) := by
  have M j (hj : j ∈ members (preparers B)) := (H j (mem15.1 hj)).2.1
  have U {j} : j ∈ listed (preparers B) ↔ j ∈ members (preparers B) := by rw [← listed_toFinset, List.mem_toFinset]
  have : Nonempty Mem := ⟨nothing⟩
  let q := asked zero (k 0).«name»
  obtain ⟨id, hid⟩ : ∃ id, id = firmName q (bytes zero.to_slice.val) := ⟨_, rfl⟩
  let key := ((bytes zero.val).take 32, (bytes zero.val).drop 32)
  let label := tallyName id 0 joinNo
  choose! e0 ne h0 using fun j (hj : j ∈ members (preparers B)) =>
    starts (aes := aes) (M j hj) zero (H j (mem15.1 hj)).2.2.2 (bytes zero.to_slice.val) (bytes zero.val)
  replace h0 j (hj : j ∈ members (preparers B)) : Member.start aes (k j) (c j) ⟨zero, (k j).«name», zero, none⟩ q (bytes zero.to_slice.val) B (bytes zero.val) =
      .ok (st j (k j) (c j) id key id .Joined 0 nothing [] .Joining [id] [[]] (some ⟨label, id, e0 j, none, false⟩), commitOf label id j (e0 j)) := by
    have := h0 j hj
    dsimp only at this
    rwa [show asked zero (k j).«name» = q by rw [(H j (mem15.1 hj)).2.2.1], ← hid] at this
  obtain ⟨root, D1, y, e1, lists, D2, d1, s1, d2, -, -, pass⟩ := Proof.joinPasses aes B setup seed k c _ q _ _ _ _ firmB O fun j hj => h0 j (U.1 hj)
  rw [← hid] at d1
  have lr : root.length = 64 := by
    by_contra n
    obtain ⟨z, a, -⟩ := s1 0 (U.2 (mem15.2 (by decide)))
    simp [Member.take, st, Party.On, (M 0 (mem15.2 (by decide))).on, Member.now, Member.joining, Member.takeRoot, n, Member.ends, pure, Except.pure,
      Functor.map, Except.map] at a
  have same j (hj : j ∈ members (preparers B)) : e1 j = e0 j ∧ y j = st j (k j) (c j) id key id .Joined 0 nothing [] .Joining [id] [e0 j]
      (some ⟨label, id, e0 j, some root, true⟩) := by
    obtain ⟨z, a, b⟩ := s1 j (U.2 hj)
    cases (take_root (M j hj) lr).symm.trans a
    simpa [eq_comm] using (send_entry (M j hj)).symm.trans b
  choose! m1 j1 h1 using fun j (hj : j ∈ members (preparers B)) => take_list (aes := aes) (M j hj) (ne j hj) ((same j hj).2 ▸ pass j (U.2 hj))
  choose! o1 own h2 using fun j (hj : j ∈ members (preparers B)) =>
    send1 (c := c j) (key := key) (g := id) (views := [id]) (sent := [e0 j]) (M j hj) (j1 j hj)
  have empty (T : Table) j : Within nothing (pointsOf T j) := ⟨fun _ t => (t rfl).elim, fun _ t => (t rfl).elim⟩
  refine ⟨id, key, D2, m1, own, e0, o1, j1, fun e v => ?_⟩
  have cv j (hj : j ∈ members (preparers B)) : Within (m1 j) (pointsOf (table aes k id e v) j) := ⟨fun w t => by
    rw [(j1 j hj).1] at t ⊢
    exact (if_neg fun c : w = 2 => t (c ▸ drawn1_is.2.2.1)).trans (if_neg fun c : w = 3 => t (c ▸ drawn1_is.2.2.2)), fun u t => (t ((j1 j hj).2.1 u)).elim⟩
  have t0 := Together.start (aes := aes) (T := table aes k id e v) B c _ q zero.to_slice (fun _ => zero) _ _ firmB (by simp [q, asked, vec_val])
    fun j hj => ⟨(H j (mem15.1 hj)).2.2.2, h0 j hj⟩
  rw [← hid] at t0
  have t1 := Together.reply _ _ _ _ [] _ _ _ t0 ((if_pos rfl).trans d1) fun j hj =>
    ⟨by rw [rank_is (j := j) rfl rfl (mem15.1 hj)]; exact take_root (M j hj) lr, empty _ j⟩
  have t2 := Together.send _ _ _ e1 _ t1 fun j hj => ⟨by rw [(same j hj).1]; exact send_entry (M j hj), empty _ j⟩
  have t3 := Together.reply _ _ _ _ [] _ _ _ t2 ((if_pos rfl).trans d2) fun j hj => ⟨by rw [rank_is (j := j) rfl rfl (mem15.1 hj)]; exact h1 j hj, cv j hj⟩
  exact .send _ _ _ _ _ t3 fun j hj => ⟨h2 j hj, cv j hj⟩
include W A L
/-- The three rounds, up to the reveal. -/
theorem plays : ∃ id e, Values .Bit 1 (e 4) ∧ ∀ v, ∃ x D m, (∀ j, (x j).done = 2) ∧ Together aes k (table aes k id e v) B x D (some m) := by
  have K : Keys k B := ⟨⟨_, _, O⟩, fun j hj => (H j (mem15.1 hj)).1⟩
  have M j (hj : j ∈ members (preparers B)) := (H j (mem15.1 hj)).2.1
  obtain ⟨id, key, D2, m1, own, e0, o1, j1, first⟩ := joins O H aes
  obtain ⟨r1, D3, d3, rd⟩ := answers W A L K (first noVecs noVecs) (r := 1) (fun _ _ => ⟨rfl, by simp [st, Member.now]⟩) (by simp [b5])
  let e (p : ℕ) := if p < 5 then (decode (step B p).ring (step B p).count.val (Desk.shownAt B ((listed (preparers B)).map o1) 1 p)).getD .none else .none
  have got i (hi : i < 5) : decode (step B i).ring (step B i).count.val (Desk.shownAt B ((listed (preparers B)).map o1) 1 i) = some (e i) ∧
      ∀ j < 4, (st j (k j) (c j) id key id .Sent 0 (m1 j) (own j) .Working [id] ([e0 j] ++ [o1 j]) none).openedAt r1[rank (st j (k j) (c j) id key id .Sent 0
        (m1 j) (own j) .Working [id] ([e0 j] ++ [o1 j]) none)]! i = some (e i, .none) := by
    have one j hj := (rd j hj).2 i (by rw [b1.2.1]; exact hi)
    have p : (places B 1)[i]'(by rw [b1.2.1]; exact hi) = i := by simp only [b1.2.1]; interval_cases i <;> rfl
    simp only [p] at one
    obtain ⟨u, a, -⟩ := one 0 (by decide)
    refine ⟨by simp [e, hi, a], fun j hj => ?_⟩
    obtain ⟨u, a, b⟩ := one j hj
    rw [b]
    simp [e, hi, a]
  choose! g1 h3 using fun j (hj : j ∈ members (preparers B)) => take1 (aes := aes) (M j hj) (rd j (mem15.1 hj)).1 fun i hi => (got i hi).2 j (mem15.1 hj)
  have v4 : Values .Bit 1 (e 4) := ⟨_, by simpa [b2, keptStep] using (got 4 (by decide)).1⟩
  obtain ⟨a4, ea⟩ : ∃ a, e 4 = .k [a] := by
    obtain ⟨⟨a, b⟩, -⟩ := (kitB firmB.terms).values.1 v4
    obtain ⟨u, c⟩ := List.length_eq_one_iff.1 b
    exact ⟨u, c ▸ a⟩
  have there i (hi : i < 5) : (e i).There := decode_there firmB (by rw [b1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hi) (got i hi).1
  let m2 (j : ℕ) := after1 e (m1 j)
  have is j hj := after1_is (e := e) (j1 j hj) fun u h => if_neg h
  have op j (hj : j ∈ members (preparers B)) : Opened (m2 j) := by
    obtain ⟨⟨a, p0⟩, ⟨b, p1⟩, -⟩ := drawn1_is (aes := aes) (k := k j) (id := id)
    obtain ⟨i1, i2, i3⟩ := is j hj
    exact ⟨by simp [m2, i1, p0, Vec.There], by simp [m2, i1, p1, ea, Vec.add, Vec.There], fun u hu => by rw [i2]; exact there u hu, i3⟩
  choose! o2 e2 hd h4 using fun j (hj : j ∈ members (preparers B)) => send2 (aes := aes) (c := c j) (id := id) (key := key) (g := g1 j) (views := [id] ++ [g1 j])
    (sent := [e0 j] ++ [o1 j]) (own := own j) (M j hj) (op j hj)
  refine ⟨id, e, v4, fun v => ?_⟩
  have cv2 j hj := (covers (k := k) (v := v) (is j hj)).1
  have cv3 j hj := (covers (k := k) (v := v) (is j hj)).2 (hd j)
  have t5 := Together.send _ _ _ _ _ (Together.reply _ _ _ _ [] _ _ _ (first e v) d3 fun j hj => ⟨h3 j hj, cv2 j hj⟩) fun j hj => ⟨h4 j hj, cv3 j hj⟩
  obtain ⟨r2, D4, d4, rd2⟩ := answers W A L K t5 (r := 2) (fun _ _ => ⟨rfl, by simp [st, Member.now]⟩) (by simp [b5])
  choose! g2 h5 using fun j (hj : j ∈ members (preparers B)) => take2 (aes := aes) (c := c j) (id := id) (key := key) (g := g1 j)
    (m := { Batch.drawn aes B (k j) .Blind id (m2 j) with handed := hd j }) (views := [id] ++ [g1 j]) (sent := [e0 j] ++ [o1 j] ++ [o2 j])
    (label := tallyName id 0 0) (e := e2 j) (M j hj) ((rd2 j (mem15.1 hj)).1.trans (by simp [repliedFirm, repliedTo, b1, b4, b6]))
  have t7 := Together.send _ _ _ e2 _ (Together.reply _ _ _ _ [] _ _ _ t5 d4 fun j hj => ⟨h5 j hj, cv3 j hj⟩) fun j hj =>
    ⟨send3 (M j hj) (by exact (is j hj).2.2), cv3 j hj⟩
  exact ⟨_, _, _, by exact fun _ => rfl, t7⟩
end

theorem wholeMet : WholeMet := fun W => by
  obtain ⟨setup, seed, k, c, O, H⟩ := keys_exist
  obtain ⟨X, A, L⟩ : Lawful default := Witness.aligned _
  generalize (default : Cipher) = aes at A
  have E j (hj : j ∈ members (preparers B)) := (H j (mem15.1 hj)).1
  obtain ⟨id, e, v4, play⟩ := plays W A L O H
  let v (w : ℕ) := allPieces aes B.terms setup seed id (region B w) .Bit 1 0
  obtain ⟨x, D, m, done, t7⟩ := play v
  have slots : (node B 0).slot.val = 0 ∧ (node B 1).slot.val = 0 ∧ (node B 2).ring = .Bit ∧ (node B 2).count.val = 1 := by simp [B, A6, node, vec_val]
  have n4 := b1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have s0 : Shared B .Bit 1 0 (preparers B) B.terms.f.val ((table aes k id e v).points · 0) (v 0) := by
    simpa [b7, slots, word_val] using drawn_shared (aes := aes) (rid := id) (y := ((table aes k id e v).points · 0)) firmB O (by omega) b7.2.2.1 fun j _ =>
      drawn1_eq.1
  have s1 : Shared B .Bit 1 0 (preparers B) B.terms.f.val ((table aes k id e v).points · 1) (v 1) := by
    simpa [b7, slots, word_val] using drawn_shared (aes := aes) (rid := id) (y := ((table aes k id e v).points · 1)) firmB O (by omega) b7.2.2.2.1 fun j _ =>
      drawn1_eq.2
  have kit := kitB firmB.terms
  have s2 : Shared B .Bit 1 0 (preparers B) B.terms.f.val ((table aes k id e v).points · 2) ((v 1).add (e 4)) :=
    kit.unlaned (kit.plus (kit.laned one_pos s1) (kit.laned one_pos (kit.shared v4 (fun j _ => ⟨(kit.values.1 v4).1.1, (kit.values.1 v4).1.2, fun a ha => by
      obtain ⟨b, rfl⟩ := (kit.values.1 v4).2 a ha
      exact Lies.bit firmB.toFramed.degree b⟩) fun _ _ => .const ..)))
  have steps s (hs : s ∈ B.steps.val) : s.form = none ∨ s = keptStep := by
    obtain ⟨p, hp, rfl⟩ := Batch.Proof.Safe.exists_step hs
    rw [b1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp
    interval_cases p <;> simp [b2, noteStep]
  have backs s (hs : s ∈ B.steps.val) : Backs (table aes k id e v) B s := by
    rcases steps s hs with q | rfl
    · simp [Backs, q]
    · simp [Backs, keptStep, square, reads, formWires, starWires, dotWires, nats, vec_val, word_val, SharedIn, b7, decoded]
      exact ⟨s1, s0⟩
  have kept : keptStep ∈ B.steps.val := b2.2.2.2.2 ▸ Batch.Proof.Safe.step_mem (by rw [b1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
  have rp : Repeats (line B 0) keptStep := by simp [Repeats, Build.Rowed, b7, keptStep]
  have past j (_ : j ∈ members (preparers B)) : keptStep.round.val ≤ (x j).done := by simp [keptStep, word_val, done]
  have sh := Proof.repliesShow W X aes A L B setup seed k _ _ _ _ O E t7 backs _ kept rfl past
  have out : ∀ o ∈ keptStep.out, SharedIn (table aes k id e v) B keptStep.slot.val o.val := by
    simp [keptStep, word_val, SharedIn, slots]
    exact s2
  have order : Slots.order T = [0] := by simp [Slots.order, T, nats, vec_val, word_val]
  have tal : tally ∈ tallies B := by simp [b4]
  have test : T ∈ tally.tests.val := by simp [b4]
  have hold := Proof.placeRows W X aes A L B setup seed k _ _ _ _ O E sited t7 _ tal _ test T fun i hi => ⟨hi, by
    obtain rfl : i = 0 := by simpa [order] using hi
    exact ⟨_, kept, rp, past, backs _ kept, sh, out⟩⟩
  refine ⟨aes, B, setup, seed, k, _, _, _, _, 3, 0, ⟨X, A, L⟩, finishedB, O, E, sited, t7, fun j _ => by rw [done], by simp [b5], fun i hi => ?_, backs,
    _, tal, _, test, 0, by simp [order], by simp [Slots.Multiplies, b7, square, vec_val], _, kept, rp, past, sh, out⟩
  obtain rfl : i = 0 := by simpa [b5] using hi
  rw [b5.2.1]
  refine ⟨⟨fun i hi => ?_, by simp [T, vec_val]⟩, hold, fun _ => 0, by simp [T, vec_val]⟩
  obtain rfl : i = 0 := by simpa [order] using hi
  have wire {w v'} (s : Shared B .Bit 1 0 (preparers B) B.terms.f.val ((table aes k id e v).points · w) v') (c : (node B w).count.val = 1)
      (ev : (table aes k id e v).values w = v') : WireOn fieldK (pointE (deg B)) (slotE B.terms) B T (fun j => (pointsOf (table aes k id e v) j).points)
        (table aes k id e v).mem (line B 0) 0 w := by
    have has := (kit.values.1 s.1).1
    have ks (u : Vec) : lanesIn fieldK (line B 0) u = u.ks := ite_self _
    simp only [WireOn, ks, Table.mem, ev, c]
    exact ⟨has.2, _, ⟨fun j hj => (s.2.2.1 j hj).trans has.2.symm, (Round.lensK firmB.terms (.inr rfl)).curve has s⟩, fun _ _ => rfl⟩
  simp only [b7.1]
  rw [← b7.1]
  simp [b7.1, rowWires, reads, formWires, starWires, square, nats, vec_val, word_val]
  rw [← square, ← b7.1]
  exact ⟨wire s0 b7.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl, wire s2 slots.2.2.2 rfl⟩

end Refine.SeedEngineFirm.Met.Whole
namespace Refine.SeedEngineFirm.Proof
theorem wholeMet : Met.WholeMet := Met.Whole.wholeMet
end Refine.SeedEngineFirm.Proof
