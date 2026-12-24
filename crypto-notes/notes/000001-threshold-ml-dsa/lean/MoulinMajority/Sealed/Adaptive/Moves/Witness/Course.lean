import MoulinMajority.Sealed.Adaptive.Moves.Witness.Forms
import MoulinMajority.Sealed.Adaptive.Moves.Witness.ScriptKey
import MoulinMajority.Sealed.Adaptive.Moves.Witness.ScriptHand
import MoulinMajority.Sealed.Adaptive.Moves.Witness.CourseInner
import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Inner
import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Fields
/-! # The inner courses of the two runs -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Witness.KeyRuns (Sc)
open MoulinMajority.Linking (passAt)
variable {G : Setup}

/-! ## The values of a reply on both sides -/
section
variable (t : MoulinMajority.Task (G.static ∅)) (F : List (MoulinMajority.Field (G.static ∅))) (b : Party G → MoulinMajority.Message (G.static ∅)) (d : ℕ) (i j : Party G)
theorem up_sumOf : sumOf (F.map upField) (fun j => (b j).up) = MoulinMajority.Witness.KeyRuns.sumOf F b := by
  unfold sumOf MoulinMajority.Witness.KeyRuns.sumOf
  rw [List.findSome?_map]
  congr 2
  funext f; cases f <;> rfl
theorem up_listedBy : listedBy t.up (F.map upField) j = (MoulinMajority.Witness.KeyRuns.listed t F j).map upField := by
  unfold listedBy MoulinMajority.Witness.KeyRuns.listed
  rw [List.find?_map]
  congr 2
  funext f
  simp only [comp_def, up_senders]
  cases f <;> rfl
theorem up_listOf : listOf t.up (F.map upField) (fun j => (b j).up) = MoulinMajority.Witness.KeyRuns.listOf t F b := funext fun j => by
  unfold listOf MoulinMajority.Witness.KeyRuns.listOf
  rw [up_listedBy]
  cases MoulinMajority.Witness.KeyRuns.listed t F j
  exacts [rfl, congrArg (fun x => cut (MoulinMajority.Form.span x) _) (up_fieldEntry ..)]
theorem up_handOf : handOf t.up (F.map upField) (fun j => (b j).up) i = MoulinMajority.Witness.KeyRuns.handOf t F b i := funext₂ fun e j => by
  have z (f : MoulinMajority.Field (G.static ∅)) : upField f = .deal e ↔ f = .deal e := by cases f <;> simp [upField]
  unfold handOf MoulinMajority.Witness.KeyRuns.handOf
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [List.find?_map]
  generalize hx : List.find? _ F = x
  generalize hy : List.find? _ F = y
  obtain rfl : x = y := by
    rw [← hx, ← hy]
    congr 1
    funext f
    simp only [comp_def, up_sources, z]
    cases f <;> rfl
  cases x
  · rfl
  · simp only [Option.map_some, Option.elim_some, up_piece, z]; rfl
theorem up_echoAt : echoAt t.up d = MoulinMajority.Witness.KeyRuns.echoAt t d := by
  unfold echoAt MoulinMajority.Witness.KeyRuns.echoAt fieldsAt MoulinMajority.Witness.KeyRuns.at'
  rw [up_round, List.find?_map]
  generalize hx : List.find? _ (t.rounds.getD d []) = x
  generalize hy : List.find? _ (t.rounds.getD d []) = y
  obtain rfl : x = y := by
    rw [← hx, ← hy]
    congr 1
    funext f
    cases f <;> rfl
  cases x
  exacts [rfl, congrArg List.toFinset (up_senders ..)]
theorem up_entryOf : entryOf t.up d (fun j => (b j).up) i j = MoulinMajority.Witness.KeyRuns.entryOf t d b i j := by
  unfold entryOf MoulinMajority.Witness.KeyRuns.entryOf fieldsAt MoulinMajority.Witness.KeyRuns.at'
  rw [up_round, up_listOf, up_handOf, List.any_map]
  congr 3
  funext f
  cases f <;> rfl
end

/-- A script on the static types gives a course. -/
theorem course_of {S : Sc (G.static ∅)} (ok : S.Ok) (last : lastOf S.t.up = passAt S.t + S.sto) (sub : ∀ d, tagging S.t.up d ⊆ MoulinMajority.Witness.KeyRuns.act S.t)
    (reach : ∀ d ≤ passAt S.t + S.sto, ∀ j ∈ tagging S.t.up d, d ≤ passAt S.t + S.N j) (fin : ∀ j ∈ tagging S.t.up (passAt S.t + S.sto + 1), S.N j = S.sto)
    (echo : ∀ d, echoAt S.t.up d ⊆ tagging S.t.up d) :
    Course S.t.up S.rid S.g (upTable S.T) S.v S.key.up S.u (fun d j => (S.B d j).up) fun d j m => ∃ m₀, m = upMemory m₀ ∧ MoulinMajority.Witness.KeyRuns.Holds S d j m₀ := by
  have fits {d r} (h : Carries S.t.up d (fun j => (S.B d j).up) r) : MoulinMajority.Witness.KeyRuns.Fits S.t (MoulinMajority.Witness.KeyRuns.at' S.t d) (S.B d) (r.down ∅) := by
    obtain ⟨a, b, c, -⟩ := h
    rw [fieldsAt, up_round] at a b
    exact ⟨a.trans (up_sumOf ..), b.trans (up_listOf ..), c⟩
  have check {n : (x : Need G) → x.Ans} {d j τ} (h : Passes n S.t.up d (fun j => (S.B d j).up) j τ) : ∀ i ∈ (MoulinMajority.Witness.KeyRuns.echoAt S.t d).erase j, ∀ late past,
      downNeed _ (n (upNeed (.check S.t i late past (MoulinMajority.Witness.KeyRuns.entryOf S.t d (S.B d) j i) (τ i)))) = true := fun i m late past => by
    have := h i (by rwa [up_echoAt]) late (past.map (·.up))
    rwa [up_entryOf] at this
  have hand (d j) : handOf S.t.up (fieldsAt S.t.up d) (fun j => (S.B d j).up) j = MoulinMajority.Witness.KeyRuns.handOf S.t (MoulinMajority.Witness.KeyRuns.at' S.t d) (S.B d) j := by rw [fieldsAt, up_round, up_handOf]; rfl
  refine ⟨fun j m n hn => ?_, ?_, fun d pos lt j mj m h n ora r τ c ps => ?_, fun j mj m h n ora r τ c ps => ?_, fun d pos le j mj i mi ne => ?_, fun d name x m j mj i mi => ?_⟩
  · obtain ⟨y, m₀, e, h⟩ := MoulinMajority.Witness.KeyRuns.dealt_at (j := j) (g := fun x => downNeed x (n (upNeed x))) ok (by rw [Same.up_everyone] at m; exact m) fun i out => by
      show (fun u : MoulinMajority.Use => n (.stream S.t.up i out) u.up) = _
      rw [hn]; funext u; cases out <;> simp [upTable]
    exact ⟨y, _, by rw [(Same.dealt_same j S.t).eval, e]; rfl, m₀, rfl, h⟩
  · rintro d j _ ⟨m, rfl, h⟩
    obtain ⟨a, b, c, e, f, g, k, -⟩ := h.shows ok
    rw [up_lastEntry, up_faceOf, up_echoAt]
    refine ⟨by simpa [upMemory] using a, fun p u => ?_, c, congrArg MoulinMajority.Task.up e, (List.length_map _).trans f, fun r u => ?_, k⟩
    · have := (up_waits (C := ∅) { t := S.t, source := (0, 0), nonce := 0, memory := m }).trans (b _ rfl)
      unfold Proc.waits at this ⊢
      rw [u]; exact this
    · obtain ⟨r, v, rfl⟩ := List.mem_map.1 u; exact g r v
  · obtain ⟨m, rfl, h⟩ := h
    rw [last] at lt ⊢
    obtain ⟨y, m', e, h'⟩ := MoulinMajority.Witness.KeyRuns.replied_at (g := fun x => downNeed x (n (upNeed x))) ok ora pos (reach (d + 1) lt j mj) h (fits c) (congrArg Prod.fst c.2.2.2) (check ps)
    refine ⟨y, _, ?_, m', rfl, h'⟩
    rw [hand, ← broadcast_up_down (C := ∅) r, (Same.replied_same j S.t m ..).eval, e]
    split_ifs <;> rfl
  · obtain ⟨m, rfl, h⟩ := h
    rw [last] at mj h c ps ⊢
    obtain ⟨y, m', z, e, h'⟩ := MoulinMajority.Witness.KeyRuns.ended_at (g := fun x => downNeed x (n (upNeed x))) ok (fin j mj) h (fits c) (check ps)
    refine ⟨y, upMemory m', Same.upStored z, ?_, by rw [Same.up_confirmed, h']; rfl⟩
    rw [hand, ← broadcast_up_down (C := ∅) r, (Same.replied_same j S.t m ..).eval, e]; rfl
  · obtain ⟨m, h⟩ := MoulinMajority.Witness.KeyRuns.holds_some ok (sub d (echo d mj)) d pos (reach d (last ▸ le) j (echo d mj))
    rw [up_entryOf]
    exact (h.shows ok).2.2.2.2.2.2.2 i (sub _ mi) (up_echoAt S.t d ▸ mj) ne
  · rw [fieldsAt, up_round] at m
    obtain ⟨f, mf, e⟩ := List.mem_map.1 m
    obtain rfl : f = .batched name x := by cases f <;> cases e; rfl
    rw [up_parties] at mj mi
    rw [up_f]
    exact ok.script.coded d name x mf j mj i mi

theorem key_near (hG : Ready G) (g : (z : Ora) → z.Ans) {s : Pair} (hs : InRange s) (hb : bits (G.params 0).row s = (true, true)) (A₀ : Table G) :
    ∃ (A : Table G) (key : KeyInfo) (c : ℕ → Vals), Shifted A₀ A ∧ key.committee = 0 ∧ Finds (g (.a key.rho)) key.t s ∧ c 0 = keyAndGram (G.params 0).row s ∧
      ∀ A', Alike A A' → ∃ b P, Course (born G) 0 g A' 0 key (fun j => curve (G.f 0) c (G.point j)) b P := by
  have ok := tie_ok (C := ∅).1 hG.1
  obtain ⟨T, key, c, ⟨pads, δ, near⟩, home, img, zero, run⟩ := MoulinMajority.Witness.KeyRuns.key_script (G := G.static ∅) ok rfl hG.2.1 g hs hb (downTable ∅ A₀)
  refine ⟨upTable T, key.up, c, ⟨pads, near⟩, home, ⟨hs, img⟩, zero, fun A' al => ?_⟩
  obtain ⟨B, κ, p, own, A, q, sc⟩ := run (downTable ∅ A') fun i mi j mj => al i mi j mj
  have tg (d) : tagging (born G) d = G.members 0 := ite_self _
  have := course_of (S := ⟨.keygen 0, downTable ∅ A', B, 0, g, 0, key, fun j => curve (G.f 0) c (G.point j), κ, p, own, A, q, fun _ => 4, 4⟩)
    ⟨sc, (up_ok _).1 (kind_ok hG (.inl rfl)).1, rfl, show 3 ≤ 23 by decide, show 4 ≠ 0 by decide, MoulinMajority.Witness.KeyRuns.simple_keygen 0, ⟨rfl, rfl, rfl⟩⟩ rfl
    (fun d j m => mem_union_left _ ((tg d).subset m)) (fun _ u _ _ => u) (fun _ _ => rfl) fun d => (echo_sub hG (.inl rfl)).1
  rw [table_up_down] at this
  exact ⟨_, _, this⟩
theorem key_course (hG : Ready G) (g : (z : Ora) → z.Ans) {s : Pair} (hs : InRange s) (hb : bits (G.params 0).row s = (true, true)) :
    ∃ (A : Table G) (key : KeyInfo) (c : ℕ → Vals), key.committee = 0 ∧ Finds (g (.a key.rho)) key.t s ∧ c 0 = keyAndGram (G.params 0).row s ∧
      ∀ A', Alike A A' → ∃ b P, Course (born G) 0 g A' 0 key (fun j => curve (G.f 0) c (G.point j)) b P :=
  let ⟨A, key, c, _, h⟩ := key_near hG g hs hb 0; ⟨A, key, c, h⟩
theorem hand_course (hG : Ready G) {key : KeyInfo} (home : key.committee = 0) (g : (z : Ora) → z.Ans) (A : Table G) (rid : Dig) {c : ℕ → Vals} (short : cut (2944, 1280) (c 0) = c 0) :
    ∃ c' : ℕ → Vals, c' 0 = c 0 ∧ ∃ b P, Course (handed G key) rid g A (fun j => if j ∈ G.members 0 then curve (G.f 0) c (G.point j) else 0)
      { key with runNo := code rid, committee := 1 } (fun j => curve (G.f 1) c' (G.point j)) b P := by
  have ok := tie_ok (C := ∅).1 hG.1
  have k : Kind (handed G key) := .inr ⟨key, home, rfl⟩
  have tok : (MoulinMajority.Task.reshare (G := G.static ∅) (G.members 0) key.down 1).Ok := (up_ok _).1 (kind_ok hG k).1
  obtain ⟨c', zero, B, κ, p, own, A₀, q, sc⟩ := MoulinMajority.Witness.KeyRuns.hand_script (G := G.static ∅) (key := key.down) ok home tok g (downTable ∅ A) rid short
  have tg (d) : tagging (handed G key) d = if 6 ≤ d then G.members 1 else G.members 0 ∪ G.members 1 := rfl
  have new {j : Party G} (m : j ∈ G.members 1) : j ∉ G.members 0 := fun u => absurd ((mem_filter.1 u).2.symm.trans (mem_filter.1 m).2) (by decide)
  have := course_of (S := ⟨.reshare (G.members 0) key.down 1, downTable ∅ A, B, rid, g, fun j => if j ∈ G.members 0 then curve (G.f 0) c (G.point j) else 0,
      { key.down with runNo := code rid, committee := 1 }, fun j => curve (G.f 1) c' (G.point j), κ, p, own, A₀, q, fun j => if j ∈ G.members 0 then 2 else 3, 3⟩)
    ⟨sc, tok, rfl, le_rfl, show 3 ≠ 0 by decide, MoulinMajority.Witness.KeyRuns.simple_reshare _ _ _, ⟨rfl, rfl, rfl⟩⟩ rfl
    (fun d j m => (tagging_sub k).2.1 m) (fun d u j m => ?_) (fun j m => if_neg (new m)) fun d => (echo_sub hG k).1
  · rw [table_up_down] at this
    exact ⟨c', zero, _, _, this⟩
  · have m : j ∈ tagging (handed G key) d := m
    have u : d ≤ 6 := u
    rw [tg] at m
    show d ≤ 3 + if j ∈ G.members 0 then 2 else 3
    split_ifs with b
    · by_contra v
      rw [if_pos (by omega)] at m; exact new m b
    · exact u
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
