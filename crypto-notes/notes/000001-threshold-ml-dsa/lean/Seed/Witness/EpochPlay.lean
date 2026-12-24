import Seed.Witness.EpochFrame
import Seed.Witness.EpochRun
import Seed.Witness.EpochGoes
import Seed.Proof.Keys.All
/-! # A run of an epoch from the session to the challenge, and two refusals -/
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Seed.Witness.Epoch
open Classical Finset Common Seed.Phase Seed.Keys Seed.Witness.Session Seed.Epoch.Frame
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
variable {C Lb : Type} [Fintype C] [Fintype Lb] (m : Timelock.Kem C) (l : Lb)

abbrev run4 : (frame m).seed.τ.Run := runOf' (four id fun _ => True) procOf (pts 4) ()
/-- The session runs to its root, and the adversary goes on with c. -/
def first (c : (frame m).Adversary Key Lb) : (frame m).Adversary Key Lb :=
  viaSeed (session procOf (pts 4) () fun _ => .ret ()) fun _ => c
/-- The phase starts, all sign go, party 1 follows, and the adversary asks for the challenge. It says whether it got
one. -/
def player : (frame m).Adversary Key Lb := first m (.ask (.start (run4 m) ()) fun _ =>
  viaKeys (Game.chain (w := (frame m).game (∅, 0, ∅)) (0, ∅) Game.toGo (fun _ => none) fun P =>
    .ask (.round 1 (Game.give (w := (frame m).game (∅, 0, ∅)) .decide P 1)) fun _ => .ret ()) fun _ =>
    .ask (.seal (.challenge l 0 0)) fun y => .ret y.isSome)

open Seed.Session.Frame in
theorem first_runs (s : Bool) (d : (frame m).Draws Key Lb) : ∃ ys, (after Safe d.1 ys).book = {} ∧
    (after Safe d.1 ys).record (run4 m) ≠ none ∧ Fit (after Safe d.1 ys) ∧
    (∀ j ∈ pts 4, j ∈ (left d.1 (after Safe d.1 ys) (run4 m)).2.2) ∧
    trueTails (w := frame m) (after Safe d.1 ys) (run4 m) 0 = (frame m).tails (fun v => (through ((frame
        m).seed.base.low 3
      (pts 4)) (fun i => truePairs d.1 (run4 m) i 0 v) 0).1.2) ∧ ∀ {H}, Like s d H → ∀ c r,
      Runs H c { seed := after Safe d.1 ys } r → Runs H (first m c) {} r := by
  have ht := team (U := Unit) (V := Unit) id (fun _ => True) (n := 4) (by norm_num) le_rfl
  obtain ⟨σ, t, mm, L, net, -, rc, hm, run⟩ := session_runs (α := Unit) (g := same Key _) (rule := Safe) (real := s)
    (z := d.1) (small_ok 1 _ _) (finds_all _ _) ht
  have hq : Only (fun x => ∃ π y, x = .round π y)
      (session procOf (pts 4) () fun _ => .ret () : (frame m).seed.Adversary Key Unit) := by
    refine only_session (w := frame m) (fun π y => ⟨π, y, rfl⟩) (fun _ => ?_) _ _
    exact True.intro
  have h := fun {H} (hH : Like s d H) => viaSeed_runs (w := frame m) (d := d) (xs := []) hH hq
    (run (fun _ => .ret ()) _ (Runs.ret _ () _))
  obtain ⟨ys, rfl⟩ := (h fun _ _ _ => rfl).1
  refine ⟨ys, net.book, by rw [rc]; nofun, fun r i e => ?_, fun j hj => ?_, ?_,
    fun hH c r a => (h hH).2 {} _ r rfl rfl a⟩
  rotate_right
  · rw [trueTails, rc]
    exact congrArg (frame m).tails (funext fun v => congrArg Prod.snd (value_eq (small_ok 1 _ _) ht net.mem net.rest
      (fun j hj => ⟨(hm j hj).1, (hm j hj).2.1⟩) v))
  rotate_left
  · refine mem_filter.2 ⟨ht.sub hj, ?_⟩
    rw [kept_at (π := procOf j) (if_pos hj) (ht.proc j hj).1 (ht.proc j hj).2
      (by rw [net.mem j hj, (hm j hj).2.1]), net.mem j hj]
    obtain ⟨-, -, hh, hp⟩ := hm j hj
    simp [Session.carry, hp, hh.whole]
  by_cases hi : i ∈ pts 4
  · obtain ⟨c, hc⟩ := poly_row (z := d.1) (small_ok 1 _ _) ht.members.ge ht.many hi
    refine ⟨c, fun π y _ e2 => ?_⟩
    by_cases hπ : ∀ j ∈ pts 4, π ≠ procOf j
    · rw [net.rest π hπ] at e2; cases e2
    · push Not at hπ
      obtain ⟨j, hj, rfl⟩ := hπ
      rw [net.mem j hj, (hm j hj).1, heldOf, if_pos hi] at e2
      rw [(ht.proc j hj).2]
      exact (Option.some.inj (Prod.mk.inj (Option.some.inj e2)).2).symm.trans (hc _)
  · refine ⟨0, fun π y _ e2 => ?_⟩
    by_cases hπ : ∀ j ∈ pts 4, π ≠ procOf j
    · rw [net.rest π hπ] at e2; cases e2
    · push Not at hπ
      obtain ⟨j, hj, rfl⟩ := hπ
      rw [net.mem j hj, (hm j hj).1, heldOf, if_neg hi] at e2
      cases e2

theorem exposed_none : (frame m).seed.exposedIn ∅ (run4 m) = ∅ :=
  exposedIn_team (team id (fun _ => True) (n := 4) (by norm_num) le_rfl) fun _ _ => notMem_empty _
open Seed.Session.Frame in
theorem test_taken : ((run4 m, ()) : _ × Unit) ∈ (Book.step Safe ({} : (frame m).seed.Book)
    (.testTail (run4 m) ())).tailTests := by
  rw [Book.step, if_pos]
  · simp [Book.move]
  · have := exposed_none m
    simp only [frame] at this
    simp [Book.move, Safe, this, sized]

abbrev batch : (core m).τ.Run := Game.runN (w := (frame m).game (∅, 0, ∅)) (0, ∅)
/-- The values whose squares open: sums of what the four parties deal. -/
def dealt (e : (core m).Draws) (x : Fin 8224) : Zp := ∑ i ∈ pts 4, e.values (batch m) i () (inValues ((), .inl x))
def bump (e : (core m).Draws) (c : Fin 8224 → Zp) : (core m).Draws :=
  { e with
    values := fun r i s pl => e.values r i s pl +
      if r = batch m ∧ i = 1 then Function.extend (fun x => inValues ((), .inl x)) c 0 pl else 0 }
theorem one_mem : (1 : Zp) ∈ pts 4 := by simpa using mem_pts 0 (show 0 < 4 by norm_num)
theorem dealt_bump (e c) : dealt m (bump m e c) = dealt m e + c := funext fun x => by
  have inj : (fun x : Fin 8224 => inValues ((), .inl x)).Injective := fun _ _ h => by
    simpa using inValues.injective h
  simp [dealt, bump, sum_add_distrib, inj.extend_apply, one_mem]
theorem bump_bump (e c) : bump m (bump m e c) (-c) = e := by
  have : (bump m (bump m e c) (-c)).values = e.values := by
    funext r i s pl
    simp only [bump]
    split_ifs
    · by_cases h : ∃ x, inValues ((), .inl x) = pl <;> simp [Function.extend_def, h]
    · simp
  exact congrArg (fun v => ({ e with values := v } : (core m).Draws)) this
theorem dealt_uniform (D : (Fin 8224 → Zp) → Prop) :
    share (fun d : (frame m).Draws Key Lb => D (dealt m d.2.1)) = share D := by
  rw [← share_fst (Ω' := Fin 8224 → Zp), ← share_invol (fun z : (frame m).Draws Key Lb × (Fin 8224 → Zp) =>
    ((z.1.1, bump m z.1.2.1 (z.2 - dealt m z.1.2.1), z.1.2.2), dealt m z.1.2.1)) fun z => by
      simp only [dealt_bump, add_sub_cancel]
      rw [← neg_sub z.2, bump_bump],
    ← share_fst (Ω' := (frame m).Draws Key Lb) D, ← share_equiv (Equiv.prodComm ((frame m).Draws Key Lb) _)]
  simp only [dealt_bump, add_sub_cancel, Equiv.prodComm_apply, Prod.fst_swap]

theorem phase_goes {T H} (lo : Low 1 T) (e : (core m).Draws) : ∃ τ a, τ.secret = some (some a) ∧
    (valsOf a ()).1 = dealt m e ∧ Runs (Game.host (w := (frame m).game (∅, T, H)) true e)
      (Game.chain (w := (frame m).game (∅, T, H)) (0, ∅) Game.toGo (fun _ => none) fun P => .ask (.round 1 (Game.give
        (w := (frame m).game (∅, T, H)) .decide P 1)) fun _ => .ret ()) ((frame m).game (∅, T, H)).init ((), τ) := by
  have act : ((frame m).game (∅, T, H)).act (0, ∅) = pts 4 := sdiff_empty
  obtain ⟨τ, ha, go⟩ := Game.goes_true (w := (frame m).game (∅, T, H)) (z := e) (n := (0, ∅)) (j := 1)
    (σ := ((frame m).game (∅, T, H)).init) (live m (∅, T, H) lo)
    ⟨⟨rfl, rfl⟩, Nat.zero_le _, by simp, fun j hj => ⟨⟨(mem_sdiff.1 hj).1, notMem_empty _, notMem_empty _,
      notMem_empty _⟩, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl (by rw [act, card_pts (by norm_num)]; exact Nat.le_succ 3)
    (by rw [act]; exact one_mem) (by simp) fun _ _ => rfl
  refine ⟨τ, _, ha, funext fun v => ?_, go⟩
  refine (Game.valuesN_zero (w := (frame m).game (∅, T, H)) (z := e) (n := (0, ∅)) ((), .inl v)).trans ?_
  rw [act]
  exact sum_congr rfl fun i _ => (congrArg (· * _) (pow_zero i)).trans (one_mul _)

attribute [local irreducible] secret dealt
/-- The session gives a record, the phase starts and goes on, and the challenge is answered exactly when the dealt
values give a key, so with chance at least 1 - 0.9 / 2^83. -/
theorem challenge_answered (s : Bool) :
    1 - 0.9 / 2 ^ 83 ≤ chance (Seed.Epoch.Frame.host true s) {} (player m l) fun b _ _ => b = true := by
  rw [chance_of_runs (G := fun d => ¬ secret (dealt m d.2.1) = none) fun d => ?_]
  · rw [dealt_uniform m fun a => ¬ secret a = none, share_not]
    exact sub_le_sub_left keyLikely 1
  obtain ⟨ys, hb, hr, hf, -, -, run⟩ := first_runs m s d
  set t := Seed.Session.Frame.after Seed.Session.Frame.Safe d.1 ys
  have lo : Low 1 (left d.1 t (run4 m)).2.1 := by
    rw [left_tails (w := frame m) (small_ok 1 _ _) hf (by rw [hb]; exact (congrArg card (exposed_none m)).trans_le (by
        simp))]
    exact low_trueTails t _ rfl
  have e1 : (left d.1 t (run4 m)).1 = ∅ := by
    refine eq_empty_of_forall_notMem fun j hj => ?_
    simp only [left, mem_sdiff] at hj
    exact hj.2 ((team id (fun _ => True) (n := 4) (by norm_num) le_rfl).members.ge hj.1)
  have st : ∃ t', start d.1 (run4 m) ({ seed := t } : (frame m).State Lb) () = (true, ⟨t',
      some (run4 m, (), left d.1 t (run4 m)), ((frame m).game (left d.1 t (run4 m))).init, none⟩) := by
    refine ⟨_, if_pos ⟨rfl, rfl, rfl, hr, ?_, fun j _ c => ?_, fun π c => ?_⟩⟩
    · change _ ∈ (Seed.Session.Frame.Book.step _ t.book _).tailTests
      rw [hb]
      exact test_taken m
    · change _ ∈ t.book.corrupt at c
      rw [hb] at c
      exact absurd c (Finset.notMem_empty _)
    · change _ ∈ t.book.cleared at c
      rw [hb] at c
      exact absurd c (Finset.notMem_empty _)
  obtain ⟨t', st⟩ := st
  generalize left d.1 t (run4 m) = θ at lo e1 st
  obtain ⟨X, T, H⟩ := θ
  obtain rfl : X = ∅ := e1
  obtain ⟨τ, a, ha, ev, go⟩ := phase_goes m (H := H) lo d.2.1
  have h := (viaKeys_runs (w := frame m) (d := d) (s := s) (r := run4 m) (u := ()) (θ := (∅, T, H))
    (only_chain (w := frame m) (θ := (∅, T, H)) _ (fun _ => by exact ⟨⟨_, _, rfl⟩, fun _ => trivial⟩) _ _) go).2
    (by rw [ha]; nofun)
  let σ₁ : (frame m).State Lb := ⟨t', some (run4 m, (), ∅, T, H), τ, none⟩
  let o := Seed.Epoch.Frame.host true s d (.seal (.challenge l 0 0)) σ₁
  refine ⟨(Option.isSome o.1, o.2), run (fun _ _ _ => rfl) _ _ (Runs.ask ?_), ?_⟩
  · simp only [Seed.Epoch.Frame.host, st]
    rw [chain_eq (∅, T, H)]
    exact h _ _ _ rfl rfl (Runs.ask (Runs.ret _ _ _))
  · simp [o, σ₁, Seed.Epoch.Frame.host, values, ha, Timelock.answer, ev, Option.isSome_iff_ne_none]

/-- After the session the adversary makes the calls xs to it, then tries to start the phase. -/
def late (xs : List (frame m).seed.Call) : (frame m).Adversary Key Lb :=
  first m (xs.foldr (fun x c => .ask (.seed x) fun _ => c) (.ask (.start (run4 m) ()) fun b => .ret b))
open Seed.Session.Frame in
theorem late_refused (s : Bool) (xs : List (frame m).seed.Call) (hx : ∀ x ∈ xs, (∀ r v, x ≠ .testTail r v) ∧
    (∀ π y, x ≠ .round π y) ∧ ∀ t, x ≠ .fix t) (hb : ¬ (((run4 m, ()) : _ × Unit) ∈ (Book.step Safe
      (xs.foldl (Book.step Safe) ({} : (frame m).seed.Book)) (.testTail (run4 m) ())).tailTests ∧
      Owned (w := frame m) (xs.foldl (Book.step Safe) {}) (run4 m))) :
    chance (Seed.Epoch.Frame.host true s) {} (late (Lb := Lb) m xs) (fun b _ _ => b = false) = 1 := by
  refine (chance_of_runs fun d => ?_).trans share_true
  obtain ⟨ys, h0, -, -, -, -, run⟩ := first_runs (Lb := Lb) m s d
  suffices ∀ t : (frame m).seed.State, ¬ (((run4 m, ()) : _ × Unit) ∈ (Book.step Safe (xs.foldl (Book.step Safe) t.book)
      (.testTail (run4 m) ())).tailTests ∧ Owned (w := frame m) (xs.foldl (Book.step Safe) t.book) (run4 m)) → ∃ σ,
          Runs (Seed.Epoch.Frame.host true s d) (xs.foldr
        (fun x c => .ask (.seed x) fun _ => c) (.ask (.start (run4 m) ()) fun b => .ret b)) { seed := t } (false, σ) by
    obtain ⟨σ, h⟩ := this _ (h0 ▸ hb)
    exact ⟨_, run (fun _ _ _ => rfl) _ _ h, by simp⟩
  clear hb
  induction xs with
  | nil =>
    refine fun t ht => ⟨{ seed := t }, Runs.ask ?_⟩
    have : start d.1 (run4 m) ({ seed := t } : (frame m).State Lb) () = (false, { seed := t }) :=
      if_neg fun c => ht c.2.2.2.2
    simp only [Seed.Epoch.Frame.host, this]
    exact Runs.ret _ _ _
  | cons x xs ih =>
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hx x (by simp)
    obtain ⟨σ, h⟩ := ih (fun y hy => hx y (by simp [hy])) { t with book := t.book.step Safe x } ht
    refine ⟨σ, Runs.ask ?_⟩
    simp only [Seed.Epoch.Frame.host, onSeed]
    rw [if_neg (by
      rintro (a | ⟨_, -, _, a, -⟩)
      · cases x <;> first | exact h1 _ _ rfl | cases a
      · cases a)]
    cases x <;> first | exact h | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _)
open Seed.Session.Frame in
/-- If the row's tail was shown, the phase does not start with that view named. -/
theorem shown_refused (s : Bool) : chance (Seed.Epoch.Frame.host true s) {} (late (Lb := Lb) m [.tail (run4 m) ()])
    (fun b _ _ => b = false) = 1 :=
  late_refused m s _ (by simp) (by simp [Book.step, Book.move])
open Seed.Session.Frame in
/-- If T parties have voted on the row, the phase does not start with that view named. -/
theorem voted_refused (s : Bool) (c) : chance (Seed.Epoch.Frame.host true s) {}
    (late (Lb := Lb) m ([1, 2, 3].map fun j => .vote (run4 m) () j 0 c)) (fun b _ _ => b = false) = 1 := by
  refine late_refused m s _ (by simp) (mt And.left ?_)
  simp only [List.map, List.foldl]
  rw [Session.step_free (x := .vote _ _ 1 _ _) rfl rfl, Session.step_free (x := .vote _ _ 2 _ _) rfl rfl,
    Session.step_free (x := .vote _ _ 3 _ _) rfl rfl, Book.step, if_neg]
  · simp [Book.move]
  · intro h
    have := (h.2 (run4 m, ()) (by simp [Book.move])).2
    refine absurd this (not_lt.2 (le_trans (show 3 ≤ #(pts 3) from (card_pts (by norm_num)).ge)
      (card_le_card fun j hj => ?_)))
    simp only [mem_filter]
    refine ⟨pts_mono (by norm_num) hj, .inr (.inr ?_)⟩
    simp only [pts, mem_image, mem_range] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    interval_cases i <;> simp [Book.move] <;> norm_num
open Seed.Session.Frame in
/-- If the process of party 1 erases all and the party is then corrupted, the row stays safe, and the phase does not
start: the party could have listed a phase key of its own. -/
theorem usurped_refused (s : Bool) : chance (Seed.Epoch.Frame.host true s) {} (late (Lb := Lb) m
    [.erase (procOf 1) true, .corrupt (setup.party () 1)]) (fun b _ _ => b = false) = 1 := by
  refine late_refused m s _ (by simp) (mt And.right fun h => ?_)
  have ht := team (U := Unit) (V := Unit) id (fun _ => True) (n := 4) (by norm_num) le_rfl
  simp only [List.foldl] at h
  rw [Session.step_free (x := .erase _ _) rfl rfl, Session.step_free (x := .corrupt _) rfl rfl] at h
  have := h.1 1 (ht.members.ge one_mem) (mem_insert_self _ _)
  rw [exposedIn_team ht fun j hj a => ?_] at this
  · exact notMem_empty _ this
  · simp only [Book.move, if_true, empty_union, mem_filter, mem_compl, mem_insert, notMem_empty, or_false] at a
    have e : j = 1 := ((ht.proc j hj).2.symm.trans a.2 :)
    exact a.1 (congrArg procOf e)
end Seed.Witness.Epoch
