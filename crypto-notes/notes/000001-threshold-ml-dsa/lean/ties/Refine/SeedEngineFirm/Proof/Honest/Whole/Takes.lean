import Refine.SeedEngineFirm.Proof.Honest.Whole.Sends
/-! # The reply, the starts and the calls between messages, for one party -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Rows (replied masksOn)
open Refine.SeedEngineFirm.Proof.Safe (moves mem_moves flows)
variable {aes : Cipher} {k : keys.Keys} {x y : Member} {P : Plan} {m : Mem} {reply : Bytes}

/-! ## The places of a reply -/
/-- A turn that sets a part of the memory, among turns that leave it. -/
theorem fold_at {α β : Type} (f : Mem → α → Mem) (get : Mem → β) {l : List α} (h : ∀ b ∈ l, ∀ m, get (f m b) = get m) (m : Mem) :
    get (l.foldl f m) = get m := List.foldlRecOn (motive := fun a => get a = get m) _ _ rfl fun a e b hb => (h b hb a).trans e
/-- One move of a mask. -/
def moved (P : Plan) (e : Vec) (y : Mem) (a : Wire × Wire) : Mem := { y with
  points := update (if P.run then y.points else update y.points a.1.val .none) a.2.val ((y.points a.1.val).add e), values := update y.values a.1.val .none }
theorem shows_points (p e) : (shows P p e m).points = ((moves (step P p)).foldl (moved P e) m).points := rfl
theorem moved_off {e a w} (h1 : w ≠ a.1.val) (h2 : w ≠ a.2.val) : (moved P e m a).points w = m.points w := by
  simp only [moved, update_of_ne h2]
  split
  exacts [rfl, update_of_ne h1 ..]
theorem shows_off {p e w} (h : ∀ a ∈ moves (step P p), w ≠ a.1.val ∧ w ≠ a.2.val) : (shows P p e m).points w = m.points w :=
  fold_at (moved P e) (·.points w) (fun b hb _ => moved_off (h b hb).1 (h b hb).2) m
/-- Each shown wire has one place. -/
def OneOut (P : Plan) : Prop := ∀ p < P.steps.val.length, ∀ o ∈ (step P p).out, (∀ b ∈ (step P p).also.val, b.2 ≠ o) ∧
  ∀ q < P.steps.val.length, q ≠ p → ∀ b ∈ moves (step P q), b.2 ≠ o
theorem after_is (ok : ∀ i < (places x.plan (x.done + 1)).length, (x.openedAt reply i).isSome) : x.afterPlaces reply =
    (List.range (places x.plan (x.done + 1)).length).foldl (fun m i => shows x.plan (places x.plan (x.done + 1))[i]! ((x.openedAt reply i).getD default).1 m) x.mem := by
  rw [Member.afterPlaces, List.takeWhile_eq_self_iff.2 fun i hi => ok i (List.mem_range.1 hi)]
theorem after_place (h : FirmOk x.plan) (hd : x.done < rounds x.plan) (ok : ∀ i < (places x.plan (x.done + 1)).length, (x.openedAt reply i).isSome)
    {i} (hi : i < (places x.plan (x.done + 1)).length) {e n} (he : x.openedAt reply i = some (e, n)) : let s := step x.plan (places x.plan (x.done + 1))[i]
    (∀ u ∈ s.public, (x.afterPlaces reply).publics u.val = e) ∧
      (OneOut x.plan → ∀ a ∈ s.mask, ∀ o ∈ s.out, (x.afterPlaces reply).points o.val = (x.mem.points a.val).add e) := by
  have F := flows h
  have mem {p : ℕ} := h.mem_places (r := x.done + 1) (by omega) hd (p := p)
  have nd := (h.places_sorted (r := x.done + 1) (by omega) hd).nodup
  rw [after_is ok]
  generalize places x.plan (x.done + 1) = l at *
  have lp := (mem.1 (List.getElem_mem hi)).1
  have cut : List.range l.length = List.range i ++ i :: List.range' (i + 1) (l.length - (i + 1)) := by
    rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ]
    have := List.range'_append_1 (s := 0) (m := i) (n := l.length - (i + 1) + 1)
    rwa [Nat.zero_add, show i + (l.length - (i + 1) + 1) = l.length by omega, eq_comm] at this
  have other {j} (hj : j ∈ List.range i ++ List.range' (i + 1) (l.length - (i + 1))) : l[j]! < x.plan.steps.val.length ∧ l[j]! ≠ l[i] := by
    have : j < l.length ∧ j ≠ i := by simp only [List.mem_append, List.mem_range, List.mem_range'_1] at hj; omega
    rw [bang this.1]
    exact ⟨(mem.1 (List.getElem_mem _)).1, fun c => this.2 (nd.getElem_inj_iff.1 c)⟩
  rw [cut, List.foldl_append, List.foldl_cons, he, bang hi]
  refine ⟨fun u hu => (fold_at _ (·.publics u.val) (fun j hj m => ?_) _).trans ?_, fun O a ha o ho => (fold_at _ (·.points o.val) (fun j hj m => ?_) _).trans ?_⟩
  · obtain ⟨a, b⟩ := other (List.mem_append_right _ hj)
    rw [Pair.shows_publics]
    cases q : (step x.plan l[j]!).public with
    | none => rfl
    | some v => exact update_of_ne (fun c => b ((h.fresh _ lp u hu).2 _ a (q.trans (congrArg some (UScalar.eq_of_val_eq c.symm))))) ..
  · rw [Pair.shows_publics, show _ = some u from hu]; exact update_self ..
  all_goals have mv : (a, o) ∈ moves (step x.plan l[i]) := mem_moves.2 (.inl ⟨ha, ho⟩)
  · obtain ⟨c, b⟩ := other (List.mem_append_right _ hj)
    exact shows_off fun u hu => ⟨fun q => (F.mask_op c hu).1 (q ▸ (F.wires _ lp _ mv).2.2.1),
      fun q => (O _ lp o ho).2 _ c b u hu (UScalar.eq_of_val_eq q.symm)⟩
  · have mv' : moves (step x.plan l[i]) = (a, o) :: (step x.plan l[i]).also.val := by simp [moves, show _ = some a from ha, show _ = some o from ho]
    rw [shows_points, mv', List.foldl_cons]
    refine (fold_at (moved _ _) (·.points o.val) (fun b hb m => moved_off (fun q => (F.mask_op lp (mv' ▸ List.mem_cons_of_mem _ hb)).1
      (q ▸ (F.wires _ lp _ mv).2.2.1)) fun q => (O _ lp o ho).1 b hb (UScalar.eq_of_val_eq q.symm)) _).trans ((update_self ..).trans ?_)
    refine congrArg (Vec.add · e) (fold_at _ (·.points a.val) (fun j hj m => ?_) _)
    obtain ⟨c, b⟩ := other (List.mem_append_left _ hj)
    exact shows_off fun u hu => ⟨fun q => b (F.once _ c _ lp u hu _ mv q.symm), fun q => (F.mask_op lp mv).1 (q ▸ (F.wires _ c _ hu).2.2.1)⟩

/-! ## The levels -/
/-- The reply of round r carries the claims u on to v. -/
def Folds (x : Member) (r : ℕ) (u v : Work) : Prop := let t := testAt x.plan u.check u.ring; let l := r - t.weighed.val - 1
  key v = key u ∧ (r - t.weighed.val ≤ t.levels.val.length → Slots.GroupsThere x.plan t x.mem l ∧ Slots.KeptThere x.plan t x.mem l ∧
    u.claims.fold x.plan t x.mem l (coinsOf x.views[r]! u.check t.ring) = some (some v.claims)) ∧ (t.levels.val.length < r - t.weighed.val → v = u)
/-- The coin of the claims u in round r is a node. -/
def Fails (x : Member) (r : ℕ) (u : Work) : Prop := let t := testAt x.plan u.check u.ring
  t.weighed.val < r ∧ r - t.weighed.val ≤ t.levels.val.length ∧
    u.claims.fold x.plan t x.mem (r - t.weighed.val - 1) (coinsOf x.views[r]! u.check t.ring) = some none
theorem fold_is {r b} (e : x.fold r = .ok b) : if b.1 then List.Forall₂ (Folds x r) x.works b.2 else ∃ u ∈ x.works, Fails x r u := by
  refine (Safe.soft_loop (S := False) _ _ (fun l (b : Bool × List Work) => if b.1 then List.Forall₂ (Folds x r) l b.2 else ∃ u ∈ x.works, Fails x r u)
    _ (by simp) fun u c v ec a I => ⟨nofun, fun a' e => ?_⟩).2 b e
  dsimp only at e
  split at e
  swap
  · cases halts_pure.1 e
    rwa [if_neg ‹_›] at I
  rw [if_pos ‹_›] at I
  have snoc {v : Work} (q : Folds x r c v) : List.Forall₂ (Folds x r) (u ++ [c]) (a.2 ++ [v]) := List.rel_append I (.cons q .nil)
  obtain ⟨n, e⟩ := need_bind.1 e
  split at e <;> rename_i le
  swap
  · cases halts_pure.1 e
    exact (if_pos rfl).mpr (snoc ⟨rfl, fun q => absurd q le, fun _ => rfl⟩)
  obtain ⟨n', e⟩ := need_bind.1 e
  obtain ⟨_ | σ, q, e⟩ := draws_bind.1 e <;> cases halts_pure.1 e <;> obtain ⟨n1, n2, n3⟩ := n' <;> rw [n1] at q n2 n3
  · exact (if_neg Bool.false_ne_true).mpr ⟨c, by simp [ec], n, le, q⟩
  · exact (if_pos rfl).mpr (snoc (v := { c with level := c.level + 1, claims := σ }) ⟨rfl, fun _ => ⟨n2, n3, q⟩, fun q => absurd le q.not_ge⟩)

/-! ## The reply -/
theorem weigh_off {y : Party} {o} (e : y.weigh = .ok o) (n : ¬ AtLink y.plan 1 y.done) : o = y.link := by
  unfold Party.weigh at e
  split at e
  · rw [if_neg n] at e; exact (halts_pure.1 e).symm
  · exact (halts_pure.1 e).symm.trans ‹_ = none›.symm
theorem tail_entry (r b) (n : revealIn x.plan r = none) : ∀ p ∈ x.tally, ∃ q ∈ (x.takeTail r b).2.tally, q.entry = p.entry := fun p hp => by
  have : ∀ p ∈ x.tally, ∃ q ∈ (x.takeRoot b).2.tally, q.entry = p.entry := fun p hp => by
    unfold Member.takeRoot
    rw [show x.tally = some p from hp]
    dsimp only
    split
    exacts [⟨_, rfl, rfl⟩, ⟨p, hp, rfl⟩]
  simp only [Member.takeTail, n, Option.elim_none]
  split <;> rename_i c <;> (try split) <;> first | exact this p hp | exact ⟨p, hp, rfl⟩
/-- The party x takes a reply that is well formed, and v is its state before the levels. -/
structure Took (x : Member) (reply : Bytes) (v : Member) : Prop where
  same : Keeps x v ∧ v.works = x.works ∧ v.done = x.done + 1 ∧ v.mem = x.afterPlaces reply ∧ v.views = x.views ++ [v.g]
  sent : x.stage = .Sent
  link : ¬ AtLink x.plan 1 (x.done + 1) → v.link = x.link
  tally : revealIn x.plan (x.done + 1) = none → ∀ p ∈ x.tally, ∃ q ∈ v.tally, q.entry = p.entry
theorem wrapped (ph) (a : Member.Move Unit) : let b := if a.2.phase = ph then Member.ends a else a
    b.1 = a.1 ∧ (b.2.passed = a.2.passed ∧ b.2.views = a.2.views) ∧ (a.1 = .ok () → b = a) := by
  obtain ⟨_ | u, v⟩ := a <;> dsimp only <;> split <;> first | exact ⟨rfl, ⟨rfl, rfl⟩, fun _ => rfl⟩ | exact ⟨rfl, ⟨rfl, rfl⟩, nofun⟩
theorem take_is (F : FirmOk x.plan) (n : x.now = .Working) {a} (e : x.take aes k reply = .ok a) (fit : x.On k) (s : x.stage = .Sent)
    (len : reply.length = repliedFirm x.plan (x.done + 1) x.me) (ok : ∀ i < (places x.plan (x.done + 1)).length, x.openedAt reply i ≠ none) :
    ∃ v, Took x reply v ∧ (a.2.passed = v.passed ∧ a.2.views = v.views) ∧ (a.1 ≠ .ok () ∧ (∀ c ∈ revealIn x.plan (x.done + 1), v.passed[c]? ≠ some true) ∨
      (∀ c ∈ revealIn x.plan (x.done + 1), v.passed[c]? = some true) ∧
        ∃ b, v.fold (x.done + 1) = .ok b ∧ if b.1 then a = (.ok (), { v with works := b.2 }) else a.1 ≠ .ok ()) := by
  unfold Member.take at e
  rw [if_pos ⟨fit, .inr n⟩, if_neg (by rw [n]; nofun)] at e
  replace e := halts_map.1 e
  obtain ⟨a, e, rfl⟩ := e
  simp only [Member.taken] at e
  rw [if_neg (not_not.2 s), if_neg (not_not.2 len), if_neg fun ⟨i, hi, c⟩ => ok i hi c] at e
  generalize digest _ _ = g at e
  generalize (if 0 < appended _ _ then _ else _ : Bytes) = more at e
  replace e := halts_bind.1 e
  obtain ⟨o, e1, e⟩ := e
  generalize hz : Member.takeTail _ _ _ = b at e
  obtain ⟨t, p, ph, eb, -⟩ := hz ▸ Safe.takeTail_keeps _ (x.done + 1) _
  have T : Took x reply b.2 := ⟨by rw [eb]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, s, fun c => by rw [eb]; exact (weigh_off e1 c :),
    fun c p hp => by rw [← hz]; exact tail_entry _ _ (by exact c) p (by exact hp)⟩
  obtain ⟨w1, w2, w3⟩ := wrapped x.phase a
  refine ⟨b.2, T, ?_⟩
  rw [w1, w2.1, w2.2]
  have good (d) (hd : d ∈ revealIn x.plan (x.done + 1)) : b.2.passed[d]? = some true ↔ b.1 = .ok () := by
    rw [← hz]
    simp only [Member.takeTail, show revealIn x.plan (x.done + 1) = some d from hd, (Desk.revealIn_some F hd).2.2, Option.isSome_none,
      Bool.false_eq_true, if_false, ne_eq, not_true, Option.elim_some, Member.tallied]
    rw [List.getElem?_set_self (by simp; omega)]
    simp
  split at e <;> rename_i c
  · obtain rfl := (halts_pure.1 e).symm
    exact ⟨⟨rfl, rfl⟩, .inl ⟨c, fun d hd q => c ((good d hd).1 q)⟩⟩
  · obtain ⟨⟨f, l⟩, e2, e⟩ := halts_bind.1 e
    obtain rfl := (halts_pure.1 e).symm
    refine ⟨⟨rfl, rfl⟩, .inr ⟨fun d hd => (good d hd).2 (not_not.1 c), _, e2, ?_⟩⟩
    cases f
    exacts [(if_neg Bool.false_ne_true).mpr nofun, (if_pos rfl).mpr (w3 rfl)]

/-! ## Join, and the calls between messages -/
theorem Keeps.trans {z : Member} (a : Keeps x y) (b : Keeps y z) : Keeps x z :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩
theorem Prepared.keeps (h : Prepared x y) : Keeps x y ∧ y.done = x.done ∧ y.views = x.views := by
  obtain ⟨_, _, _, _, rfl⟩ := h.same
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
theorem take_now (e : x.take aes k reply = .ok (.ok (), y)) : x.On k ∧ (x.now = .Joining ∨ x.now = .Working) := by
  by_contra c
  unfold Member.take at e
  rw [if_neg c] at e
  cases halts_pure.1 e
theorem join_take (n : x.now = .Joining) (e : x.take aes k reply = .ok (.ok (), y)) : Keeps x y ∧ y.done = x.done ∧ (y.now = .Joining ∨ y.now = .Working ∧
    y.mem.points = (Batch.drawn aes x.plan k .Mask x.rid (Batch.drawn aes x.plan k .Source x.rid x.mem)).points) := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have fit := (take_now e).1
  unfold Member.take at e
  rw [if_pos ⟨fit, .inl n⟩, if_pos n] at e
  replace e := halts_map.1 e
  obtain ⟨a, e, q⟩ := e
  obtain ⟨w1, -, w3⟩ := wrapped x.phase a
  rw [q] at w1 w3
  obtain rfl := w3 w1.symm
  unfold Member.joining at e
  split at e
  · rw [show y = (x.takeRoot reply).2 from congrArg (·.2) (halts_pure.1 e).symm, root_keeps]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, .inl n⟩
  split at e
  swap
  · cases halts_pure.1 e
  cases halts_pure.1 (need_bind.1 e).2
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, .inr ⟨by simp [Member.now], ?_⟩⟩
  dsimp only
  split
  exacts [fold_at (enterN ·) (·.points) (fun d _ m => fold_at (fun x u => { x with values := update x.values u.nu_bits.val (bitsOfN x u) })
    (·.points) (l := d.sums.val) (fun _ _ _ => rfl) m) _, rfl]
theorem send_cases (G : Good x) {out} (e : x.send aes k = .ok (.ok out, y)) : Keeps x y ∧ y.done = x.done ∧
    (x.now = .Locked ∧ x.stage = .Ready ∨ x.now = .Joining ∧ y.now = .Joining ∨ x.now = .Working) := by
  by_cases n : x.now = .Working
  · obtain ⟨-, z, e1, q⟩ := sent_is G n e
    have := (prepared G n e1).keeps
    exact ⟨this.1.trans q.same.1, q.same.2.2.1.trans this.2.1, .inr (.inr n)⟩
  unfold Member.send at e
  split at e
  · cases halts_pure.1 e
  split at e
  · cases halts_pure.1 e
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, .inl ‹_›⟩
  split at e
  · replace e := Pair.ends_ok (halts_pure.1 e)
    obtain ⟨t, q⟩ := Safe.reveal_keeps x
    generalize x.reveal = a at e q
    obtain ⟨_ | o, u⟩ := a <;> cases e
    cases q
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, .inr (.inl ⟨‹_›, ‹_›⟩)⟩
  · cases halts_pure.1 e
/-- What a call between messages leaves. -/
def Calm (x y : Member) : Prop := y.done = x.done ∧ y.works = x.works ∧ y.link = x.link ∧ y.tally = x.tally ∧ y.now = x.now
theorem alone_keeps (F : FirmOk x.plan) (h : Alone x y) : Keeps x y ∧ Calm x y := by
  cases h with
  | settle _ e =>
    unfold Member.settle at e
    split at e <;> cases e
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  | gift y g _ => cases g <;> first | exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ | exact (Safe.no_factors F ‹_›).elim
  | pour t Q s u _ _ _ e =>
    rw [Rows.pour_run e]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

end Refine.SeedEngineFirm.Honest.Whole
