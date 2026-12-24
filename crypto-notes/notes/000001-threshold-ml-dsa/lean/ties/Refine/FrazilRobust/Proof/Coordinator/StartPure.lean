import Refine.FrazilRobust.Proof.Coordinator.Stock
import Refine.Frazil.Proof.Coordinator.Entries
/-! # A new list meets the invariant -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable {g : Group} {t : Terms} {B : Board} {a : ℕ} {β : Option (Course × Got)} {O : Office} {E : Tagged} {S : ℕ} {μ : Bytes}

/-! ## The parts of start -/
def startCount (O : Office) (S : ℕ) : ℕ := min (min O.schedule.length.val (O.usable 0 S).length) (O.usable 1 S).length
def startSeats (O : Office) (S : ℕ) : List (Ident × Ident) := ((O.usable 0 S).zip (O.usable 1 S)).take (startCount O S)
def startTale (S : ℕ) (s : items.Source) (coin : Ident) : Tale × List (Bytes × Ident) :=
  ({ ((Tale.empty S).enter s).2 with coin := (((Tale.empty S).enter s).1, coin.2) }, [])
def begun (g : Group) (O : Office) (μ : Bytes) (S : ℕ) (coin : Ident) (y : Tale × List (Bytes × Ident)) : Office × Course × Bytes :=
  let positions := startSeats O S
  ({ O with
      free := List.zipWith (fun l u => l.filter (· ∉ u)) O.free [positions.map (·.1), positions.map (·.2), [coin]]
      score.lists := O.score.lists + 1 },
    ⟨{ y.1 with first := listDigest g S μ coin y.2 }, μ, coin, positions, y.2, [],
      .replicate g.profile.t.val ⟨.replicate 5 ⟨[], []⟩, [], none, [], []⟩, 0, none, 0, []⟩, (Desk.listEntry g.profile S coin positions).tail)
theorem start_eq (g : Group) (O : Office) (μ : Bytes) (S : ℕ) : O.start g μ S =
    if startCount O S < O.schedule.least.val then none else (O.usable 2 S).head?.bind fun coin => (O.stored coin).bind fun b =>
      ((startSeats O S).foldlM O.enter (startTale S b.1.source coin)).map (begun g O μ S coin) := by
  unfold Office.start
  dsimp only
  split
  · rw [if_pos (by assumption)]; rfl
  · rw [if_neg (by assumption)]
    refine congrArg _ (funext fun coin => congrArg _ (funext fun b => ?_))
    show Option.bind _ _ = _
    rw [Option.map_eq_bind]; rfl
theorem seats_fst (O : Office) (S : ℕ) : (startSeats O S).map (·.1) = (O.usable 0 S).take (startCount O S) := by
  rw [startSeats, List.zip, List.take_zipWith]
  exact List.map_fst_zip (by simp [startCount])
theorem seats_snd (O : Office) (S : ℕ) : (startSeats O S).map (·.2) = (O.usable 1 S).take (startCount O S) := by
  rw [startSeats, List.zip, List.take_zipWith]
  exact List.map_snd_zip (by simp [startCount])
theorem seats_length (O : Office) (S : ℕ) : (startSeats O S).length = startCount O S := by simp [startSeats, startCount]
theorem mem_usable {k x} (h : x ∈ O.usable k S) : x ∈ O.free[k]! ∧ S &&& O.left x = S := by simpa [Office.usable] using h

/-! ## The view -/
theorem enter_sources (y : Tale) (s : items.Source) : ∃ l, (y.enter s).2 = { y with sources := y.sources ++ l } ∧ l.length ≤ 1 ∧ ∀ x ∈ l, x = s := by
  unfold Tale.enter
  dsimp only
  split
  · exact ⟨[], by simp, by simp, by simp⟩
  · exact ⟨[s], rfl, by simp, by simp⟩
theorem enter_finds (y : Tale) (s : items.Source) (h : ∀ x ∈ y.sources, x.rid = s.rid → x = s) : (y.enter s).2.sources[(y.enter s).1]? = some s := by
  unfold Tale.enter
  dsimp only
  split
  · rename_i c
    rw [List.getElem?_eq_getElem c, h _ (List.getElem_mem c) (by simpa using List.findIdx_getElem (w := c))]
  · rename_i c
    have : List.findIdx (fun x => decide (x.rid = s.rid)) y.sources = y.sources.length := le_antisymm List.findIdx_le_length (by omega)
    simp [this]
theorem has_more {y : Tale} {k x} (h : y.Has k x) (y' : Tale) {l} (e : y'.sources = y.sources ++ l) : y'.Has k x := by
  obtain ⟨s, m, c⟩ := h
  refine ⟨s, ?_, c⟩
  rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1]; exact m
/-- A source of a batch in stock, whose preparers hold S. -/
def Stocked (g : Group) (O : Office) (S : ℕ) (s : items.Source) : Prop := (∃ b ∈ O.batches, b.1.source = s) ∧ IsSource g s ∧ S &&& crew s = S
/-- The view after k positions. -/
structure Entered (g : Group) (O : Office) (S i k : ℕ) (y : Tale × List (Bytes × Ident)) : Prop where
  plain : y.1.signers = S ∧ y.1.coin.2 = i ∧ y.1.shown = [] ∧ y.1.steps = [] ∧ y.1.hashes = [] ∧ y.1.numbers = []
  sources : y.1.sources.length ≤ 1 + 2 * k ∧ ∀ s ∈ y.1.sources, Stocked g O S s
  coin : y.1.Has 2 y.1.coin
  seats : y.1.seats.length = k ∧ y.2.length = k ∧
    ∀ s ∈ y.1.seats, (y.1.Has 0 s.attempt ∧ y.1.Has 1 s.kit) ∧ Bounded 256 (2 ^ 17) s.shown ∧ s.told.1 < 2 ^ 22
theorem Inv.usable (h : Inv g t B a β O E) {k x} (hk : k < 3) (m : x ∈ O.usable k S) :
    (k, x) ∈ loose O ++ (aside β ++ E) ∧ ∃ b, O.stored x = some b ∧ Has b.1 (k, x) ∧ FitStored g b.1 ∧ Stocked g O S b.1.source := by
  obtain ⟨m, s⟩ := mem_usable m
  have i := List.mem_append_left (aside β ++ E) (mem_loose hk m)
  obtain ⟨b, mb, e, has, fit, sub⟩ := h.stored i
  rw [Office.left, e] at s
  exact ⟨i, b, e, has, fit, ⟨b, mb, rfl⟩, fit.1, sub_iff.2 fun j c => sub_iff.1 sub j (sub_iff.1 s j c)⟩
theorem Inv.same (h : Inv g t B a β O E) {s s'} (k : Stocked g O S s) (k' : Stocked g O S s') (e : s.rid = s'.rid) : s = s' := by
  obtain ⟨⟨b, m, rfl⟩, -⟩ := k
  obtain ⟨⟨b', m', rfl⟩, -⟩ := k'
  exact h.stock.rids b m b' m' e
theorem Inv.entered (h : Inv g t B a β O E) {coin b} (m : coin ∈ O.usable 2 S) (e : O.stored coin = some b) :
    Entered g O S coin.2 0 (startTale S b.1.source coin) := by
  obtain ⟨-, b', e', has, -, st⟩ := h.usable (by omega) m
  obtain rfl : b' = b := by simpa [e'] using e
  have : startTale S b'.1.source coin = ({ Tale.empty S with sources := [b'.1.source], coin := (0, coin.2) }, []) := by
    simp [startTale, Tale.enter, Tale.empty]
  rw [this]
  exact ⟨by simp [Tale.empty], by simpa using st, ⟨b'.1.source, rfl, by simpa using has.2⟩, by simp [Tale.empty]⟩
theorem bounded_nats {ty n m} {l : List (UScalar ty)} (h : Sized n m l) : Bounded n m (nats l) :=
  ⟨by simpa using h.1, fun x k => by obtain ⟨y, my, rfl⟩ := List.mem_map.1 k; exact h.2 y my⟩
theorem Inv.enter (h : Inv g t B a β O E) {i k y} (hy : Entered g O S i k y) {x : Ident × Ident} (m : x.1 ∈ O.usable 0 S ∧ x.2 ∈ O.usable 1 S) :
    ∃ z, O.enter y x = some z ∧ Entered g O S i (k + 1) z := by
  obtain ⟨i0, b, eb, has, fit, st⟩ := h.usable (by omega) m.1
  obtain ⟨-, d, ed, has', fit', st'⟩ := h.usable (by omega) m.2
  obtain ⟨w, ew, -, -, sz⟩ := h.kept i0
  refine ⟨_, by simp only [Office.enter, eb, ed, ew]; rfl, ?_⟩
  have f1 := enter_finds y.1 b.1.source fun s ms => h.same (hy.sources.2 s ms) st
  obtain ⟨l, e1, n1, s1⟩ := enter_sources y.1 b.1.source
  have all : ∀ s ∈ (y.1.enter b.1.source).2.sources, Stocked g O S s := fun s ms => by
    rw [e1] at ms; exact (List.mem_append.1 ms).elim (hy.sources.2 s) fun c => s1 s c ▸ st
  have f2 := enter_finds _ d.1.source fun s ms => h.same (all s ms) st'
  obtain ⟨l', e2, n2, s2⟩ := enter_sources (y.1.enter b.1.source).2 d.1.source
  have lt : x.1.2 < b.1.source.order.attempts.val := by
    have := has.2
    rw [← fit.2.1]
    by_contra c
    simp [List.getElem?_eq_none (not_lt.1 c)] at this
  have lt' : x.2.2 < d.1.source.order.kits.val := by simpa using has'.2
  have h1 : (y.1.enter b.1.source).2.Has 0 ((y.1.enter b.1.source).1, x.1.2) := ⟨_, f1, lt⟩
  have h2 : ((y.1.enter b.1.source).2.enter d.1.source).2.Has 1 (((y.1.enter b.1.source).2.enter d.1.source).1, x.2.2) := ⟨_, f2, lt'⟩
  generalize (y.1.enter b.1.source).1 = u, ((y.1.enter b.1.source).2.enter d.1.source).1 = v at *
  rw [e2] at h2 ⊢
  rw [e1] at h1 h2 all ⊢
  have := hy.sources.1; have := hy.seats
  refine ⟨hy.plain, ⟨by simp; omega, fun s ms => (List.mem_append.1 ms).elim (all s) fun c => s2 s c ▸ st'⟩,
    has_more hy.coin _ (List.append_assoc ..), by simp; omega, by simp; omega, fun s ms => ?_⟩
  rcases List.mem_append.1 ms with c | c
  · have := hy.seats.2.2 s c
    exact ⟨⟨has_more this.1.1 _ (List.append_assoc ..), has_more this.1.2 _ (List.append_assoc ..)⟩, this.2⟩
  · obtain rfl := List.mem_singleton.1 c
    refine ⟨⟨has_more h1 _ rfl, h2⟩, bounded_nats sz, ?_⟩
    have : x.2.2 < d.1.kits.val.length := fit'.2.2.2.1 ▸ lt'
    simpa [List.getElem?_eq_getElem this, toldIn] using fit'.2.2.2.2 _ (List.getElem_mem this)
theorem Inv.enters (h : Inv g t B a β O E) {i} (l : List (Ident × Ident)) (m : ∀ x ∈ l, x.1 ∈ O.usable 0 S ∧ x.2 ∈ O.usable 1 S) {k y}
    (hy : Entered g O S i k y) : ∃ z, l.foldlM O.enter y = some z ∧ Entered g O S i (k + l.length) z := by
  induction l generalizing k y with
  | nil => exact ⟨y, rfl, hy⟩
  | cons x l ih =>
    obtain ⟨z, e, hz⟩ := h.enter hy (m x List.mem_cons_self)
    obtain ⟨w, e', hw⟩ := ih (fun x c => m x (List.mem_cons_of_mem _ c)) hz
    exact ⟨w, by rw [List.foldlM_cons, e]; exact e', by rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]⟩
theorem mem_seats {x} (m : x ∈ startSeats O S) : x.1 ∈ O.usable 0 S ∧ x.2 ∈ O.usable 1 S := List.of_mem_zip (List.mem_of_mem_take m)

/-! ## The items -/
theorem split_off_perm {α : Type} {l u : List α} (h : l.Nodup) (s : u.Sublist l) {p : α → Bool} (hp : ∀ x, p x ↔ x ∉ u) :
    (l.filter p ++ u).Perm l := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_append.2 ⟨h.filter _, h.sublist s, fun x m y m' e => ?_⟩) h).2 fun x => ?_
  · subst e; simpa [m', hp] using m
  · have := s.subset (a := x)
    by_cases c : x ∈ u <;> simp [c, hp] <;> tauto
theorem taken_perm {f0 f1 f2 u0 u1 u2 : List Ident} (I : Tagged) (n : (f0.map (0, ·) ++ f1.map (1, ·) ++ f2.map (2, ·) : Tagged).Nodup)
    (s0 : u0.Sublist f0) (s1 : u1.Sublist f1) (s2 : u2.Sublist f2) {q0 q1 q2 : Ident → Bool} (h0 : ∀ x, q0 x ↔ x ∉ u0) (h1 : ∀ x, q1 x ↔ x ∉ u1)
    (h2 : ∀ x, q2 x ↔ x ∉ u2) :
    (f0.map (0, ·) ++ f1.map (1, ·) ++ f2.map (2, ·) ++ (I ++ E)).Perm ((f0.filter q0).map (0, ·) ++ (f1.filter q1).map (1, ·) ++
      (f2.filter q2).map (2, ·) ++ (I ++ (u0.map (0, ·) ++ u1.map (1, ·) ++ u2.map (2, ·) ++ E))) := by
  have p0 := (split_off_perm (n.of_append_left.of_append_left.of_map _) s0 h0).map ((0 : ℕ), ·)
  have p1 := (split_off_perm (n.of_append_left.of_append_right.of_map _) s1 h1).map ((1 : ℕ), ·)
  have p2 := (split_off_perm (n.of_append_right.of_map _) s2 h2).map ((2 : ℕ), ·)
  rw [← Multiset.coe_eq_coe] at p0 p1 p2 ⊢
  simp only [List.map_append, ← Multiset.coe_add] at p0 p1 p2 ⊢
  rw [← p0, ← p1, ← p2]; abel
/-- **start keeps the invariant,** and gives a list that waits for its first answers. -/
theorem Inv.started (h : Inv g t B a β O E) (hS : card S = g.profile.t.val) (hμ : μ.length = 64) (least : O.schedule.least.val ≤ startCount O S) {coin y}
    (m : (O.usable 2 S).head? = some coin) (hy : Entered g O S coin.2 (startCount O S) y) : let z := begun g O μ S coin y
    z.2.2.length < 2 ^ 10 ∧ Inv g t B (a + 1) β z.1 (tags z.2.1 ++ E) ∧ (Waits g z.2.1 ∧ z.2.1.tale.steps = [] ∧ z.2.1.cut = 0) ∧
      z.2.1.tale.signers = S := by
  have sc := h.fixed.2.2.2.2.1
  have le : startCount O S ≤ 16 := by unfold startCount; have := sc.2.2.2.2.2; omega
  have pos : 0 < startCount O S := by have := sc.2.2.2.1; omega
  have mc := List.mem_of_mem_head? m
  obtain ⟨-, b, -, has, -, st⟩ := h.usable (by omega) mc
  have lt : S < 2 ^ g.profile.n.val := lt_of_sub st.2.2 st.2.1.crew.1
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hy.plain
  refine ⟨?_, ?_, ⟨⟨⟨⟨⟨⟨⟨⟨p1 ▸ hS, ?_, fun s ms => p1 ▸ (hy.sources.2 s ms).2⟩, ?_, ?_, ?_, Nat.zero_le _, hy.coin⟩, ⟨?_, fun s ms => (hy.seats.2.2 s ms).1⟩,
    ?_, ?_⟩, ?_, fun s ms => (hy.seats.2.2 s ms).2⟩, p2, by simp [begun, p3, p4], p1 ▸ lt⟩, ?_, ?_, ?_⟩, ?_⟩, p4, rfl⟩, p1⟩
  · have := Desk.Proof.listEntry_length g.profile S coin (startSeats O S)
    simp only [begun, List.length_tail, seats_length] at this ⊢
    omega
  · obtain ⟨f0, f1, f2, ef⟩ := List.length_eq_three.1 h.free
    have p := taken_perm (E := E) (f0 := f0) (f1 := f1) (f2 := f2) (aside β) (by simpa [loose, ef] using h.stock.once.of_append_left)
      (u0 := (startSeats O S).map (·.1)) (u1 := (startSeats O S).map (·.2)) (u2 := [coin])
      (by rw [seats_fst]; exact (List.take_sublist ..).trans (by simp [Office.usable, ef]))
      (by rw [seats_snd]; exact (List.take_sublist ..).trans (by simp [Office.usable, ef]))
      (List.singleton_sublist.2 (by simpa [ef] using (mem_usable mc).1)) (fun _ => decide_eq_true_iff) (fun _ => decide_eq_true_iff)
      (fun _ => decide_eq_true_iff)
    have q : (loose O ++ (aside β ++ E)).Perm (loose (begun g O μ S coin y).1 ++ (aside β ++ (tags (begun g O μ S coin y).2.1 ++ E))) := by
      simp only [loose, begun, tags, ef]
      simp only [List.map_map] at p
      exact p
    have k := h.mono (Nat.le_add_right a 1)
    exact { k with
      free := by simp [begun, ef]
      stock := h.stock.perm q
      few := q.length_eq ▸ h.few
      score := ⟨fun c mc => by
        rcases List.mem_cons.1 mc with rfl | mc
        · have := h.score.plain _ List.mem_cons_self; show _ + 1 < _; omega
        · exact k.score.plain c (List.mem_cons_of_mem _ mc), k.score.spent⟩ }
  · exact p1 ▸ lt.trans_le (Nat.pow_le_pow_right two_pos (show _ ≤ 32 by have := robust_sizes h.fixed.1.row; omega))
  · have := hy.sources.1; show y.1.sources.length ≤ 33; omega
  · simp [begun, Tale.InTurn, p4]
  · simp [begun, Tale.masked, Tale.maskedIn, p4]
  · simp [begun, Tale.masked, Tale.maskedIn, p4]
  · simp [begun, Tale.masked, Tale.maskedIn, p4, p5]
  · simp [begun, Tale.released, Tale.releasedIn, p4, p6, Bounded]
  · simp [begun, Tale.released, Tale.releasedIn, p4]
  · have := congrArg List.length has.1
    have := hy.seats
    simp only [begun, seats_length, bytes_length] at *
    exact ⟨by rw [← ‹_ = coin.1.length›]; exact b.1.digest.property, hμ, by omega, by omega, pos, le⟩
  · simp [begun, Tale.masked, Tale.maskedIn, p4]
  · have : (begun g O μ S coin y).2.1.opened = 0 := by
      unfold Course.opened begun
      rcases g.profile.t.val with _ | n <;> rfl
    rw [this]
    refine ⟨by simp [begun], fun v mv => ?_⟩
    obtain rfl := List.eq_of_mem_replicate mv
    simp [begun, p4, List.range_succ]
  · have : (begun g O μ S coin y).2.1.opened = 0 := by
      unfold Course.opened begun
      rcases g.profile.t.val with _ | n <;> rfl
    rw [this]
    simp [begun, Tale.released, Tale.releasedIn, p4]

end Refine.FrazilRobust.Proof.Bureau
