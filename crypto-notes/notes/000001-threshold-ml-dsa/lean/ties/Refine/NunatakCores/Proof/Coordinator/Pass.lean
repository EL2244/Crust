import Refine.NunatakCores.Proof.Coordinator.Hold
import Refine.NunatakCores.Proof.Profile.Facts
import Rust.Std.Extra.VecAppend
/-! # The pass of a batch at the coordinator -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)

/-- The parts of attempt k, each with its name and its number. -/
abbrev partsAt (o : items.Order) (g : Bytes) (k : ℕ) := ((named o)[k]!.zip (namesOf o g k)).zipIdx
theorem named_at (o : items.Order) {k : ℕ} (hk : k < o.attempts.val.length) : (named o)[k]! = o.attempts.val[k].val.map (·.map nameId) := by
  simp [named, hk]
theorem namesOf_length (o : items.Order) (g : Bytes) {k : ℕ} (hk : k < o.attempts.val.length) :
    (namesOf o g k).length = o.attempts.val[k].val.length := by
  simp [namesOf, named, hk]
theorem namesOf_at (o : items.Order) (g : Bytes) {k j : ℕ} (hk : k < o.attempts.val.length) (hj : j < o.attempts.val[k].val.length) :
    (namesOf o g k)[j]'(by rw [namesOf_length o g hk]; exact hj) =
      (o.attempts.val[k].val[j].map nameId).getD (g, k * o.attempts.val[k].val.length + j) := by
  simp [namesOf, named, hk]

theorem hold_parts_spec (l : Items) (spent : Names) (w : coordinator.Work) (s : items.Seen) (k : Usize) (G : ℕ → Bytes) (n : ℕ)
    (hk : k.val < w.order.attempts.val.length) (hk' : k.val < s.attempts.val.length) (hk64 : k.val < 64)
    (hn : w.order.attempts.val[k.val].val.length = n) (hn7 : n ≤ 7) (nd : (s.g.val.map (·.1)).Nodup)
    (hl : l.val.length + spent.val.length + 8 < Usize.max) (hG : ∀ i, k.val * n ≤ i → gAt s.g.val i = G i) :
    coordinator.hold_parts l spent w s k ⦃ names l' spent' s' =>
      names.val.map nameId = namesOf w.order (bytes s.digest.val) k.val ∧
      (l'.val.map known, spent'.val.map nameId) = (partsAt w.order (bytes s.digest.val) k.val).foldl
        (holdP (bytes w.rid.val) (bytes s.digest.val) G k.val s.attempts.val[k.val].1) (l.val.map known, spent.val.map nameId) ∧
      s'.digest = s.digest ∧ s'.attempts = s.attempts ∧ s'.g.val.map (·.1) = s.g.val.map (·.1) ∧
      ∀ i, (k.val + 1) * n ≤ i → gAt s'.g.val i = G i ⦄ := by
  have := @usize_big
  unfold coordinator.hold_parts coordinator.hold_parts_loop
  step as ⟨v, hv⟩
  have hlen : (alloc.vec.Vec.len v).val = n := by simp [hv, hn]
  have hN := namesOf_length w.order (bytes s.digest.val) hk
  refine index_loop _ (fun j (x : Items × Names × items.Seen × Names) =>
    x.2.2.2.val.map nameId = (namesOf w.order (bytes s.digest.val) k.val).take j ∧
    (x.1.val.map known, x.2.1.val.map nameId) = ((partsAt w.order (bytes s.digest.val) k.val).take j).foldl
      (holdP (bytes w.rid.val) (bytes s.digest.val) G k.val s.attempts.val[k.val].1) (l.val.map known, spent.val.map nameId) ∧
    x.1.val.length + x.2.1.val.length ≤ l.val.length + spent.val.length + j ∧
    x.2.2.1.digest = s.digest ∧ x.2.2.1.attempts = s.attempts ∧ x.2.2.1.g.val.map (·.1) = s.g.val.map (·.1) ∧
    ∀ i, k.val * n + j ≤ i → gAt x.2.2.1.g.val i = G i) _ _ _ _ (by simp) ⟨by simp, by simp, by simp, rfl, rfl, rfl, hG⟩ ?_ ?_
  · rintro j it it' ⟨l1, sp1, s1, names⟩ hj e ⟨h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    rw [hlen] at hj
    simp only [coordinator.hold_parts_loop.body, e, bind_tc_ok]
    step with hold_spec l1 sp1 w s1 k j G hk (h5 ▸ hk') hk64 (by omega) (by omega) (h6 ▸ nd) (by omega) (by rw [hn]; exact h7 _ le_rfl)
      as ⟨x, l2, sp2, s2, a1, a2, a3, a4, a5, a6⟩
    have hnl : names.val.length = j.val := by
      have := congrArg List.length h1
      simp only [List.length_map, List.length_take] at this
      omega
    step as ⟨names1, hn1⟩
    have hx : (namesOf w.order (bytes s.digest.val) k.val)[j.val]'(by omega) = nameId x := by
      rw [namesOf_at _ _ hk (by omega), a1, h4]
    have hp : (partsAt w.order (bytes s.digest.val) k.val).take (j.val + 1) = (partsAt w.order (bytes s.digest.val) k.val).take j.val ++
        [((w.order.attempts.val[k.val].val[j.val].map nameId, nameId x), j.val)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [named_at _ hk]; omega)]
      simp [named_at _ hk, hx]
    have gr := (holdP_grows (bytes w.rid.val) (bytes s.digest.val) G k.val s.attempts.val[k.val].1 (l1.val.map known, sp1.val.map nameId)
      ((w.order.attempts.val[k.val].val[j.val].map nameId, nameId x), j.val) le_rfl).1
    simp only [h4, h5] at a2
    rw [← a2] at gr
    simp only [List.length_map] at gr
    refine ⟨_, rfl, ?_, ?_, by dsimp only; omega, a3.trans h4, a4.trans h5, a5.trans h6, fun i hi => ?_⟩
    · rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hx, hn1, List.map_append, h1]; rfl
    · rw [hp, List.foldl_append, ← h2]; exact a2
    · rw [a6 i (by rw [hn]; omega)]; exact h7 i (by omega)
  · rintro it it' ⟨l1, sp1, s1, names⟩ e ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [coordinator.hold_parts_loop.body, e, bind_tc_ok]
    rw [hlen] at h1 h2 h7
    rw [List.take_of_length_le (by omega)] at h1
    rw [List.take_of_length_le (by simp [named_at _ hk]; omega)] at h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h4, h5, h6, fun i hi => h7 i (by rw [Nat.add_mul] at hi; omega)⟩

/-- All parts of the attempts in a list. -/
def holdAll (o : items.Order) (rid g : Bytes) (G : ℕ → Bytes) (P : List Known × List Ident) (L : List ((Bool × alloc.vec.Vec U32) × ℕ)) :=
  L.foldl (fun P a => (partsAt o g a.2).foldl (holdP rid g G a.2 a.1.1) P) P
def dueOf (o : items.Order) (g : Bytes) (a : (Bool × alloc.vec.Vec U32) × ℕ) : Due := ⟨(g, a.2), namesOf o g a.2, nats a.1.2.val⟩

theorem foldl_grows (rid g G k void) {m : ℕ} (L : List ((Option Ident × Ident) × ℕ)) (hL : ∀ x ∈ L, x.2 ≤ m) (P) :
    Grows m L.length P (L.foldl (holdP rid g G k void) P) := by
  induction L generalizing P with
  | nil => exact .refl ..
  | cons x L ih =>
    rw [List.length_cons, Nat.add_comm]
    exact (holdP_grows rid g G k void P x (hL x (by simp))).trans (ih (fun y hy => hL y (by simp [hy])) _)
theorem partsAt_grows (o : items.Order) (rid g G void P) {k n : ℕ} (hk : k < o.attempts.val.length) (hn : o.attempts.val[k].val.length = n + 1) :
    Grows n (n + 1) P ((partsAt o g k).foldl (holdP rid g G k void) P) := by
  have e : (partsAt o g k).length = n + 1 := by simp [named_at _ hk, namesOf_length _ _ hk, hn]
  rw [← e]
  refine foldl_grows _ _ _ _ _ _ (fun x hx => ?_) _
  have := List.snd_lt_of_mem_zipIdx hx
  simp only [List.length_zipIdx] at e
  omega

theorem hold_all_spec (l : Items) (spent : Names) (w : coordinator.Work) (s : items.Seen) (n : ℕ) (hs : FitSeen w.order s)
    (h64 : w.order.attempts.val.length ≤ 64) (hn : ∀ a ∈ w.order.attempts.val, a.val.length = n + 1) (hn6 : n ≤ 6)
    (hl : l.val.length + spent.val.length < 2 ^ 30) :
    coordinator.hold_all l spent w s ⦃ r l' spent' s' =>
      r.1.val.map nameId = s.attempts.val.zipIdx.flatMap (fun a => namesOf w.order (bytes s.digest.val) a.2) ∧ r.1.val.length ≤ 448 ∧
      r.2.val.map due = (s.attempts.val.zipIdx.filter (!·.1.1)).map (dueOf w.order (bytes s.digest.val)) ∧
      (l'.val.map known, spent'.val.map nameId) = holdAll w.order (bytes w.rid.val) (bytes s.digest.val) (gAt s.g.val)
        (l.val.map known, spent.val.map nameId) s.attempts.val.zipIdx ∧
      Grows n 448 (l.val.map known, spent.val.map nameId) (l'.val.map known, spent'.val.map nameId) ∧ s'.digest = s.digest ⦄ := by
  have := @usize_big
  have hc : s.attempts.val.length = w.order.attempts.val.length := by simpa [named] using hs.count
  unfold coordinator.hold_all coordinator.hold_all_loop
  refine spec_bind (index_loop _ (fun k (x : Items × Names × items.Seen × Names × alloc.vec.Vec coordinator.Ready) =>
    x.2.2.2.1.val.map nameId = (s.attempts.val.zipIdx.take k).flatMap (fun a => namesOf w.order (bytes s.digest.val) a.2) ∧
    x.2.2.2.1.val.length = k * (n + 1) ∧
    x.2.2.2.2.val.map due = ((s.attempts.val.zipIdx.take k).filter (!·.1.1)).map (dueOf w.order (bytes s.digest.val)) ∧
    (x.1.val.map known, x.2.1.val.map nameId) = holdAll w.order (bytes w.rid.val) (bytes s.digest.val) (gAt s.g.val)
      (l.val.map known, spent.val.map nameId) (s.attempts.val.zipIdx.take k) ∧
    Grows n (k * (n + 1)) (l.val.map known, spent.val.map nameId) (x.1.val.map known, x.2.1.val.map nameId) ∧
    x.2.2.1.digest = s.digest ∧ x.2.2.1.attempts.val.length = s.attempts.val.length ∧
    (∀ j, k ≤ j → x.2.2.1.attempts.val[j]? = s.attempts.val[j]?) ∧ x.2.2.1.g.val.map (·.1) = s.g.val.map (·.1) ∧
    ∀ i, k * (n + 1) ≤ i → gAt x.2.2.1.g.val i = gAt s.g.val i)
    (fun x => x.2.2.2.1.val.map nameId = s.attempts.val.zipIdx.flatMap (fun a => namesOf w.order (bytes s.digest.val) a.2) ∧
      x.2.2.2.1.val.length ≤ 448 ∧ x.2.2.2.2.val.map due = (s.attempts.val.zipIdx.filter (!·.1.1)).map (dueOf w.order (bytes s.digest.val)) ∧
      (x.1.val.map known, x.2.1.val.map nameId) = holdAll w.order (bytes w.rid.val) (bytes s.digest.val) (gAt s.g.val)
        (l.val.map known, spent.val.map nameId) s.attempts.val.zipIdx ∧
      Grows n 448 (l.val.map known, spent.val.map nameId) (x.1.val.map known, x.2.1.val.map nameId) ∧ x.2.2.1.digest = s.digest)
    _ _ _ (by simp) ⟨by simp, by simp, by simp, by simp [holdAll], by simpa using Grows.refl .., rfl, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨l1, sp1, s1, all, new⟩ hk e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have hk : k.val < w.order.attempts.val.length := by simpa using hk
    have hm : k.val * (n + 1) ≤ 63 * 7 := Nat.mul_le_mul (by omega) (by omega)
    have hlen := hn _ (List.getElem_mem hk)
    have hat : s1.attempts.val[k.val]'(by omega) = s.attempts.val[k.val] := by
      have := h8 k.val le_rfl
      rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
    have g1 := h5.1
    simp only [List.length_map] at g1
    simp only [coordinator.hold_all_loop.body, e, bind_tc_ok]
    step with hold_parts_spec l1 sp1 w s1 k (gAt s.g.val) (n + 1) hk (by omega) (by omega) hlen (by omega) (h9 ▸ hs.once) (by omega) h10
      as ⟨names, l2, sp2, s2, a1, a2, a3, a4, a5, a6⟩
    rw [h6] at a1 a2 a3
    rw [hat] at a2
    have hnl : names.val.length = n + 1 := by
      have := congrArg List.length a1
      rwa [List.length_map, namesOf_length _ _ hk, hlen] at this
    step with extend_spec' items.Name.Insts.CoreCloneClone (fun _ => rfl) all names.deref (by simp; omega) as ⟨all1, b1⟩
    simp only [deref_val] at b1
    have ht : s.attempts.val.zipIdx.take (k.val + 1) = s.attempts.val.zipIdx.take k.val ++ [(s.attempts.val[k.val], k.val)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
    have c1 : all1.val.map nameId = (s.attempts.val.zipIdx.take (k.val + 1)).flatMap (fun a => namesOf w.order (bytes s.digest.val) a.2) := by
      rw [ht, b1, List.map_append, h1, a1]; simp
    have c2 : all1.val.length = (k.val + 1) * (n + 1) := by rw [b1, List.length_append, h2, hnl]; ring
    have c4 : (l2.val.map known, sp2.val.map nameId) = holdAll w.order (bytes w.rid.val) (bytes s.digest.val) (gAt s.g.val)
        (l.val.map known, spent.val.map nameId) (s.attempts.val.zipIdx.take (k.val + 1)) := by
      rw [ht, holdAll, List.foldl_append]; rw [holdAll] at h4; rw [← h4]; exact a2
    have c5 : Grows n ((k.val + 1) * (n + 1)) (l.val.map known, spent.val.map nameId) (l2.val.map known, sp2.val.map nameId) := by
      rw [Nat.add_mul, Nat.one_mul, a2]; exact h5.trans (partsAt_grows _ _ _ _ _ _ hk hlen)
    have hk2 : k.val < s2.attempts.val.length := by rw [a4]; omega
    have hat2 : s2.attempts.val[k.val] = s.attempts.val[k.val] := by simp only [a4]; exact hat
    step as ⟨void, d, hv⟩
    rw [hat2] at hv
    split
    · rename_i cv
      refine (spec_ok _).2 ⟨_, rfl, c1, c2, ?_, c4, c5, a3, by rw [a4]; exact h7, fun j hj => by rw [a4]; exact h8 j (by omega), a5.trans h9, a6⟩
      rw [ht, List.filter_append, h3, ← hv]; simp [cv]
    · rename_i cv
      step as ⟨b2, v1, back, d1, d2⟩
      rw [hat2] at d1
      simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
      have hnew : new.val.length ≤ k.val := by
        have := congrArg List.length h3
        have h := List.length_filter_le (fun x : (Bool × alloc.vec.Vec U32) × ℕ => !x.1.1) (s.attempts.val.zipIdx.take k.val)
        simp only [List.length_map, List.length_take] at this h
        omega
      step as ⟨new1, d3⟩
      refine ⟨_, rfl, c1, c2, ?_, c4, c5, a3, ?_, fun j hj => ?_, a5.trans h9, a6⟩
      · rw [ht, List.filter_append, d3, List.map_append, h3, List.map_append]
        have : b2 = false := by have := hv.trans d1.symm; simp only [Prod.mk.injEq] at this; rw [← this.1]; simpa using cv
        simp only [List.map_cons, List.map_nil, List.filter_cons, this, Bool.not_false, if_true, List.filter_nil, due, dueOf, a1, a3, ← d1]
      · simp only [d2, alloc.vec.Vec.set_val_eq, List.length_set, a4]; exact h7
      · simp only [d2, alloc.vec.Vec.set_val_eq, a4]
        rw [List.getElem?_set_ne (by omega)]; exact h8 j (by omega)
  · rintro it it' ⟨l1, sp1, s1, all, new⟩ e ⟨h1, h2, h3, h4, h5, h6, -⟩
    simp only [coordinator.hold_all_loop.body, e, bind_tc_ok]
    have hl' : (alloc.vec.Vec.len w.order.attempts).val = w.order.attempts.val.length := by simp
    rw [hl'] at h1 h2 h3 h4 h5
    rw [List.take_of_length_le (by simp; omega)] at h1 h3 h4
    have hm : w.order.attempts.val.length * (n + 1) ≤ 64 * 7 := Nat.mul_le_mul h64 (by omega)
    exact (spec_ok _).2 ⟨_, rfl, h1, by dsimp only at h2 ⊢; omega, h3, h4, ⟨h5.1.trans (by omega), h5.2⟩, h6⟩
  · rintro ⟨l1, sp1, s1, all, new⟩ h
    exact (spec_ok _).2 h

theorem pass_eq (b : Board) (w : coordinator.Work) (s : items.Seen) : b.pass w s =
    let g := bytes s.digest.val
    let P := holdAll w.order (bytes w.rid.val) g (gAt s.g.val) (b.items, b.spent) s.attempts.val.zipIdx
    { b with
      items := P.1, spent := P.2, work := none, ended := some (g, s.attempts.val.zipIdx.flatMap fun a => namesOf w.order g a.2),
      ready := ((s.attempts.val.zipIdx.filter (!·.1.1)).map (dueOf w.order g)).reverse ++ b.ready,
      counts := { b.counts with void := b.counts.void + (s.attempts.val.zipIdx.filter (·.1.1)).length } } := by
  have key : ∀ (L : List ((Bool × alloc.vec.Vec U32) × ℕ)) (b : Board), L.foldl (fun b a =>
      (partsAt w.order (bytes s.digest.val) a.2).foldl (Board.hold (bytes w.rid.val) s a.2 a.1.1) b) b =
      { b with items := (holdAll w.order (bytes w.rid.val) (bytes s.digest.val) (gAt s.g.val) (b.items, b.spent) L).1,
               spent := (holdAll w.order (bytes w.rid.val) (bytes s.digest.val) (gAt s.g.val) (b.items, b.spent) L).2 } := by
    intro L
    induction L with
    | nil => intro b; rfl
    | cons a L ih => intro b; rw [List.foldl_cons, ih, foldl_hold]; rfl
  unfold Board.pass
  dsimp only
  rw [key]
  rfl

/-- pass reads the order and the name of the batch in work alone. -/
theorem pass_spec (W : Words64) (c : Coordinator) (w w' : coordinator.Work) (s : items.Seen) (b : Board) (hw : c.work = some w')
    (ho : w'.order = w.order ∧ w'.rid = w.rid) (hb : board c = { b with work := some w' }) (hf : FitCoordinator c) (hr : Room b)
    (hs : FitSeen w.order s) : Coordinator.pass c s ⦃ c' => Becomes c c' (b.pass w s) ⦄ := by
  have := @usize_big
  obtain ⟨h64, hn⟩ := hf.work w' hw
  have st := hf.group.row.block_eq
  have e1 : c.items.val.map known = b.items := congrArg Board.items hb
  have e2 : c.spent.val.map nameId = b.spent := congrArg Board.spent hb
  have e3 : c.ready.val.map due = b.ready := congrArg Board.ready hb
  have e4 : c.counts.void.val = b.counts.void := congrArg (·.counts.void) hb
  obtain ⟨r1, -, r2⟩ := hr
  have l1 := congrArg List.length e1
  have l2 := congrArg List.length e2
  have l3 := congrArg List.length e3
  simp only [List.length_map] at l1 l2 l3
  have h64' : w'.order.attempts.val.length ≤ 64 := by simpa [named] using h64
  have hn' : ∀ a ∈ w'.order.attempts.val, a.val.length = c.group.profile.stages.val + 1 := fun a ha => by
    have := hn _ (List.mem_map_of_mem (f := fun a : alloc.vec.Vec (Option items.Name) => a.val.map (·.map nameId)) ha)
    rw [List.length_map] at this; omega
  have hc : s.attempts.val.length = w'.order.attempts.val.length := by have := hs.count; rw [← ho.1] at this; simpa [named] using this
  unfold Coordinator.pass
  simp only [core.option.Option.take, hw]
  step with hold_all_spec c.items c.spent w' s c.group.profile.stages.val (ho.1 ▸ hs) h64' hn' (by omega) (by omega)
    as ⟨r, l', sp', s', a1, a2, a3, a4, a5, a6⟩
  obtain ⟨all, new⟩ := r
  dsimp only at a1 a2 a3 ⊢
  have n1 : new.val.length = (s.attempts.val.zipIdx.filter (!·.1.1)).length := by simpa using congrArg List.length a3
  have n2 := List.length_eq_length_filter_add (l := s.attempts.val.zipIdx) (·.1.1)
  rw [List.length_zipIdx] at n2
  step as ⟨i2, hi2⟩
  simp only [lift, bind_tc_ok]
  have hi3 : (UScalar.cast .U64 i2).val = (s.attempts.val.zipIdx.filter (·.1.1)).length := by
    rw [usize_cast_u64, hi2, vec_len_val, vec_len_val]; omega
  step as ⟨i4, hi4⟩
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step as ⟨v2, v3, hv2, hv3⟩
  have fits : (v3.val ++ c.ready.val).length ≤ Usize.max := by simp [hv3]; omega
  simp only [alloc.vec.Vec.append, dif_pos fits, bind_tc_ok]
  rw [ho.1, ho.2] at a4
  rw [ho.1] at a1 a3
  have rd : (v3.val ++ c.ready.val).map due = ((s.attempts.val.zipIdx.filter (!·.1.1)).map (dueOf w.order (bytes s.digest.val))).reverse ++ b.ready := by
    rw [List.map_append, e3, hv3, ← a3]; simp
  refine (spec_ok _).2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨hf.group, hf.key, hf.limits, hf.roles, hf.approvers, ⟨hf.asked.1.trans (by simpa using a5.2.1), hf.asked.2⟩, a5.2.2 hf.parts, ?_,
      hf.current, hf.ahead, hf.macs, by simp, ?_⟩
    · intro a ha
      simp only [board, alloc.vec.Vec.from_val, rd] at ha
      rcases List.mem_append.1 ha with h | h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h)
        have hx := (List.mem_filter.1 hx).1
        have hk := List.snd_lt_of_mem_zipIdx hx
        have hk' : x.2 < w'.order.attempts.val.length := by omega
        refine ⟨?_, ?_⟩
        · show (namesOf w.order _ x.2).length = 1 + c.group.profile.stages.val
          rw [← ho.1, namesOf_length _ _ hk', hn' _ (List.getElem_mem hk')]; omega
        · show (nats x.1.2.val).length = _
          rw [nats_length]; exact hs.differences _ (List.fst_mem_of_mem_zipIdx hx)
      · exact hf.ready a (by rw [← e3] at h; exact h)
    · intro x hx
      simp only [board, Option.map_some, Option.mem_def, Option.some.injEq] at hx
      rw [← hx]; simpa using a2
  · rw [pass_eq, ← e1, ← e2]
    dsimp only
    rw [← a4, ← rd, ← a1, ← a6, ← hi3, ← e4, ← hi4]
    have := hb
    cases b
    simp only [board, Board.mk.injEq, alloc.vec.Vec.from_val] at this ⊢
    obtain ⟨-, -, t1, t2, -, -, -, t3, t4, t5, t6, t7, t8, t9, t10⟩ := this
    simp [t1, t2, t3, t4, t5, t6, t7, t8, t9, ← t10]

end Refine.NunatakCores.Proof.Coord
