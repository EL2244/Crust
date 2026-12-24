import Coordinator.GFit
import Coordinator.GViewA
import Coordinator.LFormC
/-! Disclosures give one run of the engine, which passes the tests. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place}
variable {Y : Place → Rerun}

theorem gv_zip {β : Type} {G : List Place} (nd : G.Nodup) (f : Nat → β) : (G.zipIdx.map fun j => (j.1, f j.2)) = G.map fun j => (j, f (G.idxOf j)) :=
  List.ext_getElem (by simp) fun u h1 h2 => by
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, nd.idxOf_getElem]
theorem gv_tell (g : Ctx o x) (a : i ∈ x.c.R.places) {B : Ledger} {d tags binds : Bytes} (b : IsBytes d) {Z : Rerun}
    (h : (tell o x.c B True i d tags binds).2 = some Z) : ∃ k : Place → Bytes, Z = ⟨i, Z.seeds, (x.mates 2 i).map fun j => (j, k j), zeroOm, []⟩ ∧
      Z.seeds.length = x.c.seedNo i ∧ (∀ s ∈ Z.seeds, Octs 64 s) ∧ binds = bindsOf o x.c B i Z.seeds Z.rk := by
  have nd := (g.len ((g.speaks 2 i).2 a)).2.2
  have m : x.mates 2 i = x.c.R.places.filter (· ≠ i) := g.mates 2 i
  unfold tell at h
  dsimp only at h
  rw [← m] at h
  generalize e : L.strip o _ B.rid i true _ = s at h
  split at h; · cases h
  split at h; · cases h
  next l =>
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  next q =>
  cases h
  have l' : s.length = 64 + 64 * (x.c.seedNo i + (x.mates 2 i).length) := by
    rw [← e, strip_len, List.length_drop, Classical.not_not.1 l]; omega
  have sb : IsBytes s := e ▸ xor_bytes (fun y hy => b y (List.mem_of_mem_drop hy)) (octs_take _ _).2
  refine ⟨fun j => cut s (64 + 64 * (x.c.seedNo i + (x.mates 2 i).idxOf j)) 64, ?_, SF.ltab _ _, fun z hz => ?_, Classical.not_not.1 q⟩
  · rw [gv_zip nd fun u => cut s (64 + 64 * (x.c.seedNo i + u)) 64]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    have := List.mem_range.1 hu
    exact ⟨by rw [cut, List.length_take, List.length_drop]; omega, ib_cut sb _ _⟩
theorem gv_hash {B : Ledger} {s : List Bytes} {G : List Place} (k : Place → Bytes) (h : j ∈ G) :
    cut (bindsOf o x.c B i s (G.map fun j => (j, k j))) (192 * (s.length + G.idxOf j)) 192 = (o.ro (.key (k j) (.rkHash B.rid (lo i j) (hi i j)))).take 192 := by
  rw [← List.append_nil (bindsOf ..)]
  refine fa_cut [] ?_ (fc_all _ _ _ _)
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_zipIdx, Nat.add_sub_cancel_left, List.map_map, map_idxOf _ h]
  rfl
theorem told_of (g : Ctx o x) (c : x.Came o 2) {d : Place → Bytes} (b : ∀ i ∈ x.c.R.places, IsBytes (d i))
    (h : ∀ i ∈ x.c.R.places, (tell o x.c (x.ledger o n) True i (d i) (x.tags 2 d i) (x.binds o i)).2 = some (Y i)) :
    let k := fun i j => ((Y i).rk.lookup j).getD []; let u := fun i j => (o.ro (.key (k i j) (.rkHash (x.rs o 2).rid (lo i j) (hi i j)))).take 64
    (∀ i ∈ x.c.R.places, ∀ j ∈ x.mates 2 i, u i j = u j i → k i j = k j i) → Told x Y := by
  intro k u calm
  have one : ∀ i ∈ x.c.R.places, (Y i = ⟨i, (Y i).seeds, (x.mates 2 i).map fun j => (j, k i j), zeroOm, []⟩ ∧ (Y i).seeds.length = x.c.seedNo i ∧
      ∀ s ∈ (Y i).seeds, Octs 64 s) ∧ ∀ j ∈ x.mates 2 i, (x.hash77 o i j).take 64 = u i j := fun i a => by
    obtain ⟨v, e1, e2, e3, e4⟩ := gv_tell g a (b i a) (h i a)
    have r : (Y i).rk = (x.mates 2 i).map fun j => (j, v j) := congrArg Rerun.rk e1
    have kv : ∀ j ∈ x.mates 2 i, k i j = v j := fun j m => by show ((Y i).rk.lookup j).getD [] = _; rw [r, lookup_pair v m]; rfl
    refine ⟨⟨e1.trans ?_, e2, e3⟩, fun j m => ?_⟩
    · rw [List.map_congr_left fun j m => congrArg (j, ·) (kv j m)]
    · rw [Mixed.hash77, e4, r, ← e2, gv_hash v m, fa_take _ (by decide), ← kv j m]; rfl
  refine ⟨k, fun i a => ⟨fun j m => calm i a j m ?_, (one i a).1⟩⟩
  have s := (g.speaks 2 i).2 a
  have m' := g.mem.1 m
  rw [← (one i a).2 j m, ← (one j ((g.speaks 2 j).1 m'.1)).2 i (g.mem.2 ⟨s, m'.2.symm⟩), (c i s).2.2.2 rfl j m]
theorem twin_send (g : Ctx o x) (h : Told x Y) (a : i ∈ x.c.R.places) {r : Nat} (hr : r < 17) :
    x.c.R.send ((twin o x i Y r).view o x.c (x.ledger o n)) .nil i ((play o x Y r).tr i) = ((play o x Y (r + 1)).h.getD r .nil) i := by
  obtain ⟨k, h⟩ := h
  obtain ⟨-, -, pk, -, -, i17, -⟩ := g.par
  have pm : ∀ i, x.mates 2 i = partners x.c.R i := fun i => by rw [partners, if_pos (.inr pk), g.mates]; rfl
  have rk : ∀ i ∈ x.c.R.places, Spec.fetch o x.c.R i (x.rs o 2).rid (fun _ => zeros 64) (Y i).rk = gvStrm o x.c.R (x.rs o 2).rid (zeros 64) k i :=
    fun i a => by rw [show (Y i).rk = _ from congrArg Rerun.rk (h i a).2.1, pm]; rfl
  have me : (Y i).i = i := congrArg Rerun.i (h i a).2.1
  have v : (twin o x i Y r).view o x.c (x.ledger o n) =
      view (alone x.c.R i).C (twin o x i Y r).ω i ⟨fun _ => true, gvStrm o x.c.R (x.rs o 2).rid (zeros 64) k i, .nil⟩ := by
    rw [← rk i a]
    show view (alone x.c.R (Y i).i).C _ (Y i).i ⟨_, Spec.fetch o x.c.R (Y i).i _ _ (Y i).rk, _⟩ = _
    rw [me]; rfl
  have s := gv_view (o := o) (rid := (x.rs o 2).rid) (z := zeros 64) (k := k) a
    (fun b m ne => (h i a).1 b (g.mem.2 ⟨(g.speaks 2 b).2 m, ne⟩)) (ω := (twin o x i Y r).ω) (ω' := om o x Y)
    (by unfold twin; dsimp only; split <;> rfl) (by unfold twin; dsimp only; split <;> rfl)
    (fun _ _ b _ _ => ite_congr rfl (fun m => by rw [← rk b m]) fun _ => rfl) (fun _ _ b _ _ => ite_congr rfl (fun m => by rw [← rk b m]) fun _ => rfl) .nil
  rw [v, show (play o x Y (r + 1)).h.getD r .nil = _ from fb_get _ _ _ _ _ (Nat.lt_succ_self r), E2E.Hon.msg,
    if_pos ((sends_iff g.ok (by omega) i).2 a)]
  by_cases z : r = 0
  · subst z; exact send_blk g.ok s _ _ (.inr rfl)
  · have e : ∀ u v : View, u.s = v.s → u.blk = v.blk → u = v := fun ⟨_, _⟩ ⟨_, _⟩ x y => by cases x; cases y; rfl
    rw [e _ _ s (by unfold twin; dsimp only; rw [if_neg z]; rfl)]
    rfl
theorem play_tests (g : Ctx o x) (h : ¬ E2E.Hon.FewP x.c.R (om o x Y).1) {r : Nat} (hr : r < 17) :
    x.c.R.test (play o x Y r).cs ((play o x Y (r + 1)).cs.getD r .nil) ∧
    ∀ u k, u < x.c.R.task.R → k < x.c.R.kap → LK.NzSquare (E2E.Hon.opened x.c.R (play o x Y 1).cs (play o x Y 2).h 3 u k) :=
  gv_tests g.ok g.par.2.1 g.words h hr
end Threshold.Moulin.Out.G
