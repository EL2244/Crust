import Coordinator.LFollow
import Honest.SForm
import Honest.SSeal
import MoulinProg.SCases
import MoulinProg.SRunA
/-! Sealed messages as bytes, and the cases of a step. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
variable {o : Ops} {c : Lot} {B B' : Ledger} {P : SP} {x y : Bytes} {f : File}

theorem fa_len (b : Big) (n : Nat) : (b.take n).length = n := JPf.length_take' b n
theorem fa_take (b : Big) {m n : Nat} (h : m ≤ n) : (b.take n).take m = b.take m := by
  unfold Big.take tab; rw [← List.map_take, List.take_range, Nat.min_eq_left h]
theorem fa_xtake (a s : Bytes) (n : Nat) : (xorB a s).take n = xorB (a.take n) (s.take n) := List.take_zipWith
theorem fa_zero : ∀ (n : Nat) (a s : Bytes), a.length = n → s.length = n → (xorB a s = zeros n ↔ a = s) ∧ xorB (zeros n) a = a
  | 0, [], [], _, _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
  | n + 1, u :: a, v :: s, h, k => by
    have z := fa_zero n a s (Nat.succ.inj h) (Nat.succ.inj k)
    simp only [zeros, xorB] at z
    simp only [zeros, xorB, List.replicate_succ, List.zipWith_cons_cons, List.cons.injEq, z.1, z.2, Nat.zero_xor, and_true]
    exact and_congr_left fun _ => ⟨fun e => by rw [← Nat.zero_xor v, ← e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero], fun e => e ▸ Nat.xor_self _⟩
theorem strip_len (z : Bytes) (t : Y) (i : Place) (w : Bool) (a : Bytes) : (strip o z t i w a).length = a.length :=
  (Hon.xor_cancel (Nat.le_of_eq (fa_len ..).symm)).2
theorem strip_strip (z : Bytes) (t : Y) (i : Place) (w : Bool) (a : Bytes) : strip o z t i w (strip o z t i w a) = a := by
  rw [strip, strip_len]; exact (Hon.xor_cancel (Nat.le_of_eq (fa_len ..).symm)).1
theorem strip_take (z : Bytes) (t : Y) (i : Place) (w : Bool) {a : Bytes} {n : Nat} (h : n ≤ a.length) :
    (strip o z t i w a).take n = strip o z t i w (a.take n) := by
  rw [strip, strip, fa_xtake, fa_take _ h, List.length_take, Nat.min_eq_left h]
/-- The first bytes of a text with zeros under a stream, and the test on them. -/
theorem strip_head (z : Bytes) (t : Y) (i : Place) (w : Bool) {a : Bytes} (h : a.take 64 = zeros 64) :
    (strip o z t i w a).take 64 = (o.ro (.key z (.stream t i w))).take 64 := by
  have l : 64 ≤ a.length := by have := congrArg List.length h; rw [List.length_take, zeros, List.length_replicate] at this; omega
  rw [strip_take _ _ _ _ l, h, strip, show (zeros 64).length = 64 from List.length_replicate]
  exact (fa_zero 64 _ (zeros 64) (fa_len ..) List.length_replicate).2
theorem strip_opens (z : Bytes) (t : Y) (i : Place) (w : Bool) {a : Bytes} (l : 64 ≤ a.length) :
    (strip o z t i w a).take 64 = zeros 64 ↔ a.take 64 = (o.ro (.key z (.stream t i w))).take 64 := by
  have e : (a.take 64).length = 64 := by rw [List.length_take]; omega
  rw [strip_take _ _ _ _ l, strip, e]
  exact (fa_zero 64 _ _ e (fa_len ..)).1
theorem plain_head (m : Inner) (keys : List Bytes) : (plain m keys).take 64 = zeros 64 ∧ (plain m keys).drop 64 = keys.flatten ++ encM m := by
  rw [plain, List.append_assoc]; exact ⟨List.take_left' List.length_replicate, List.drop_left' List.length_replicate⟩
theorem CalmS.eq {t : Y} {w : Bool} {G : List Place} {z : Bytes} (h : CalmS o P t w G z)
    (e : (o.ro (.key z (.stream t P.i w))).take 64 = (o.ro (.key (sumKey o P t w G) (.stream t P.i w))).take 64) : z = sumKey o P t w G :=
  h e
/-- A sum that opens the string of P is the true one. -/
theorem CalmS.opens {t : Y} {w : Bool} {G : List Place} {z a : Bytes} (h : CalmS o P t w G z) (ha : a.take 64 = zeros 64)
    (e : (strip o z t P.i w (strip o (sumKey o P t w G) t P.i w a)).take 64 = zeros 64) : z = sumKey o P t w G := by
  have l : 64 ≤ a.length := by have := congrArg List.length ha; rw [List.length_take, zeros, List.length_replicate] at this; omega
  rw [strip_opens _ _ _ _ (by rw [strip_len]; exact l), strip_head _ _ _ _ ha] at e
  exact h.eq e.symm
theorem fa_cut {n : Nat} {v : Bytes} (r : Bytes) : ∀ {l : List Bytes} {u : Nat}, l[u]? = some v → (∀ a ∈ l, a.length = n) → cut (l.flatten ++ r) (n * u) n = v
  | a :: l, 0, e, h => by
    cases e; rw [cut, Nat.mul_zero, List.drop_zero, List.flatten_cons, List.append_assoc]; exact List.take_left' (h _ List.mem_cons_self)
  | a :: l, u + 1, e, h => by
    rw [cut, List.flatten_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h _ List.mem_cons_self)]
    exact fa_cut r e fun a m => h a (List.mem_cons_of_mem _ m)
theorem fa_flat {n : Nat} : ∀ {l : List Bytes}, (∀ a ∈ l, a.length = n) → l.flatten.length = n * l.length
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatten_cons, List.length_append, h a List.mem_cons_self, fa_flat fun a m => h a (List.mem_cons_of_mem _ m), List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem fa_cut_add (p a : Bytes) {k u n : Nat} (h : p.length = k) : cut (p ++ a) (k + u) n = cut a u n := by
  rw [cut, cut, ← List.drop_drop, List.drop_left' h]
/-- The parts of a sealed message. -/
theorem sealed_parts (t : Y) (w : Bool) (G H : List Place) (m : Inner) (keys : List Bytes) :
    let a := outOf (sealed o P t w G H m keys)
    a.length = 64 * G.length + 64 * H.length + (plain m keys).length ∧
    a.drop (64 * G.length + 64 * H.length) = strip o (sumKey o P t w G) t P.i w (plain m keys) ∧
    ∀ (u : Nat) j, H[u]? = some j → cut a (64 * G.length + 64 * u) 64 = (o.ro (.key (derive o (P.pk j) (.vtag j P.i t w)) (.thash t j P.i))).take 64 := by
  intro a
  have l1 : ((G.map fun j => (j, derive o (P.pk j) (.vtag P.i j t w))).flatMap (·.2)).length = 64 * G.length := by
    rw [List.flatMap_map]; exact Hon.SF.lflat _ _ 64 fun _ => fa_len ..
  have h2 : ∀ b ∈ tagHashes o P t w H, b.length = 64 := fun b hb => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; exact fa_len ..
  have l2 : (tagHashes o P t w H).flatten.length = 64 * H.length := by rw [fa_flat h2, Spec.tagHashes, List.length_map]
  have e : a = (G.map fun j => (j, derive o (P.pk j) (.vtag P.i j t w))).flatMap (·.2) ++ (tagHashes o P t w H).flatten ++
    strip o (sumKey o P t w G) t P.i w (plain m keys) := rfl
  refine ⟨by rw [e, List.length_append, List.length_append, l1, l2, strip_len], by rw [e]; exact List.drop_left' (by rw [List.length_append, l1, l2]),
    fun u j hj => ?_⟩
  rw [e, List.append_assoc, fa_cut_add _ _ l1]
  exact fa_cut _ (by rw [Spec.tagHashes, List.getElem?_map, hj]; rfl) h2
/-- Tags that meet the hashes in a last message give the true sum. -/
theorem CalmT.meets {t : Y} {w : Bool} {G : List Place} {tags : Bytes} {m : Inner} {keys : List Bytes} (h : CalmT o P t w G tags)
    (k : Meets o t P.i G tags (outOf (sealed o P t w G G m keys))) : tagSum G.length tags = sumKey o P t w G := by
  refine congrArg sumOf (List.ext_getElem (by simp [tab]) fun u h1 h2 => ?_)
  have lt : u < G.length := by simpa using h2
  have g := List.getElem?_eq_getElem lt
  have e := (k u _ g).trans ((sealed_parts t w G G m keys).2.2 u _ g)
  simp only [tab, List.getElem_map, List.getElem_range]
  exact h.2 u _ g e

theorem fa_ne {l : List Place} {i : Place} (nd : l.Nodup) (h : i ∈ l) : (l.filter (· ≠ i)).length = l.length - 1 := by
  rw [← List.length_erase_of_mem h, nd.erase_eq_filter]
  exact congrArg List.length (List.filter_congr fun _ _ => by simp only [ne_eq, decide_not, bne]; rfl)
theorem Follows.par (h : Follows o c B P) : c.U.par P.hd = c.R ∧ c.R.Ok ∧ c.R.kind = .batch ∧ c.R.pk ∧ c.R.k = 10 ∧ c.R.K = 32 ∧ P.hd.kind = .batch ∧
    P.i ∈ c.R.places ∧ c.R.task.Ka = 8 ∧ nPairs c.R = 40 ∧ (c.R.places.filter (· ≠ P.i)).length = c.R.places.length - 1 := by
  have e : c.U.par P.hd = c.R := by rw [h.task.1]; rfl
  have ok : c.R.Ok := e ▸ h.inv.ok
  have kb : c.R.kind = .batch := h.task.2.2.1
  obtain ⟨p, k, n⟩ := Hon.kind_bt ok kb
  have me : P.i ∈ c.R.places := e ▸ h.inv.me.1
  have t := JPf.Pk.task_eq p ok
  have a : c.R.task.Ka = 8 := by rw [Index.Task.Ka, t.2.2.2.1, n]; rfl
  refine ⟨e, ok, kb, p, k, n, by rw [h.task.1]; exact kb, me, a, by rw [nPairs, if_pos p, Index.Task.Kc, a, t.2.2.2.1, n], ?_⟩
  exact fa_ne (JPf.places_nodup h.task.2.2.2.2) me
/-- Where P stands. -/
theorem Follows.at (h : Follows o c B P) (r : 2 ≤ B.round) :
    (P.cs = none ∧ B.round ≤ 18 ∧ (P.t.tr P.i).length + 2 = B.round ∧ P.round = B.round ∧ P.phases = []) ∨
    ∃ cs, P.cs = some cs ∧ P.i ∈ c.R.S ∧ 19 ≤ B.round ∧ B.round = cs.length + 2 := by
  obtain ⟨e, ok, kb, p, k, -⟩ := h.par
  have st := Hon.stop_cases ok P.i
  rw [kb] at st
  cases g : P.cs with
  | none =>
    have a := (h.inv.run (by rw [(h.ids r).1]; rfl)).2 g
    have b := h.round.1
    rw [e] at a
    have : (P.t.tr P.i).length ≤ 16 := by
      rcases st with z | ⟨-, -, -, ⟨m, z⟩ | ⟨-, z, -⟩⟩ | z
      · cases z.1
      · have := a.2.2 ⟨.inl (by rw [kb]; decide), fun u => u.2 m⟩; omega
      · omega
      · cases z.1
    exact .inl ⟨rfl, by omega, by omega, by omega, (h.inv.idle fun ⟨_, z, _⟩ => by rw [g] at z; cases z).2⟩
  | some cs =>
    have a := h.inv.post cs g
    have b := h.round.2.2.2 cs g
    rw [e] at a
    rcases st with z | ⟨-, -, -, ⟨m, z⟩ | ⟨-, -, z⟩⟩ | z
    · cases z.1
    · exact .inr ⟨cs, rfl, m, by omega, b⟩
    · exact absurd a.1 z
    · cases z.1
theorem call_step (h : P.dead = false) : call o c.U P .step y [] = still P ∨
    ∃ p g, stepPlan c.U P = some p ∧ p.read y = some g ∧ call o c.U P .step y [] = reply o c.U P g.1 g.2.1 g.2.2 := by
  unfold call
  rw [if_neg (by rw [h]; nofun)]
  dsimp only
  cases e : (stepPlan c.U P).bind (·.read y) with
  | none => exact .inl rfl
  | some g => obtain ⟨p, a, b⟩ := Option.bind_eq_some_iff.1 e; exact .inr ⟨p, g, a, b, rfl⟩
/-- A step before the outputs: silence, a complaint, or the tests pass. -/
theorem run_shape (h : Follows o c B P) (k : Keeps o c P f) (r2 : 2 ≤ B.round) (hc : P.cs = none) :
    let r := call o c.U P .step y []; let tr := P.t.tr P.i
    let J : Join := ⟨fun _ => true, fetch o c.R P.i B.rid P.pk P.rk, P.share⟩
    r.1 = .quiet ∨ (∃ j ∈ JPf.sendersOf c.U P, r.1 = .complaint j) ∨ ∃ g t, (runPlan c.R P.i tr.length c.R.places.length).read y = some g ∧
      stepPlan c.U P = some (runPlan c.R P.i tr.length c.R.places.length) ∧ JPf.Received o c.U P g ∧
      let u := JPf.innerOf o c.U P B.rid g; let v := JPf.viewOf o c.U P B.rid J g; let th := JPf.thOf o P g; let m := c.R.send v P.share P.i (tr ++ [u])
      tr.length < c.R.stop P.i ∧ c.R.Form P.i tr.length u ∧ c.R.test (tr.map (·.com)) u.com ∧ JPf.After P t u ∧
      if B.round = 18 then ∃ cs z d, r = passed o c.U { P with th := th, t := t, cs := some cs, out := z } cs d
      else r = emit o c.U { P with th := th, ω := JPf.omOf' o P B.rid g, t := t } ({ m with seeds := [] }, JPf.tagsOut o c.U P th (tr.length + 1) m)
        (if m.seeds = [] then [] else (audOf c.R ((tr ++ [u]).map (·.com))).map fun s => P.seeds.getD s []) := by
  intro r tr J
  obtain ⟨e, ok, kb, p, k10, -, kp, me, -⟩ := h.par
  obtain ⟨-, r18, ln, rn, ph⟩ := (h.at r2).resolve_right fun ⟨_, z, _⟩ => by rw [hc] at z; cases z
  have hr := (h.ids r2).1
  replace ln : tr.length + 2 = B.round := ln
  rcases call_step (o := o) (c := c) (y := y) h.live.1 with z | ⟨pl, g, a, b, z⟩
  · exact .inl (congrArg (·.1) z)
  have a' := a
  unfold stepPlan at a
  simp only [hr, hc] at a
  split at a
  · cases a
  next lt =>
  replace lt : tr.length < (c.U.par P.hd).stop P.i := Nat.lt_of_not_le fun u => lt (.inr u)
  cases a
  rw [show RO.listed c.U P.hd P.round = c.R.places by unfold RO.listed; rw [if_neg (by rw [e]; omega), e]] at b a'
  obtain ⟨-, q1, q2⟩ := JPf.run_cases o c.U P B.rid J g h.inv.ok h.inv.me.1 hr hc ph h.live.2 ⟨(k.run _ hr).2.2, rfl, rfl⟩ lt ⟨k.om.1, k.om.2.1⟩
    (JPf.read_some.2 g b).1
  rw [← z] at q1 q2
  by_cases u : JPf.Received o c.U P g ∧ (c.U.par P.hd).Form P.i tr.length (JPf.innerOf o c.U P B.rid g) ∧ JPf.OwnRun c.U P J g
  case neg => exact .inl (q1 u).1
  obtain ⟨s1, s2, s3⟩ := q2 u.1 u.2.1 u.2.2
  cases w : JPf.badRun o c.U P g with
  | cons j l =>
    have m : j ∈ JPf.badRun o c.U P g := w ▸ List.mem_cons_self
    exact .inr (.inl ⟨j, (List.mem_filter.1 m).1, ((s1 j (by rw [w]; rfl)).1).trans (if_pos kp)⟩)
  | nil =>
    by_cases v : (c.U.par P.hd).test (tr.map (·.com)) (JPf.innerOf o c.U P B.rid g).com
    case neg => exact .inl (s2 w v).1
    obtain ⟨t, a1, a2⟩ := s3 w v
    rw [e] at b lt u v a2 a'
    refine .inr (.inr ⟨g, t, b, a', u.1, lt, u.2.1, v, a1, ?_⟩)
    have st := Hon.stop_cases ok P.i
    rw [kb] at st
    have iff : (tr.length + 1 = c.R.stop P.i ∧ c.R.keeps P.i) ↔ B.round = 18 := by
      rcases st with z | ⟨-, -, -, ⟨m, z⟩ | ⟨-, z, n⟩⟩ | z
      · cases z.1
      · exact ⟨fun a => by have := a.1; omega, fun a => ⟨by omega, .inl (by rw [kb]; decide), fun u => u.2 m⟩⟩
      · exact ⟨fun a => absurd a.2 n, fun a => by omega⟩
      · cases z.1
    by_cases d : B.round = 18
    · rw [if_pos d]; rw [if_pos (iff.2 d)] at a2; exact ⟨_, _, _, a2⟩
    · rw [if_neg d]; rw [if_neg fun a => d (iff.1 a)] at a2; exact a2
end Threshold.Moulin.Out.L
