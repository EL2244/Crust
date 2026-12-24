import Coordinator.LLedgerW
import Coordinator.LFormA
import Coordinator.Decode
import Coordinator.DFaceB1
import Honest.BOut
import Honest.BCall
/-! Message 19, and the test on one column of the lists. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
variable {o : Ops} {c : Lot} {B : Ledger} {P : SP} {y : Bytes} {U : Setup}

/-- a is message 19 of Q among w holders. -/
def Loaded (o : Ops) (Q : SP) (w : Nat) (a : Bytes) : Prop := IsBytes a ∧ ∃ t, a.drop (64 * (w - 1)) = strip o Q.sk Q.th Q.i false (zeros 64 ++ (body (loadOf o Q) ++ t))
theorem ll_plain (v : E2E.Vec) (g : List (Place × Bytes)) : plain ({ ent := v }, g) [] = zeros 64 ++ (body v ++ encM ({}, g)) := by
  simp only [plain, encM, show body Vec.nil = [] from rfl, List.flatten_nil, List.append_nil, List.nil_append, List.append_assoc]; rfl
attribute [local irreducible] Par.step Par.emit form Spec.runChecks Spec.newOm in
theorem ll_pass (hI : SInv U P) (hb : P.hd.kind = .batch) (hc : P.cs = none) (m : Bytes) : let r := call o U P .step y m
    r.2.1.cs.isSome → IsBytes y ∧ r.2.2 = none ∧ r.2.1.sent = loadOf o r.2.1 ∧ Loaded o r.2.1 (U.par P.hd).S.length (outOf r.1) := by
  have no : ∀ {q : Prop}, P.cs.isSome → q := fun z => by rw [hc] at z; cases z
  unfold call stepPlan reply
  dsimp only
  split
  · exact no
  cases hr : P.rid with
  | none => exact no
  | some rid =>
  rw [hc]
  dsimp only
  by_cases hn : P.t.dead P.i = true ∨ (U.par P.hd).stop P.i ≤ (P.t.tr P.i).length
  · rw [if_pos hn]; exact no
  rw [if_neg hn, Option.bind_some]
  cases hg : Plan.read _ y with
  | none => exact no
  | some g =>
  obtain ⟨⟨-, -, f3, -, f5, -, -, f8, -⟩, rfl⟩ := fo_some hg
  have ib := Hon.ib_wire (runPlan (U.par P.hd) P.i (P.t.tr P.i).length (listed U P.hd P.round).length) (c := g.1.x.com) (v := g.1.x.prv) (rc := g.2.2)
    (fun b e => by rw [e] at f3; exact f3.2.2) (tg := g.1.tags) (fun j => by
      have := (f5 j).2.2.2.2.2
      split at this
      · exact this.2
      · rw [this]; nofun) f8.2
  unfold run
  dsimp only
  rw [if_neg hn]
  rcases receive_cases (o := o) (U := U) (P := P) g.1 g.2.1 g.2.2 _ with e | e <;> rw [e]
  · exact no
  dsimp only
  split
  · exact no
  have rn := hI.run (by rw [hr]; rfl)
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 rn.1
  rcases reply_cases (alone (U.par P.hd) P.i) _ _ hJ hn with ⟨a, ha, e⟩ | e <;> rw [e]
  · rcases ha with rfl | ⟨j, rfl⟩ <;> exact no
  rcases emit_cases (alone (U.par P.hd) P.i) _ P.t J P.i _ with ⟨k, z, v, e⟩ | ⟨-, m, t, e⟩ <;> rw [e] <;> dsimp only
  case inr => exact no
  have kb := Hon.kind_bt hI.ok hb
  have s : P.i ∈ (U.par P.hd).S := not_not.1 fun n => k.2.2 ⟨kb.1, n⟩
  have l : _ = (U.par P.hd).k + 7 := k.1.trans (stop_batch (by rw [show (alone (U.par P.hd) P.i).kind = .batch from hb]; decide) k.2)
  rw [List.length_append, List.length_singleton] at l
  have G : (peers U P.hd P.i (P.round + 1)).length = (U.par P.hd).S.length - 1 := by
    rw [peers, if_neg fun z => (by rw [hb] at z; cases z.1), RO.listed, if_pos ⟨hb, by have := (rn.2 hc).1; omega⟩]
    exact fa_ne (hI.ok.S_sorted.imp Fin.ne_of_lt) s
  unfold Spec.passed Spec.emit
  dsimp only
  rw [hb]
  dsimp only
  rw [if_neg fun z => z.elim (fun z => by rw [show _ = Kind.batch from hb] at z; cases z.1) fun z => z.2.2 s]
  refine fun _ => ⟨ib, rfl, rfl, Hon.Cf.sealed_bytes _ _ _ _ _ nofun, ?_⟩
  rw [← G]
  exact ⟨_, (sealed_parts _ false _ [] _ []).2.1.trans (congrArg _ (ll_plain ..))⟩
/-- A step into round 19 passes the commit point. -/
theorem ll_step (hI : SInv U P) (m : Bytes) : let r := call o U P .step y m; r.2.1.hd.kind = .batch → r.2.1.round = 19 → r.2.1.dead = false →
    P.cs = none ∨ r = (.quiet, P, none) := by
  intro r hb h19 d
  cases hc : P.cs with
  | none => exact .inl rfl
  | some cs =>
  by_cases hS : Stuck P
  · exact .inr (stuck_call hI hS ..)
  rw [(call_keeps (o := o) hI .step y m).2.1] at hb
  have k := (Hon.kind_bt hI.ok hb).2.1
  have p := hI.post cs hc
  rcases three (o := o) hI hS .step y m with ⟨-, a, h, rfl | ⟨z, -⟩⟩ | ⟨n, -, x, z | g⟩
  · exact .inr h
  · cases z
  · rcases z.2.2 with z | ⟨_, -, z, -⟩
    · rw [show r.2.1 = _ from z] at d; cases d
    · rw [hc] at z; cases z
  have e : r.2.1.round = n.1.round := congrArg Pub.round g.pub
  have dd := d.symm.trans g.dead
  have u : (pub P).cs = some cs := hc
  have v : (pub P).hd.kind = .batch ∧ (U.par (pub P).hd).k = 10 ∧ (pub P).round = P.round := ⟨hb, k, rfl⟩
  clear g
  generalize pub P = π at x u v
  cases x
  case report => cases dd
  case run | pass | moved => rename (π.cs = none) => z; rw [u] at z; cases z
  case write z _ => rw [v.1] at z; cases z
  case post a z => cases u.symm.trans a; rw [v.1, v.2.1] at z; dsimp only at e; simp only [reduceCtorEq, false_and, false_or] at z; omega
  case ready a _ z => cases u.symm.trans a; dsimp only at e; omega
theorem ll_encP : ∀ (u : Nat) (l : List FP) (r : Bytes), 2 * u + 2 ≤ l.length → cut (encP l ++ r) (9 * u) 9 = encP (tab 2 fun t => l.getD (2 * u + t) 0)
  | 0, a :: b :: l, r, _ => by
    rw [encP, List.append_assoc]
    exact (List.take_left' (length_le ..)).trans (List.append_nil _).symm
  | u + 1, a :: b :: l, r, h => by
    rw [encP, List.append_assoc, show 9 * (u + 1) = 9 + 9 * u by omega, fa_cut_add _ _ (length_le ..), ll_encP u l r (by simp only [List.length_cons] at h; omega)]
    exact congrArg encP (List.map_congr_left fun t _ => by rw [show 2 * (u + 1) + t = 2 * u + t + 1 + 1 by omega]; rfl)
  | _, [], _, h | _, [_], _, h => by simp at h
theorem ll_encQ (n k : Nat) (l : List Fq) (r : Bytes) (h : n + k ≤ l.length) : cut (encQ l ++ r) (3 * n) (3 * k) = encQ (tab k fun t => l.getD (n + t) 0) := by
  have e : (l.drop n).take k = tab k fun t => l.getD (n + t) 0 := List.ext_getElem (by simp [tab]; omega) fun t a _ => by
    have : n + t < l.length := by rw [List.length_take] at a; omega
    simp [tab, List.getD_eq_getElem?_getD, this]
  have s : encQ l = encQ (l.take n) ++ (encQ ((l.drop n).take k) ++ encQ ((l.drop n).drop k)) := by
    simp only [encQ, ← List.flatMap_append, List.take_append_drop]
  rw [← e, cut, s, List.append_assoc, List.drop_left' (by rw [length_encQ, List.length_take]; omega), List.append_assoc,
    List.take_left' (by rw [length_encQ, List.length_take, List.length_drop]; omega)]
theorem ll_cell (z : Big) {a : Bytes} {x n : Nat} (h : x + n ≤ a.length) :
    xorB (cut (xorB a (z.take a.length)) x n) ((z.take (x + n)).drop x) = cut a x n := by
  rw [cut, cut, List.take_drop, List.take_drop, fa_xtake, fa_take _ h, xorB, ← List.drop_zipWith, ← xorB,
    (Hon.xor_cancel (by rw [fa_len, List.length_take]; omega)).1]
theorem ll_off {F : Type} [Lean.Grind.Field F] {pt : Place → F} {n : Nat} {e : Place → Option (List F)} (ok : c.R.Ok) (hd : Distinct pt c.R.S)
    {v : Nat → Place → F} (fit : ∀ t, t < n → MM.Cons pt c.R.f (c.R.hon c.R.S) (v t)) (he : ∀ i ∈ c.R.hon c.R.S, e i = some (tab n (v · i)))
    {k : Nat} {i : Place} (hk : c.R.S[k]? = some i) (hi : i ∈ c.R.hon c.R.S) : (offs' c pt n e).getD k 0 = 0 := by
  obtain ⟨g, q⟩ := axiomOfChoice (r := fun t (u : F → F) => IsPoly (c.R.f + 1) u ∧ (t < n → ∀ i ∈ c.R.hon c.R.S, v t i = u (pt i))) fun t =>
    if z : t < n then let ⟨u, a, b⟩ := fit t z; ⟨u, a, fun _ => b⟩ else ⟨_, IsPoly.zero _, fun c => absurd c z⟩
  have tr : ∀ i ∈ c.R.hon c.R.S, e i = some (tab n (g · (pt i))) := fun i m => (he i m).trans (congrArg some (tab_ext.2 fun t a => (q t).2 a i m))
  unfold offs'
  split
  case h_2 => rfl
  next d h =>
  split
  case isFalse => rfl
  have few : (c.R.S.filter c.R.C).length ≤ c.R.f := Nat.le_trans ((hd.nodup.sublist List.filter_sublist).length_le_of_subset fun j m =>
    List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (ok.S_old j (List.mem_filter.1 m).1)⟩, (List.mem_filter.1 m).2⟩) ok.S_cor
  rw [decode_true hd h (fun t => (q t).1) c.R.C (by omega) fun j m z => by rw [tr j (List.mem_filter.2 ⟨m, by rw [z]; rfl⟩)]; rfl,
    List.getD_eq_getElem?_getD, List.getElem?_map, hk]
  exact if_neg (not_not.2 (tr i hi))
/-- **The column names no honest holder.** -/
theorem list_true (ok : c.R.Ok) {fam : Place → E2E.Vec} (fit : FitV c.R.f (c.R.hon c.R.S) fam (3840, 65536)) {u : Nat} {sums heads cells : Bytes}
    (h : u < 23766 → ∀ i ∈ c.R.hon c.R.S, (fam i).Len (3840, 65536) ∧ ∃ sk t, let k := c.R.S.idxOf i; let x := cut sums (64 * k) 64
      let a := strip o sk (B.ths 19) i false (zeros 64 ++ (body (fam i) ++ t))
      cut heads (64 * k) 64 = a.take 64 ∧ cut cells (9 * k) 9 = cut a (64 + (9 * u - 6 * (u / 23765))) 9 ∧
      ((o.ro (.key x (.stream (B.ths 19) i false))).take 64 = (o.ro (.key sk (.stream (B.ths 19) i false))).take 64 → x = sk))
    {k : Nat} {i : Place} (hk : c.R.S[k]? = some i) (hi : i ∈ c.R.hon c.R.S) : (listed19 o c B u sums heads cells).getD k 0 = 0 := by
  unfold listed19
  dsimp only
  split
  · rfl
  next g =>
  obtain ⟨-, g1, -, -, -, g2⟩ := not_not.1 g
  have nd : c.R.S.Nodup := ok.S_sorted.imp Fin.ne_of_lt
  have key : ∀ j ∈ c.R.hon c.R.S, (fam j).Len (3840, 65536) ∧ ∃ t, xorB (cut cells (9 * c.R.S.idxOf j) 9) (((o.ro (.key (cut sums (64 * c.R.S.idxOf j) 64)
      (.stream (B.ths 19) j false))).take (73 + (9 * u - 6 * (u / 23765)))).drop (64 + (9 * u - 6 * (u / 23765)))) = cut (encP (fam j).p ++ (encQ (fam j).q ++ t)) (9 * u - 6 * (u / 23765)) 9 := fun j m => by
    obtain ⟨l, sk, t, a1, a2, a3⟩ := h g1 j m
    have b := g2 j (List.mem_filter.1 m).1
    rw [a1, strip_head _ _ _ _ (List.take_left' List.length_replicate), fa_take _ (by omega)] at b
    refine ⟨l, t, ?_⟩
    rw [a2, a3 b, show 73 + (9 * u - 6 * (u / 23765)) = 64 + (9 * u - 6 * (u / 23765)) + 9 by omega, strip,
      ll_cell _ (by simp only [List.length_append, length_body, l.1, l.2, zeros, List.length_replicate, lenP]; omega),
      fa_cut_add (zeros 64) _ List.length_replicate, body, List.append_assoc]
  split
  · refine ll_off ok (placePt_distinct (by decide) nd (.inl ok.S_old)) (fun t a => fit.1 (2 * u + t) (by omega) (by omega)) (fun j m => ?_) hk hi
    obtain ⟨l, t, e⟩ := key j m
    rw [e, show (9 * u - 6 * (u / 23765)) = 9 * u by omega, ll_encP _ _ _ (by rw [l.1]; omega)]; exact Hon.valsRead_enc rfl
  · refine ll_off ok (placePt_distinct (by decide) nd (.inl ok.S_old)) (fun t a => fit.2 (3 * (u - 1920) - 2 * (u / 23765) + t) (by omega) (by omega)) (fun j m => ?_) hk hi
    obtain ⟨l, t, e⟩ := key j m
    rw [e, show (9 * u - 6 * (u / 23765)) = 17280 + 3 * (3 * (u - 1920) - 2 * (u / 23765)) by omega, fa_cut_add _ _ (by rw [length_encP, l.1]; rfl), ll_encQ _ 3 _ _ (by rw [l.2]; omega)]
    exact fb_readQ rfl
end Threshold.Moulin.Out.L
