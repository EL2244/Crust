import LedgerRules.LaneCallLimit
import LedgerRules.Press
/-! Liveness, and the reader of the lane text at Enrol. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace Lane
variable {W E : Type} [DecidableEq W] {P : Par W E}
def sI {α} (l : List α) (f : α → Int) : Int := (l.map f).sum
theorem sI_perm {α} {a b : List α} (h : a.Perm b) (f) : sI a f = sI b f := by unfold sI; induction h <;> simp [*] <;> omega
theorem block_sums {s s' l o c} (h : run P s (blockItems l o c) = some s') :
    (s'.B : Int) + sI l (fun t => t.up - t.dn + t.fee) = s.B + sI l (fun t => minted t.outs) + minted o ∧
    sI l (fun t => vO t.outs) + vO o = s.fees + sI l (·.vin) + sI l (fun t => t.up - t.dn + t.fee) + P.sub s.ht ∧ s'.fees = 0 := by
  induction l generalizing s with
  | nil =>
    have k := cap h
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; cases b
    obtain ⟨_, _, a⟩ := Option.bind_eq_some_iff.mp a
    split at a; rotate_left; · cases a
    rename_i g; obtain ⟨s1, f, e⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨_, _, _, _, g2⟩ := file_spec P (fun _ => true) f
    have := g.2.1
    exact ⟨by simp [blockItems, flow, sI] at k ⊢; omega, by simp [sI]; omega, by cases e; exact g2⟩
  | cons t r ih =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, v, w⟩ := ih b
    have k := cap (P := P) (s := s) (l := [.tx t]) (s' := s1) (by simp [run, a])
    rw [(apply_total P a).2] at v
    simp only [step, apply, Option.bind_eq_some_iff] at a
    obtain ⟨_, _, _, _, _, _, f⟩ := a
    split at f; rotate_left; · cases f
    rename_i g; obtain ⟨_, _, _, _, g2⟩ := file_spec P (fun _ => true) f
    have := g.2.2.2
    simp [flow, sI] at k u v g2 ⊢; omega
/-- In place order, the ready run is the plain run. -/
theorem ready_of {s l z} (h : run P s (l.map .tx) = some z) : ready P l.length s l = some (l, z) := by
  induction l generalizing s with
  | nil => cases h; rfl
  | cons t r ih =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h
    have a : apply P s t = some s1 := a
    have : (t.ins.all fun i => s.U.any (·.id = i.id)) = true := List.all_eq_true.mpr fun i m => by
      simpa using apply_inputs a i.id (List.mem_map_of_mem m)
    simp only [List.length_cons, ready, pick, this, if_true, Option.bind_some, a, ih b, Option.map_some]
/-- A tied section that is funded, signed, on unspent ids and in its window is applied. -/
theorem apply_ok (N : NoCol P) {s : St W} {gone} (I : Inv P s gone) {x : Tx W E} {mu} (hm : hMu P x.eff = some mu) (g : In W E → Ent W)
    (hB : x.up + x.fee ≤ s.B + x.dn)
    (nl : (x.ins.map (·.id)).Nodup) (hi : ∀ i ∈ x.ins, g i ∈ s.U ∧ (g i).id = i.id ∧ keyOk P s.ht mu (g i) i)
    (sum : vE (x.ins.map g) = x.vin ∧ vO x.outs + x.dn ≤ x.vin + x.up) (ex : x.exp = 0 ∨ s.ht ≤ x.exp)
    (br : x.eff.bare → (mu, x.exp) ∉ s.seen ∧ x.exp ≠ 0 ∧ x.exp ≤ s.ht + P.D) (pos : ∀ o ∈ x.outs, o.v ≠ 0)
    (tot : ∀ k, k < x.outs.length → ∃ id, P.h tId [mu, P.num k] = some id) : ∃ s', apply P s x = some s' := by
  obtain ⟨r, hr⟩ := spend_ok I.nd nl g hi
  simp only [apply, hm, hr, subOk, hB, if_true, Option.bind_some]
  rw [if_pos ⟨br, ex, sum.1, sum.2⟩]
  refine file_ok N pos (fun k _ b => tot k (by omega)) fun k id _ h hU => ?_
  refine fresh N I hm (fun b => ⟨(br b).1, by have := br b; simp only [Tx.eff]; omega⟩) (fun i h => ?_) h (.inr ?_)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨g b, (hi b hb).1, (hi b hb).2.1⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hU
    exact List.mem_map_of_mem ((spend_spec hr).1.subset (List.mem_append_right _ he))
/-- No halt: an honest coinbase closes the block. -/
theorem close_ok (N : NoCol P) {s : St W} {gone} (I : Inv P s gone) {o c mu} (hm : hMu P ⟨0, [], o, 0, 0, s.ht, c⟩ = some mu) (ns : (mu, s.ht) ∉ s.seen)
    (sum : vO o = P.sub s.ht + s.fees)
    (pf : P.must s.ht <+: o) (pos : ∀ q ∈ o, q.v ≠ 0)
    (tot : ∀ k, k < o.length → ∃ id, P.h tId [mu, P.num k] = some id) : ∃ s', close P s o c = some s' := by
  obtain ⟨t, f⟩ := file_ok (cb := true) (j := 0) (s := { s with fees := 0 }) N pos
    (fun k _ b => tot k (by omega)) fun k id _ h hU => fresh N I hm (fun _ => ⟨ns, Nat.le_refl _⟩) nofun h (.inr hU)
  exact ⟨_, by simp only [close, hm, Option.bind_some]; rw [if_pos ⟨ns, sum, List.isPrefixOf_iff_prefix.mpr pf⟩, f]; rfl⟩
theorem mints_ids (mu j l) : mintsOf P mu j l = (idsOf P mu j l).filter (·.2.kind != 0) := by
  induction l generalizing j with
  | nil => rfl
  | cons o r ih => rw [mintsOf, idsOf, List.filter_append, ih]; congr 1; cases P.h tId [mu, P.num j] <;> split <;> simp [*]
end Lane
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
variable {W E : Type} [DecidableEq W] {o : Ops W} {c : Cf W E}
theorem worth_eq {x} (w : whole c x = true) (v : ∀ q ∈ x.1.2.2.outs, q.v < 2 ^ 64) : worth ((reads c).mints x.2.1 x.2.2 x.1) = minted x.1.2.2.outs ∧
    (reads c).out x.1 + minted x.1.2.2.outs = vO x.1.2.2.outs := by
  have d := beq_iff_eq.mp (Bool.and_eq_true_iff.mp w).2
  have oi : (item c x.1 x.2.1 x.2.2).outs = x.1.2.2.outs := by unfold item; split <;> simp [Item.outs, Sec.tx]
  have ⟨l, e1, e2⟩ : ∃ l : List (Nat × Out Nat), l.map (·.2) = x.1.2.2.outs ∧ itemMints c.P x.1.1 (item c x.1 x.2.1 x.2.2) = l.filter (·.2.kind != 0) := by
    unfold idsX itemIds at d; unfold itemMints; rw [oi] at d ⊢
    cases g : hMu c.P _ <;> simp only [g, Option.toList, List.flatMap_nil, List.flatMap_singleton] at d ⊢
    · exact ⟨[], (List.eq_nil_of_length_eq_zero d.symm).symm, rfl⟩
    · exact ⟨_, ids_all d, mints_ids ..⟩
  show worth (conv c _) = _ ∧ vO (List.filter _ x.1.2.2.outs) + _ = _
  rw [e2]; rw [← e1] at v ⊢; clear e1 e2
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons m r ih =>
    have := ih fun q k => v q (.tail _ k); have := Nat.mod_eq_of_lt (v m.2 (.head _))
    by_cases a : m.2.kind = 0 <;> simp [worth, conv, minted, vO, isMint, a] at * <;> omega
theorem sum_secs (b : Wire E) (hs) (f : List (Out Nat) → Nat) (f0 : f [] = 0) : sI (secsOf c b hs) (fun x => f x.1.2.2.outs) = sI (txs c b hs) (fun t => f t.outs) + f b.cb := by
  simp only [sI, secsOf, txs, List.map_append, List.sum_append, List.map_map, Function.comp_def, Sec.tx, Int.add_assoc]
  congr 1
  · induction hs.zip b.tied with
    | nil => rfl
    | cons z r ih => obtain ⟨h, _ | x⟩ := z <;> rw [List.map_cons, List.sum_cons, ← ih] <;> simp [nil, f0]
/-- EXACT: beyond the duties the lane asks for its own rules only (form, a run in its order, the coinbase, the tail). -/
theorem block_of {s n} {y : LBlk W} {b z t} (d : c.dec y.1 = some b) (ht : b.y = s.ht ∧ b.y = 1 + n)
    (tie : (reads c).tie o y = true) (wh : ∀ x ∈ secsOf c b y.2.1, whole c x = true ∧ ∀ q ∈ x.1.2.2.outs, q.v < 2 ^ 64)
    (fr : b.free.all (!·.ins.isEmpty) = true ∧ rising (((txs c b y.2.1).drop y.2.1.length).map fun x => (hMu c.P x.eff).getD 0) = true)
    (r : ready c.P (txs c b y.2.1).length s (txs c b y.2.1) = some z) (q : close c.P z.2 b.cb b.extra = some t) (ow : y.2.2 = (reads c).owed y)
    (pl : y.leaves ≤ s.B) (f0 : s.fees = 0)
    (tl : b.cnt = t.B ∧ stDig c t = some b.st) : block o c s n y.1 y.2.1 y.2.2 = .ok t := by
  obtain ⟨pm, rn⟩ := ready_run (o := b.cb) (c := b.extra) r
  obtain ⟨u, v, _⟩ := block_sums (rn.trans q)
  simp only [sI_perm pm, ← ht.1] at u v
  have lv : sI (txs c b y.2.1) (fun t => t.up - t.dn + t.fee) = y.leaves := by
    have l : (readB c y.1).1.length = y.2.1.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tie).1).1
    simp only [readB, d, Option.map_some, Option.getD_some, List.length_map] at l
    have z : ∀ l : List (Sec E), (l.map fun _ => (0 : Int)).sum = 0 := fun l => by induction l <;> simp [*]
    simp only [sI, txs, List.map_append, List.sum_append, List.map_map, Function.comp_def, Sec.tx, LBlk.leaves]
    conv => rhs; rw [← List.map_fst_zip (l₂ := b.tied) (Nat.le_of_eq l.symm), List.map_map]
    simp only [Int.toNat_zero, Int.neg_zero, Int.natCast_zero, Int.sub_zero, Int.add_zero, z]
    exact congrArg _ (List.map_congr_left fun x _ => by simp only [Function.comp]; omega)
  have w : ∀ l : List ((Nat × Bool × Sec E) × W × Int), l ⊆ secsOf c b y.2.1 → worth (l.flatMap fun x => (reads c).mints x.2.1 x.2.2 x.1) = sI l (fun x => minted x.1.2.2.outs) ∧
      ((l.map fun x => (reads c).out x.1).sum : Nat) + sI l (fun x => minted x.1.2.2.outs) = sI l fun x => vO x.1.2.2.outs := fun l h => by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons x r ih =>
      have := ih fun _ m => h (.tail _ m); have a := worth_eq (wh x (h (.head _))).1 (wh x (h (.head _))).2
      simp only [worth, sI, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at *; omega
  obtain ⟨w1, w2⟩ := w _ fun _ h => h
  rw [sum_secs b _ _ rfl] at w1; rw [sum_secs b _ _ rfl, sum_secs b _ _ rfl] at w2
  have w3 : worth ((reads c).owed y) = worth ((secsOf c b y.2.1).flatMap fun x => (reads c).mints x.2.1 x.2.2 x.1) := by rw [Reads.owed, secs_eq d]; rfl
  have w4 : (((reads c).secs y).map fun x => (reads c).out x.1).sum = ((secsOf c b y.2.1).map fun x => (reads c).out x.1).sum := by rw [secs_eq d]; rfl
  have vi : sI (txs c b y.2.1) (·.vin) = (((txs c b y.2.1).map (·.vin)).sum : Nat) := by unfold sI; induction txs c b y.2.1 <;> simp [*]
  have a4 : ((reads c).secs y).all (whole c) = true := List.all_eq_true.mpr fun x m => (wh x (secs_eq d ▸ m)).1
  have a1 : (b.y == s.ht && b.y == 1 + n) = true := by simp [← ht.1, ← ht.2]
  have a5 : (t.B : Int) = s.B + worth ((reads c).owed y) - y.leaves := by omega
  have a6 : (((reads c).secs y).map ((reads c).out ·.1)).sum + worth ((reads c).owed y) ≤ ((txs c b y.2.1).map (·.vin)).sum + y.leaves + iss c n := by
    unfold iss; rw [← ht.2]; omega
  have nd : ∀ {β k n p} {f : Unit → Except Ck β}, p = true → (need' c k n p >>= f) = f () := fun e => by subst e; rfl
  have os : ∀ {α β k} {x : α} {f : α → Except Ck β}, (or k (some x) >>= f) = f x := rfl
  unfold block
  rw [d, os, nd a1, nd tie, nd (by rw [fr.1, fr.2]; exact (congrArg (· && true && true) a4)), r, os, q, os, nd (beq_iff_eq.mpr ow),
    nd (Bool.and_eq_true_iff.mpr ⟨decide_eq_true pl, beq_iff_eq.mpr a5⟩), nd (decide_eq_true a6), nd (by simp [tl])]
  rfl
theorem run_fees (on : c.off = 0) {ch s} (h : (laneBuilt o c).Run ch s) : s.fees = 0 := by
  cases h with
  | nil => rfl
  | cons _ a =>
    obtain ⟨b, A⟩ := block_ok on a; obtain ⟨_, _, rn⟩ := A.run
    exact (block_sums rn).2.2
/-- Heads with no section pass whenever their fees fit the counter; they change counter and fees only. -/
theorem plain_run {y} {hs : List (LHead W)} {s : _root_.Lane.St Nat} (f : (hs.map (·.fee)).sum ≤ s.B)
    (df : ∀ h ∈ hs, (hMu c.P (nil.tx c y h.txid 0 h.fee).eff).isSome) : run c.P s ((hs.map fun h => nil.tx c y h.txid 0 h.fee).map .tx) =
      some { s with B := s.B - (hs.map (·.fee)).sum, fees := s.fees + (hs.map (·.fee)).sum } := by
  induction hs generalizing s with
  | nil => simp [run]
  | cons h r ih =>
    obtain ⟨mu, hm⟩ := Option.isSome_iff_exists.mp (df h (.head _))
    simp only [List.map_cons, List.sum_cons] at f ⊢
    have : _root_.Lane.apply c.P s (nil.tx c y h.txid 0 h.fee) = some { s with B := s.B - h.fee, fees := s.fees + h.fee } := by
      unfold _root_.Lane.apply; rw [hm]; simp [Sec.tx, nil, spend, subOk, (by omega : h.fee ≤ s.B), Eff.bare, Tx.eff, vE, vO, file]
    rw [run, step, this, Option.bind_some, ih (s := { s with B := s.B - h.fee, fees := s.fees + h.fee }) (by dsimp only; omega) fun x m => df x (.tail _ m)]; simp [Nat.sub_sub, Nat.add_assoc]
theorem run_ht (on : c.off = 0) {ch s} (h : (laneBuilt o c).Run ch s) : s.ht = 1 + ch.length := by
  cases h with
  | nil => rfl
  | @cons ch s _ _ _ a =>
    obtain ⟨b, A⟩ := block_ok on a; obtain ⟨l, _, rn⟩ := A.run
    have : ∀ {l u t}, run c.P u (blockItems l b.cb b.extra) = some t → t.ht = u.ht + 1 := fun {l u t} h => by
      induction l generalizing u with
      | nil => obtain ⟨_, a, e⟩ := Option.bind_eq_some_iff.mp h; cases e; exact (close_total _ a).2
      | cons x r ih => obtain ⟨_, a, e⟩ := Option.bind_eq_some_iff.mp h; rw [ih e, (apply_total _ a).2]
    have := this rn; have := A.ht; simp; omega
theorem cIds_mem {P : _root_.Lane.Par Nat E} {mu j l k} (h : k < l.length) : (tId, [mu, P.num (j + k)]) ∈ cIds P mu j l := by
  induction l generalizing j k with
  | nil => cases h
  | cons q r ih => cases k with
    | zero => exact .head _
    | succ k => exact .tail _ (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact ih (by simpa using h))
/-- OPEN, for the built node at any state of a run. b: an honest template (no sections; the fixed outputs, the miner's rest).
    The outputs that the issuance rules fix are named; words fit; extra is picked off the kept mu. Either two listed calls collide, or the block is accepted. -/
theorem laneBuilt_open (on : c.off = 0) (n : c.P.num = id)
    (rng : ∀ t l w, c.P.h t l = some w → w < 2 ^ 256) {ch s hs} (h : (laneBuilt o c).Run ch s)
    (pl : ∀ h ∈ hs, h.dig = zero o ∧ h.id = 0 ∧ h.vbal = 0) (fee : LBlk.leaves ([], hs, []) ≤ pooled ch) {b : Wire E} {mu} {M : U}
    (form : b.tied = hs.map (fun _ => none) ∧ b.free = [] ∧ b.y = s.ht)
    (cb : c.P.must b.y <+: b.cb ∧ vO b.cb = c.P.sub b.y + (hs.map (·.fee)).sum ∧ ∀ q ∈ b.cb, q.v ≠ 0 ∧ q.v ≤ M.toNat)
    (hm : hMu c.P ⟨0, [], b.cb, 0, 0, b.y, b.extra⟩ = some mu ∧ (mu, b.y) ∉ s.seen)
    (fit : (∀ t ∈ txs c b hs, (hMu c.P t.eff).isSome) ∧ (∀ x ∈ secsOf c b hs, whole c x = true) ∧
      ∀ t, run c.P s (blockItems (txs c b hs) b.cb b.extra) = some t → ∃ lb d, stDig c t = some d ∧ c.dec lb = some { b with cnt := t.B, st := d })
    (inj : let D := laneC o c ch ++ cItem c.P b.y (.cb b.cb b.extra); ∀ a ∈ D, ∀ a' ∈ D, ∀ w, c.P.h a.1 a.2 = some w → c.P.h a'.1 a'.2 = some w → a = a') :
    ∃ lb ms s', (laneBuilt o c).block s ch.length lb hs ms = .ok s' ∧ ms.length ≤ b.cb.length ∧ ∀ m ∈ ms, m.2.2 ≤ M ∧ m.1 < 2 ^ 256 := by
  generalize hD : laneC o c ch ++ cItem c.P b.y (.cb b.cb b.extra) = D at inj
  have N : NoCol (c.lim D).P := ⟨fun a b => by
    obtain ⟨a1, a⟩ := Option.ite_none_right_eq_some.mp a; obtain ⟨b1, b⟩ := Option.ite_none_right_eq_some.mp b
    exact Prod.mk.inj (inj _ a1 _ b1 _ a b), fun e => by simpa [Cf.lim, Par.lim, n] using e⟩
  have ci : cItem c.P b.y (.cb b.cb b.extra) ⊆ D := hD ▸ List.subset_append_right ..
  obtain ⟨_, ⟨pb, _⟩, gone, I, _⟩ := laneBuilt_paid (c := c.lim D) on N
    (run_lim h (hD ▸ fun _ m => List.mem_append_left _ m)).1 (List.suffix_refl _)
  have zp : hs.zip b.tied = hs.map (·, none) := by rw [form.1]; clear pl fee form cb fit; induction hs <;> simp [*]
  have tx : txs c b hs = hs.map fun h => nil.tx c b.y h.txid 0 h.fee := by
    simp only [txs, zp, form.2.1, List.map_map, List.map_nil, List.append_nil]; exact List.map_congr_left fun h m => by simp [(pl h m).2.2]
  have se : secsOf c b hs = [((b.y, true, ⟨vO b.cb, b.y, b.extra, [], b.cb⟩), c.dn ((Sec.dig c ⟨vO b.cb, b.y, b.extra, [], b.cb⟩).getD 0), 0)] := by
    simp [secsOf, zp, form.2.1]
  have lv : LBlk.leaves ([], hs, []) = ((hs.map (·.fee)).sum : Nat) := by
    clear fee form cb fit zp tx se; unfold LBlk.leaves; induction hs with
    | nil => rfl
    | cons a r ih => have := ih fun h m => pl h (.tail _ m); simp [(pl a (.head _)).2.2] at this ⊢; omega
  have rn := plain_run (c := c) (y := b.y) (s := s) (by omega) fun h m => fit.1 _ (tx ▸ List.mem_map_of_mem m)
  rw [← tx] at rn
  have f0 := run_fees on h
  have w := fit.2.1; rw [se] at w; have w := w _ (.head _)
  have ia : (idsOf c.P mu 0 b.cb).map (·.2) = b.cb := ids_all (by simpa [idsX, itemIds, item, Item.eff, Item.outs, hm.1] using (Bool.and_eq_true_iff.mp w).2)
  obtain ⟨c1, c2⟩ := List.append_subset.mp ci
  obtain ⟨t, q⟩ := close_ok (s := { s with B := s.B - (hs.map (·.fee)).sum, fees := s.fees + (hs.map (·.fee)).sum }) (o := b.cb) (c := b.extra) N ⟨I.nd, I.dis, I.org⟩
    (form.2.2 ▸ (mu_lim c1).trans hm.1) (form.2.2 ▸ hm.2) (by have := cb.2.1; rw [form.2.2] at this; simp only [f0, Nat.zero_add]; exact this)
    (form.2.2 ▸ cb.1) (fun q m => (cb.2.2 q m).1) fun j lt => by
      have : ∀ {i l}, (idsOf c.P mu i l).length = l.length → ∀ j, j < l.length → ∃ id, c.P.h tId [mu, c.P.num (i + j)] = some id := fun {i l} e => by
        induction l generalizing i with
        | nil => nofun
        | cons a r ih =>
          have le : ∀ i (r : List (Out Nat)), (idsOf c.P mu i r).length ≤ r.length := fun i r => by
            induction r generalizing i with
            | nil => simp [idsOf]
            | cons a r ih => have := ih (i + 1); rw [idsOf]; cases c.P.h tId [mu, c.P.num i] <;> simp <;> omega
          have := le (i + 1) r; rw [idsOf] at e
          cases g : c.P.h tId [mu, c.P.num i] <;> simp [g] at e; · omega
          rintro (_ | j) lt; exact ⟨_, g⟩; rw [← Nat.add_assoc, Nat.add_right_comm]; exact ih e j (by simpa using lt)
      obtain ⟨id, e⟩ := this (by simpa using congrArg List.length ia) j lt
      have c2 : th (some mu) (cIds c.P · 0 b.cb) ⊆ D := hm.1 ▸ c2
      exact ⟨id, by rw [← Nat.zero_add j]; exact (lim_h (c2 (List.mem_append_left _ (cIds_mem (P := c.P) (j := 0) lt)))).trans e⟩
  have q := (close_lim (form.2.2 ▸ ci)).symm.trans q
  obtain ⟨lb, d, sd, dc⟩ := fit.2.2 t ((ready_run (ready_of rn)).2.trans q)
  have ow : (reads c).owed (lb, hs, []) = conv c (mintsOf c.P mu 0 b.cb) := by
    rw [Reads.owed, secs_eq dc]; show List.flatMap _ (secsOf c b hs) = _
    rw [se]; exact (List.append_nil _).trans (by show conv c (itemMints ..) = _; simp [itemMints, item, Item.eff, Item.outs, hm.1])
  refine ⟨lb, (reads c).owed (lb, hs, []), _, block_of (y := (lb, hs, _)) dc ⟨form.2.2, form.2.2.trans (run_ht on h)⟩ ?_
    (fun x m => ⟨fit.2.1 x m, ?_⟩) ⟨by simp [form.2.1], ?_⟩ (ready_of rn) q rfl (by show LBlk.leaves ([], hs, []) ≤ _; omega) f0 ⟨rfl, sd⟩, ?_, ?_⟩
  · show (reads c).tie o (lb, hs, []) = true
    unfold Reads.tie Reads.ins; rw [secs_eq dc]
    show ((readB c lb).1.length == hs.length && !(List.flatMap _ (secsOf c b hs)).contains 0 && (hs.zip (readB c lb).1).all _) = true
    rw [se]; simp only [readB, dc, Option.map_some, Option.getD_some, List.zip_map_right, List.length_map, form.1, beq_self_eq_true, Bool.true_and, List.map_map]
    exact Bool.and_eq_true_iff.mpr ⟨rfl, List.all_eq_true.mpr fun z m => by
      obtain ⟨h, a, rfl⟩ := List.mem_map.mp m; have := pl h.1 (List.of_mem_zip a).1
      show (h.1.dig == zero o && h.1.id == 0 && h.1.vbal == 0) = true; simp [this]⟩
  · have m : x ∈ secsOf c b hs := m
    rw [se] at m; cases List.mem_singleton.mp m; exact fun q m => Nat.lt_of_le_of_lt (cb.2.2 q m).2 M.toNat_lt
  · show rising (((txs c b hs).drop hs.length).map _) = true
    rw [List.drop_eq_nil_of_le (by simp [tx])]; rfl
  · rw [ow, conv, List.length_map]; exact Nat.le_trans (List.length_filter_le ..) (by simpa using (mints_sub (P := c.P) mu 0 b.cb).length_le)
  · rw [ow]; intro m hm'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨j, a1, _, a3⟩ := mem_mints (List.mem_filter.mp ha).1
    have := (cb.2.2 _ (List.mem_of_getElem? a1)).2
    exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by simp; exact Nat.mod_le ..) this), rng _ _ _ a3⟩
/-- The lane text of a shared account, and its reader for enrolN. th of the members' keys spend a lane coin; if th' is not 0, th' of the same keys
    spend it from height abs on (a multisignature whose threshold falls with height, so coins stay spendable when members drop out). LK: the lane key word from seed, label and the text less keys. -/
structure Text where
  (ver th th' abs : Nat)
  keys : List Nat
def Text.less (z : Text) : List Nat := [z.ver, z.th, z.th', z.abs, z.keys.length]
def lzOk (o : Ops W) (c : Cf W E) (KL : W → W × W) (LK : W → W → List Nat → Nat) (z : Text) (sd : W) (R : Roster W) : Bool :=
  (c.P.h 19 (z.less ++ z.keys)).map c.dn == some R.lz && z.th == R.t.toNat && z.th' ≤ z.th && z.keys.length == R.ks.length && z.keys.Nodup &&
    z.keys[R.ks.idxOf (myLeaf o KL sd R.label)]? == some (LK sd R.label z.less)
#print axioms block_of
#print axioms laneBuilt_open
end LedgerRules.ChainCircuits.TransparentLane
