import LedgerRules.LaneHeldPayees
/-! The lane instance: the node on the whole hash is the node limited to the calls that it makes (a computable list). -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace Lane
variable {W E : Type} [DecidableEq W] (P : Par W E)
abbrev Cl (W : Type) := Nat × List W
def Par.lim (B : List (Cl W)) : Par W E := { P with h := fun t l => if (t, l) ∈ B then P.h t l else none }
def th {α} (a : Option α) (f : α → List (Cl W)) : List (Cl W) := a.toList.flatMap f
def ask (t : Nat) (l : List W) (f : W → List (Cl W)) : List (Cl W) := (t, l) :: th (P.h t l) f
def cMu (e : Eff W) : List (Cl W) := ask P tL e.ids fun a => e.outs.map (fun o => (tOut, [P.num o.kind, P.num o.v, o.d, o.w])) ++
  th (hAll (hOut P) e.outs) fun os => ask P tL os fun b => ask P tX [P.num e.vin, a, b] fun x => [(tMu, [P.num e.up, P.num e.dn, P.num e.exp, e.ctx, x])]
def cClimb (tag : Nat) (x : W) : Path W → List (Cl W)
  | [] => [] | (b, s) :: r => cClimb tag x r ++ th (climb P tag x r) fun y => [(tag, if b then [s, y] else [y, s])]
def cKey (mu : W) (i : In W E) : List (Cl W) := ask P tLf (leafWords P i.leaf) (fun l => (tMsg, [mu, l]) :: cClimb P tLn l i.path ++
  th (climb P tLn l i.path) fun rho => [(tO, [rho, i.t])]) ++ i.tris.flatMap fun q => ask P tKy [P.num q.alg, q.key] (cClimb P tKn · q.path)
def cSpend (mu : W) : List (In W E) → List (Ent W) → List (Cl W)
  | [], _ => [] | a :: r, U => th (take a.id U) fun p => cKey P mu a ++ cSpend mu r p.2
def cIds (mu : W) : Nat → List (Out W) → List (Cl W)
  | _, [] => [] | j, _ :: r => (tId, [mu, P.num j]) :: cIds mu (j + 1) r
def cItem (y : Nat) (i : Item W E) : List (Cl W) := cMu P (i.eff y) ++ th (hMu P (i.eff y)) (cIds P · 0 i.outs)
def cReady : Nat → St W → List (Tx W E) → List (Cl W)
  | 0, _, _ => []
  | f + 1, s, l => th (pick (fun x => x.ins.all fun i => s.U.any (·.id = i.id)) l) fun y =>
      th (hMu P y.1.eff) (cSpend P · y.1.ins s.U) ++ th (apply P s y.1) (cReady f · y.2)
variable {P} {B : List (Cl W)}
theorem lim_h {t l} (h : (t, l) ∈ B) : (P.lim B).h t l = P.h t l := if_pos h
theorem th_lim {α β} {a : Option α} {g} {f f' : α → Option β} (h : th a g ⊆ B) (k : ∀ x, g x ⊆ B → f' x = f x) : a.bind f' = a.bind f := by
  cases a with
  | none => rfl
  | some x => exact k x (by simpa [th] using h)
theorem ask_lim {β t l g} {f f' : W → Option β} (h : ask P t l g ⊆ B) (k : ∀ x, g x ⊆ B → f' x = f x) : ((P.lim B).h t l).bind f' = (P.h t l).bind f := by
  rw [lim_h (h (.head _))]; exact th_lim (fun _ m => h (.tail _ m)) k
theorem hAll_congr {α} {f g : α → Option W} {l} (h : ∀ a ∈ l, f a = g a) : hAll f l = hAll g l := by
  induction l with
  | nil => rfl
  | cons a r ih => rw [hAll, hAll, h a (.head _), ih fun x m => h x (.tail _ m)]
theorem mu_lim {e : Eff W} (h : cMu P e ⊆ B) : hMu (P.lim B) e = hMu P e := by
  unfold hMu
  refine ask_lim h fun a h => ?_
  obtain ⟨h1, h2⟩ := List.append_subset.mp h
  unfold muOf; rw [hAll_congr (f := hOut (P.lim B)) (g := hOut P) fun o m => lim_h (h1 (List.mem_map_of_mem m))]
  exact th_lim h2 fun _ h => ask_lim h fun _ h => ask_lim h fun _ h => lim_h (h (.head _))
theorem climb_lim {tag x q} (h : cClimb P tag x q ⊆ B) : climb (P.lim B) tag x q = climb P tag x q := by
  induction q with
  | nil => rfl
  | cons b r ih => obtain ⟨h1, h2⟩ := List.append_subset.mp h; rw [climb, climb, ih h1]; exact th_lim h2 fun _ h => lim_h (h (.head _))
theorem key_lim {y mu e i} (h : cKey P mu i ⊆ B) : keyOk (P.lim B) y mu e i = keyOk P y mu e i := by
  obtain ⟨h2, h3⟩ := List.append_subset.mp h
  have t : ∀ kr msg, i.tris.all (triOk (P.lim B) y kr msg) = i.tris.all (triOk P y kr msg) := fun kr msg => by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun q => forall_congr' fun m => ?_
    unfold triOk; rw [show ((P.lim B).h tKy [(P.lim B).num q.alg, q.key]).bind (climb (P.lim B) tKn · q.path) = _ from
      ask_lim (fun _ x => h3 (List.mem_flatMap.mpr ⟨q, m, x⟩)) fun _ => climb_lim]; rfl
  have b : opens (P.lim B) y mu e i = opens P y mu e i := by
    unfold opens; rw [show (P.lim B).h tLf (leafWords (P.lim B) i.leaf) = P.h tLf (leafWords P i.leaf) from lim_h (h2 (.head _))]
    cases g : P.h tLf (leafWords P i.leaf) with
    | none => rfl
    | some l =>
      simp only [ask, th, g, Option.toList, List.flatMap_singleton, List.cons_subset, List.append_subset, List.cons_append] at h2
      simp only [Option.bind_some, climb_lim h2.2.2.1, lim_h h2.2.1, t]
      cases k : climb P tLn l i.path with
      | none => rfl
      | some rho => simp only [k, List.flatMap_singleton] at h2; simp only [lim_h (h2.2.2.2 (.head _))]; rfl
  unfold keyOk; rw [b]; rfl
theorem spend_lim {y mu l U} (h : cSpend P mu l U ⊆ B) : spend (·.id) (keyOk (P.lim B) y mu) l U = spend (·.id) (keyOk P y mu) l U := by
  induction l generalizing U with
  | nil => rfl
  | cons a r ih => exact th_lim h fun p h => by obtain ⟨h1, h2⟩ := List.append_subset.mp h; simp only [key_lim h1, ih h2]
theorem ids_lim {mu j l} (h : cIds P mu j l ⊆ B) : (∀ cb s, file (P.lim B) mu cb j l s = file P mu cb j l s) ∧ mintsOf (P.lim B) mu j l = mintsOf P mu j l ∧
    idsOf (P.lim B) mu j l = idsOf P mu j l := by
  induction l generalizing j with
  | nil => exact ⟨fun _ _ => rfl, rfl, rfl⟩
  | cons o r ih =>
    obtain ⟨h1, h2⟩ := List.cons_subset.mp h; obtain ⟨a, b, d⟩ := ih h2
    have e : (P.lim B).h tId [mu, (P.lim B).num j] = P.h tId [mu, P.num j] := lim_h h1
    exact ⟨fun cb s => by unfold file; simp only [e, a], by rw [mintsOf, mintsOf, e, b], by rw [idsOf, idsOf, e, d]⟩
theorem item_lim {y i} (h : cItem P y i ⊆ B) : itemMints (P.lim B) y i = itemMints P y i ∧ itemIds (P.lim B) y i = itemIds P y i := by
  obtain ⟨h1, h2⟩ := List.append_subset.mp h
  unfold itemMints itemIds; rw [mu_lim h1]
  cases g : hMu P (i.eff y) with
  | none => exact ⟨rfl, rfl⟩
  | some mu => simp only [g, th, Option.toList, List.flatMap_singleton] at h2 ⊢; exact (ids_lim h2).2
theorem close_lim {s o c} (h : cItem P s.ht (.cb o c) ⊆ B) : close (P.lim B) s o c = close P s o c := by
  obtain ⟨h1, h2⟩ := List.append_subset.mp h
  unfold close; rw [mu_lim (e := ⟨0, [], o, 0, 0, s.ht, c⟩) h1]
  exact th_lim h2 fun mu h => by simp only [(ids_lim (l := o) h).1]; rfl
theorem ready_lim {f s l} (it : ∀ t ∈ l, cItem P 0 (.tx t) ⊆ B) (h : cReady P f s l ⊆ B) : ready (P.lim B) f s l = ready P f s l := by
  induction f generalizing s l with
  | zero => cases l <;> rfl
  | succ f ih =>
    cases l with
    | nil => rfl
    | cons a r =>
      unfold ready; unfold cReady at h
      cases g : pick (fun x : Tx W E => x.ins.all fun i => s.U.any (·.id = i.id)) (a :: r) with
      | none => rfl
      | some y =>
        simp only [g, th, Option.toList, List.flatMap_singleton, List.append_subset] at h
        have m := (pick_perm g).subset
        obtain ⟨n2, n3⟩ := List.append_subset.mp (it _ (m (.head _)))
        have : apply (P.lim B) s y.1 = apply P s y.1 := by
          unfold apply; rw [mu_lim (e := y.1.eff) n2]
          refine th_lim (B := B) (g := fun mu => cSpend P mu y.1.ins s.U ++ cIds P mu 0 y.1.outs) ?_ fun mu k => ?_
          · have a := h.1; change th (hMu P y.1.eff) _ ⊆ B at n3 a; revert n3 a; cases hMu P y.1.eff <;> simp [th]; exact fun a b => ⟨b, a⟩
          · obtain ⟨k1, k2⟩ := List.append_subset.mp k; simp only [spend_lim k1, (ids_lim k2).1]; rfl
        simp only [Option.bind_some, this]
        exact th_lim h.2 fun s' k => by rw [ih (fun t x => it t (m (.tail _ x))) k]
end Lane
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
variable {W E : Type} [DecidableEq W] (o : Ops W) (c : Cf W E)
def Cf.lim (B : List (Cl Nat)) : Cf W E := { c with P := c.P.lim B }
def cSec (x : (Nat × Bool × Sec E) × W × Int) : List (Cl Nat) := let z := x.1.2.2; let e : Eff Nat := ⟨z.vin, z.ins.map (·.id), z.outs, 0, 0, z.exp, z.memo⟩
  (16, [c.branch x.1.1, z.memo, c.up x.2.1]) :: (cMu c.P e ++ th (hMu c.P e) fun d => [(15, [d])]) ++ cItem c.P x.1.1 (item c x.1 x.2.1 x.2.2)
def cTr : Nat → List (Ent Nat) → List (Cl Nat)
  | _, [] => [(0, [])] | _, [e] => [(17, [e.id, e.v, e.d, e.w, e.ht, e.cb.toNat])] | 0, _ => []
  | d + 1, l => cTr d (l.filter (!·.id.testBit d)) ++ (cTr d (l.filter (·.id.testBit d)) ++
    th (tr c d (l.filter (!·.id.testBit d))) fun a => th (tr c d (l.filter (·.id.testBit d))) fun b => [(0, [a, b])])
omit [DecidableEq W] in
theorem tr_lim {B d l} (h : cTr c d l ⊆ B) : tr (c.lim B) d l = tr c d l := by
  induction d generalizing l with
  | zero => match l with
    | [] => rw [tr, tr]; exact lim_h (h (.head _)) | [e] => rw [tr, tr]; exact lim_h (h (.head _)) | _ :: _ :: _ => simp [tr]
  | succ k ih => match l with
    | [] => rw [tr, tr]; exact lim_h (h (.head _)) | [e] => rw [tr, tr]; exact lim_h (h (.head _))
    | _ :: _ :: _ =>
      rw [cTr] at h
      · obtain ⟨h1, h⟩ := List.append_subset.mp h; obtain ⟨h2, h⟩ := List.append_subset.mp h
        rw [tr, tr, ih h1, ih h2]
        · exact th_lim h fun _ h => th_lim h fun _ h => lim_h (h (.head _))
        all_goals simp
      all_goals simp
def cSt (s : _root_.Lane.St Nat) : List (Cl Nat) := cTr c 256 s.U ++ (cTr c 256 (s.seen.map kept) ++ th (tr c 256 s.U) fun a =>
  th (tr c 256 (s.seen.map kept)) fun m => [(18, [a, m])])
def cBlock (s : _root_.Lane.St Nat) (y : LBlk W) : List (Cl Nat) := th (c.dec y.1) fun b =>
  (secsOf c b y.2.1).flatMap (cSec c) ++ (y.2.1.map (fun h => (16, [c.branch b.y, 0, c.up h.txid])) ++ ((txs c b y.2.1).flatMap (fun t => cItem c.P 0 (.tx t)) ++
    (cReady c.P (txs c b y.2.1).length s (txs c b y.2.1) ++ th (ready c.P (txs c b y.2.1).length s (txs c b y.2.1)) fun z =>
      cItem c.P z.2.ht (.cb b.cb b.extra) ++ th (close c.P z.2 b.cb b.extra) (cSt c))))
def runS : List (LBlk W) → _root_.Lane.St Nat
  | [] => .empty | y :: r => ((block o c (runS r) r.length y.1 y.2.1 y.2.2).toOption).getD (runS r)
/-- every call of the lane's hash that a node makes on the chain -/
def laneC : List (LBlk W) → List (Cl Nat)
  | [] => [] | y :: r => cBlock c (runS o c r) y ++ laneC r
variable {o c} {B : List (Cl Nat)}
theorem sec_lim {x} (h : cSec c x ⊆ B) : x.1.2.2.dig (c.lim B) = x.1.2.2.dig c ∧ x.1.2.2.ctx (c.lim B) x.1.1 x.2.1 = x.1.2.2.ctx c x.1.1 x.2.1 ∧
    (reads (c.lim B)).mints x.2.1 x.2.2 x.1 = (reads c).mints x.2.1 x.2.2 x.1 ∧ idsX (c.lim B) x = idsX c x := by
  obtain ⟨h1, h4⟩ := List.append_subset.mp h; obtain ⟨h1, h2⟩ := List.cons_subset.mp h1; obtain ⟨h2, h3⟩ := List.append_subset.mp h2
  have a : x.1.2.2.ctx (c.lim B) x.1.1 x.2.1 = x.1.2.2.ctx c x.1.1 x.2.1 := lim_h h1
  have i : item (c.lim B) x.1 x.2.1 x.2.2 = item c x.1 x.2.1 x.2.2 := by simp only [item, Sec.tx, a]
  have k := item_lim h4
  refine ⟨?_, a, congrArg (conv c) (i ▸ k.1), by unfold idsX; rw [i]; exact k.2⟩
  show (hMu (c.P.lim B) _).bind _ = _
  rw [mu_lim h2]; exact th_lim h3 fun _ h => lim_h (h (.head _))
theorem block_lim {s n} {y : LBlk W} (h : cBlock c s y ⊆ B) : block o (c.lim B) s n y.1 y.2.1 y.2.2 = block o c s n y.1 y.2.1 y.2.2 := by
  unfold block
  cases d : c.dec y.1 with
  | none => rw [show (c.lim B).dec y.1 = none from d]; rfl
  | some b =>
    rw [show (c.lim B).dec y.1 = some b from d]
    simp only [cBlock, d, th, Option.toList, List.flatMap_singleton, List.append_subset] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have sx := fun x m => sec_lim (c := c) (x := x) fun _ z => h1 (List.mem_flatMap.mpr ⟨x, m, z⟩)
    have fr : ∀ x ∈ b.free, _ := fun x m => sx ((b.y, false, x), _, 0) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem m)))
    have td : ∀ h x, (h, some x) ∈ y.2.1.zip b.tied → _ := fun h x m => sx ((b.y, false, x), h.txid, h.vbal) (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, rfl⟩))
    have e1 : secsOf (c.lim B) b y.2.1 = secsOf c b y.2.1 := by
      unfold secsOf; rw [(sx _ (List.mem_append_right _ (List.mem_append_right _ (.head _)))).1, List.map_congr_left fun x m => by rw [(fr x m).1]]; rfl
    have e1 : (reads (c.lim B)).secs y = (reads c).secs y := (secs_eq (c := c.lim B) d).trans (e1.trans (secs_eq d).symm)
    have e2 : txs (c.lim B) b y.2.1 = txs c b y.2.1 := by
      unfold txs Sec.tx; congr 1 <;> refine List.map_congr_left fun z m => ?_
      · obtain ⟨h, _ | x⟩ := z
        · exact congrArg (fun t : Option Nat => Tx.mk _ _ _ _ _ _ _ (t.getD 0)) (lim_h (h2 (List.mem_map_of_mem (List.of_mem_zip m).1)))
        · exact congrArg (fun t : Option Nat => Tx.mk _ _ _ _ _ _ _ (t.getD 0)) (td h x m).2.1
      · rw [(fr z m).1]; exact congrArg (fun t : Option Nat => Tx.mk _ _ _ _ _ _ _ (t.getD 0)) (fr z m).2.1
    have it : ∀ t ∈ txs c b y.2.1, cItem c.P 0 (.tx t) ⊆ B := fun t m _ z => h3 (List.mem_flatMap.mpr ⟨t, m, z⟩)
    have e3 : (reads (c.lim B)).tie o y = (reads c).tie o y := by
      unfold Reads.tie Reads.ins; rw [e1]; congr 1
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun z => forall_congr' fun m => ?_
      have m : z ∈ y.2.1.zip (readB c y.1).1 := m
      simp only [readB, d, Option.map_some, Option.getD_some, List.zip_map_right] at m
      obtain ⟨⟨h, _ | x⟩, m', rfl⟩ := List.mem_map.mp m
      · rfl
      · show (h.dig == c.dn ((x.dig (c.lim B)).getD 0) && _) = true ↔ _
        rw [(td h x m').1]; rfl
    have e4 : (reads (c.lim B)).owed y = (reads c).owed y := by
      unfold Reads.owed; rw [e1]; exact congrArg List.flatten (List.map_congr_left fun x m => (sx x (secs_eq d ▸ m)).2.2.1)
    have e5 : ((reads c).secs y).all (whole (c.lim B)) = ((reads c).secs y).all (whole c) := by
      refine Bool.eq_iff_iff.mpr (List.all_eq_true.trans (.trans (forall_congr' fun x => forall_congr' fun m => ?_) List.all_eq_true.symm))
      unfold whole; rw [(sx x (secs_eq d ▸ m)).1, (sx x (secs_eq d ▸ m)).2.1, (sx x (secs_eq d ▸ m)).2.2.2]
    have e6 : ((txs c b y.2.1).drop y.2.1.length).map (fun x => (hMu (c.lim B).P x.eff).getD 0) = ((txs c b y.2.1).drop y.2.1.length).map fun x => (hMu c.P x.eff).getD 0 :=
      List.map_congr_left fun t m => by
        have := it t (List.mem_of_mem_drop m); exact congrArg (·.getD 0) (mu_lim (e := t.eff) (List.append_subset.mp this).1)
    have e7 : ready (c.lim B).P (txs c b y.2.1).length s (txs c b y.2.1) = _ := ready_lim it h4
    simp only [or, bind, Except.bind]
    simp only [Prod.eta]
    rw [e1, e2, e3, e4, e6, e7]; erw [e5]
    cases r : ready c.P (txs c b y.2.1).length s (txs c b y.2.1) with
    | none => rfl
    | some z =>
      simp only [r, List.flatMap_singleton, List.append_subset] at h5 ⊢
      rw [show close (c.lim B).P z.2 b.cb b.extra = _ from close_lim h5.1]
      cases q : close c.P z.2 b.cb b.extra with
      | none => rfl
      | some t =>
        simp only [q, List.flatMap_singleton, cSt, List.append_subset] at h5 ⊢
        have : stDig (c.lim B) t = stDig c t := by
          unfold stDig; rw [tr_lim c h5.2.1, tr_lim c h5.2.2.1]
          exact th_lim h5.2.2.2 fun _ h => th_lim h fun _ h => lim_h (h (.head _))
        rw [this]; rfl
/-- RESTRICTION: same chain, same state. -/
theorem run_lim {ch s} (h : (laneBuilt o c).Run ch s) (k : laneC o c ch ⊆ B) : (laneBuilt o (c.lim B)).Run ch s ∧ runS o c ch = s := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | @cons ch s y s' _ a ih =>
    obtain ⟨k1, k2⟩ := List.append_subset.mp k
    obtain ⟨u, v⟩ := ih k2
    have a : block o c s ch.length y.1 y.2.1 y.2.2 = .ok s' := a
    exact ⟨.cons u ((block_lim (v ▸ k1)).trans a), by rw [runS, v, a]; rfl⟩
def toW (a : Cl Nat) : Nat × List W4 := (216 + a.1, a.2.map .ofNat)
/-- The end for the built node. Either H collides on the list B, or all duties hold. -/
theorem laneBuilt_bytes {c : Cf W4 E} {o H} (on : c.off = 0) (e : c.P.h = hB H fun _ => true) (n : c.P.num = id)
    {ch s} (h : (laneBuilt o c).Run ch s) :
    let B := laneC o c ch; let c' := c.lim B
    (∀ a ∈ B.map toW, ∀ b ∈ B.map toW, H a.1 a.2 = H b.1 b.2 → a = b) →
      NoCol c'.P ∧ (laneBuilt o c').Run ch s ∧ Paid o (reads c') (Sg c' ch) (val c') (iss c) ch ∧
        (reads c').Held (made c') (val c') ch := by
  intro B c' inj
  have N0 := noCol_of (P := { c.P with h := hB H ((B.map toW).contains ·) }) rfl n inj
  have sub : ∀ {t l w}, c'.P.h t l = some w → hB H ((B.map toW).contains ·) t l = some w := fun {t l w} a => by
    obtain ⟨m, a⟩ := Option.ite_none_right_eq_some.mp a
    have : (B.map toW).contains (216 + t, l.map W4.ofNat) = true := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := toW) m)
    rw [e] at a; simp only [hB, this] at a ⊢; exact a
  have N : NoCol c'.P := ⟨fun a b => N0.h (sub a) (sub b), N0.num⟩
  have r := (run_lim (B := B) h (List.Subset.refl _)).1
  exact ⟨N, r, (laneBuilt_paid (c := c') on N r (List.suffix_refl _)).1, laneBuilt_held (c := c') on N r⟩
#print axioms laneBuilt_bytes
end LedgerRules.ChainCircuits.TransparentLane
