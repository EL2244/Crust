import LedgerRules.GameFreeEnd
import LedgerRules.Upgrades
/-! The whole node: a schedule of parameters, mints, the lane port. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} (F : Fam o P Hs) {Sg : W × W → Prop} {D : List (Call W)}
abbrev Mt (W : Type) := Nat × W × U
namespace Fam
structure Ledger (Z : List (WB W)) (M : List (Nat × Mk W)) : Prop where
  balance : ∀ z ∈ Z, ((((F.sps z).map (·.p.v.toNat)).sum : Nat) : Int) =
    (((F.mks z).map (·.v.toNat)).sum : Nat) + (toInt z.b.vbal + z.b.fee.toNat)
  born : ∀ z ∈ Z, ∀ a ∈ F.sps z, ∃ t < z.t, ∃ n, F.Made Z M t n ∧ n.cm o = a.cm o P ∧ n.v = a.p.v
  oneSpend : ((Z.flatMap F.sps).map (·.cm o P)).Nodup
  oneKey : ((Z.flatMap F.sps).map (·.mkk o P)).Nodup
  oneBirth : ((Z.flatMap F.mks ++ M.map (·.2)).map (·.cm o)).Nodup
  onePsi : ((Z.flatMap F.mks ++ M.map (·.2)).map (·.psi)).Nodup
  oneTx : (Z.map (·.b.m o P)).Nodup
  /-- value that left + value of the unspent notes = value minted -/
  supply : (Z.map fun z => toInt z.b.vbal + z.b.fee.toNat).sum + ((((Z.flatMap F.mks ++ M.map (·.2)).filter fun n =>
    n.cm o ∉ (Z.flatMap F.sps).map (·.cm o P)).map (·.v.toNat)).sum : Nat) = ((M.map (·.2.v.toNat)).sum : Nat)
variable {F}
theorem Ok.ledger {lv vs Z M} (c : Cx o P D) (H : F.Ok Sg D lv vs Z M) : F.Ledger Z M := by
  obtain ⟨u1, u2, _⟩ := (H.lawsM c).unique
  rw [all_S] at u1; rw [all_M] at u2
  have pM : F.sig.M Z.reverse ++ M.map (·.2) ~ Z.flatMap F.mks ++ M.map (·.2) := ((reverse_perm Z).flatMap_right _).append_right _
  have u1 : ((Z.flatMap F.sps).map (·.cm o P)).Nodup := (((reverse_perm Z).flatMap_right _).map _).nodup_iff.1 u1
  have u2 : ((Z.flatMap F.mks ++ M.map (·.2)).map (·.cm o)).Nodup := (pM.map _).nodup_iff.1 u2
  have bal : ∀ z ∈ Z, ((((F.sps z).map (·.p.v.toNat)).sum : Nat) : Int) =
      (((F.mks z).map (·.v.toNat)).sum : Nat) + (toInt z.b.vbal + z.b.fee.toNat) := fun z m => (H.body z m).1.bal' (cx c _)
  have born : ∀ z ∈ Z, ∀ a ∈ F.sps z, ∃ t < z.t, ∃ n, F.Made Z M t n ∧ n.cm o = a.cm o P ∧ n.v = a.p.v := fun z m a ma =>
    let ⟨y, l, n, mn, e, _, v, _⟩ := H.birth c (H.body z m).1 (H.body z m).2 ma; ⟨y, l, n, mn, e, v⟩
  refine ⟨bal, born, u1, ?_, u2, (pM.map _).nodup_iff.1 (H.psiN c), pairwise_map.2 ((H.roots c).imp_of_mem fun a b r e => ?_), ?_⟩
  · refine pairwise_map.2 ((pairwise_map.1 u1).imp_of_mem fun a b r e => r ?_)
    obtain ⟨y, my, a⟩ := mem_flatMap.1 a; obtain ⟨z, mz, b⟩ := mem_flatMap.1 b
    have := H.same_note c (H.body y my).1 (H.body y my).2 (H.body z mz).1 (H.body z mz).2 a b (.inr e)
    exact (note_cm (mem_filter.1 a).2).symm.trans (this ▸ note_cm (mem_filter.1 b).2)
  · obtain ⟨x, p, q⟩ := m_share c (H.body _ a).1 (H.body _ b).1 e; exact r x q p
  · have s : ((Z.flatMap F.mks ++ M.map (·.2)).map (·.v.toNat)).sum = ((Z.flatMap F.sps).map (·.p.v.toNat)).sum +
        (((Z.flatMap F.mks ++ M.map (·.2)).filter fun n => n.cm o ∉ (Z.flatMap F.sps).map (·.cm o P)).map (·.v.toNat)).sum :=
      sum_split (g := F.sig) _ _ u2 u1 fun a m =>
        let ⟨z, mz, m⟩ := mem_flatMap.1 m; let ⟨_, _, n, mn, e, v⟩ := born z mz a m; ⟨n, pM.subset mn.mem, e, congrArg UInt64.toNat v⟩
    have t := sum_bal F.sps F.mks Z bal
    rw [map_append, sum_append, map_map] at s
    have : (M.map ((fun n : Mk W => n.v.toNat) ∘ (·.2))).sum = (M.map (·.2.v.toNat)).sum := rfl
    omega

variable (F)
def sch : Sched := fun t => (F.at' t, upH Hs (F.h t))
theorem sch_ok : F.sch.Ok o P Hs := fun t => ⟨F.ok t, ⟨(F.N t).toSound⟩⟩
/-- a block with its mints, as the node sees it -/
def mb (o : Ops W) (b : Blk W × List (Mt W)) : MB W := (b.1, b.2.map (mintCm o))
def mkZ (lk : Nat → Look W) : List (Blk W × List (Mt W)) → List (WB W)
  | [] => []
  | l :: r => mkZ lk r ++ blkZ o (F.at' r.length) (l.1, lk r.length, 0) r.length
def mkM (o : Ops W) (P : Par) : List (Blk W × List (Mt W)) → List (Nat × Mk W)
  | [] => []
  | l :: r => mkM o P r ++ l.2.map fun m => (r.length, ⟨m.2.1, mintPsi o m.1, m.2.2, r.length / P.E⟩)
def mints (ch : List (Blk W × List (Mt W))) : List (Mt W) := ch.reverse.flatMap (·.2)
/-- clear calls; sc t = the call lists of the slots in force at height t -/
def clear (sch : Sched) (sc : Nat → List (View W) → List (Call W)) (ch : List (Blk W × List (Mt W))) : List (Call W) :=
  ancsC o P (archS o P Hs sch (ch.map (mb o))).ancs ++ treesC o P (leavesM (ch.map (mb o))) ++
  ((range ch.length).flatMap fun t => sc t (viewsM o P (ch.map (mb o)))).eraseDups ++ (bodies (ch.map (·.1))).flatMap (hdC o ·.toHd) ++
  (mints ch).flatMap fun m => [cmC o m.2.1 (mintPsi o m.1) m.2.2, (DomainTagNumber.mt, [o.num m.1])]
variable {F} {lk : Nat → Look W} {ch : List (Blk W × List (Mt W))} {z : WB W}
theorem mem_mkZ (m : z ∈ F.mkZ lk ch) : ∃ pre l r, ch = pre ++ l :: r ∧ z ∈ blkZ o (F.at' r.length) (l.1, lk r.length, 0) r.length := by
  induction ch with
  | nil => cases m
  | cons l r ih =>
    rcases mem_append.1 m with m | m
    · obtain ⟨p, l', r', e, q⟩ := ih m; exact ⟨l :: p, l', r', by rw [e]; rfl, q⟩
    · exact ⟨[], l, r, rfl, m⟩
theorem mkZ_t (m : z ∈ F.mkZ lk ch) : z.t < ch.length := by
  obtain ⟨p, l, r, rfl, q⟩ := mem_mkZ m; simp [blkZ_t q]; omega
theorem mkZ_b : (F.mkZ lk ch).map (·.b) = bodies (ch.map (·.1)) := by
  induction ch with
  | nil => rfl
  | cons l r ih => rw [mkZ, map_append, ih, blkZ, map_map]; simp only [bodies, map_cons, reverse_cons, flatMap_append, flatMap_singleton]; rfl
theorem mkM_eq : (mkM o P ch).map (fun x => (x.2.psi, x.2.k, x.2.v)) = (mints ch).map (fun m => (mintPsi o m.1, m.2)) ∧
    ∀ x ∈ mkM o P ch, x.2.b = x.1 / P.E := by
  induction ch with
  | nil => exact ⟨rfl, nofun⟩
  | cons l r ih => exact ⟨by simp [mkM, ih.1, mints], forall_mem_append.2 ⟨ih.2, forall_mem_map.2 fun _ _ => rfl⟩⟩
theorem link (c : Cx o P D) {s} (h : ChainS o P Hs F.sch (ch.map (mb o)) s) (cD : clear (o := o) (P := P) (Hs := Hs) F.sch (fun t => (F.N t).fileC) ch ⊆ D)
    (w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Wd (F.Au r.length) (F.N r.length) Sg D (lk r.length) f)
    (u : OneUse (ch.map (·.1))) (mi : ((mints ch).map (·.1)).Nodup ∧ ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) :
    F.Ok Sg D (leavesM (ch.map (mb o))) (viewsM o P (ch.map (mb o))) (F.mkZ lk ch) (mkM o P ch) := by
  simp only [clear, append_subset] at cD
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := cD
  have mc : ∀ m ∈ mints ch, cmC o m.2.1 (mintPsi o m.1) m.2.2 ∈ D ∧ (DomainTagNumber.mt, [o.num m.1]) ∈ D := fun m a =>
    ⟨c5 (mem_flatMap.2 ⟨m, a, .head _⟩), c5 (mem_flatMap.2 ⟨m, a, .tail _ (.head _)⟩)⟩
  refine ⟨fun z m => ?_, ⟨_, (h.spec F.sch_ok P Hs).run⟩, ?_, ?_, fun x m => ?_, ?_, ?_, ?_, fun n => (trees_sub _ n).trans c2,
    fun z m _ q => c3 (mem_eraseDups.2 (mem_flatMap.2 ⟨_, mem_range.2 (mkZ_t m), q⟩))⟩
  · have hd : hdC o z.b.toHd ⊆ D := fun _ q => c4 (mem_flatMap.2 ⟨_, mkZ_b (F := F) (lk := lk) ▸ mem_map_of_mem m, q⟩)
    obtain ⟨p, l, r, e, q⟩ := mem_mkZ m
    obtain ⟨y, my, _, rfl⟩ := mem_blkZ q
    have e1 : ch.map (mb o) = p.map (mb o) ++ mb o l :: r.map (mb o) := by simp [e]
    have e2 : ch.map (mb o) = (p.map (mb o) ++ [mb o l]) ++ r.map (mb o) := by simp [e]
    obtain ⟨_, k, _⟩ := ChainS.suffix (e1 ▸ h)
    obtain ⟨_, _, t, pf⟩ := ChainS.suffix (e2 ▸ h)
    cases k with
    | cons c0 a =>
      have b := c0.body F.sch_ok a y my
      have sp := h.spec F.sch_ok (F.at' r.length) (upH Hs (F.h r.length))
      obtain ⟨an, k1, k2⟩ := b.known
      have le := (c0.spec F.sch_ok P Hs).anc.le k1
      simp only [viewsM, length_map, length_reverse] at b k2 le
      obtain ⟨g1, g2⟩ := wb_ok (lv := leavesM (ch.map (mb o))) (id := 0) (cx c r.length) sp.anc (sp.n ▸ sp.room) c1
        (by simp only [viewsM, leavesM, map_map]; rfl) { b with known := ⟨an, by
          rw [e2, ← pf, getElem?_append_left (List.getElem?_eq_some_iff.1 k1).1, k1], k2⟩ } le hd (w l r ⟨p, e.symm⟩ y my)
      exact ⟨g1, fun k lt => let ⟨n, a, b, d, e, sn, r, q⟩ := g2 k lt; ⟨n, a, b, d, e, sn, Run.down r, q⟩⟩
  case refine_4 =>
    obtain ⟨y, my, e⟩ := mem_map.1 ((mkM_eq (o := o) (P := P) (ch := ch)).1 ▸ mem_map_of_mem (f := fun x : Nat × Mk W => (x.2.psi, x.2.k, x.2.v)) m)
    simp only [Prod.ext_iff] at e; obtain ⟨e1, e2, e3⟩ := e
    exact ⟨e1 ▸ e2 ▸ e3 ▸ (mc y my).1, mkM_eq.2 x m, e3 ▸ (mi.2 y my).1, _, (mc y my).2, e1.symm⟩
  case refine_5 =>
    have := congrArg (map Prod.fst) (mkM_eq (o := o) (P := P) (ch := ch)).1
    rw [map_map, map_map] at this
    exact this ▸ pairwise_map.2 ((pairwise_map.1 mi.1).imp_of_mem fun a b r e =>
      r (c.num _ _ (mi.2 _ a).2 (mi.2 _ b).2 (by simpa using (c.nc.args (mc _ a).2 (mc _ b).2 e).2)))
  case refine_7 => rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b]; exact u
  all_goals clear mc c1 c2 c3 c4 c5 mi u w h
  · induction ch with
    | nil => rfl
    | cons l r ih =>
      rw [mkZ, flatMap_append, ← ih, blkZ_acts P _ _ (mb o l).2]; simp [viewsM, actsT_snoc, -map_reverse, mb]
  · induction ch with
    | nil => simp [leavesM]
    | cons l r ih =>
      intro i x e y m
      simp only [leavesM, map_cons, reverse_cons, map_append, getElem?_append, length_map, length_reverse] at e
      split at e
      · exact (ih i x e y m).imp (fun ⟨z, a, b⟩ => ⟨z, mem_append_left _ a, b⟩) fun ⟨z, a, b⟩ => ⟨z, mem_append_left _ a, b⟩
      · have : i = r.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
        subst this; simp only [Nat.sub_self, map_nil, getElem?_cons_zero, Option.some.injEq] at e; subst e
        exact (mem_append.1 m).imp (fun m => let ⟨_, a, b⟩ := mem_flatMap.1 m; ⟨_, mem_append_right _ (mem_map_of_mem a), rfl, b⟩)
          fun m => let ⟨_, a, b⟩ := mem_map.1 m; ⟨_, mem_append_right _ (mem_map_of_mem a), b⟩
  · induction ch with
    | nil => exact .nil
    | cons l r ih =>
      exact pairwise_append.2 ⟨ih, pairwise_of_forall_mem_list fun a p b q => by rw [blkZ_t p, blkZ_t q]; exact Nat.le_refl _,
        fun a p b q => by rw [blkZ_t q]; exact Nat.le_of_lt (mkZ_t p)⟩
end Fam
open Fam
/-- what the lane is asked, in order: (coin, vbal, fee, lane, m) of a body, or (id, v) of a mint -/
def lstep (Ln : Lane W) (s : Ln.S) : (Nat × Int × Nat × W × W) ⊕ (Nat × U) → Except Ck Ln.S
  | .inl x => Ln.step s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 | .inr m => Ln.mint s m.1 m.2
/-- the lane's duty to integrity: no input id is accepted twice, no mint id twice -/
def LaneOnce (Ln : Lane W) : Prop := ∀ l s, List.foldlM (lstep Ln) Ln.init l = .ok s →
  ((l.filterMap Sum.getLeft?).Pairwise fun x y => x.1 ≠ 0 → x.1 ≠ y.1) ∧ ((l.filterMap Sum.getRight?).map (·.1)).Nodup
theorem lane0_once (hP : P.Ok) : LaneOnce (lane0 P : Lane W) := by
  have : ∀ l s s', List.foldlM (lstep (lane0 P : Lane W)) s l = .ok s' → (∀ y ∈ l, Sum.elim (·.1) (·.1) y ∉ s.1 ∧ ∀ m, y = .inr m → m.1 ≠ 0) ∧
      l.Pairwise fun x y => Sum.elim (·.1) (·.1) x ≠ 0 → Sum.elim (·.1) (·.1) x ≠ Sum.elim (·.1) (·.1) y := by
    intro l; induction l with
    | nil => simp
    | cons y l ih =>
      intro s s' h
      rw [foldlM_cons] at h
      obtain ⟨s1, a, h⟩ := bind_ok.1 h
      obtain ⟨p, q⟩ := ih _ _ h
      have k : (Sum.elim (·.1) (·.1) y ∉ s.1 ∧ ∀ m, y = .inr m → m.1 ≠ 0) ∧ s.1 ⊆ s1.1 ∧
          (Sum.elim (·.1) (·.1) y ≠ 0 → Sum.elim (·.1) (·.1) y ∈ s1.1) := by
        cases y <;> obtain ⟨_, a0, g⟩ := bind_ok.1 a <;> have a0 := (need_ok hP).1 a0
        · obtain ⟨_, _, g⟩ := bind_ok.1 g; obtain ⟨_, _, g⟩ := bind_ok.1 g; cases g
          exact ⟨⟨by simpa using a0, nofun⟩, by show s.1 ⊆ ite _ _ _; split <;> simp, fun n => by simp_all⟩
        · cases g; simp_all
      exact ⟨forall_mem_cons.2 ⟨k.1, fun z m => ⟨fun e => (p z m).1 (k.2.1 e), (p z m).2⟩⟩, .cons (fun z m n e => (p z m).1 (e ▸ k.2.2 n)) q⟩
  intro l s h
  obtain ⟨p, q⟩ := this l _ s h
  refine ⟨pairwise_filterMap.2 (q.imp fun {a b} r x ea y eb => ?_), pairwise_map.2 (pairwise_filterMap.2 (q.imp_of_mem fun {a b} m _ r x ea y eb => ?_))⟩
  · cases a <;> cases ea; cases b <;> cases eb; exact r
  · cases a <;> cases ea; cases b <;> cases eb; exact r ((p _ m).2 _ rfl)
variable (o P Hs) in
/-- the whole node: pool, mints, lane, under a schedule; newest block first -/
inductive NodeL (sch : Sched) (Ln : Lane W) : List (Blk W × List (Mt W)) → St W (Hs.S W) × Ln.S → Prop
  | nil : NodeL sch Ln [] (genesis o P Hs, Ln.init)
  | cons {ch s b ms s'} : NodeL sch Ln ch s → applyL o (P.re (sch s.1.n).1) (Hs.re (sch s.1.n).2) Ln s b ms = .ok s' → NodeL sch Ln ((b, ms) :: ch) s'
variable (o P Hs) in
/-- the same, the lane's state moving freely between blocks -/
inductive NodeO (sch : Sched) (Ln : Lane W) : List (Blk W × List (Mt W)) → St W (Hs.S W) → Prop
  | nil : NodeO sch Ln [] (genesis o P Hs)
  | cons {ch s l b ms s'} : NodeO sch Ln ch s → applyL o (P.re (sch s.n).1) (Hs.re (sch s.n).2) Ln (s, l) b ms = .ok s' → NodeO sch Ln ((b, ms) :: ch) s'.1
/-- all that integrity needs of the lane: on this chain no input id and no mint id recurs -/
def Fresh (ch : List (Blk W × List (Mt W))) : Prop := OneUse (ch.map (·.1)) ∧ ((mints ch).map (·.1)).Nodup
variable {F} {Ln : Lane W} {ch : List (Blk W × List (Mt W))}
theorem NodeL.toO {sch s} (h : NodeL o P Hs sch Ln ch s) : NodeO o P Hs sch Ln ch s.1 := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih a
theorem NodeO.split {s} (h : NodeO o P Hs F.sch Ln ch s) : ChainS o P Hs F.sch (ch.map (mb o)) s ∧ ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256 := by
  induction h with
  | nil => exact ⟨.nil, nofun⟩
  | cons _ a ih =>
    obtain ⟨_, a0, g⟩ := bind_ok.1 a; obtain ⟨_, _, g⟩ := bind_ok.1 g; obtain ⟨_, a2, g⟩ := bind_ok.1 g; obtain ⟨_, _, g⟩ := bind_ok.1 g
    cases g
    simp only [mints, reverse_cons, flatMap_append, flatMap_singleton, forall_mem_append]
    exact ⟨.cons ih.1 a2, ih.2, by simpa using (need_ok (F.ok _)).1 a0⟩
theorem NodeL.split {s} (h : NodeL o P Hs F.sch Ln ch s) : ChainS o P Hs F.sch (ch.map (mb o)) s.1 ∧ (∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) ∧
    ∃ l, List.foldlM (lstep Ln) Ln.init l = .ok s.2 ∧ l.filterMap Sum.getLeft? = (bodies (ch.map (·.1))).map (fun y => (y.coin, toInt y.vbal, y.fee.toNat, y.lane, y.m o P)) ∧
      l.filterMap Sum.getRight? = (mints ch).map fun m => (m.1, m.2.2) := by
  induction h with
  | nil => exact ⟨.nil, nofun, [], rfl, rfl, rfl⟩
  | @cons _ _ b ms _ _ a ih =>
    obtain ⟨i1, i2, l, i3, i4, i5⟩ := ih
    obtain ⟨_, a0, g⟩ := bind_ok.1 a; obtain ⟨_, a1, g⟩ := bind_ok.1 g; obtain ⟨_, a2, g⟩ := bind_ok.1 g; obtain ⟨_, a3, g⟩ := bind_ok.1 g
    cases g
    refine ⟨.cons i1 a2, ?_, l ++ b.flatten.map (fun y => .inl (y.1.coin, toInt y.1.vbal, y.1.fee.toNat, y.1.lane, y.1.m o P)) ++ ms.map fun m => .inr (m.1, m.2.2), ?_, ?_, ?_⟩
    · simp only [mints, reverse_cons, flatMap_append, flatMap_singleton, forall_mem_append]
      exact ⟨i2, by simpa using (need_ok (F.ok _)).1 a0⟩
    · simp only [foldlM_append, foldlM_map, bind_ok]; exact ⟨_, ⟨_, i3, a1⟩, a3⟩
    · simp [i4, bodies, filterMap_map, Function.comp_def, -map_flatten, -filterMap_flatten]
    · simp [i5, mints, filterMap_map, Function.comp_def, -map_flatten]
theorem NodeL.fresh {s} (h : NodeL o P Hs F.sch Ln ch s) (ln : LaneOnce Ln) : Fresh ch := by
  obtain ⟨_, _, l, h3, h4, h5⟩ := h.split
  obtain ⟨u1, u2⟩ := ln l _ h3
  rw [h4, pairwise_map] at u1; rw [h5, map_map] at u2; exact ⟨u1, u2⟩
variable (F Sg D) in
/-- the common premise of the safety theorems and the ledger statements -/
def WitS (ch : List (Blk W × List (Mt W))) : Prop := Cx o P D ∧ ∃ Z, Z.map (·.b) = bodies (ch.map (·.1)) ∧
  F.Ok Sg D (leavesM (ch.map (mb o))) (viewsM o P (ch.map (mb o))) Z (mkM o P ch) ∧ F.Ledger Z (mkM o P ch)
theorem witO (c : Cx o P D) {s} (h : NodeO o P Hs F.sch Ln ch s) (fr : Fresh ch)
    (cD : clear (o := o) (P := P) (Hs := Hs) F.sch (fun t => (F.N t).fileC) ch ⊆ D)
    (cv : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2,
      ∃ w, True1 o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) Sg (f, w) ∧ witC (F.N r.length).sc (f, w) ⊆ D) : WitS F Sg D ch := by
  classical
  obtain ⟨h1, h2⟩ := h.split
  obtain ⟨u1, u2⟩ := fr
  have H := Fam.link (Sg := Sg) (lk := fun t f => if h : ∃ w, True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg (f, w) ∧ witC (F.N t).sc (f, w) ⊆ D
    then some h.choose else none) c h1 cD (fun l r e y my f mf => by
      have g := cv l r e y my f mf
      exact ⟨_, dite_eq_left g, g.choose_spec.1.1, g.choose_spec.2, g.choose_spec.1.2⟩) u1 ⟨u2, h2⟩
  exact ⟨c, _, Fam.mkZ_b, H, H.ledger c⟩
theorem witS (c : Cx o P D) {s} (h : NodeL o P Hs F.sch Ln ch s) (ln : LaneOnce Ln)
    (cD : clear (o := o) (P := P) (Hs := Hs) F.sch (fun t => (F.N t).fileC) ch ⊆ D)
    (cv : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2,
      ∃ w, True1 o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) Sg (f, w) ∧ witC (F.N r.length).sc (f, w) ⊆ D) : WitS F Sg D ch :=
  witO c h.toO (h.fresh ln) cD cv

/-- native calls behind the items of each block, under the parameters of its height -/
def stmtC (Q : Nat → Par) (L : Nat → Lim) : List (Blk W × List (Mt W)) → List (Call W)
  | [] => []
  | l :: r => (if (L r.length).two then factsC o (Q r.length) [l.1] else itemsC o (Q r.length) [l.1]) ++ stmtC Q L r
theorem stmtC_sub {Q L l r} (h : l :: r <:+ ch) : stmtC (o := o) Q L (l :: r) ⊆ stmtC (o := o) Q L ch := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact Subset.refl _
  | cons a p ih => exact ih.trans (subset_append_right ..)
/-- an extracted unit: a leaf, or one fact of a lane -/
abbrev Un (W : Type) := Lf W ⊕ Fact W × Wit W
def Un.calls (N : SC o P Hs) : Un W → List (Call W) := Sum.elim (Lf.calls N) (laneC N)
variable (o P Hs Sg) in
/-- unit e answers item y -/
def Un.Ok (Au : Auth) (two : Bool) (y : W) : Un W → Prop
  | .inl e => two = false ∧ e.item o = y ∧ ∀ x ∈ e.tab o P, True1 o P Hs Au Sg x
  | .inr x => two = true ∧ x.1.item o = y ∧ True1 o P Hs Au Sg x ∧ ∀ i l, x.1 ≠ .d i l
theorem un_cover {Au} {N : SC o P Hs} {L : Lim} {b : Blk W} (c : Cx o P D) (s : (if L.two then factsC o P [b] else itemsC o P [b]) ⊆ D)
    (k : ∀ p ∈ b, ∀ y ∈ p.stmt o P L, ∃ e : Un W, e.Ok o P Hs Sg Au L.two y ∧ e.calls N ⊆ D) :
    ∀ y ∈ b.flatten, ∀ f ∈ y.1.facts o P y.2.2, ∃ w, True1 o P Hs Au Sg (f, w) ∧ witC N (f, w) ⊆ D := fun y my f mf => by
  obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
  cases t : L.two <;> simp only [Pack.stmt, t, Bool.false_eq_true, ite_true, ite_false, factsC, itemsC, flatMap_singleton] at s k
  · obtain ⟨i, mi, mf⟩ := mem_flatMap.1 mf
    obtain ⟨e | e, ⟨⟨⟩, q, g⟩, d⟩ := k p mp _ (mem_flatMap.2 ⟨y, mq, mem_map_of_mem mi⟩)
    obtain ⟨v, mv, rfl⟩ := mem_map.1 (leaf_cover c (append_subset.1 d).1 (fun _ a => s (mem_flatMap.2 ⟨y, my, mem_flatMap.2 ⟨i, mi, a⟩⟩)) q mf)
    exact ⟨v.2, g v mv, fun _ a => (append_subset.1 d).2 (mem_flatMap.2 ⟨v, mv, a⟩)⟩
  · have mf' : f ∈ Pack.facts o P p := mem_flatMap.2 ⟨y, mq, mf⟩
    obtain ⟨e | e, ⟨⟨⟩, q, g⟩, d⟩ := k p mp _ (mem_map_of_mem mf')
    cases lane_cover c (append_subset.1 d).1 (fun _ a => s (mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨f, mf', a⟩⟩)) q g.2 mf
    exact ⟨e.2, g.1, (append_subset.1 d).2⟩

/-- byte strings accepted in turn, newest first; limits and back end may change with the height too -/
inductive Accepted (o : Ops W4) (P : Par) (Hs : Hist) (sch : Sched) (L : Nat → Lim) (Ln : Lane W4) (Check : Nat → List W4 → Bytes → Bool) :
    List Bytes → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Ln.S → Prop
  | nil : Accepted o P Hs sch L Ln Check [] [] (genesis o P Hs, Ln.init)
  | cons {xs ch s x b s'} : Accepted o P Hs sch L Ln Check xs ch s →
      checkBytes (P.re (sch s.1.n).1) o (Hs.re (sch s.1.n).2) (L s.1.n) Ln (Check s.1.n) s x = .ok (s', b) →
      Accepted o P Hs sch L Ln Check (x :: xs) (b :: ch) s'
inductive AcceptedO (o : Ops W4) (P : Par) (Hs : Hist) (sch : Sched) (L : Nat → Lim) (Ln : Lane W4) (Check : Nat → List W4 → Bytes → Bool) :
    List Bytes → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) → Prop
  | nil : AcceptedO o P Hs sch L Ln Check [] [] (genesis o P Hs)
  | cons {xs ch s l x b s'} : AcceptedO o P Hs sch L Ln Check xs ch s →
      checkBytes (P.re (sch s.n).1) o (Hs.re (sch s.n).2) (L s.n) Ln (Check s.n) (s, l) x = .ok (s', b) →
      AcceptedO o P Hs sch L Ln Check (x :: xs) (b :: ch) s'.1
/-- the calls of the port Check on the accepted blocks: height, items, evidence -/
def asked (o : Ops W4) (Pt : Nat → Par) (L : Nat → Lim) : List Bytes → List (Blk W4 × List (Mt W4)) → List (Nat × List W4 × Bytes)
  | x :: xs, l :: r => (l.1.zip (evs (Pt r.length) x)).map (fun p => (r.length, p.1.stmt o (Pt r.length) (L r.length), p.2)) ++ asked o Pt L xs r
  | _, _ => []
/-- what the back ends owe on this run: for each of these calls that passed at height t, each item has Q t -/
def Knows (o : Ops W4) (Pt : Nat → Par) (L : Nat → Lim) (Check : Nat → List W4 → Bytes → Bool) (xs : List Bytes)
    (ch : List (Blk W4 × List (Mt W4))) (Q : Nat → W4 → Prop) : Prop :=
  ∀ q ∈ asked o Pt L xs ch, Check q.1 q.2.1 q.2.2 = true → ∀ y ∈ q.2.1, Q q.1 y
theorem Knows.imp {o Pt L Check xs ch Q Q'} (k : Knows o Pt L Check xs ch Q) (g : ∀ t y, Q t y → Q' t y) : Knows o Pt L Check xs ch Q' :=
  fun q m c y d => g _ _ (k q m c y d)
theorem check_evs {o : Ops W4} {L Ln Check s x s' b ms} (h : checkBytes P o Hs L Ln Check s x = .ok (s', b, ms)) :
    applyL o P Hs Ln s b ms = .ok s' ∧ ∀ p ∈ b, ∃ e, (p, e) ∈ b.zip (evs P x) ∧ Check (p.stmt o P L) e = true := by
  unfold checkBytes at h
  split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  split at h; · cases h
  split at h
  · next ws _ a _ l c z _ _ d e =>
    cases h
    refine ⟨d, forall_mem_map.2 fun y m => ⟨y.2, ?_, all_eq_true.1 e y m⟩⟩
    simpa [evs, a, mapM_res c, wire, zip_map', Function.comp_def] using m
  · cases h
variable {o : Ops W4} {F : Fam o P Hs} {Sg : W4 × W4 → Prop} {Ln : Lane W4} {L Check xs} {ch : List (Blk W4 × List (Mt W4))} {s}
theorem AcceptedO.node {Q s} (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) (k : Knows o F.at' L Check xs ch Q) : NodeO o P Hs F.sch Ln ch s ∧
    ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∀ y ∈ p.stmt o (F.at' r.length) (L r.length), Q r.length y := by
  induction h with
  | nil => exact ⟨.nil, by simp⟩
  | @cons _ ch s _ _ b _ _ a ih =>
    obtain ⟨b, ms⟩ := b
    obtain ⟨a, g⟩ := check_evs a
    have ih := ih fun q m => k q (mem_append_right _ m)
    have n : s.n = ch.length := by simpa using ih.1.split.1.n F.sch_ok
    refine ⟨.cons ih.1 a, fun l' r e => (suffix_cons_iff.1 e).elim (fun e p m => ?_) (ih.2 l' r)⟩
    cases e; rw [n] at g; obtain ⟨y, my, g⟩ := g p m
    exact k _ (mem_append_left _ (mem_map_of_mem my)) g
theorem Accepted.node {Q} (h : Accepted o P Hs F.sch L Ln Check xs ch s) (k : Knows o F.at' L Check xs ch Q) : NodeL o P Hs F.sch Ln ch s ∧
    ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∀ y ∈ p.stmt o (F.at' r.length) (L r.length), Q r.length y := by
  induction h with
  | nil => exact ⟨.nil, by simp⟩
  | @cons _ ch s _ b _ _ a ih =>
    obtain ⟨b, ms⟩ := b
    obtain ⟨a, g⟩ := check_evs a
    have ih := ih fun q m => k q (mem_append_right _ m)
    have n : s.1.n = ch.length := by simpa using ih.1.split.1.n F.sch_ok
    refine ⟨.cons ih.1 a, fun l' r e => (suffix_cons_iff.1 e).elim (fun e p m => ?_) (ih.2 l' r)⟩
    cases e; rw [n] at g; obtain ⟨y, my, g⟩ := g p m
    exact k _ (mem_append_left _ (mem_map_of_mem my)) g
theorem Accepted.toO {sch} (h : Accepted o P Hs sch L Ln Check xs ch s) : AcceptedO o P Hs sch L Ln Check xs ch s.1 := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih a
theorem Accepted.fresh (h : Accepted o P Hs F.sch L Ln Check xs ch s) (ln : LaneOnce Ln) : Fresh ch :=
  (h.node (Q := fun _ _ => True) fun _ _ _ _ _ => trivial).1.fresh ln
theorem bytes_wit {D s} (c : Cx o P D) (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) (fr : Fresh ch)
    (c1 : clear (o := o) (P := P) (Hs := Hs) F.sch (fun t => (F.N t).fileC) ch ⊆ D) (c2 : stmtC (o := o) F.at' L ch ⊆ D)
    (k : Knows o F.at' L Check xs ch fun t y => ∃ e : Un W4, e.Ok o (F.at' t) (upH Hs (F.h t)) Sg (F.Au t) (L t).two y ∧ e.calls (F.N t).sc ⊆ D) :
    WitS F Sg D ch :=
  witO c (h.node k).1 fr c1 fun l r e => un_cover (cx c _) (fun _ a => c2 (stmtC_sub e (mem_append_left _ a))) ((h.node k).2 l r e)
/-- From bytes: the whole node, any schedule. X: extracted units of any type; cl x: the calls of x.
    The lane owes Fresh, unless its own calls (in B) collide. -/
theorem bytes_endO {Ux : Type} {s} (hP : P.Ok) (num : NumInj o) (B : List (Call W4)) {X : List Ux} (cl : Ux → List (Call W4))
    (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) (fr : NC o.H (zero o) B → Fresh ch)
    (k : Knows o F.at' L Check xs ch fun t y => ∃ x ∈ X, ∃ e : Un W4,
      e.Ok o (F.at' t) (upH Hs (F.h t)) Sg (F.Au t) (L t).two y ∧ e.calls (F.N t).sc ⊆ cl x) :
    let C := clear (o := o) (P := P) (Hs := Hs) F.sch (fun t => (F.N t).fileC) ch ++ stmtC (o := o) F.at' L ch ++ B
    OrBad o.H (zero o) C X cl (WitS F Sg (C ++ X.flatMap cl) ch) :=
  orBad fun nc => bytes_wit ⟨nc, num, hP⟩ h (fr (nc.mono fun _ a => mem_append_left _ (mem_append_right _ a))) (by simp) (by simp)
    (k.imp fun _ _ ⟨x, mx, u, a, b⟩ => ⟨u, a, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨x, mx, b q⟩)⟩)
/-- the same for a lane that keeps its ids -/
theorem bytes_end {Ux : Type} (hP : P.Ok) (num : NumInj o) (B : List (Call W4)) {X : List Ux} (cl : Ux → List (Call W4))
    (h : Accepted o P Hs F.sch L Ln Check xs ch s) (ln : LaneOnce Ln)
    (k : Knows o F.at' L Check xs ch fun t y => ∃ x ∈ X, ∃ e : Un W4,
      e.Ok o (F.at' t) (upH Hs (F.h t)) Sg (F.Au t) (L t).two y ∧ e.calls (F.N t).sc ⊆ cl x) :
    let C := clear (o := o) (P := P) (Hs := Hs) F.sch (fun t => (F.N t).fileC) ch ++ stmtC (o := o) F.at' L ch ++ B
    OrBad o.H (zero o) C X cl (WitS F Sg (C ++ X.flatMap cl) ch) :=
  bytes_endO hP num B cl h.toO (fun _ => h.fresh ln) k
end LedgerRules.Safe
#print axioms LedgerRules.Safe.bytes_end
