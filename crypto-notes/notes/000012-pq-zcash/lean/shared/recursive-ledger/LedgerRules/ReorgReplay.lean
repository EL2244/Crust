import LedgerRules.Upgrades
/-! A node that applies and undoes in any order agrees with replay from genesis; size of its records; the lane. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (sch : Sched)

/-- state, undo records (newest first), and the chain it stands for (not stored by the node) -/
structure Nd (W S Un : Type) where
  st : St W S
  recs : List (St W Un)
  ch : List (MB W)
inductive NOp (W : Type) | add (b : MB W) | back | forget (keep : Nat)
def Nd.step (x : Nd W (Hs.S W) (Hs.Un W)) : NOp W → Nd W (Hs.S W) (Hs.Un W)
  | .add b => match applyS o P Hs sch x.st b with
    | .ok s => ⟨s, mark P Hs x.st :: x.recs, b :: x.ch⟩
    | .error _ => x
  | .back => match x.recs with
    | r :: rs => ⟨undo Hs x.st r, rs, x.ch.tail⟩
    | [] => x
  | .forget k => { x with recs := x.recs.take k }
/-- the records of a chain, from replay -/
def marks : List (MB W) → List (St W (Hs.Un W))
  | [] => []
  | _ :: ch => mark P Hs (archS o P Hs sch ch).st :: marks ch
def Nd.Ok (x : Nd W (Hs.S W) (Hs.Un W)) : Prop := ChainS o P Hs sch x.ch x.st ∧ x.recs <+: marks o P Hs sch x.ch
variable {o P Hs sch} (ok : sch.Ok o P Hs) (hP : P.Ok) (law : Law o P Hs)
section
include ok law
theorem Nd.Ok.step {x} (h : Nd.Ok o P Hs sch x) (m) : (x.step o P Hs sch m).Ok o P Hs sch := by
  obtain ⟨st, recs, ch⟩ := x
  obtain ⟨c, p⟩ := h
  cases m with
  | add b =>
    simp only [Nd.step]; split
    · next a => exact ⟨c.cons a, by simp only [marks, c.arch.1]; exact (List.prefix_cons_inj _).2 p⟩
    · exact ⟨c, p⟩
  | back =>
    cases recs with
    | nil => exact ⟨c, p⟩
    | cons r rs =>
      cases c with
      | nil => simp [marks] at p
      | cons c a =>
        obtain ⟨rfl, q⟩ := List.cons_prefix_cons.1 p
        exact ⟨by simp only [Nd.step, c.arch.1, c.undo ok law a]; exact c, q⟩
  | forget k => exact ⟨c, (List.take_prefix _ _).trans p⟩
/-- From genesis, or from any joined state, the node always holds the state of replay of its current chain. -/
theorem Nd.run {x} (h : Nd.Ok o P Hs sch x) (ms : List (NOp W)) : let y := ms.foldl (Nd.step o P Hs sch) x
    y.Ok o P Hs sch ∧ y.st = (archS o P Hs sch y.ch).st := by
  induction ms generalizing x with
  | nil => exact ⟨h, h.1.arch.1.symm⟩
  | cons m r ih => exact ih (h.step ok law m)
end
theorem Nd.start {ch s} (c : ChainS o P Hs sch ch s) : Nd.Ok o P Hs sch ⟨s, [], ch⟩ := ⟨c, List.nil_prefix⟩
/-- with d records held, d blocks are undone -/
theorem Nd.rewind (x : Nd W (Hs.S W) (Hs.Un W)) {d} (h : d ≤ x.recs.length) :
    ((List.replicate d NOp.back).foldl (Nd.step o P Hs sch) x).ch = x.ch.drop d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    obtain ⟨st, recs, ch⟩ := x
    cases recs with
    | nil => simp at h
    | cons r rs => rw [List.replicate_succ, List.foldl_cons, ih _ (by simpa [Nd.step] using h)]; simp [Nd.step]

/-! Words of the records under gap files. -/
def recW {two K} (r : St W ((hGap P two K).Un W)) : Nat :=
  4 + r.last.length + r.fr.length + r.spf.length + r.hs.1.shut.length + r.hs.1.cur.length + 2 * r.ancs.length + PrunedWindows.words r.hs.1
def Par.recW (P : Par) : Nat := 8 + 2 * P.dH + P.lgE + 2 * (P.dH - P.lgE)
section
variable {two : Bool} {K : Nat}
include hP
theorem drops_gap {t t'} (a : drops P two t = true) (b : drops P two t' = true) (l : t < t') : t + P.E ≤ t' := by
  have a := ((PrunedWindows.drops_iff two hP t).1 a).2; have b := ((PrunedWindows.drops_iff two hP t').1 b).2
  have := PrunedWindows.mul_E (P := P) (Nat.succ_le_of_lt (PrunedWindows.lt_E (P := P) (show t / P.E * P.E < t' / P.E * P.E by omega)))
  rw [Nat.succ_mul] at this; omega
/-- a record is small, but at the height where a set and the anchors of its index are dropped -/
theorem Spec.recW {vs as a} {s : St W (Win W)} (hl : two = true → P.lag = 0) (sp : Spec o P (hGap P two K) vs as s)
    (h : ∀ v ∈ vs, v.pairs.length ≤ a) :
    recW (mark P (hGap P two K) s) ≤ P.recW + if drops P two vs.length then
      2 * (P.E + P.lag + 1) + (P.E + two.toNat * (P.E + P.E) - P.cut two) * a else 0 := by
  have i := PrunedWindows.run_inv o two hP sp.run
  have a1 : s.fr.length = P.dH := by rw [sp.fr, frOf_length]
  have a2 : s.spf.length = P.lgE + 2 := by rw [sp.spf]; simp
  have a0 : s.last.length ≤ P.dH + 2 := by
    have := List.length_filterMap_le id (frOf o DomainTagNumber.nd P.dH ((vs.take (P.x s.n * P.E + P.lag)).map (·.root)))
    rw [sp.last]; split; simp; cases as[P.x s.n * P.E + P.lag]? <;> simp at this ⊢ <;> omega
  have a3 : s.hs.shut.length = P.dH - P.lgE := by rw [i.st]; exact frOf_length ..
  have a4 : s.hs.cur.length = P.dH - P.lgE := by rw [i.st]; exact frOf_length ..
  have a5 : s.hs.s0.length ≤ (P.E + two.toNat * (P.E + P.E) - P.cut two) * a := by
    rw [i.st]; simp only [PrunedWindows.winOf]; split
    · exact PrunedWindows.set_cap two hP i.fit h _
    · simp
  have dead : ∀ y : Anc W, (!decide (s.n + 1 ≤ P.exp two (P.x y.n)) && decide (s.n ≤ P.exp two (P.x y.n))) = true →
      drops P two s.n = true ∧ (s.n / P.E - 1) * P.E ≤ y.n ∧ y.n < (s.n / P.E - 1) * P.E + P.E + P.lag + 1 := fun y c => by
    have e := PrunedWindows.exp_eq two hP (P.x y.n); have := PrunedWindows.cut_lt two hP; have := P.x_lo y.n; have u := P.x_hi y.n
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at c
    have q : s.n / P.E = P.x y.n + 1 := PrunedWindows.ep_eq (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)
    rw [PrunedWindows.drops_iff two hP, q, Nat.add_sub_cancel]; rw [Nat.add_mul] at *; omega
  have a6 : (mark P (hGap P two K) s).ancs.length ≤ if drops P two s.n then P.E + P.lag + 1 else 0 := by
    simp only [mark, sp.ancs, List.filter_reverse, List.length_reverse, List.filter_map, List.length_map, List.filter_filter]
    split
    · exact Nat.le_trans (sp.anc.filter_len _ _ _ fun y _ c => (dead y c).2) (by omega)
    · next c => exact Nat.le_of_eq (congrArg _ (List.filter_eq_nil_iff.2 fun y _ q => c (dead y q).1))
  rw [← sp.n]
  show 4 + s.last.length + s.fr.length + s.spf.length + s.hs.shut.length + s.hs.cur.length + 2 * (mark P (hGap P two K) s).ancs.length +
    ((if drops P two s.n then s.hs.s0 else []).length + 0 + 0) ≤ _
  unfold Par.recW
  split <;> simp only [*, ite_true, ite_false, List.length_nil, Bool.false_eq_true] at * <;> omega
/-- R <= E records hold at most one dropped set -/
theorem recs_le {sch ch s a} (hl : two = true → P.lag = 0) (ok : Sched.Ok o P (hGap P two K) sch) (c : ChainS o P (hGap P two K) sch ch s)
    (h : ∀ v ∈ viewsM o P ch, v.pairs.length ≤ a) (R) :
    ((∀ t < ch.length, ch.length ≤ t + R → drops P two t = false) →
      (((marks o P (hGap P two K) sch ch).take R).map recW).sum ≤ R * P.recW) ∧
    (R ≤ P.E → (((marks o P (hGap P two K) sch ch).take R).map recW).sum ≤
      R * P.recW + (2 * (P.E + P.lag + 1) + (P.E + two.toNat * (P.E + P.E) - P.cut two) * a)) := by
  induction c generalizing R with
  | nil => simp [marks]
  | @cons ch s b s' c _ ih =>
    cases R with
    | zero => simp
    | succ R =>
      have h' : ∀ v ∈ viewsM o P ch, v.pairs.length ≤ a := fun v m => h v (by simp [viewsM] at m ⊢; exact .inl m)
      have i1 := c.arch.1
      have r := (c.spec ok P (hGap P two K)).recW hP hl h'
      obtain ⟨j1, j2⟩ := ih h' R
      simp only [marks, i1, List.take_succ_cons, List.map_cons, List.sum_cons, List.length_cons, viewsM, List.length_map, List.length_reverse, Nat.add_mul] at r ⊢
      refine ⟨fun q => ?_, fun l => ?_⟩
      · have := j1 fun t lt u => q t (by omega) (by omega)
        rw [q _ (by omega) (by omega)] at r; simp at r; omega
      · cases d : drops P two ch.length
        · have := j2 (by omega); rw [d] at r; simp at r; omega
        · have := j1 fun t lt u => Bool.eq_false_iff.2 fun q => by have := drops_gap hP q d lt; omega
          rw [d] at r; simp only [ite_true] at r; omega
/-- the three sets of epoch T + 1, the dropped one included (kept in a record until the seam), hold under 5E a words -/
theorem three_sets {vs : List (View W)} {a T} (f : PrunedWindows.AllFit P true vs) (h : ∀ v ∈ vs, v.pairs.length ≤ a)
    (e : vs.length ≤ (T + 2) * P.E) :
    (setOf P true vs T).length + (setOf P true vs (T + 1)).length + (setOf P true vs (T + 2)).length ≤ 5 * P.E * a := by
  simp only [PrunedWindows.setOf_eq, setFrom, List.length_reverse]
  refine Nat.le_trans (PrunedWindows.three_wt _ _ _ (fun y => decide ((T - 1) * P.E ≤ y.1)) (fun y => decide (T * P.E ≤ y.1)) _
    fun y m => ?_) (Nat.le_trans (Nat.add_le_add (PrunedWindows.cnt_le h _) (PrunedWindows.cnt_le h _)) ?_)
  · have lo : ∀ j, j ≤ y.2.1 → j * P.E ≤ y.1 := fun j q =>
      Nat.le_trans (PrunedWindows.mul_E (Nat.le_trans q (Nat.le_trans (f y m).1 (PrunedWindows.x_le _)))) (PrunedWindows.ep_bounds _).1
    have l1 := lo (T - 1); have l2 := lo T
    simp only [pick, Bool.not_true, Bool.false_eq_true, false_and, ite_false]
    by_cases p : (T - 1) * P.E ≤ y.1 <;> by_cases q : T * P.E ≤ y.1 <;> (repeat' split) <;> simp [p, q] <;> omega
  · have := PrunedWindows.mul_E (P := P) (show T ≤ T - 1 + 1 by omega)
    simp only [Nat.add_mul] at *
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
end

/-! The lane. -/
abbrev Out (y : Body W × Nat × W) : Int := toInt y.1.vbal + y.1.fee.toNat
def coinsOf (l : List (Body W × Nat × W)) : List Nat := (l.map (·.1.coin)).filter (· ≠ 0)
/-- coins are new, deposits are funded, the counter covers every prefix -/
structure LaneOk (s : List Nat × Int) (l : List (Body W × Nat × W)) : Prop where
  once : (coinsOf l).Nodup ∧ ∀ y ∈ l, y.1.coin ∉ s.1
  fund : ∀ y ∈ l, 0 ≤ toInt y.1.vbal ∨ y.1.coin ≠ 0
  pool : ∀ k < l.length, ((l.take (k + 1)).map Out).sum ≤ s.2
def step0 (P : Par) (x : List Nat × Int) (y : Body W × Nat × W) : Except Ck (List Nat × Int) :=
  (lane0 P : Lane Unit).step x y.1.coin (toInt y.1.vbal) y.1.fee.toNat () ()
def mint0 (P : Par) (x : List Nat × Int) (m : Nat × W × U) : Except Ck (List Nat × Int) := (lane0 P : Lane Unit).mint x m.1 m.2.2
include hP
theorem lane0_iff {l : List (Body W × Nat × W)} {s s' : List Nat × Int} :
    l.foldlM (step0 P) s = .ok s' ↔
      LaneOk s l ∧ s' = ((coinsOf l).reverse ++ s.1, s.2 - (l.map Out).sum) := by
  induction l generalizing s with
  | nil => simp [pure, Except.pure, coinsOf, eq_comm]; exact fun _ => ⟨by simp [coinsOf], by simp, by simp⟩
  | cons y r ih =>
    simp only [List.foldlM_cons, bind_ok, ih]
    simp only [step0, mint0, lane0, bind_ok, need_ok hP, pure, Except.pure, Except.ok.injEq, exists_const, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, List.contains_eq_mem, decide_eq_false_iff_not]
    have cs : coinsOf (y :: r) = if y.1.coin = 0 then coinsOf r else y.1.coin :: coinsOf r := by
      by_cases c : y.1.coin = 0 <;> simp [coinsOf, c]
    have mem : ∀ c, c ∈ coinsOf r ↔ c ≠ 0 ∧ ∃ z ∈ r, z.1.coin = c := fun c => by simp [coinsOf, and_comm]
    constructor
    · rintro ⟨_, ⟨a, b, c, rfl⟩, k, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, by simpa [b] using k.fund, fun j l => ?_⟩, ?_⟩
      · rw [cs]; split
        · exact k.once.1
        · next z => exact List.nodup_cons.2 ⟨fun m => let ⟨_, t, mt, e⟩ := (mem _).1 m; k.once.2 t mt (by simp [z, e]), k.once.1⟩
      · intro t mt; rcases List.mem_cons.1 mt with rfl | mt
        · exact a
        · exact fun q => k.once.2 t mt (by simp only; split <;> simp [q])
      · cases j with
        | zero => simpa [Out] using c
        | succ j => have := k.pool j (by simpa using l); simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Out] at *; omega
      · rw [cs]; split <;> simp [Out] <;> omega
    · rintro ⟨k, rfl⟩
      have n := cs ▸ k.once.1
      refine ⟨_, ⟨k.once.2 y (.head _), k.fund y (.head _), by simpa [Out] using k.pool 0 (by simp), rfl⟩,
        ⟨⟨by split at n; exact n; exact (List.nodup_cons.1 n).2, fun t mt q => ?_⟩, fun t mt => k.fund t (.tail _ mt), fun j l => ?_⟩, ?_⟩
      · simp only at q; split at q
        · exact k.once.2 t (.tail _ mt) q
        · next z =>
          rw [if_neg z] at n
          exact (List.mem_cons.1 q).elim (fun e => (List.nodup_cons.1 n).1 ((mem _).2 ⟨z, t, mt, e⟩)) (k.once.2 t (.tail _ mt))
      · have := k.pool (j + 1) (by simpa using l); simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Out] at *; omega
      · rw [cs]; split <;> simp [Out] <;> omega
theorem mint0_iff {l : List (Nat × W × U)} {s s' : List Nat × Int} :
    l.foldlM (mint0 P) s = .ok s' ↔
      ((l.map (·.1)).Nodup ∧ ∀ m ∈ l, m.1 ≠ 0 ∧ m.1 ∉ s.1) ∧
      s' = ((l.map (·.1)).reverse ++ s.1, s.2 + (l.map fun m => (m.2.2.toNat : Int)).sum) := by
  induction l generalizing s with
  | nil => simp [pure, Except.pure, eq_comm]
  | cons y r ih =>
    simp only [List.foldlM_cons, bind_ok, ih]
    simp only [step0, mint0, lane0, bind_ok, need_ok hP, pure, Except.pure, Except.ok.injEq, exists_const, Bool.not_eq_true',
      Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_false_iff_not]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, k, rfl⟩
      refine ⟨⟨List.nodup_cons.2 ⟨fun m => ?_, k.1⟩, List.forall_mem_cons.2 ⟨a, fun m q =>
        ⟨(k.2 m q).1, fun u => (k.2 m q).2 (.tail _ u)⟩⟩⟩, by simp; omega⟩
      obtain ⟨t, mt, e⟩ := List.mem_map.1 m; exact (k.2 t mt).2 (e ▸ .head _)
    · rintro ⟨k, rfl⟩
      have n := List.nodup_cons.1 k.1
      exact ⟨_, ⟨k.2 y (.head _), rfl⟩, ⟨n.2, fun m q => ⟨(k.2 m (.tail _ q)).1, fun u => (List.mem_cons.1 u).elim
        (fun e => n.1 (List.mem_map.2 ⟨m, q, e⟩)) (k.2 m (.tail _ q)).2⟩⟩, by simp; omega⟩
/-- the node with its lane accepts exactly when both do -/
theorem applyL_iff {s s' : St W (Hs.S W) × List Nat × Int} {b : Blk W} {ms} : applyL o P Hs (lane0 P) s b ms = .ok s' ↔
    apply o P Hs s.1 b (ms.map (mintCm o)) = .ok s'.1 ∧ LaneOk s.2 b.flatten ∧
    ((ms.map (·.1)).Nodup ∧ ∀ m ∈ ms, (m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) ∧ m.1 ≠ 0 ∧ m.1 ∉ coinsOf b.flatten ∧ m.1 ∉ s.2.1) ∧
    s'.2 = ((ms.map (·.1)).reverse ++ ((coinsOf b.flatten).reverse ++ s.2.1),
      s.2.2 - (b.flatten.map Out).sum + (ms.map fun m => (m.2.2.toNat : Int)).sum) := by
  show (need P .mint _ >>= fun _ => b.flatten.foldlM (step0 P) s.2 >>= fun l => apply o P Hs s.1 b _ >>= fun x =>
    ms.foldlM (mint0 P) l >>= fun y => pure (x, y)) = (Except.ok s' : Except Ck (St W (Hs.S W) × List Nat × Int)) ↔ _
  simp only [bind_ok, need_ok hP, pure, Except.pure, Except.ok.injEq, exists_const, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨v, _, l0, _, a, _, m0, rfl⟩
    obtain ⟨l, rfl⟩ := (lane0_iff hP).1 l0; obtain ⟨m, rfl⟩ := (mint0_iff hP).1 m0
    exact ⟨a, l, ⟨m.1, fun y q => ⟨v y q, (m.2 y q).1, by simpa using (m.2 y q).2⟩⟩, rfl⟩
  · rintro ⟨a, l, m, e⟩
    exact ⟨fun y q => (m.2 y q).1, _, (lane0_iff hP).2 ⟨l, rfl⟩, _, a, _,
      (mint0_iff hP).2 ⟨⟨m.1, fun y q => ⟨(m.2 y q).2.1, by simpa using (m.2 y q).2.2⟩⟩, e⟩, rfl⟩
/-- the lane is undone from the block alone -/
theorem applyL_undo {s s' : St W (Hs.S W) × List Nat × Int} {b : Blk W} {ms} (h : applyL o P Hs (lane0 P) s b ms = .ok s') :
    (s'.2.1.drop (ms.length + (coinsOf b.flatten).length),
      s'.2.2 + (b.flatten.map Out).sum - (ms.map fun m => (m.2.2.toNat : Int)).sum) = s.2 := by
  rw [((applyL_iff hP).1 h).2.2.2, ← List.append_assoc, List.drop_left' (by simp)]
  exact Prod.ext rfl (by simp only; omega)
omit hP in
/-- with no deposit in this block, the total is all that the counter must cover -/
theorem pool_of_total {l : List (Body W × Nat × W)} {c : Int} (p : ∀ y ∈ l, 0 ≤ Out y) (h : (l.map Out).sum ≤ c) (k) :
    ((l.take k).map Out).sum ≤ c := by
  have : ∀ m : List (Body W × Nat × W), (∀ y ∈ m, 0 ≤ Out y) → 0 ≤ (m.map Out).sum := fun m q => by
    induction m with
    | nil => simp
    | cons a r ih => have := q a (.head _); have := ih fun y m => q y (.tail _ m); simp only [List.map_cons, List.sum_cons]; omega
  have := this (l.drop k) fun y m => p y (List.mem_of_mem_drop m)
  rw [← List.take_append_drop k l, List.map_append, List.sum_append] at h; omega
end LedgerRules.ChainCircuits
