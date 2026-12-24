import SeedEngine.Proof.HonestPromiseInv
/-! Each move keeps the invariant. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {l : G.Log} {s s' : G.Func}

/-- A step that changes no record, run or output. -/
theorem Inv.side (h : Inv X l s) (e : (c : G.Both) × Both.Ans G c) (r1 : s'.records = s.records) (r2 : s'.stand = s.stand)
    (r3 : s'.made = s.made) (r4 : s'.hid = s.hid) (r5 : s.known.isSome → s'.known = s.known)
    (salt : ∀ i, (s'.salt i).isSome → i ∉ G.corrupt ∧ s'.known.isSome)
    (used : ∀ i n, s.stand i n ≠ .idle → n < s'.count i ∨ n = s'.count i ∧ s'.salt i = none)
    (store : ∀ k n v z, s'.store k n = some (v, z) →
      s.store k n = some (v, z) ∨ v ∈ (G.kind k).W ∧ e = ⟨.inl (.store k n v z), ()⟩)
    (known : ∀ k, s'.known = some k → s.known = some k ∨ e = ⟨.inr (.fix k), ()⟩)
    (e1 : ∀ i x a r, e ≠ ⟨.inl (.start i x a), some r⟩)
    (e2 : ∀ i n out, e = ⟨.inl (.result i n), some out⟩ → s.stand i n = .passed out)
    (e3 : ∀ rid a, e ≠ ⟨.inr (.spoil rid), some a⟩) : Inv X (e :: l) s' :=
  h.frame e ⟨r5, r4, r1 ▸ records_same, r3 ▸ fun _ => id⟩ salt (r2 ▸ used) (fun i n out k => r2 ▸ k.elim id (e2 i n out)) store known
    (fun _ _ k => .inl (r1 ▸ k)) (fun _ _ _ _ _ _ => .inl (by rw [r2])) (fun _ _ _ _ _ k => absurd k (e1 _ _ _ _))
    (fun _ _ _ k => .inl (r2 ▸ k)) (fun _ _ _ r k => .inl ⟨r, r2 ▸ k⟩) (fun _ _ k => .inl (r3 ▸ k))
    (fun _ _ ⟨B, a, b⟩ => .inl ⟨B, r1 ▸ a, b⟩) fun _ _ k => absurd k (e3 _ _)

theorem Inv.same (h : Inv X l s) (e : (c : G.Both) × Both.Ans G c) (e1 : ∀ i x a r, e ≠ ⟨.inl (.start i x a), some r⟩)
    (e2 : ∀ i n out, e = ⟨.inl (.result i n), some out⟩ → s.stand i n = .passed out)
    (e3 : ∀ rid a, e ≠ ⟨.inr (.spoil rid), some a⟩) : Inv X (e :: l) s :=
  h.side e rfl rfl rfl rfl (fun _ => rfl) h.salt h.used (fun _ _ _ _ => .inl) (fun _ => .inl) e1 e2 e3

theorem update_cases {rid n : G.Dg} {B' B : G.Record} (k : update s.records rid (some B') n = some B) :
    n = rid ∧ B = B' ∨ n ≠ rid ∧ s.records n = some B := by
  by_cases e : n = rid
  · subst e; rw [update_self] at k; exact .inl ⟨rfl, (Option.some.inj k).symm⟩
  · rw [update_of_ne e] at k; exact .inr ⟨e, k⟩

theorem closed_back {rid : G.Dg} {B' : G.Record} (r : s'.records = update s.records rid (some B'))
    (k : B'.first.isSome → ∃ B, s.records rid = some B ∧ strip B' = strip B) {n C} (c : Closed s' n C) : Closed s n C := by
  obtain ⟨B, a, rfl, b⟩ := c
  rw [r] at a
  rcases update_cases a with ⟨rfl, rfl⟩ | ⟨-, a⟩
  · obtain ⟨B₀, a, e⟩ := k b
    exact ⟨B₀, a, e.symm, b⟩
  · exact ⟨B, a, rfl, b⟩

/-- A step that changes the record of one name, which keeps its first pass, and no run. -/
theorem Inv.record (h : Inv X l s) (e : (c : G.Both) × Both.Ans G c) {rid B B'} (a : s.records rid = some B) (ext : Ext B B')
    (fst : B'.first = B.first)
    (rec : Later s { s with records := update s.records rid (some B') } →
      Rec X (e :: l) { s with records := update s.records rid (some B') } rid B')
    (e1 : ∀ i x a r, e ≠ ⟨.inl (.start i x a), some r⟩) (e2 : ∀ i n out, e ≠ ⟨.inl (.result i n), some out⟩)
    (e3 : ∀ n a, e = ⟨.inr (.spoil n), some a⟩ → n = rid ∧ B'.spoiled) :
    Inv X (e :: l) { s with records := update s.records rid (some B') } :=
  have later : Later s { s with records := update s.records rid (some B') } :=
    ⟨fun _ => rfl, rfl, records_update fun _ k => Option.some.inj (a.symm.trans k) ▸ ext, fun _ => id⟩
  h.frame e later h.salt h.used (fun i n out k => k.elim id fun k => absurd k (e2 i n out)) (fun _ _ _ _ => .inl) (fun _ => .inl)
    (fun _ _ k => (update_cases k).elim (fun ⟨a, b⟩ => .inr (by subst a b; exact rec later)) fun k => .inl k.2)
    (fun _ _ _ _ _ _ => .inl rfl) (fun _ _ _ _ _ k => absurd k (e1 _ _ _ _)) (fun _ _ _ => .inl) (fun _ _ _ r k => .inl ⟨r, k⟩)
    (fun _ _ => .inl) (fun _ _ c => .inl (closed_back rfl (fun k => ⟨B, a, ext.first (fst ▸ k)⟩) c))
    fun _ _ k => by obtain ⟨rfl, b⟩ := e3 _ _ k; exact ⟨B', by simp, b⟩

/-- The state of a live run changes, with no call. -/
theorem Inv.restand (h : Inv X l s) {i n rid t} (live : s.stand i n = .joined rid ∨ ∃ r, s.stand i n = .going rid r)
    (ht : t = .over ∨ ∃ r, t = .going rid r ∧ ∃ B, s.records rid = some B ∧ B.Joined) (r1 : s'.records = s.records)
    (r2 : s'.stand = put s.stand i n t) (r3 : s'.made = s.made) (r4 : s'.hid = s.hid) (r5 : s'.known = s.known)
    (r6 : s'.salt = s.salt) (r7 : s'.count = s.count) (r8 : s'.store = s.store) (e : (c : G.Both) × Both.Ans G c) (he : Plain e) :
    Inv X (e :: l) s' := by
  have busy : s.stand i n ≠ .idle := by rcases live with k | ⟨_, k⟩ <;> simp [k]
  refine h.frame e ⟨fun _ => r5, r4, r1 ▸ records_same, r3 ▸ fun _ => id⟩ (r5 ▸ r6 ▸ h.salt) (fun j m k => ?_) (fun j m out k => ?_)
    (fun _ _ _ _ k => .inl (r8 ▸ k)) (fun _ k => .inl (r5 ▸ k)) (fun _ _ k => .inl (r1 ▸ k)) (fun j m x a g k => ?_)
    (fun _ _ _ _ _ k => absurd k (he.1 _ _ _ _)) (fun j m g k => .inl ?_) (fun j m g r k => ?_) (fun _ _ k => .inl (r3 ▸ k))
    (fun _ _ ⟨B, a, b⟩ => .inl ⟨B, r1 ▸ a, b⟩) fun _ _ k => absurd k (he.2.2 _ _)
  all_goals rw [r2] at *
  · rw [r6, r7]
    rcases put_cases s.stand i n t j m with ⟨rfl, rfl, -⟩ | ⟨-, c⟩
    exacts [h.used _ _ busy, h.used _ _ (c ▸ k)]
  · replace k := k.resolve_right (he.2.1 _ _ _)
    rcases put_cases s.stand i n t j m with ⟨rfl, rfl, -⟩ | ⟨-, c⟩
    · rcases live with b | ⟨_, b⟩ <;> simp [b] at k
    · exact c.trans k
  · rcases put_cases s.stand i n t j m with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
    · obtain ⟨_, -, -, -, b⟩ := h.run _ _ _ _ _ k
      refine .inr ?_
      rw [c]
      rcases ht with rfl | ⟨r, rfl, -⟩
      · trivial
      · rcases live with d | ⟨_, d⟩ <;> rw [d] at b <;> exact b
    · exact .inl c
  · rcases put_cases s.stand i n t j m with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
    · rw [c] at k
      rcases ht with rfl | ⟨r, rfl, -⟩
      · rcases k with k | ⟨_, k⟩ <;> cases k
      · rcases k with k | ⟨_, k⟩ <;> cases k; exact live
    · exact c ▸ k
  · rcases put_cases s.stand i n t j m with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
    · rw [c] at k
      rcases ht with rfl | ⟨r, rfl, b⟩ <;> cases k
      exact .inr b
    · exact .inl ⟨r, c ▸ k⟩

theorem Inv.tail {e e' : (c : G.Both) × Both.Ans G c} (h : Inv X (e :: e' :: l) s) (he : e' = e) : Inv X (e :: l) s := by
  subst he
  have m : ∀ y, y ∈ e' :: e' :: l ↔ y ∈ e' :: l := by simp
  have st : ∀ i n x a rid, Log.Started (e' :: e' :: l) i n x a rid ↔ Log.Started (e' :: l) i n x a rid := fun _ _ _ _ _ => m _
  exact ⟨h.salt, h.used, fun i n out k => h.got i n out ((m _).2 k), fun k n v z a => ⟨(h.store k n v z a).1, (m _).1 (h.store k n v z a).2⟩,
    fun k a => (m _).1 (h.known k a),
    fun rid B a => (h.each rid B a).later (fun y k => (m y).1 k) ⟨fun _ => rfl, rfl, records_same, fun _ => id⟩,
    fun i n x a rid k => h.run i n x a rid ((m _).2 k), fun i n rid k => (h.back i n rid k).imp fun _ k => k.imp fun _ k => (m _).1 k,
    h.going, fun _ _ _ _ _ _ _ _ k k' => h.once _ _ _ _ _ _ _ _ ((m _).2 k) ((m _).2 k'), h.made, h.uniq,
    fun rid ⟨a, k⟩ => h.spoil rid ⟨a, (m _).2 k⟩⟩

theorem wire_mem (P : G.Program) {k : Kind G.H G.σ} (w : G.Wire k) {h : G.Hand} (hc : ∀ k c, h.car k c ∈ (G.kind k).W)
    (hl : ∀ k n, h.las k n ∈ (G.kind k).W) (e : G.Replies) : P.wire w none h e ∈ k.W := by
  refine add_mem (add_mem (add_mem (sum_mem fun U _ => w.piece_mem ..) (sum_mem fun s _ => sum_mem fun c _ => ?_))
    (sum_mem fun s _ => sum_mem fun c _ => ?_)) (w.const_mem e)
  · cases w.carried s c e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hc s c)
  · cases w.lasting s c e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hl s c)

theorem Inv.value_mem (h : Inv X l s) {rid C} (c : Closed s rid C) {k : Kind G.H G.σ} (w : G.Wire k) (t e) :
    C.req.prog.wire w none (C.hand t) e ∈ k.W := by
  obtain ⟨B, a, rfl, -⟩ := c
  exact wire_mem _ w (h.each _ _ a).car (h.each _ _ a).las e

theorem Inv.source (h : Inv X l s) {x y i a} (f : y.Fits i (s.salt i) a (addresses s i) s.store) (k c ad)
    (r : y.prog.reads k c = some ad) : Source s y (fresh s x y).car k c ad := by
  have := f.2.2.2.2.1 k c ad r
  unfold addresses at this
  split_ifs at this
  obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 this
  obtain ⟨outs, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨rid, C, z, j, b, cl, f1, p1, rfl⟩ := h.made _ _ h3
  obtain ⟨u, h5, rfl⟩ := Option.map_eq_some_iff.1 h4
  obtain ⟨t, h6, rfl⟩ := Option.map_eq_some_iff.1 h2
  exact ⟨C, z, j, b, u, cl, f1, p1, h5, h6, rfl, rfl, by simp only [fresh, r, h1]; rfl⟩

theorem Inv.fresh (h : Inv X l s) {x y i a} (p : X.parse x = some y) (f : y.Fits i (s.salt i) a (addresses s i) s.store) (rid) :
    Rec X l s rid (fresh s x y) where
  parse := p
  known := (h.salt i (by rw [f.2.1]; rfl)).2
  priv := nofun
  car k c := by
    cases r : y.prog.reads k c with
    | none => simp only [Promise.fresh, r]; exact zero_mem _
    | some ad =>
      obtain ⟨C, z, j, b, u, cl, -, -, -, -, -, -, e⟩ := h.source (x := x) f k c ad r
      exact e ▸ h.value_mem cl ..
  reads k c ad r := h.source f k c ad r
  las k n := by
    show s.store.at none k n ∈ _
    unfold Store.at
    cases e : s.store k n with
    | none => exact zero_mem _
    | some v => exact (h.store k n v.1 v.2 e).1
  needs k n a := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (f.2.2.2.1 k n a)
    refine ⟨v.2, ?_⟩
    have : (Promise.fresh s x y).las k n = v.1 := by simp [Promise.fresh, Store.at, e]
    rw [this]
    exact (h.store k n v.1 v.2 e).2
  given := nofun
  own := fun _ _ _ _ _ _ _ => nofun
  spoiled := nofun
  first := nofun

theorem inv_start (h : Inv X l s) {i x a y rid B} (p : X.parse x = some y) (f : y.Fits i (s.salt i) a (addresses s i) s.store)
    (hB : s.records rid = some B ∨ s.records rid = none ∧ B = fresh s x y) (bx : B.x = x) (bp : B.priv i = none) :
    Inv X (⟨.inl (.start i x a), some (rid, s.count i)⟩ :: l) { s with
      salt := update s.salt i none
      records := update s.records rid (some { B with priv := update B.priv i (some a) })
      stand := put s.stand i (s.count i) (.joined rid) } := by
  have R : Rec X l s rid B := hB.elim (h.each _ _) fun k => k.2 ▸ h.fresh p f rid
  obtain rfl : B.req = y := Option.some.inj (R.parse.symm.trans (bx ▸ p))
  have hon := h.salt i (by rw [f.2.1]; rfl)
  have nf : B.first = none := by
    cases e : B.first with
    | none => rfl
    | some g => have := (R.first g.1 g.2 e).2.1 i f.1 hon.1; simp [strip, bp] at this
  have idle : s.stand i (s.count i) = .idle := by
    by_contra k
    rcases h.used _ _ k with k | k
    · exact lt_irrefl _ k
    · simp [f.2.1] at k
  have grow : ∀ j b, B.priv j = some b → update B.priv i (some a) j = some b := fun j b k => by
    rwa [update_of_ne (by rintro rfl; simp [bp] at k)]
  have later : Later s { s with
      salt := update s.salt i none
      records := update s.records rid (some { B with priv := update B.priv i (some a) })
      stand := put s.stand i (s.count i) (.joined rid) } := ⟨fun _ => rfl, rfl, records_update fun B₀ k => by
    obtain rfl : B₀ = B := hB.elim (fun b => Option.some.inj (k.symm.trans b)) fun b => by simp [b.1] at k
    exact ⟨rfl, rfl, grow, id, fun k => by simp [nf] at k⟩, fun _ => id⟩
  refine h.frame _ later (fun j k => ?_) (fun j m k => ?_) (fun j m out k => ?_) (fun _ _ _ _ => .inl) (fun _ => .inl)
    (fun n B' k => (update_cases k).elim (fun ⟨a, b⟩ => .inr ?_) fun k => .inl k.2) (fun j m x' a' g k => .inl ?_)
    (fun j m x' a' g k => ?_) (fun j m g k => ?_) (fun j m g r k => ?_) (fun _ _ => .inl)
    (fun _ _ c => .inl (closed_back rfl (fun k => by simp [nf] at k) c)) nofun
  · refine h.salt j ?_
    by_cases e : j = i
    · subst e; simp at k
    · simpa only [update_of_ne e] using k
  · rcases put_cases s.stand i (s.count i) (.joined rid) j m with ⟨rfl, rfl, -⟩ | ⟨-, c⟩
    · exact .inr ⟨rfl, update_self ..⟩
    · refine (h.used j m (c ▸ k)).imp_right fun d => ⟨d.1, ?_⟩
      by_cases e : j = i
      · subst e; exact update_self ..
      · exact (update_of_ne e ..).trans d.2
  · replace k := k.resolve_right nofun
    exact (put_ne _ _ (by rintro ⟨rfl, rfl⟩; simp [idle] at k)).trans k
  · subst a b
    have R' := R.later (List.subset_cons_self ⟨.inl (.start i B.x a), some (n, s.count i)⟩ l) (bx ▸ later)
    subst bx
    refine ⟨R'.parse, R'.known, fun j b k => ?_, R'.car, R'.reads, R'.las, R'.needs, fun j r e k => ?_, fun p j v e b r1 r2 r3 r4 => ?_,
      R'.spoiled, fun g z k => by simp [nf] at k⟩
    · by_cases e : j = i
      · subst e
        obtain rfl : a = b := by simpa using k
        exact ⟨hon.1, f.2.2.1, _, List.mem_cons_self⟩
      · exact R'.priv j b (by simpa only [update_of_ne e] using k)
    · obtain ⟨b, k⟩ := Option.isSome_iff_exists.1 (R.given j r e k)
      simp [grow j b k]
    · have ne : j ≠ i := by rintro rfl; have := R.given _ _ _ r3; simp [bp] at this
      exact R'.own p j v e b r1 r2 r3 (by simpa only [update_of_ne ne] using r4)
  · refine put_ne _ _ ?_
    rintro ⟨rfl, rfl⟩
    obtain ⟨_, -, -, -, b⟩ := h.run _ _ _ _ _ k
    rw [idle] at b; exact b
  · cases k
    refine ⟨⟨{ B with priv := update B.priv i (some a) }, by simp, bx, by simp, put_self ..⟩, fun m x' a' k => ?_⟩
    obtain ⟨B₀, b1, -, b2, -⟩ := h.run _ _ _ _ _ k
    rcases hB with b | b
    · obtain rfl := Option.some.inj (b1.symm.trans b); simp [bp] at b2
    · simp [b.1] at b1
  · rcases put_cases s.stand i (s.count i) (.joined rid) j m with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
    · simp only [c] at k
      rcases k with k | ⟨_, k⟩ <;> cases k
      exact .inr ⟨_, _, rfl⟩
    · exact .inl (c ▸ k)
  · rcases put_cases s.stand i (s.count i) (.joined rid) j m with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
    · simp only [c] at k; cases k
    · exact .inl ⟨r, c ▸ k⟩

theorem truth_pub {P : G.Program} {p j value} (r : P.role p = .input j value) (h : G.Hand) {x x' : G.H → G.Priv} {e e' : G.Replies}
    (hx : x j = x' j) (he : P.pub (P.before (P.round p) e) = P.pub (P.before (P.round p) e')) :
    P.truth h x e p = P.truth h x' e' p := by
  simp only [Program.truth, r, hx, he]

theorem inv_enter (h : Inv X l s) {i n e offset rid r B x y u} (h1 : s.stand i n = .going rid r) (h3 : s.records rid = some B)
    (h4 : B.priv i = some x) (E) (a) :
    Inv X (⟨.inr (.enter i n e offset), a⟩ :: l) { s with
      records := update s.records rid (some (B.enter (s.streams B.req.prog rid) x i r (B.extend i r e) y offset u).2)
      stand := put s.stand i n (.going rid (r + 1))
      entry := E } := by
  have R := h.each _ _ h3
  have := h.record ⟨.inr (.enter i n e offset), a⟩ (B' := (B.enter (s.streams B.req.prog rid) x i r (B.extend i r e) y offset u).2) h3
    ⟨rfl, rfl, fun _ _ => id, id, fun _ => rfl⟩ rfl (fun later => by
      have R' := R.later (List.subset_cons_self ⟨.inr (.enter i n e offset), a⟩ l) later
      refine ⟨R'.parse, R'.known, R'.priv, R'.car, R'.reads, R'.las, R'.needs, fun j k e' g => ?_,
        fun p j v e' b r1 r2 r3 r4 => ?_, R'.spoiled, R'.first⟩
      · rcases put_cases B.given i r (some (B.extend i r e)) j k with ⟨rfl, rfl, -⟩ | ⟨-, c⟩
        · exact (show (B.priv j).isSome by simp [h4])
        · exact R.given j k e' (c.symm.trans g)
      · replace r1 : B.req.prog.role p = .input j v := r1
        replace r4 : B.priv j = some b := r4
        rcases put_cases B.given i r (some (B.extend i r e)) j (B.req.prog.round p) with ⟨rfl, rfl, c⟩ | ⟨ne, c⟩
        · obtain rfl := Option.some.inj (c.symm.trans r3)
          obtain rfl := Option.some.inj (r4.symm.trans h4)
          simp only [Record.enter, r1, r2, and_self, if_true, Option.some_or]
          rfl
        · refine Eq.trans ?_ (R.own p j v e' b r1 r2 (c.symm.trans r3) r4)
          simp only [Record.enter, r1]
          split_ifs with d1 d2
          · exact absurd ⟨d2.1, d1⟩ ne
          · rfl
          · rfl) nofun nofun nofun
  obtain ⟨B₀, b1, b2⟩ := this.going i n rid r h1
  refine Inv.tail (e' := ⟨.inr (.enter i n e offset), a⟩) ?_ rfl
  exact this.restand (.inr ⟨r, h1⟩) (.inr ⟨r + 1, rfl, B₀, b1, b2⟩) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) _ (by exact ⟨nofun, nofun, nofun⟩)

theorem inv_pass (h : Inv X l s) {i n g e got y rid r B x} (h1 : s.stand i n = .going rid r) (h2 : s.records rid = some B)
    (h3 : B.priv i = some x) (al : B.Allows (s.streams B.req.prog rid) x e) (h5 : B.first.elim (s.made g = none) fun a => a.1 = g) :
    Inv X (⟨.inr (.judge i n (some (g, e, got, y))), ()⟩ :: l) { s with
      records := update s.records rid (some { B with first := some (g, (B.first.map (·.2)).getD y) })
      stand := put s.stand i n (.passed (B.result (s.streams B.req.prog rid) x rid i g got ((B.first.map (·.2)).getD y)))
      made := update s.made g (some (B.outputs (s.streams B.req.prog rid) x rid))
      holds := fun j g' => s.holds j g' ∨ (j = i ∧ g' = g) } := by
  set z := (B.first.map (·.2)).getD y with hz
  set out := B.result (s.streams B.req.prog rid) x rid i g got z
  set s' : G.Func := { s with
      records := update s.records rid (some { B with first := some (g, z) })
      stand := put s.stand i n (.passed out)
      made := update s.made g (some (B.outputs (s.streams B.req.prog rid) x rid))
      holds := fun j g' => s.holds j g' ∨ (j = i ∧ g' = g) } with hs
  have R := h.each _ _ h2
  have keep : B.first.isSome → strip { B with first := some (g, z) } = strip B := fun k => by
    obtain ⟨w, k⟩ := Option.isSome_iff_exists.1 k
    have : w.1 = g := by simpa [k] using h5
    have : some (g, z) = B.first := by simp [hz, k, ← this]
    rw [this]
  have later : Later s s' := ⟨fun _ => rfl, rfl, records_update fun B₀ k => by
    obtain rfl := Option.some.inj (k.symm.trans h2)
    exact ⟨rfl, rfl, fun _ _ => id, id, keep⟩, fun g' k => by
      by_cases d : g' = g
      · subst d; simp [hs]
      · simpa only [hs, update_of_ne d] using k⟩
  have cl : Closed s' rid (strip { B with first := some (g, z) }) := ⟨_, by simp [hs], rfl, rfl⟩
  have busy : s.stand i n ≠ .idle := by simp [h1]
  have jn : B.Joined := by
    obtain ⟨B₀, b1, b2⟩ := h.going _ _ _ _ h1
    exact Option.some.inj (b1.symm.trans h2) ▸ b2
  have back : ∀ rid' C', Closed s' rid' C' → rid' = rid ∨ Closed s rid' C' := fun rid' C' ⟨B₀, b1, b2⟩ =>
    (update_cases b1).elim (fun k => .inl k.1) fun k => .inr ⟨B₀, k.2, b2⟩
  refine h.frame _ later h.salt (fun j m k => ?_) (fun j m o k => ?_) (fun _ _ _ _ => .inl) (fun _ => .inl)
    (fun n' B' k => (update_cases k).elim (fun ⟨a, b⟩ => .inr ?_) fun k => .inl k.2) (fun j m x' a' g k => ?_)
    nofun (fun j m g k => .inl ?_) (fun j m g r k => .inl ⟨r, ?_⟩) (fun g' outs k => ?_) (fun rid' C c => ?_) nofun
  · rcases put_cases s.stand i n (.passed out) j m with ⟨rfl, rfl, -⟩ | ⟨-, c⟩
    exacts [h.used _ _ busy, h.used _ _ (c ▸ k)]
  · replace k := k.resolve_right nofun
    exact (put_ne _ _ (by rintro ⟨rfl, rfl⟩; simp [h1] at k)).trans k
  · subst a b
    have R' := R.later (List.subset_cons_self ⟨.inr (.judge i n (some (g, e, got, y))), ()⟩ l) later
    refine ⟨R'.parse, R'.known, R'.priv, R'.car, R'.reads, R'.las, R'.needs, R'.given, R'.own, fun k => absurd k al.1,
      fun g' z' k => ⟨?_, jn, al.2.1, i, x, h3, al.2.2.2.2.2.1, al.2.2.2.2.2.2.1, al.2.2.2.2.2.2.2, ?_⟩⟩
    · cases k; simp [hs]
    · intro p j v b r1 r2 r3 r4 r5 r6 r7
      obtain ⟨e', g1, g2⟩ := al.2.2.2.1 j r3 r7 _ r4 r5
      exact (al.2.2.2.2.1 p _ (R.own p j v e' b r1 r2 g1 r6)).trans (truth_pub r1 _ rfl g2)
  · rcases put_cases s.stand i n (.passed out) j m with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
    · obtain ⟨B₀, b1, -, b2, b⟩ := h.run _ _ _ _ _ k
      rw [h1] at b
      obtain rfl : rid = g := b
      obtain rfl := Option.some.inj (b1.symm.trans h2)
      obtain rfl := Option.some.inj (b2.symm.trans h3)
      refine .inr ?_
      rw [show s'.stand j m = _ from c]
      exact ⟨_, _, z, got, cl, rfl, rfl⟩
    · exact .inl c
  · rcases put_cases s.stand i n (.passed out) j m with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
    · rw [show s'.stand j m = _ from c] at k
      rcases k with k | ⟨_, k⟩ <;> cases k
    · exact c ▸ k
  · rcases put_cases s.stand i n (.passed out) j m with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
    · rw [show s'.stand j m = _ from c] at k; cases k
    · exact c ▸ k
  · by_cases d : g' = g
    · subst d
      obtain rfl : B.outputs (s.streams B.req.prog rid) x rid = outs := by simpa [hs] using k
      exact .inr ⟨rid, _, z, i, x, cl, rfl, h3, rfl⟩
    · exact .inl (by simpa only [hs, update_of_ne d] using k)
  · rcases back _ _ c with rfl | c'
    · obtain rfl := c.unique cl
      cases f : B.first with
      | some w => exact .inl ⟨B, h2, (keep (by simp [f])).symm, rfl⟩
      | none =>
        refine .inr fun g' z' k => ⟨?_, back⟩
        cases k; simpa [f] using h5
    · exact .inl c'

/-- What stood in the store at a salt still stands. -/
def Stood (s : G.Func) : Prop := ∀ i k n w, s.stood i k n = some w → s.store k n = some w

theorem Stood.move (h : Stood s) {T c a} (m : Move X M s T c a s') : Stood s' := by
  cases m with
  | store k n v y =>
    intro i k' n' w e
    replace e := h i k' n' w e
    simp only [Store.put]
    split_ifs with d
    · by_cases d1 : k' = k
      · subst d1
        rw [update_self, update_of_ne (by rintro rfl; rw [d.1] at e; cases e), e]
      · rw [update_of_ne d1, e]
    · exact e
  | draw i =>
    intro j k n w e
    by_cases d : j = i
    · subst d; simpa only [update_self] using e
    · exact h j k n w (by simpa only [update_of_ne d] using e)
  | _ => exact h

/-- Each move keeps the invariant. -/
theorem Inv.move (h : Inv X l s) (st : Stood s) {T c a} (m : Move X M s T c a s') : Inv X (⟨c, a⟩ :: l) s' := by
  cases m with
  | store k n v y =>
    refine h.side _ rfl rfl rfl rfl (fun _ => rfl) h.salt h.used (fun k' n' v' z e => ?_) (fun _ => .inl) nofun nofun nofun
    simp only [Store.put] at e
    split_ifs at e with d
    · by_cases d1 : k' = k
      · subst d1
        rw [update_self] at e
        by_cases d2 : n' = n
        · subst d2; rw [update_self] at e; cases e; exact .inr ⟨d.2.1, rfl⟩
        · rw [update_of_ne d2] at e; exact .inl e
      · rw [update_of_ne d1] at e; exact .inl e
    · exact .inl e
  | draw i a h1 h2 =>
    refine h.side _ rfl rfl rfl rfl (fun _ => rfl) (fun j k => ?_) (fun j n k => ?_) (fun _ _ _ _ => .inl) (fun _ => .inl)
      nofun nofun nofun
    · by_cases d : j = i
      · subst d; exact ⟨h1, h2⟩
      · exact h.salt j (by simpa only [update_of_ne d] using k)
    · by_cases d : j = i
      · subst d; have := h.used j n k; simp only [update_self]; omega
      · simpa only [update_of_ne d] using h.used j n k
  | noDraw => exact h.same _ nofun nofun nofun
  | refuse => exact h.same _ nofun nofun nofun
  | again i =>
    refine h.side _ rfl rfl rfl rfl (fun _ => rfl) (fun j k => ?_) (fun j n k => ?_) (fun _ _ _ _ => .inl) (fun _ => .inl)
      nofun nofun nofun
    · by_cases d : j = i
      · subst d; simp at k
      · exact h.salt j (by simpa only [update_of_ne d] using k)
    · refine (h.used j n k).imp_right fun b => ⟨b.1, ?_⟩
      by_cases d : j = i
      · subst d; simp
      · simpa only [update_of_ne d] using b.2
  | start i x a y rid B h1 h2 _ h4 h5 h6 =>
    refine inv_start h h1 ⟨h2.1, h2.2.1, h2.2.2.1, fun k n e => ?_, h2.2.2.2.2⟩ h4 h5 h6
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (h2.2.2.2.1 k n e)
    rw [st i k n w e]; rfl
  | give => exact h.side _ rfl rfl rfl rfl (fun _ => rfl) h.salt h.used (fun _ _ _ _ => .inl) (fun _ => .inl) nofun nofun nofun
  | result i n =>
    refine h.same _ nofun (fun j m out k => ?_) nofun
    obtain ⟨k1, k2⟩ := Sigma.mk.inj k
    cases k1
    replace k2 := eq_of_heq k2
    cases e : s.stand i n <;> rw [e] at k2 <;> cases k2
    rfl
  | peek => exact h.same _ nofun nofun nofun
  | still c a h1 _ => exact h.same _ nofun nofun fun rid b k => h1 rid (Sum.inr.inj (Sigma.mk.inj k).1)
  | fix k =>
    refine h.side _ rfl rfl rfl rfl (fun d => ?_) (fun j d => ⟨(h.salt j d).1, rfl⟩) h.used (fun _ _ _ _ => .inl) (fun k' d => ?_)
      nofun nofun nofun
    · obtain ⟨w, d⟩ := Option.isSome_iff_exists.1 d; simp [d]
    · cases e : s.known with
      | none => obtain rfl : k = k' := by simpa [e] using d
                exact .inr rfl
      | some w => exact .inl (by simpa [e] using d)
  | go i n rid B h1 h2 h3 =>
    exact h.restand (.inl h1) (.inr ⟨1, rfl, B, h2, h3⟩) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) _ (by exact ⟨nofun, nofun, nofun⟩)
  | name rid e B h1 _ h3 =>
    have R := h.each _ _ h1
    have nf : B.first = none := by
      cases f : B.first with
      | none => rfl
      | some w => exact absurd (R.first w.1 w.2 f).2.2.1 (not_le.2 h3)
    refine h.record _ h1 ⟨rfl, rfl, fun _ _ => id, id, fun k => by simp [nf] at k⟩ rfl (fun later => ?_) nofun nofun nofun
    have R' := R.later (List.subset_cons_self ⟨.inr (.name rid e), ()⟩ l) later
    exact ⟨R'.parse, R'.known, R'.priv, R'.car, R'.reads, R'.las, R'.needs, R'.given, R'.own, R'.spoiled,
      fun g z k => by simp [named, nf] at k⟩
  | enter i n e offset rid r B x y u h1 _ h3 h4 => exact inv_enter h h1 h3 h4 _ _
  | spoil rid B h1 h2 _ h4 =>
    refine h.record _ h1 ⟨rfl, rfl, fun _ _ => id, fun _ => trivial, fun _ => rfl⟩ rfl (fun later => ?_) nofun nofun
      fun n a k => ⟨?_, trivial⟩
    · have R' := (h.each _ _ h1).later (List.subset_cons_self
        ⟨.inr (.spoil rid), some ((M B.req.prog).rest (s.streams B.req.prog rid), B.car, B.priv)⟩ l)
        later
      exact ⟨R'.parse, R'.known, R'.priv, R'.car, R'.reads, R'.las, R'.needs, R'.given, R'.own, fun _ => ⟨h4, h2⟩, R'.first⟩
    · cases (Sigma.mk.inj k).1; rfl
  | noSpoil => exact h.same _ nofun nofun nofun
  | pass i n g e got y rid r B x h1 h2 h3 h4 h5 => exact inv_pass h h1 h2 h3 h4 h5
  | fail i n o h1 =>
    obtain ⟨rid, h1⟩ : ∃ rid, s.stand i n = .joined rid ∨ ∃ r, s.stand i n = .going rid r :=
      h1.elim (fun ⟨a, b⟩ => ⟨a, .inl b⟩) fun ⟨a, b⟩ => ⟨a, .inr b⟩
    exact h.restand h1 (.inl rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) _ (by exact ⟨nofun, nofun, nofun⟩)

/-- Each log that occurs has a state with the invariant. -/
theorem occurs_inv {l : G.Log} (h : l.Occurs X M) : ∃ s, Inv X l s := by
  obtain ⟨α, A, h⟩ := h
  obtain ⟨s₀, h0, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨t, rfl⟩ := mem_start h0
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  refine ⟨y.2.1, (lawWith_serve_inv (g := host X M) (Inv := fun (l : G.Log) (u : G.Func × Tb G) => Inv X l u.1 ∧ Stood u.1)
    (fun c l u hu r hr => ?_) A ⟨inv_first t, fun _ _ _ _ e => by cases e⟩ y hy).1⟩
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_call] at hw
  exact ⟨hu.1.move hu.2 (step c u w hw).1, hu.2.move (step c u w hw).1⟩

end SeedEngine.Proof.Promise
