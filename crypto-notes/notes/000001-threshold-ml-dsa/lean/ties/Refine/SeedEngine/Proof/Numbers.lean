import Refine.SeedEngine.Proof.Numbers.Calls
import Refine.SeedEngine.Proof.Draw.Serves
/-! # The claims on draws in all rings, and outside batches -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {aes : Cipher} {k : keys.Keys} {P : Plan} {u : Use} {rid : Bytes} {streams : List (Array U8 64#usize)} {T : ℕ → Prop} {r : ℕ}

theorem primeAt_eq {G : Region} (h : G.unit = .Prime ∨ G.unit = .Down) (form κ i) :
    cellAt aes form κ G i = stringAt aes form G κ i % wideP := by
  rcases h with h | h <;> simp only [cellAt, h, primeAt, stringAt, numberAt, unitSize, Nat.mul_add, ← Nat.mul_assoc]
theorem numberAt_eq {G : Region} (h : (∃ s, G.unit = .Number s) ∨ G.unit = .Up ∨ G.unit = .Small) (form κ i) :
    cellAt aes form κ G i = numberAt aes form G κ i := by
  rcases h with ⟨s, h⟩ | h | h <;> simp only [cellAt, h, numberAt, unitSize, unitBytes]
/-- Sums modulo P give the vector total, if the pieces agree modulo P. -/
theorem primes_total (C : Ready P k u rid streams) {G : Region} (hu : G.stream = u) {n : Node} (hn : n.ring = .P ∨ n.ring = .Six) {a b planes form}
    {y : ℕ → Weights} {y' x d} (ey : ∀ j, (y (setAt k j)).p = y' j)
    (ex : ∀ j i, ((form (cellAt aes k.terms.long (keyAt streams j) G i) : ℕ) : Fp) = (x j i : ℕ))
    (h : PrimesAt (inFamily k G) y' x n a d) : IsVec (deg P) planes n.ring n.count.val d (total aes k rid G n a b form y) := by
  unfold PrimesAt at h
  rcases hn with e | e <;> simp only [e, reduceCtorEq, if_false, if_true] at h <;> obtain ⟨l, rfl, h1, h2, h3⟩ := h <;> simp only [total, e]
  · exact ⟨rfl, h1, h2, h3.trans (List.map_congr_left fun i _ => by simp only [overSets_eq C hu, ey, ex])⟩
  · refine ⟨rfl, h1, h2, h3.trans (List.map_congr_left fun i _ => ?_)⟩
    simp only [overSets_eq C hu, ey, sixFrom, Finset.mul_sum, inSix, map_sum, Finset.sum_mul, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c hc => ?_
    rw [getElem!_pos _ c (by simpa using hc), List.getElem_map, List.getElem_range, ← Nat.add_assoc, ← ex, map_natCast, mul_assoc]
/-- The points of a wire that reads region r or a copy c. -/
theorem points_total (C : Ready P k u rid streams) (hw : WideRegion P r) (h0 : (region P r).copy = none) {c w} (hc : c = r ∨ c ∈ copiesOf P r)
    (m : w ∈ wiresOf P c) (hu : (region P c).stream = u) {D : ℕ → Prop} (hD : D c) (x : Mem) {d}
    (h : PointsAt aes k streams P (region P r) (foldBits P) w d) :
    IsVec (deg P) (deg P) (node P w).ring (node P w).count.val d ((drawnOn aes P k rid D x).points w) := by
  have lt := (C.ok.piece m).2.2.2
  obtain ⟨eu, es, ef⟩ : (region P c).unit = (region P r).unit ∧ (region P c).start = (region P r).start ∧
      (region P c).family = (region P r).family := by
    rcases hc with rfl | hc
    · exact ⟨rfl, rfl, rfl⟩
    · rcases (mem_copies hc).2.2 with rfl | ⟨r', e, er⟩
      · exact ⟨rfl, rfl, rfl⟩
      · have := copy_eq C.ok hw lt e er
        exact ⟨this.2.2.1, this.2.2.2.2⟩
  have fam : inFamily k (region P r) = inFamily k (region P c) := by simp only [inFamily, ef]
  have ez : pieceZ aes k.terms.long (region P r) = pieceZ aes k.terms.long (region P c) := by
    funext κ i; unfold pieceZ stringAt numberAt; rw [eu, es]
  have ep : pieceP aes k.terms.long (region P r) = pieceP aes k.terms.long (region P c) := by
    funext κ i; unfold pieceP stringAt numberAt; rw [eu, es]
  have mr : w ∈ readers P (fun _ => True) c := mem_readers.2 ⟨trivial, m⟩
  have d2 := C.ok.deg_bounds
  have bits : foldBits P ≤ 41 := by have := C.ok.bits.1; unfold foldBits; split <;> omega
  have wl (s n j) : (phis P.terms s k.me.val (setAt k j)).l n = weightL k s n j := by rw [← C.terms]; rfl
  have wide := eu ▸ hw.1
  unfold PointsAt at h
  simp only [ez, ep, fam] at h
  rcases placed mr false with s | s <;> obtain ⟨a, s⟩ := Option.isSome_iff_exists.1 s <;>
    obtain ⟨-, r', rfl, o, f1, f2⟩ := reader_facts C.ok m s <;> simp only [source_eq mr s] at h <;> simp only [drawnOn, o, if_pos hD]
  · cases g : (node P w).ring <;> simp only [g, FitsUnit, RingOk, PlainRing, WideRing, ShortRing, reduceCtorEq, if_true, if_false, false_or, or_false,
      or_true, false_and, exists_false] at f1 f2 h <;> try (simp [f2, Numbered] at wide; done)
    case Z n =>
      obtain ⟨n', e, n1, n2⟩ := f1
      obtain rfl : n = n' := by simpa using e
      have un : (∃ s, (region P r'.val).unit = .Number s) ∨ (region P r'.val).unit = .Up ∨ (region P r'.val).unit = .Small :=
        f2.imp (fun ⟨s, e, _⟩ => ⟨s, e⟩) (·.2)
      have nd : (region P r'.val).unit ≠ .Down := by rcases un with ⟨s, e⟩ | e | e <;> simp [e]
      have small : FromSmall P w ↔ (region P r'.val).unit = .Small := by simp [FromSmall, o]
      have hb : heldBits P w = bitsIn (region P r) (foldBits P) n.val := by simp only [heldBits, g, small, held_eq, bitsIn, eu]
      obtain ⟨l, rfl, h1, h2, h3⟩ := h
      rw [hb]
      simp only [total, g]
      refine ⟨⟨n, rfl, n1, ?_, ?_, by omega⟩, h1, h2, h3.trans (List.map_congr_left fun i _ => ?_)⟩
      · rw [bitsIn, ← eu]; split
        · rename_i sm
          have : n.val = 17 := f2.elim (fun ⟨s, e, _⟩ => nomatch e.symm.trans sm) (·.1)
          omega
        · omega
      · rw [bitsIn]; split <;> omega
      · simp only [overSets_eq C hu, wl, id, numberAt_eq un, pieceZ, if_neg nd]
    case L n =>
      obtain ⟨n', e, n1, n2⟩ := f1
      obtain rfl : n = n' := by simpa using e
      obtain ⟨s, e, -⟩ := f2
      obtain ⟨l, rfl, h1, h2, h3⟩ := h
      rw [show heldBits P w = n.val by simp only [heldBits, g]]
      simp only [total, g]
      refine ⟨⟨n, rfl, rfl, n1, n2⟩, h1, h2, h3.trans (List.map_congr_left fun i _ => ?_)⟩
      simp only [overSets_eq C hu, wl, id, numberAt_eq (.inl ⟨s, e⟩), pieceZ, e, reduceCtorEq, if_false, Nat.add_assoc]
    case P =>
      refine g ▸ primes_total C hu (.inl g) (fun _ => rfl) (fun j i => ?_) h
      rcases f2 with e | e <;> simp [primeAt_eq, pieceP, e]
    case Six => exact g ▸ primes_total C hu (.inr g) (fun _ => rfl) (fun j i => by simp [primeAt_eq, pieceP, f2]) h
  · obtain ⟨n, z, v⟩ := z41
    rcases f2 with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g | g⟩ <;> simp only [g, z] at h
    · exact primes_total C hu (.inl g) (fun _ => rfl) (fun j i => by simp [numberAt_eq, pieceP, e, secondForm, upOf]) h
    · have hb : heldBits P w = bitsIn (region P r) (foldBits P) n.val := by simp [heldBits, g, z, FromSmall, o, held_eq, bitsIn, ← eu, e]
      have : bitsIn (region P r) (foldBits P) n.val = max n.val (foldBits P) := by simp [bitsIn, ← eu, e]
      obtain ⟨l, rfl, h1, h2, h3⟩ := h
      rw [hb]
      simp only [total, g, z]
      refine ⟨⟨_, rfl, by omega, by omega, by omega, by omega⟩, h1, h2, h3.trans (List.map_congr_left fun i _ => ?_)⟩
      simp only [overSets_eq C hu, wl, primeAt_eq (.inr e), pieceZ, e, if_true, secondForm]
    · exact primes_total C hu (.inl g) (fun _ => rfl) (fun j i => by simp [numberAt_eq, pieceP, e, secondForm]) h
    · obtain ⟨l, rfl, h1, h2, h3⟩ := h
      have cr : r'.val = r := hc.elim id fun hc => (mem_copies hc).2.2.elim id fun ⟨_, c, _⟩ => by simp [f1] at c
      have slot : (region P r'.val).slot.val = 0 := cr ▸ (hw.2.2.2 (eu ▸ e) h0).1
      simp only [total, g]
      refine ⟨rfl, h1, h2, h3.trans (List.map_congr_left fun i _ => ?_)⟩
      simp only [overSets_eq C hu, numberAt_eq (.inr (.inr e)), pieceP, e, reduceCtorEq, if_false, if_true, secondForm, phis, slot, Draw.weightQ]
theorem values_total (C : Ready P k u rid streams) (hp : (region P r).unit = .Prime) {w} (m : w ∈ wiresOf P r) (hu : (region P r).stream = u)
    {D : ℕ → Prop} (hD : D r) (ho : Owns (region P r).family k.me.val) (x : Mem) {d} (h : ValuesAt aes k streams P (region P r) w d) :
    IsVec (deg P) 1 (node P w).ring (node P w).count.val d ((drawnOn aes P k rid D x).values w) := by
  obtain ⟨r', a, o, rfl, -, -, fit⟩ := C.ok.drawn (.inr (.inl hp)) m
  have : (node P w).ring = .P ∨ (node P w).ring = .Six := by cases g : (node P w).ring <;> simp_all [FitsUnit, Numbered]
  simp only [ValuesAt, source, o] at h
  simp only [drawnOn, o, hD, ho, and_self, if_true]
  exact primes_total C hu this (fun _ => rfl) (fun j i => by simp [primeAt_eq, pieceP, hp]) h

/-- The store after a call on region r and those of its copies that lie in T. -/
theorem stands_of_frame (C : Ready P k u rid streams) (hw : WideRegion P r) (h0 : (region P r).copy = none)
    (hT : ∀ c < P.regions.val.length, T c → (region P c).stream = u) (hr : T r) {D : ℕ → Prop}
    (hD : ∀ c < P.regions.val.length, D c ↔ T c ∧ (c = r ∨ c ∈ copiesOf P r)) {s s' x} (h : Stands P s x)
    (F : Frame (PointsAt aes k streams P (region P r) (foldBits P)) (ValuesAt aes k streams P (region P r))
      (fun w => ∃ c, (c = r ∨ c ∈ copiesOf P r) ∧ w ∈ readers P T c) (fun w => Owns (region P r).family k.me.val ∧ w ∈ readers P T r) s s') :
    Stands P s' (drawnOn aes P k rid D x) := by
  have rest {w} (hw : w < P.nodes.val.length) (n : ¬ ∃ c, (c = r ∨ c ∈ copiesOf P r) ∧ w ∈ readers P T c) :=
    drawnOn_at (aes := aes) (k := k) (rid := rid) x (D := D) (D' := fun _ => False) (w := w) fun c f => iff_of_false (fun d => by
      have m := mem_wiresOf.2 ⟨hw, f⟩
      have := (hD c (C.ok.piece m).2.2.2).1 d
      exact n ⟨c, this.2, mem_readers.2 ⟨this.1, m⟩⟩) id
  simp only [drawnOn_none] at rest
  refine ⟨⟨F.lengths.1.trans h.points.1, fun w lt => ?_⟩, ⟨F.lengths.2.trans h.values.1, fun w lt => ?_⟩, F.rest.1 ▸ h.publics,
    F.rest.2.1 ▸ h.handed, F.rest.2.2 ▸ h.stars, fun w lt => drawnOn_held (h.held w lt)⟩
  · have lt' : w < P.nodes.val.length := h.points.1 ▸ F.lengths.1 ▸ lt
    rw [← getElem!_pos s'.points.val w lt]
    by_cases n : ∃ c, (c = r ∨ c ∈ copiesOf P r) ∧ w ∈ readers P T c
    · obtain ⟨c, hc, m⟩ := id n
      obtain ⟨t, m⟩ := mem_readers.1 m
      have lc := (C.ok.piece m).2.2.2
      exact points_total C hw h0 hc m (hT c lc t) ((hD c lc).2 ⟨t, hc⟩) x ((F.points w).1 n)
    · rw [(F.points w).2 n, (rest lt' n).1]; exact stands_point h lt'
  · have lt' : w < P.nodes.val.length := h.values.1 ▸ F.lengths.2 ▸ lt
    rw [← getElem!_pos s'.values.val w lt]
    by_cases n : Owns (region P r).family k.me.val ∧ w ∈ readers P T r
    · have m := (mem_readers.1 n.2).2
      have lc := (C.ok.piece m).2.2.2
      have p : (region P r).unit = .Prime := by_contra fun c => by simpa [hw.2.1 c, Owns] using n.1
      exact values_total C p m (hT r lc hr) ((hD r lc).2 ⟨hr, .inl rfl⟩) n.1 x ((F.values w).1 n)
    · rw [(F.values w).2 n]
      convert stands_value h lt' using 1
      simp only [drawnOn]
      split
      · rename_i c a o
        refine if_neg fun ⟨d, own⟩ => n ?_
        have m := mem_wiresOf.2 ⟨lt', c, a, .inl o, rfl⟩
        have lc := (C.ok.piece m).2.2.2
        obtain ⟨t, e | e⟩ := (hD _ lc).1 d
        · exact e ▸ ⟨own, mem_readers.2 ⟨t, m⟩⟩
        · obtain ⟨-, np, e | ⟨r', e, er⟩⟩ := mem_copies e
          · exact e ▸ ⟨own, mem_readers.2 ⟨t, m⟩⟩
          · rw [(copy_eq C.ok hw lc e er).2.2.2.2.2, hw.2.1 np] at own
            exact own.elim
      · rfl

theorem wide_calls (W : Words64) [X : Ext] (A : Aes X aes) (C : Ready P k u rid streams) : ∃ Q, @WideCalls X Q aes P k u rid streams := by
  have caps : ∀ G ∈ P.regions.val, G.start.val < 2 ^ 50 ∧ G.len.val < 2 ^ 39 := fun G m =>
    ⟨(C.ok.regions G m).2.1.1, (C.ok.regions G m).2.1.2.trans (by decide)⟩
  refine ⟨_, @WideCalls.mk X ⟨SummedP aes k streams, fun l => ∀ i < k.sets.val.length, IsP l[i]! (weightP k i)⟩ _ _ _ _ _ _
    (fun _ _ _ => spec_bind (primes_new W C.fit) fun p hp => primes_all p hp _ (by simp)) (fun G m c => roomP_spec W C.fit c (caps G m).2)
    (fun _ _ _ _ h => h.skip) (fun G m c t _ s words primes key a h f hc ht y hw he hk ha => h.add W A c (caps G m).1 (caps G m).2 f hc
      (by have := sets_most C.fit; omega) words _ (y t ht) key a hw he hk ha) (fun _ _ c _ _ _ h => h.lower c) ?_ ?_⟩
  · intro r hr c hu _ wires sum _ s x e ho h hs
    have hw : WideRegion P r := by
      rcases C.ok.units r hr with d | d | d | d | d
      exacts [by simp [c] at d, by simp [c] at d, by simp [c] at d, d, by simpa [c] using d.1]
    have h0 : (region P r).copy = none := Option.eq_none_iff_forall_not_mem.2 fun _ m => by simpa [c, Numbered] using (hw.2.2.1 _ m).2.2.1
    refine spec_mono (finish_primes_spec (T := (· = r)) W (shaped C.ok hr hw h0 rfl) c (caps _ (region_mem hr)).2 wires (e.trans (readers_eq (T := (· = r)) rfl).symm)
      sum h.1 (fun i hi => ⟨(h.2 i hi).1.1, fun o => ((h.2 i hi).2 o).1⟩) s hs.points.1 hs.values.1) fun s' F => ?_
    exact stands_of_frame (T := (· = r)) C hw h0 (fun _ _ e => e ▸ hu) rfl (fun j _ => ⟨fun e => ⟨e, .inl e⟩, (·.1)⟩) hs
      (F.congr (fun w => by simp [copiesOf, c]) fun w => and_congr_left fun _ => ho.symm)
  · rintro r hr hw h0 keys wires T reader s x rfl hwi t rd hs
    refine spec_mono (numbers_frame W A r keys ⟨C.fit, C.length, (caps _ (region_mem hr)).1, (caps _ (region_mem hr)).2⟩ C.terms
      (shaped C.ok hr hw h0 t) wires hwi.1 (fun c hc => ?_) reader rd s hs.points.1 hs.values.1) ?_
    · have lt : c < P.regions.val.length := hc.elim (· ▸ hr) copies_lt
      by_cases d : T c
      · rw [((hwi.2 c lt).1 d).2, readers_eq d]
      · rw [(hwi.2 c lt).2 d, readers, List.filter_eq_nil_iff.2 (by simp [d])]; rfl
    · rintro ⟨rd', s'⟩ ⟨g, F⟩
      refine ⟨g, stands_of_frame C hw h0 (fun c lt d => ((hwi.2 c lt).1 d).1) t (fun c lt => and_congr_right fun _ => ?_) hs F⟩
      by_cases e : c = r.val
      · simp [e]
      refine or_congr_right ⟨fun d => ?_, fun d => ?_⟩
      · have := copy_eq C.ok hw lt (r' := r) d rfl
        have np : (region P r.val).unit ≠ .Prime := fun p => by simpa [p, Numbered] using this.2.1
        simp [copiesOf, np, lt, d, this.1.le]
      · obtain ⟨r', m, er⟩ := (mem_copies d).2.2.resolve_left e
        rw [← UScalar.eq_of_val_eq er]; exact m

theorem terms_eq (a : keys.Terms) : keys.Terms.Insts.CoreCmpPartialEqTerms.eq a a = ok true := by
  have l : keys.Long.Insts.CoreCmpPartialEqLong.eq a.long a.long = ok true := by simp [keys.Long.Insts.CoreCmpPartialEqLong.eq]
  simp [keys.Terms.Insts.CoreCmpPartialEqTerms.eq, array_eq, l]
theorem outside_spec (W : Words64) [X : Ext] (A : Aes X aes) [Fact (Aligns X)] (id : Array U8 64#usize) (hp : Sourced P) (ho : DrawOk P)
    (hk : Keyed k) (ht : k.terms = P.terms) (hc : P.covered = true ↔ k.tag.digest.val ≠ []) (hs : k.tag.signers.val = 0) (h1 : P.publics.val = []) (h2 : P.steps.val = []) (hg : GuardedAs P k) : draw.outside k P id ⦃ o => Stands P o.store
      (drawn aes P k .Release (bytes id.val) ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩) ⦄ := by
  unfold draw.outside
  refine spec_bind (show _ ⦃ (z : alloc.vec.Vec store.Data × alloc.vec.Vec store.Data) => z.1.val = List.replicate P.nodes.val.length .None ∧
    z.2.val = List.replicate P.nodes.val.length .None ⦄ from ?_) ?_
  · unfold draw.outside_loop
    refine index_loop _ (fun j (z : alloc.vec.Vec store.Data × alloc.vec.Vec store.Data) => z.1.val = List.replicate j .None ∧
      z.2.val = List.replicate j .None) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi e ⟨ha, hb⟩
      have hi : i.val < P.nodes.val.length := by simpa using hi
      have := P.nodes.property
      have la : a.val.length = i.val := by simpa using congrArg List.length ha
      have lb : b.val.length = i.val := by simpa using congrArg List.length hb
      simp only [draw.outside_loop.body, e, bind_tc_ok]
      step as ⟨a', ha'⟩
      step as ⟨b', hb'⟩
      exact ⟨_, rfl, by rw [ha', ha, List.replicate_succ'], by rw [hb', hb, List.replicate_succ']⟩
    · rintro it it' ⟨a, b⟩ e h
      simp only [draw.outside_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  dsimp only at ha hb
  simp only [uncurry_apply_pair, serves_eq, decide_eq_true (show _ ∧ _ ∧ _ ∧ _ from ⟨hg, ht.symm, hc, hs⟩), bind_tc_ok, massert, if_true]
  refine spec_bind (draw_spec W A _ id hp ho hk ht ?_ fun _ C => wide_calls W A C) fun _ h => (spec_ok _).2 h
  exact ⟨⟨by simp [ha], fun w hw => by simp [ha, IsVec]⟩, ⟨by simp [hb], fun w hw => by simp [hb, IsVec]⟩, ⟨by simp [h1], by simp⟩,
    ⟨by simp [h2], by simp⟩, .nil, nofun⟩
/-- The three readers of a vector, k, f and wide, where wide serves P and the large prime. -/
theorem read_k {m n c d v} (h : IsVec m n .K c d v) : store.Data.k d ⦃ l => elsK l.val = v.ks ⦄ := by
  cases d <;> cases v <;> simp_all [IsVec, store.Data.k, Vec.ks, elsK, Shared0Slice.Insts.CoreDefaultDefault.default]
theorem read_f {m n ring c d v} (h : IsVec m n ring c d v) : store.Data.f d ⦃ l => RedF l.val ∧ elsF l.val = v.fs ⦄ := by
  cases d <;> cases v <;> simp_all [IsVec, store.Data.f, Vec.fs, elsF, RedF, Shared0Slice.Insts.CoreDefaultDefault.default]
theorem read_p {m n c d v} (h : IsVec m n .P c d v) : store.Data.wide d ⦃ l => RedP l.val ∧ l.val.map resP = v.ps ⦄ := by
  cases d <;> cases v <;> simp_all [IsVec, store.Data.wide, Vec.ps, RedP, Shared0Slice.Insts.CoreDefaultDefault.default]
theorem read_large {m n c d v} (h : IsVec m n .Large c d v) : store.Data.wide d ⦃ l => Large.RedP l.val ∧ l.val.map Large.resP = v.larges ⦄ := by
  cases d <;> cases v <;> simp_all [IsVec, store.Data.wide, Vec.larges, Large.RedP, Shared0Slice.Insts.CoreDefaultDefault.default]

end Refine.SeedEngine.Batch.Proof.Num
