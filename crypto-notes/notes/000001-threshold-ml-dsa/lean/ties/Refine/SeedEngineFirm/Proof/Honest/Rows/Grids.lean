import Refine.SeedEngineFirm.Proof.Honest.Rows.Stars
import Refine.SeedEngine.Proof.Later.Base
/-! # Grids of dots modulo p and their inputs -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range)
open Prove (Rows Book Grid)
variable {aes : Cipher} {k : keys.Keys} {x : Member} {G H : Mem} {X : ℕ → Vec} {vs : Slice (Array U8 64#usize)} {mg : ℕ → Bytes} {check : Option ℕ}
  {w w' v v' : Making} {s : List Fs} {d : Dot}

/-- The lanes of a dot, and inputs that hold them. -/
def lanes (d : Dot) : ℕ := d.rows.val * d.cols.val * d.outer.val
def Made (X : ℕ → Vec) (s : List Fs) (e : Dot × ℕ) : Prop := e.2 + lanes e.1 ≤ s.length ∧
  (s.drop e.2).take (lanes e.1) = dotLanes e.1 (X e.1.left.wire.val).ss (X e.1.right.wire.val).ss
theorem Made.more {e} (h : Made X s e) (t) : Made X (s ++ t) e :=
  ⟨h.1.trans (by simp), by rw [List.drop_append_of_le_length (by have := h.1; omega), List.take_append_of_le_length (by have := h.1; simp; omega), h.2]⟩
/-- Both sheets so far, with the inner values s. -/
def Inv (x : Member) (w v : Making) (s : List Fs) : Prop := Pair w.book v.book s ∧ w.inner = v.inner ∧ ∀ e ∈ w.inner, Made x.mem.points s e
/-- A step that adds grids alone. -/
def Frame (w w' : Making) : Prop := w'.book.p = w.book.p ∧ w'.book.spent = w.book.spent ∧ w'.rest = w.rest ∧ w'.ends = w.ends
/-- The lanes of a wire add up. -/
def Side (x : Member) (G H : Mem) (a : Wire) : Prop := (x.mem.points a.val).ss = List.zipWith (· + ·) (G.points a.val).ss (H.points a.val).ss ∧
  (G.points a.val).ss.length = (H.points a.val).ss.length
theorem place {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a ∧ (a * m + b) % m = b :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add], by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]⟩
theorem cell_lt {a n b m : ℕ} (ha : a < n) (hb : b < m) : a * m + b < n * m :=
  lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hb _) (Nat.mul_le_mul_right _ ha)
theorem laid_at (y : List Fs) (u : View) {n i o r b c : ℕ} (hr : r < n) (hb : b < i) (hc : c < o) :
    (Batch.laid y u n i o).getD ((r * i + b) * o + c) 0 = sideLane y u o r b c := by
  simp [Batch.laid, cell_lt (cell_lt hr hb) hc, place hc, place hb]
theorem laid_add {a b : List Fs} (h : a.length = b.length) (u : View) (n i o) :
    List.zipWith (· + ·) (Batch.laid a u n i o) (Batch.laid b u n i o) = Batch.laid (List.zipWith (· + ·) a b) u n i o := by
  simp only [Batch.laid, zip_map, sideLane, List.length_zipWith, h, min_self]
  refine List.map_congr_left fun t _ => ?_
  cases Batch.entryOf u _ _ _
  exacts [add_zero _, (zip_getD h _).symm]
theorem grid_value {g : Grid} {y z : List Fs} (e : g.outer = d.outer.val ∧ g.cols = d.cols.val ∧ g.inner = d.inner.val)
    (hl : g.left = Batch.laid y d.left d.rows.val d.inner.val d.outer.val) (hr : ∀ c < d.cols.val, ∀ b < d.inner.val, ∀ o < d.outer.val,
      g.right.getD ((c * d.inner.val + b) * d.outer.val + o) 0 = sideLane z d.right d.outer.val c b o) {n} (hn : n < lanes d) :
    g.value n = (dotLanes d y z).getD n 0 + g.lin.getD n 0 := by
  have o : 0 < d.outer.val := Nat.pos_of_ne_zero fun c => by simp [lanes, c] at hn
  have c : 0 < d.cols.val := Nat.pos_of_ne_zero fun c => by simp [lanes, c] at hn
  rw [Grid.value, dot_at hn, e.1, e.2.1, e.2.2, hl]
  refine congrArg (· + _) (Finset.sum_congr rfl fun b hb => ?_)
  rw [laid_at _ _ ((Nat.div_lt_iff_lt_mul c).2 ((Nat.div_lt_iff_lt_mul o).2 hn)) (Finset.mem_range.1 hb) (Nat.mod_lt _ o),
    hr _ (Nat.mod_lt _ c) _ (Finset.mem_range.1 hb) _ (Nat.mod_lt _ o)]
theorem grid_ok (c : Scene) (ok : DotOk d) (h : d.cols.val ≤ 26) {lin e r n} (hl : lin.length = lanes d) (he : ∀ a ∈ e, a + lanes d ≤ n)
    (hr : ∀ a ∈ r, a + d.cols.val * d.inner.val * d.outer.val ≤ n) : (c.grid d lin e r).Ok n := by
  have len : (c.grid d lin e r).right.length = d.cols.val * d.inner.val * d.outer.val := by unfold Scene.grid; dsimp only; split <;> simp [Batch.laid]
  exact ⟨ok.sizes.1.1, ok.sizes.2.2.1.1, h, by simp [Scene.grid, Batch.laid], len, hl, fun a ha => hl ▸ he a ha, fun a ha => len ▸ hr a ha⟩
/-- The inputs for a dot hold its lanes. -/
theorem inputs_pair (I : Inv x w v s) (ok : DotOk d) (h : d.cols.val ≤ 26) (sl : Side x G H d.left.wire) (sr : Side x G H d.right.wire) {a b}
    (e : Gets ((hold aes k x G vs mg check).inputs d) w a w') (e' : Gets ((shade x H vs check).inputs d) v b v') :
    a = b ∧ Frame w w' ∧ Frame v v' ∧ ∃ t, Inv x w' v' (s ++ t) ∧ Made x.mem.points (s ++ t) (d, a) := by
  obtain ⟨P, i, M⟩ := I
  change some (Except.ok _, _) = _ at e e'
  rw [← i] at e'
  cases q : w.inner.find? (·.1 = d) with
  | some y =>
    simp only [q, Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at e e'
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := e'
    obtain rfl : y.1 = d := by simpa using List.find?_some q
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, [], by simpa using ⟨P, i, M⟩, by simpa using M y (List.mem_of_find?_eq_some q)⟩
  | none =>
    simp only [q, Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at e e'
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, s2, s3, -⟩ := P.short
    generalize hg : Scene.grid _ d _ (some w.book.shorts) none = g
    generalize hg' : Scene.grid _ d _ (some v.book.shorts) none = g'
    have val {u : Grid} (e : u.outer = d.outer.val ∧ u.cols = d.cols.val ∧ u.inner = d.inner.val) (l : u.left = (g.add g').left) (r : u.right = (g.add g').right)
        {n} (hn : n < lanes d) := grid_value (y := (x.mem.points d.left.wire.val).ss) (z := (x.mem.points d.right.wire.val).ss) e
      (by rw [l, ← hg, ← hg', sl.1, ← laid_add sl.2]; rfl) (fun c hc b hb o ho => by rw [r, ← hg, ← hg', sr.1, ← laid_at _ _ hc hb ho, ← laid_add sr.2]; rfl) hn
    have lin : (g.add g').lin = .replicate (lanes d) 0 := by rw [← hg, ← hg']; simp [Grid.add, Scene.grid, lanes]
    have t : (g.add g').values = dotLanes d (x.mem.points d.left.wire.val).ss (x.mem.points d.right.wire.val).ss :=
      List.ext_getElem (by simp [Grid.values, lin, dotLanes, lanes]) fun n h1 h2 => by
        have hn : n < lanes d := by simpa [Grid.values, lin] using h1
        simp only [Grid.values, List.getElem_map, List.getElem_range]
        rw [val (hg ▸ ⟨rfl, rfl, rfl⟩) rfl rfl hn, lin, List.getD_eq_getElem _ _ h2]; simp [hn]
    have len : (g.add g').values.length = lanes d := by simp [Grid.values, lin]
    have m : Made x.mem.points (s ++ (g.add g').values) (d, w.book.shorts) := ⟨by simp [s2, len], by rw [← s2, List.drop_left, ← len, List.take_length, t]⟩
    refine ⟨s3, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, _, ⟨?_, by rw [s3], fun e he => (List.mem_append.1 he).elim (fun c => (M e c).more _)
      fun c => List.mem_singleton.1 c ▸ m⟩, m⟩
    have o (n) (hn : w.book.shorts + lanes d ≤ n) : g.Ok n ∧ g'.Ok n := ⟨hg ▸ grid_ok _ ok h List.length_replicate (by rintro _ ⟨⟩; exact hn) nofun,
      hg' ▸ grid_ok _ ok h List.length_replicate (by rintro _ ⟨⟩; exact s3 ▸ hn) nofun⟩
    have := P.grid (g := g) (g' := g') (t := (g.add g').values) ⟨o _ m.1, by rw [← hg, ← hg', s3]; rfl, fun z hz => ?_⟩ (.inr ⟨hg ▸ rfl, rfl⟩)
    · rwa [len] at this
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hz
    have e : ((g.add g').enter (s ++ (g.add g').values)).lin = List.zipWith (· - ·) (.replicate (lanes d) 0) (g.add g').values := by
      rw [Grid.enter, show (g.add g').ends = some s.length from s2 ▸ hg ▸ rfl, lin]; simp
    have hn : n < lanes d := by simpa [e, len] using hn
    rw [val (u := (g.add g').enter _) (hg ▸ ⟨rfl, rfl, rfl⟩) rfl (by rw [Grid.enter, show (g.add g').reads = none from hg ▸ rfl]; rfl) hn, e, ← t]
    simp [hn, len]
/-- The grid of a dot whose lanes stand alone. -/
theorem grid_pair (I : Inv x w v s) (ok : DotOk d) (h : d.cols.val ≤ 26) (sl : Side x G H d.left.wire) {y z : List Fs} {r : Option ℕ} {u : List Fs}
    (ly : y.length = lanes d) (lz : z.length = lanes d) (hr : (r = none ∧ Side x G H d.right.wire ∧ u = (x.mem.points d.right.wire.val).ss) ∨ ∃ a, r = some a ∧
      a + d.cols.val * d.inner.val * d.outer.val ≤ s.length ∧ ∀ c < d.cols.val, ∀ b < d.inner.val, ∀ o < d.outer.val,
        ((s.drop a).take (d.cols.val * d.inner.val * d.outer.val)).getD ((c * d.inner.val + b) * d.outer.val + o) 0 = sideLane u d.right d.outer.val c b o)
    (zero : ∀ n < lanes d, (dotLanes d (x.mem.points d.left.wire.val).ss u).getD n 0 + (y.getD n 0 + z.getD n 0) = 0) :
    Inv x { w with book.grids := w.book.grids ++ [(hold aes k x G vs mg check).grid d y none r] }
      { v with book.grids := v.book.grids ++ [(shade x H vs check).grid d z none r] } s := by
  have rd : ∀ a ∈ r, a + d.cols.val * d.inner.val * d.outer.val ≤ s.length := by
    rcases hr with ⟨rfl, -⟩ | ⟨a, rfl, b, -⟩
    exacts [nofun, by rintro _ ⟨⟩; exact b]
  have g1 := grid_ok (hold aes k x G vs mg check) ok h (e := none) ly nofun rd
  have g2 := grid_ok (shade x H vs check) ok h (e := none) lz nofun rd
  suffices Grids s _ _ from ⟨by simpa using I.1.grid (t := []) (g := (hold aes k x G vs mg check).grid d y none r) (g' := (shade x H vs check).grid d z none r) ((List.append_nil s).symm ▸ this) (.inl ⟨rfl, rfl⟩), I.2⟩
  refine ⟨⟨g1, g2⟩, rfl, fun q hq => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
  have hn : n < lanes d := by simpa [Grid.enter, Grid.add, Scene.grid, ly, lz] using hn
  rw [grid_value (d := d) (y := (x.mem.points d.left.wire.val).ss) (z := u) ⟨rfl, rfl, rfl⟩ (by rw [sl.1, ← laid_add sl.2]; rfl) (fun c hc b hb o ho => ?_) hn]
  · exact (congrArg _ (zip_getD (ly.trans lz.symm) n)).trans (zero n hn)
  rcases hr with ⟨rfl, sr, rfl⟩ | ⟨a, rfl, -, q⟩
  · rw [sr.1, ← laid_at _ _ hc hb ho, ← laid_add sr.2]; rfl
  · rw [← q c hc b hb o ho]
    simp [Grid.enter, Grid.add, Scene.grid]
/-- Places whose lanes lie apart. -/
theorem sum_apart {R : Type} [CommRing R] {L : List (ℕ × ℕ × ℕ)} {c : ℕ → ℕ} (h : L.Pairwise fun a b => a.2.2 + c a.1 ≤ b.2.2) {a} (ha : a ∈ L) {n} (hn : n < c a.1)
    (f : ℕ × ℕ × ℕ → R) (M : ℕ → ℕ → R) : (L.map fun e => f e * inRange c M e (a.2.2 + n)).sum = f a * M a.1 n := by
  induction L with
  | nil => cases ha
  | cons e L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.sum_eq_zero fun y hy => ?_]
      · simp [inRange, hn]
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      rw [inRange, if_neg (by have := h1 b hb; omega), mul_zero]
    · rw [ih h2 ha, inRange, if_neg (by have := h1 a ha; omega), mul_zero, zero_add]
theorem alone {P : Plan} {l : Load} {r j : ℕ} (F : FirmOk P) (run : P.run = true) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (sd : l.senders.testBit j)
    (one : l.slots.2 ≤ 1 ∨ ∃ a ∈ l.places P, (step P a.1).packed = none) : (l.places P).Pairwise (fun a b => a.2.2 + cnt P a.1 ≤ b.2.2) ∧
      ∀ a ∈ l.places P, IsUnit (factorOf P l j a.2.1).s := by
  rcases load_run F run h1 h2 hl with ⟨s, most, B, -⟩ | ⟨p, hp, -, -, a2, -, -, h⟩
  · have pl : l.places P = s := by rw [Load.places, B.carry]
    replace one := one.resolve_right fun ⟨a, ha, e⟩ => by simpa [e] using (B.places a (pl ▸ ha)).2.2.1
    have sl (a) (ha : a ∈ s) : a.2.1 = l.slots.1 ∧ l.slots.2 = 1 := by have := (B.places a ha).2.2.2; omega
    rw [pl]
    refine ⟨List.pairwise_iff_getElem.2 fun a b ha hb lt => ?_, fun a ha => ?_⟩
    · rw [B.lanes a ha, B.lanes b hb, Vectors.lanesOf, Vectors.lanesOf, List.filter_eq_self.2 fun u hu => by
        simp [sl u (List.mem_of_mem_take hu), sl _ (List.getElem_mem ha)], List.filter_eq_self.2 fun u hu => by
        simp [sl u (List.mem_of_mem_take hu), sl _ (List.getElem_mem hb)]]
      refine le_trans (le_of_eq ?_) (((List.take_sublist_take_left (show a + 1 ≤ b from lt)).map _).sum_le_sum fun _ _ => Nat.zero_le _)
      rw [List.take_add_one, List.getElem?_eq_getElem ha, List.map_append, List.sum_append]; simp [cnt, -List.map_take]
    · have e : (Finset.Ico l.slots.1 (l.slots.1 + 1)).filter (some · ≠ some l.slots.1) = ∅ := by ext; simp
      simp only [factorOf, show l.Packed from ⟨_, B.carry⟩, if_true, indicatorAt, zerosAt, sl a ha, e, show SeedEngine.members 0 = ∅ by simp [SeedEngine.members]]
      show IsUnit ((1 * 1) * Ring.inverse (1 * 1) : Fs)
      simp
  have lt := ((F.mem_places h1 h2).1 hp).1
  obtain ⟨pl, np⟩ : l.places P = [(p, (step P p).slot.val, 0)] ∧ ¬ l.Packed := by
    rcases h with h | h <;> exact ⟨by rw [Load.places, h.2.1], fun ⟨_, q⟩ => nomatch h.2.1.symm.trans q⟩
  have ⟨_, _, _, _, _, _, sub, sl, _⟩ := F.steps p lt
  have low {u} (hu : l.senders.testBit u) : u < P.terms.n.val := by
    by_contra c
    have : l.senders < 2 ^ u := (a2 ▸ sub ▸ Nat.and_lt_two_pow _ (Nat.left_le_or.trans_lt F.parties.1)).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt c))
    simp [Nat.testBit_lt_two_pow this] at hu
  rw [pl]
  refine ⟨by simp, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha, factorOf, if_neg np]
  show IsUnit (weight ..)
  refine IsUnit.prod_iff.2 fun u hu => ?_
  have b := low (Finset.mem_filter.1 (Finset.mem_of_mem_erase hu)).2
  exact (Later.slotS_apart F.terms sl b).mul (Later.apartS F.terms (low sd) b (Finset.ne_of_mem_erase hu).symm).ringInverse

end Refine.SeedEngineFirm.Honest.Rows
