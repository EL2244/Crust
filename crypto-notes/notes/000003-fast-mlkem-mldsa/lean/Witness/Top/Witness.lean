import Proof.Routine.Acts
import Proof.Top.SoundEnds
import Proof.Top.Real
/-! # The contracts of the routines are satisfiable -/
namespace PQ
open NistP.Edge Top
open Spec.Keccak (little)

/-- Inputs that satisfy the precondition have results that satisfy the postcondition. -/
def Meaning.Total (μ : Meaning) : Prop :=
  ∀ ins, ins.map (·.length) = μ.sig.inSizes → μ.pre ins → ∃ outs, outs.map (·.length) = μ.sig.outSizes ∧ μ.post ins outs

def spansApart : List Span → Bool
  | [] => true
  | a :: r => r.all (fun b => Nat.ble a.2 b.1 || Nat.ble b.2 a.1) && spansApart r

/-- The results lie in their buffers and do not overlap. -/
def Sig.tidy (g : Sig) : Bool := g.params.all fun
  | .buffer n _ _ o _ _ => o.all (fun s => Nat.ble s.1 s.2 && Nat.ble s.2 n) && spansApart o
  | _ => true

def targets : Param × Val → List (Ptr × Nat)
  | (.buffer _ _ _ l _ _, .ptr p) => l.map fun s => (plus p s.1, s.2 - s.1)
  | _ => []

def Away (a b : Ptr × Nat) : Prop := a.1.blk ≠ b.1.blk ∨ a.1.off + a.2 ≤ b.1.off ∨ b.1.off + b.2 ≤ a.1.off

theorem fill_targets : ∀ (T : List (Ptr × Nat)) (outs : List Bytes) (m : Mem), outs.map (·.length) = T.map (·.2) → T.Pairwise Away →
    (∀ t ∈ T, t.1.off + t.2 ≤ m.extent t.1.blk) → ∃ m' : Mem, (∀ b : Nat, m'[b]?.map (·.past) = m[b]?.map (·.past)) ∧ T.map (fun t => m'.read t.1 t.2) = outs.map cells ∧ m'.size = m.size ∧
      (∀ b, form m' b = form m b) ∧ ∀ b o, m'.cell b o = m.cell b o ∨
        (∃ t ∈ T, b = t.1.blk ∧ t.1.off ≤ o ∧ o < t.1.off + t.2) ∧ ∃ x, m'.cell b o = .byte x
  | [], [], m, _, _, _ => ⟨m, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩
  | (p, n) :: T, x :: outs, m, len, ap, room => by
    simp only [List.map_cons, List.cons.injEq] at len
    obtain ⟨rfl, len⟩ := len
    obtain ⟨a1, a2⟩ := List.pairwise_cons.1 ap
    obtain ⟨m1, g1, r1, s1, f1, c1⟩ := fill_targets T outs m len a2 fun t ht => room t (List.mem_cons_of_mem _ ht)
    have lc : (cells x).length = x.length := by simp [cells]
    have ex : m1.extent p.blk = m.extent p.blk := by
      have := congrArg (Option.map (·.1)) (f1 p.blk); simp only [form, Option.map_map] at this
      simp only [Mem.extent]; exact congrArg (·.getD 0) this
    have rm : p.off + (cells x).length ≤ m1.extent p.blk := by rw [lc, ex]; exact room _ (List.mem_cons_self ..)
    refine ⟨m1.write p (cells x), fun b => by rw [← g1, Mem.getElem?_write]; cases m1[b]? <;> simp; split <;> rfl, ?_, by simp [s1], fun b => (Mem.shape_write ..).trans (f1 b), fun b o => ?_⟩
    · simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, r1 ▸ List.map_congr_left fun t ht => Mem.read_write_apart _ _ _ _ _ ?_⟩
      · rw [Mem.read_write_in _ _ _ _ _ rfl (Nat.le_refl _) (by omega) rm]; simp [slice, ← lc]
      · have := a1 t ht; simp only [Away] at this; omega
    · rw [Mem.cell_write]
      split
      · rename_i h
        refine .inr ⟨⟨_, List.mem_cons_self .., h.1, h.2.1, by have := h.2.2.1; simp only; omega⟩, ⟨x.getD (o - p.off) 0⟩, ?_⟩
        rw [List.getD_eq_getElem?_getD, cells_get (lc ▸ h.2.2.1)]; rfl
      · exact (c1 b o).imp_right fun ⟨⟨t, ht, k⟩, y⟩ => ⟨⟨t, List.mem_cons_of_mem _ ht, k⟩, y⟩

theorem spans_pairwise (p : Ptr) : ∀ {l : List Span}, spansApart l = true → (∀ s ∈ l, s.1 ≤ s.2) →
    (l.map fun s => (plus p s.1, s.2 - s.1)).Pairwise Away
  | [], _, _ => .nil
  | a :: r, h, le => by
    simp only [spansApart, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    refine List.pairwise_cons.2 ⟨fun t ht => ?_, spans_pairwise p h.2 fun s hs => le s (List.mem_cons_of_mem _ hs)⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    have := h.1 s hs; have := le a (List.mem_cons_self ..); have := le s (List.mem_cons_of_mem _ hs)
    simp only [Away, plus]; omega

theorem targets_ok {m : Mem} : ∀ {z : List (Param × Val)} {l}, z.mapM (fun x => x.1.areas m x.2) = some l →
    (∀ x ∈ z, (⟨false, [x.1], 0, false, true⟩ : Sig).tidy = true) →
    (l.flatten.Pairwise fun a b => (a.written || b.written) = true → a.at'.apart a.size b.at' b.size = true) →
    (z.flatMap targets).Pairwise Away ∧ (z.flatMap targets).map (·.2) = (z.flatMap fun x => match x.1 with
      | .buffer _ _ _ l _ _ => l.map fun s => s.2 - s.1
      | _ => []) ∧ ∀ t ∈ z.flatMap targets, ∃ a ∈ l.flatten, a.written = true ∧ t.1.blk = a.at'.blk ∧ a.at'.off ≤ t.1.off ∧
        t.1.off + t.2 ≤ a.at'.off + a.size
  | [], _, _, _, _ => by simp
  | (a, x) :: z, l, e, tidy, ap => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨A, e1, l, e2, rfl⟩ := e
    rw [List.flatten_cons, List.pairwise_append] at ap
    obtain ⟨i1, i2, i3⟩ := targets_ok e2 (fun x hx => tidy x (List.mem_cons_of_mem _ hx)) ap.2.1
    have one : (targets (a, x)).Pairwise Away ∧ (targets (a, x)).map (·.2) = (match (generalizing := false) a with
        | .buffer _ _ _ l _ _ => l.map fun s => s.2 - s.1
        | _ => []) ∧ ∀ t ∈ targets (a, x), ∃ b ∈ A, b.written = true ∧ t.1.blk = b.at'.blk ∧ b.at'.off ≤ t.1.off ∧
          t.1.off + t.2 ≤ b.at'.off + b.size := by
      cases a with
      | buffer n al i o j pub =>
        obtain ⟨q, rfl, rfl⟩ := areas_buffer e1
        have t := tidy _ (List.mem_cons_self ..)
        simp only [Sig.tidy, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at t
        refine ⟨spans_pairwise q t.2 fun s hs => (t.1 s hs).1, by simp [targets], fun u hu => ?_⟩
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
        have := t.1 s hs
        refine ⟨_, List.mem_singleton_self _, ?_, rfl, by simp [plus], by simp only [plus]; omega⟩
        cases o; cases hs; rfl
      | _ => simp [targets]
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, one.2.1, i2, List.pairwise_append]
    refine ⟨⟨one.1, i1, fun s hs t ht => ?_⟩, rfl, fun t ht => ?_⟩
    · obtain ⟨b, hb, w, k⟩ := one.2.2 s hs
      obtain ⟨c, hc, _, k'⟩ := i3 t ht
      have := ap.2.2 b hb c hc (by simp [w])
      simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at this
      simp only [Away]; omega
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨b, hb, k⟩ := one.2.2 t ht; exact ⟨b, by simp [hb], k⟩
      · obtain ⟨b, hb, k⟩ := i3 t ht; exact ⟨b, List.mem_append_right _ hb, k⟩

theorem fills_sizes {g : Sig} {m args w} {ins : List Bytes} (fits : g.Fits m args w) (h : Fills (g.inCells m args) ins) :
    ins.map (·.length) = g.inSizes := by
  obtain ⟨len, l, e, -⟩ := fits
  have : ins.map (·.length) = (g.inCells m args).map (·.length) := List.ext_getElem (by simp [h.1]) fun i h1 h2 => by
    have := (h.2 i (by simpa using h1)).1
    simp only [List.length_map] at h2
    simpa [h2] using this.symm
  rw [this, inCells_eq, List.map_flatMap]
  refine flatMap_eq (by simp [len]) fun i a b ha hb => ?_
  obtain ⟨y, -, k⟩ := mapM_get e i a ha
  obtain ⟨b', x⟩ := a
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans (List.getElem?_zip_eq_some.1 ha).1)
  cases b <;> cases x <;> simp only [Param.areas, reduceCtorEq] at k <;>
    simp [inOf, spanCells, encode, Function.comp_def, List.map_const']

theorem word_of_little {b : Bytes} (h : b.length = 8) : little b < 2 ^ 64 ∧ word (little b) = b := by
  match b, h with
  | [a, b, c, d, e, f, g, h], _ =>
    have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; have := e.isLt; have := f.isLt; have := g.isLt; have := h.isLt
    refine ⟨by simp only [little, List.foldr]; omega, ?_⟩
    simp only [word, little, List.foldr, List.range, List.range.loop, List.map, List.cons.injEq, and_true, Nat.shiftRight_eq_div_pow]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)

/-- What `Obeys` requires of a result. -/
def Answer (μ : Meaning) (m : Mem) (args : List Val) (r : Val × Mem) : Prop :=
  ∃ ins outs, Fills (μ.sig.inCells m args) ins ∧ μ.post ins outs ∧ μ.sig.outCells r.2 args r.1 = outs.map cells ∧
    (if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ r.1 = .int n else r.1 = .unset) ∧ r.2.size = m.size ∧ (∀ b, form r.2 b = form m b) ∧
    ∀ b o, r.2.cell b o = m.cell b o ∨ μ.sig.Writes args b o ∧ ∃ x, r.2.cell b o = .byte x

theorem answer {μ : Meaning} {m args ins} (total : μ.Total) (tidy : μ.sig.tidy = true) (fits : μ.sig.Fits m args true)
    (fill : Fills (μ.sig.inCells m args) ins) (pre : μ.pre ins) : ∃ r, Answer μ m args r := by
  obtain ⟨outs, len, post⟩ := total ins (fills_sizes fits fill) pre
  obtain ⟨la, l, e, ok, ap⟩ := fits
  obtain ⟨t1, t2, t3⟩ := targets_ok e (fun x hx => by
    simpa [Sig.tidy] using List.all_eq_true.1 tidy x.1 (List.of_mem_zip hx).1) ap
  have sz : ((μ.sig.params.zip args).flatMap targets).map (·.2) ++ (if μ.sig.status then [8] else []) = μ.sig.outSizes := by
    rw [t2, Sig.outSizes]; congr 1
    exact flatMap_eq (by simp [la]) fun i a b ha hb => by
      cases Option.some.inj (hb.symm.trans (List.getElem?_zip_eq_some.1 ha).1); rfl
  rw [← sz] at len
  obtain ⟨o1, o2, rfl, l1, l2⟩ := List.map_eq_append_iff.1 len
  obtain ⟨m', -, r, s, f, c⟩ := fill_targets _ o1 m l1 t1 fun t ht => by
    obtain ⟨a, ha, _, k⟩ := t3 t ht
    have := (Mem.ok_iff ..).1 (ok a ha).1
    simp only [widen, ite_true] at this
    rw [k.1]; omega
  have oc (v) : μ.sig.outCells m' args v = o1.map cells ++ if μ.sig.status then [(encode 8 v).getD []] else [] := by
    rw [← r, Sig.outCells, List.map_flatMap]; congr 2
    funext ⟨a, x⟩; cases a <;> cases x <;> simp [targets, spanCells]
  have wr : ∀ b o, m'.cell b o = m.cell b o ∨ μ.sig.Writes args b o ∧ ∃ x, m'.cell b o = .byte x := fun b o =>
    (c b o).imp_right fun ⟨⟨t, ht, k⟩, y⟩ => ⟨by
      obtain ⟨⟨a, x⟩, hz, ht⟩ := List.mem_flatMap.1 ht
      cases a <;> cases x <;> simp only [targets, List.not_mem_nil, List.mem_map] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      simp only [plus] at k
      exact ⟨_, _, _, _, _, _, _, s, hz, List.mem_append_left _ hs, k.1, k.2.1, by omega⟩, y⟩
  cases st : μ.sig.status <;> simp only [st, ite_true, Bool.false_eq_true, ite_false] at l2 oc
  · cases List.map_eq_nil_iff.1 l2
    exact ⟨(.unset, m'), ins, _, fill, post, by simp [oc], by simp [st], s, f, wr⟩
  · obtain ⟨b, rfl, hb⟩ := List.map_eq_singleton_iff.1 l2
    have := word_of_little hb
    exact ⟨(.int (little b), m'), ins, _, fill, post, by rw [oc, encode_word, this.2]; simp, by simpa [st] using this.1, s, f, wr⟩

/-- Total contracts, of which at most one applies to a call, are satisfied by some external functions. -/
theorem obeyed {R : String → Meaning → Prop} (h : ∀ f μ, R f μ → μ.Total ∧ μ.sig.tidy = true)
    (one : ∀ f μ μ' m m' args, R f μ → R f μ' → μ.sig.Fits m args true → μ'.sig.Fits m' args true → μ = μ') :
    Consistent R := by
  classical
  refine ⟨one, ?_⟩
  let A f args m r := ∃ μ, R f μ ∧ μ.sig.Fits m args true ∧ Answer μ m args r
  let B f args m l := ∃ μ s, R f μ ∧ μ.sig.Fits m args true ∧ (∃ ins, Fills (μ.sig.inCells m args) ins) ∧
    (∀ ins, Fills (μ.sig.inCells m args) ins → μ.seen ins = s) ∧ l = spelled s ++ μ.sig.touched m args
  refine ⟨fun f args m => if e : ∃ r, A f args m r then some e.choose else none,
    fun f args m => if e : ∃ l, B f args m l then e.choose else [], fun f μ r => ⟨fun m args fits ⟨ins, fill⟩ pre => ?_, fun m args s fits ex all => ?_⟩⟩
  · have e : ∃ x, A f args m x := let ⟨x, a⟩ := answer (h f μ r).1 (h f μ r).2 fits fill (pre ins fill); ⟨x, μ, r, fits, a⟩
    obtain ⟨μ', r', fits', a⟩ := e.choose_spec
    cases one f μ μ' m m args r r' fits fits'
    obtain ⟨i, o, a1, a2⟩ := a
    exact ⟨i, o, e.choose.1, e.choose.2, a1, by simp only [e, dite_true], a2⟩
  · have e : ∃ l, B f args m l := ⟨_, μ, s, r, fits, ex, all, rfl⟩
    obtain ⟨μ', s', r', fits', ⟨i, fi⟩, all', a⟩ := e.choose_spec
    cases one f μ μ' m m args r r' fits fits'
    simp only [e, dite_true, a, ← all i fi, ← all' i fi]

/-- The arguments of a valid call equal the constants of the signature. -/
theorem Sig.Fits.const {g : Sig} {m args w} (h : g.Fits m args w) {i : Nat} {v} (e : g.params[i]? = some (.const v)) : args[i]? = some (.int v) := by
  obtain ⟨len, l, e1, -⟩ := h
  have lt : i < args.length := len ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨y, -, k⟩ := mapM_get e1 i (.const v, args[i]) (List.getElem?_zip_eq_some.2 ⟨e, by simp⟩)
  rw [List.getElem?_eq_getElem lt]
  generalize args[i] = x at k
  cases x <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some] at k
  rw [k.1]

/-! ## Routines have results -/

open Isa in
def packed : List Bytes → List W
  | [] => []
  | b :: r => (List.range ((b.length + 7) / 8)).map (fun j => BitVec.ofNat 64 (little ((b.drop (8 * j)).take 8))) ++ packed r

theorem little_byte : ∀ (b : Bytes) (k : Nat), BitVec.ofNat 8 (little b >>> (8 * k)) = b.getD k 0
  | [], k => by simp [little]
  | x :: r, 0 => by apply BitVec.eq_of_toNat_eq; have := x.isLt; simp [little]; omega
  | x :: r, k + 1 => by
    have := x.isLt
    rw [List.getD_cons_succ, ← little_byte r k, Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]
    congr 2; simp only [little, List.foldr, Nat.shiftRight_eq_div_pow]; omega

theorem little_lt : ∀ b : Bytes, little b < 256 ^ b.length
  | [] => by simp [little]
  | x :: r => by have := little_lt r; have := x.isLt; simp only [little, List.foldr, List.length_cons, Nat.pow_succ] at *; omega

theorem cut_packed : ∀ (l : List Bytes) (x), cut (l.map (·.length)) (packed l ++ x) = l
  | [], _ => rfl
  | b :: r, x => by
    rw [List.map_cons, cut, packed, List.append_assoc, List.drop_left' (by simp), cut_packed r]
    congr 1
    refine List.ext_getElem (by simp [Isa.bytesOf]) fun i h1 h2 => ?_
    have lt : i / 8 < (b.length + 7) / 8 := by omega
    have : little ((b.drop (8 * (i / 8))).take 8) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (little_lt _) (Nat.pow_le_pow_right (n := 256) (j := 8) (by decide) (by simp; omega))
    simp only [Isa.bytesOf, List.getElem_map, List.getElem_range, Isa.Core.byteOf, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using lt)]
    simp only [List.getElem?_map, List.getElem?_range lt, Option.map_some, List.getD_eq_getElem?_getD, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, little_byte]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 8 * (i / 8) + i % 8 = i by omega]; simp [h2]

theorem length_packed : ∀ l : List Bytes, (packed l).length = ((l.map (·.length)).map fun n => (n + 7) / 8).sum
  | [] => rfl
  | _ :: r => by simp [packed, length_packed r]

theorem sizes_cut : ∀ (l : List Nat) (y), (cut l y).map (·.length) = l
  | [], _ => rfl
  | _ :: r, _ => by simp [cut, sizes_cut r, Isa.bytesOf]

open Isa.Witness in
/-- A test under which the calling conditions of `Acts` are satisfiable for all inputs. -/
def Sig.real (g : Sig) (p : Isa.Core.Program) : Bool :=
  realizable p (g.contract p.data.length 0) && Real.low p (g.contract p.data.length 0) && Nat.beq (g.inSizes.map fun n => (n + 7) / 8).sum g.size

theorem Sig.callable {g : Sig} {p} (f : String) (real : g.real p = true) : Callable p f g := fun entry _ => by
  simp only [Sig.real, Bool.and_eq_true] at real
  obtain ⟨env, β, ld, lay, lo, st⟩ := Real.met (c := g.contract p.data.length entry) real.1.1 real.1.2
  exact ⟨env, β, ld, lay, lo, fun x _ => st x⟩

theorem Acts.total {p f μ} (h : Acts p f μ) (real : μ.sig.real p = true) : μ.Total := fun ins len pre => by
  obtain ⟨entry, -, h⟩ := h
  simp only [Sig.real, Bool.and_eq_true, Nat.beq_eq] at real
  obtain ⟨env, β, ld, lay, lo, st⟩ := Real.met (c := μ.sig.contract p.data.length entry) real.1.1 real.1.2
  obtain ⟨T, h⟩ := h env ld
  obtain ⟨s, hs⟩ := st (packed ins)
  have e : cut μ.sig.inSizes (μ.sig.words (packed ins)) = ins := by
    have : μ.sig.words (packed ins) = packed ins ++ [] := by
      rw [Sig.words, ← real.2, ← len, ← length_packed, List.append_nil]
      exact List.ext_getElem (by simp) fun i _ h => by simp [h]
    rw [this, ← len, cut_packed]
  obtain ⟨_, y, -, -, post, -⟩ := h β _ s (fun _ _ => 0) lay lo hs (by simpa only [e] using pre)
  exact ⟨_, sizes_cut _ y, by simpa only [e] using post⟩

theorem memcmp_total (n) : (memcmp n).Total := fun i _ _ => by
  by_cases e : i[0]! = i[1]!
  · exact ⟨[word 0], rfl, iff_of_true (by decide) e⟩
  · exact ⟨[word 1], rfl, iff_of_false (by decide) e⟩

theorem spoil_total (n) : (spoil n).Total := fun _ _ _ => ⟨[], by unfold spoil; split <;> rfl, trivial⟩

theorem readied_total {a s P C} (h : (readies a s P C).Total) : (readied P C).Total := fun i len pre => by
  obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 len
  obtain ⟨o, lo, post⟩ := h [word 0, word 0, x] (by simp only [List.map, hx]; rfl) pre
  obtain ⟨y, _, rfl, hy, -⟩ := List.map_eq_cons_iff.1 (show o.map (·.length) = 1024 :: [8] from lo)
  exact ⟨[y], congrArg ([·]) hy, post.1⟩

/-! ## Functions in C can be called -/

theorem List.mapM_congr_left' {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a (by simp), mapM_congr_left' fun x hx => h x (by simp [hx])]

/-- Words, constants and buffers whose inputs lie inside and do not overlap. -/
def callable : Param → Bool
  | .buffer n a i _ _ _ => Nat.blt 0 a && i.all (fun s => Nat.ble s.1 s.2 && Nat.ble s.2 n) && spansApart i
  | .pointers .. => false
  | _ => true

def inSize : Param → List Nat
  | .word _ => [8]
  | .buffer _ _ l _ _ _ => l.map fun s => s.2 - s.1
  | .pointers _ _ l _ _ n s => (l.map fun s => s.2 - s.1) ++ List.replicate n (s.2 - s.1)
  | _ => []

theorem form_ok {m m' : Mem} {p : Ptr} {n al} (h : form m' p.blk = form m p.blk) : m'.ok p n al = m.ok p n al ∧ m'.room p n al = m.room p n al := by
  simp only [form] at h
  have : m'.ok p n al = m.ok p n al := by
    unfold Mem.ok; cases a : m'[p.blk]? <;> cases b : m[p.blk]? <;> simp_all [Block.aligned]
  refine ⟨this, ?_⟩
  unfold Mem.room; rw [this]; cases a : m'[p.blk]? <;> cases b : m[p.blk]? <;> simp_all

theorem laid (m0 : Mem) : ∀ (l : List Param) (ins : List Bytes), l.all callable = true → ins.map (·.length) = l.flatMap inSize →
    ∃ (m : Mem) (args : List Val) (A : List (List Area)), args.length = l.length ∧ m0.size ≤ m.size ∧ (∀ b, b < m0.size → m[b]? = m0[b]?) ∧
      (∀ b o, m0.size ≤ b → plainCell (m.cell b o)) ∧ (l.zip args).mapM (fun x => x.1.areas m x.2) = some A ∧
      (∀ a ∈ A.flatten, m0.size ≤ a.at'.blk ∧ a.at'.blk < m.size ∧ m.room a.at' a.size a.align = true) ∧
      A.flatten.Pairwise (fun a b => a.at'.blk ≠ b.at'.blk) ∧ (l.zip args).flatMap (inOf m) = ins.map cells ∧
      ∀ x ∈ l.zip args, ∀ p, x.2 = .ptr p → m0.size ≤ p.blk ∧ p.blk < m.size
  | [], ins, _, len => ⟨m0, [], [], rfl, Nat.le_refl _, fun _ _ => rfl, fun b o h => .inl (by simp [Mem.cell, Array.getElem?_eq_none h]),
      rfl, by simp, by simp, by simpa using len, by simp⟩
  | a :: l, ins, ok, len => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨i1, i2, rfl, l1, l2⟩ := List.map_eq_append_iff.1 (List.flatMap_cons ▸ len)
    obtain ⟨m, args, A, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := laid m0 l i2 ok.2 l2
    cases a with
    | pointers => cases ok.1
    | const v =>
      cases List.map_eq_nil_iff.1 l1
      exact ⟨m, .int v :: args, [] :: A, by simp [h1], h2, h3, h4, by rw [List.zip_cons_cons, List.mapM_cons, h5]; simp [Param.areas], h6, h7, by simpa [inOf] using h8,
        by simpa using h9⟩
    | word pub =>
      obtain ⟨b, rfl, hb⟩ := List.map_eq_singleton_iff.1 l1
      have := word_of_little hb
      exact ⟨m, .int (little b) :: args, [] :: A, by simp [h1], h2, h3, h4, by rw [List.zip_cons_cons, List.mapM_cons, h5]; simp [Param.areas, this.1], h6, h7,
        by simp only [List.zip_cons_cons, List.flatMap_cons, inOf, encode_word, this.2, h8]; simp, by simpa using h9⟩
    | buffer n al i o j pub =>
      have c := ok.1
      simp only [callable, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at c
      let p : Ptr := ⟨m.size, 0, n, 0⟩
      let m1 : Mem := m.push ⟨.replicate n .unset, true, al, none, 0⟩
      obtain ⟨m2, pa, r, sz, fm, ce⟩ := fill_targets (i.map fun s => (plus p s.1, s.2 - s.1)) i1 m1 (by simpa [inSize, Function.comp_def] using l1)
        (spans_pairwise p c.2 fun s hs => (c.1.2 s hs).1) fun t ht => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
          have := c.1.2 s hs
          simp only [plus, p, m1, Mem.extent_push, ite_true, Array.size_replicate]; omega
      have old : ∀ b o, b < m.size → m2.cell b o = m.cell b o := fun b o hb => by
        rcases ce b o with e | ⟨⟨t, ht, e, _⟩, _⟩
        · rw [e, Mem.cell_push, ite_eq_right (by omega)]
        · obtain ⟨s, _, rfl⟩ := List.mem_map.1 ht; simp only [plus, p] at e; omega
      have oldf : ∀ b, b < m.size → form m2 b = form m b := fun b hb => by
        rw [fm]; simp only [form, m1, Array.getElem?_push, ite_eq_right (show b ≠ m.size by omega)]
      have same : ∀ x ∈ l.zip args, x.1.areas m2 x.2 = x.1.areas m x.2 ∧ inOf m2 x = inOf m x := fun ⟨a, x⟩ hx => by
        have := List.all_eq_true.1 ok.2 a (List.of_mem_zip hx).1
        cases a <;> cases x <;> first | exact ⟨rfl, rfl⟩ | cases this | skip
        refine ⟨rfl, List.map_congr_left fun s _ => List.map_congr_left fun k _ => old _ _ (h9 _ hx _ rfl).2⟩
      have s2 : m2.size = m.size + 1 := by simp [sz, m1]
      refine ⟨m2, .ptr p :: args, [⟨p, n, al, !(o ++ j).isEmpty⟩] :: A, by simp [h1], by omega, fun b hb => ?_, fun b k hb => ?_, ?_,
        fun a ha => ?_, ?_, ?_, fun x hx q e => ?_⟩
      · rw [← h3 b hb]
        have f := oldf b (by omega)
        have lt : b < m.size := by omega
        have lt2 : b < m2.size := by omega
        simp only [form, Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at f ⊢
        have : m2[b].cells = m[b].cells := Array.ext_getElem? fun k => by
          have := old b k lt
          simp only [Mem.cell, Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt2, Option.bind_some] at this
          by_cases q : k < m[b].cells.size
          · simpa [q, f.1 ▸ q] using this
          · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
        have w : m2[b].past = m[b].past := by
          simpa only [m1, Array.getElem?_push, ite_eq_right (show b ≠ m.size by omega), Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt2,
            Option.map_some, Option.some.injEq] using pa b
        cases e1 : m2[b]; cases e2 : m[b]; simp_all
      · rcases ce b k with e | ⟨_, x, e⟩
        · rw [e, Mem.cell_push]; split
          · refine .inl ?_; simp only [Array.getElem?_replicate]; split <;> rfl
          · exact h4 b k hb
        · exact .inr ⟨x, e⟩
      · rw [List.zip_cons_cons, List.mapM_cons, List.mapM_congr_left' fun x hx => (same x hx).1, h5]; rfl
      · rcases List.mem_cons.1 ha with rfl | ha
        · refine ⟨h2, by simp only [p]; omega, (form_ok (fm _)).2.trans ?_⟩
          simp [Mem.room, Mem.ok, p, m1, Block.aligned]
        · exact ⟨(h6 a ha).1, by have := (h6 a ha).2.1; omega, (form_ok (oldf _ (h6 a ha).2.1)).2.trans (h6 a ha).2.2⟩
      · exact List.pairwise_cons.2 ⟨fun b hb => by have := (h6 b hb).2.1; simp only [p]; omega, h7⟩
      · rw [List.zip_cons_cons, List.flatMap_cons, List.map_append, ← h8, ← r, flatMap_eq (F := inOf m2) (G := inOf m) (r := l.zip args) rfl fun _ x y hx hy =>
          (Option.some.inj (hx.symm.trans hy)) ▸ (same x (List.mem_of_getElem? hx)).2]
        simp [inOf, spanCells]
      · rcases List.mem_cons.1 hx with rfl | hx
        · cases e; exact ⟨h2, by simp only [p]; omega⟩
        · have := h9 x hx q e; omega

/-- Any inputs can be passed to a function with such a signature. -/
theorem can_call (P : Program) {g : Sig} (ok : g.params.all callable = true) {ins : List Bytes}
    (len : ins.map (·.length) = g.inSizes) : ∃ m args, P.Loaded m ∧ g.Fits m args ∧ g.Plain m args ∧ g.inCells m args = ins.map cells := by
  let m0 : Mem := (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none, 0⟩ : Block)).toArray
  obtain ⟨m, args, A, h1, -, h3, h4, h5, h6, h7, h8, h9⟩ := laid m0 g.params ins ok (len.trans (by
    rw [Sig.inSizes]; congr; funext a; cases a <;> rfl))
  refine ⟨m, args, fun k d e => ?_, ⟨h1, A, h5, fun a ha => ⟨((Mem.room_iff ..).1 (h6 a ha).2.2).1, fun _ => (h6 a ha).2.2⟩,
    h7.imp fun h _ => by simp [Ptr.apart, h]⟩, fun _ _ _ _ _ _ p hp k _ => h4 _ _ (h9 _ hp p rfl).1, h8⟩
  rw [h3 k (by simpa [m0] using (List.getElem?_eq_some_iff.1 e).1)]; simp [m0, e]

end PQ
