import NistP.Small.Extra.Laid
import NistP.Small.Extra.Text
import NistP.Small.Extra.Decompress
/-! # One call on storage of the caller -/
namespace NistP.Small.Extra
open Isa (W Fn Calls)
open NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Across
open NistP.SmallBase.Trace Expect
open NistP.SmallBase.Words.Modulus (Gives)

def Lies (m : Mem) (p : Ptr) (b : Bytes) : Prop := ∀ i (h : i < b.length), m.cell p.blk (p.off + i) = .byte b[i]
def Within (p : Ptr) (n b o : ℕ) : Prop := b = p.blk ∧ p.off ≤ o ∧ o < p.off + n
def Stored (m : Mem) (p : Ptr) (n : ℕ) (x : List W) : Prop := m.room p (8 * n) 8 = true ∧ x.length = n ∧ Words m p 8 x

/-- The objects of a call: a curve with the words xc, an extra with xe, a work area that its pointer spans exactly, n bytes for the output, and the input.
No two overlap, all hold bytes throughout, and all but the input may be written. -/
structure Scene (P : Program) (m : Mem) (c e w o i : Ptr) (xc xe : List W) (n : ℕ) (input : Bytes) : Prop where
  loaded : P.Loaded m
  curve : Stored m c curveWords xc
  extra : Stored m e xe.length xe
  work : w.lo = w.off ∧ w.hi = w.off + 8 * workWords ∧ ∃ xw, Stored m w workWords xw
  out : m.room o n 1 = true ∧ ∃ old : Bytes, old.length = n ∧ Lies m o old
  inp : m.ok i input.length 1 = true ∧ Lies m i input
  apart : [(o, n), (c, 8 * curveWords), (e, 8 * xe.length), (w, 8 * workWords), (i, input.length)].Pairwise fun a b => a.1.apart a.2 b.1 b.2 = true

/-- Curve and extra hold the words of l. -/
def Laid (l : List Lay) (xc xe : List W) : Prop := ∀ e ∈ l, ∀ j < e.words.length, (xc ++ xe).getD (curveWords * (e.x - 1) + e.at' + j) 0 = .ofNat 64 (e.words.getD j 0)

/-- Only output and work area have changed, and the first bytes of the output are shown with the status. -/
def After (m : Mem) (w o : Ptr) (n : ℕ) (Q : List (List ℕ) → Prop) (v : Val) (m' : Mem) : Prop :=
  m'.size = m.size ∧ Frame m m' (fun b k => Within o n b k ∨ Within w (8 * workWords) b k) ∧ (∃ xw, Stored m' w workWords xw) ∧
    ∃ (status k : ℕ) (out : Bytes), v = .int status ∧ out.length = n ∧ Lies m' o out ∧ Q ([status] :: shown (out.take k))

def asWords (b : Bytes) : List W := b.map fun x => .ofNat 64 x.toNat
variable {m m' : Mem} {p : Ptr}

theorem aligned_one {b o} (h : b < m.size) : m.aligned b o 1 = true := by
  simp only [Mem.aligned, Array.getElem?_eq_getElem h, Option.map_some, Option.getD_some, Block.aligned]; split <;> simp [Nat.mod_one]
theorem Lies.words {b} (h : Lies m p b) : Words m p 1 (asWords b) := fun i w e => by
  simp only [asWords, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨x, e, rfl⟩ := e
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have := b[i].toNat_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, fun k hk => by obtain rfl : k = 0 := by omega
                                  simpa using h i l⟩
theorem lies_of {x : List W} (h : Words m p 1 x) : Lies m p (x.map fun w => .ofNat w.toNat) ∧ ∀ w ∈ x, w.toNat < 256 :=
  ⟨fun i l => by
    have l : i < x.length := by simpa using l
    simpa using (h i _ (List.getElem?_eq_getElem l)).2 0 one_pos, fun w hw => by obtain ⟨i, l, rfl⟩ := List.getElem_of_mem hw; simpa using (h i _ (List.getElem?_eq_getElem l)).1⟩
theorem Words.same {x : List W} (h : Words m p 8 x) (h' : Words m' p 8 x) {b o} (k : Within p (8 * x.length) b o) : m'.cell b o = m.cell b o := by
  obtain ⟨rfl, k1, k2⟩ := k
  have l : (o - p.off) / 8 < x.length := by omega
  have a := (h _ _ (List.getElem?_eq_getElem l)).2 ((o - p.off) % 8) (by omega)
  have b := (h' _ _ (List.getElem?_eq_getElem l)).2 ((o - p.off) % 8) (by omega)
  rw [show p.off + 8 * ((o - p.off) / 8) + (o - p.off) % 8 = o by omega] at a b
  rw [a, b]

variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

omit rt in
theorem shows_bytes {k status} {y : List W} {out} (h : Shows X (status :: y) (byteWant k) out) (l : k ≤ y.length) (b : ∀ w ∈ y.take k, w.toNat < 256) :
    out = [status.toNat] :: (y.take k).map ([·.toNat]) := by
  obtain ⟨_, _ | ⟨h0, h1⟩, rfl⟩ := h
  rw [List.map_cons, show _ = [status.toNat] from h0.trans (by simp [Small.words, number])]
  congr 1
  have n := h1.length_eq
  refine List.ext_getElem (by simp at n ⊢; omega) fun i a c => ?_
  have i1 : i < k := by simp at c; omega
  have := h1.get (i := i) (by simpa using i1) (by simpa using a)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, Arg.Holds, Nat.add_comm 1 i, List.getD_cons_succ] at this ⊢
  have lt := b _ (List.getElem_mem (show i < (y.take k).length by simp; omega))
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp only [List.getElem_take, Option.getD_some] at lt ⊢
  congr 1; omega

omit rt in
theorem on_path {E : List W} {π ks} (l : π.length ≤ E.length) (oc : Outcomes ks π) (s1 : Shows X (E.take π.length) (testsWant π.length) ks) : ∀ y ∈ E.zip π, (y.1 ≠ 0 ↔ y.2 = true) := fun q hq => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  simp only [List.length_zip, lt_min_iff] at hi
  obtain ⟨vs, v1, rfl⟩ := s1
  have lv : vs.length = π.length := by simpa [testsWant] using v1.length_eq.symm
  have a1 := v1.get (i := i) (by simpa [testsWant] using hi.2) (lv ▸ hi.2)
  obtain ⟨v, a2, a3⟩ := oc.get (i := i) (by simpa [lv] using hi.2) hi.2
  simp only [testsWant, List.get_eq_getElem, List.getElem_map, List.getElem_range, Arg.Holds, Format.has, if_true, Small.words, List.map, number, mul_zero, add_zero] at a1 a2 a3
  rw [a1] at a2
  simp only [List.getElem_zip, ← a3, ← List.cons.inj a2 |>.1]
  simp [hi.1, hi.2, BitVec.toNat_eq]
omit rt in
theorem nodesFrom_length : ∀ k i, (nodesFrom i k).length = k
  | 0, _ => rfl
  | k + 1, i => by simp [nodesFrom, nodesFrom_length k]

/-- On the paths, in a world F, each in a context of its own -/
theorem turn_ways {R : C.S} {P Y sums A} {F : Calls} {E : Trees} {given n more lays} {u : Sum} (t : ∀ i x, F.pre i x) (hs : ∀ u ∈ sums, Sum.Holds P Y F u)
    (c : ∀ π ∈ (E.bt A false).paths, ∃ c : Small.Ctx, c.Valid A D X R F ∧ ∃ outs b, Walked P rules sums u π outs b ∧ Reaches c given b.base b.rev (turnAims n more lays (E.bt A false) π outs))
    {ι} {Q : List (List ℕ) → Prop} (H : ∀ ι', (∀ i < rawBase, ι' i = ι i) → ∃ out, (E.tree false (real C.p (ideal C R) ι')).Holds (ideal C R) out ∧ Q out)
    {m args v} (ld : P.Loaded m) (I : Sym.Ins m u.objs u.params args v)
    (pw : (u.params.zip args).Pairwise (PairOk u)) (giv : ∀ g ∈ given, g.Holds X ι v) :
    ∃ o out j, Edge.Call P Y u.name args m (u.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (byteWant j) out ∧ Q out ∧
      ∃ σ : ℕ → W, (∀ i < v.length, σ i = v.getD i 0) ∧ (o.drop n).take (curveWords + more) = (overlaid n more lays).map (·.eval σ) := by
  rw [E.bt_paths] at c
  let ι0 (i : ℕ) := if i < rawBase then ι i else [0]
  have cp (ι' : ℕ → List ℕ) (e : ∀ i < rawBase, ι' i = ι i) : cap (real C.p (ideal C R) ι') = real C.p (ideal C R) ι0 := by
    simp only [cap, real, ι0]; congr 1; funext i; split <;> simp [*]
  obtain ⟨out, t0, q⟩ := H ι0 fun i hi => if_pos hi
  obtain ⟨π, hπ, ks, oc, t1, t2⟩ := holds_along t0
  rw [← paths_map (g := fun _ => ()), E.to_unit] at hπ
  obtain ⟨_, V, outs, b, e1, e2⟩ := c π hπ
  have St := fine_sats (F := F) e1.fine outs v
  have hw := Fn.nodes_in F (Bld.fn b outs) v
  obtain ⟨v1, a1⟩ := e2 _ (.head _)
  obtain ⟨v2, a2⟩ := e2 _ (.tail _ (.head _))
  have lt : π.length < outs.length := let ⟨_, _, z⟩ := a1; Nat.blt_eq.mp (Bool.and_eq_true_iff.1 z).1
  have keep : stays n more lays (outs.drop π.length) = true := let ⟨_, _, z⟩ := a2; (Bool.and_eq_true_iff.1 z).1
  have s1 := gives_sound (V.but v1) St hw giv a1 (fun _ z => (Bool.and_eq_true_iff.1 z).2) (E.expected_natural false π) (x := fun x e => by
      obtain ⟨n, v, e1, e2, e3⟩ := BT.along_of e
      exact ⟨_, by simp only [Trees.expected, Bool.not_false, E.tests, e1, lower, e2], e3⟩)
    (fun ι' e => by simp only [Trees.expected, cp ι' e]; exact E.lower_real basic.toBasic _ _ _ _ _ ((E.tests _ π).symm ▸ t1)) (by simp)
  have s2 := gives_sound (V.but v2) St hw giv a2 (fun _ z => (Bool.and_eq_true_iff.1 z).2) (E.expected_natural true π) E.expects
    (fun ι' e => by simp only [Trees.expected, cp ι' e]; exact E.lower_real basic.toBasic _ _ _ _ _ t2) (by simp)
  have call := e1.follows t rules_ok hs m args v ld I pw
  have ev : (Bld.fn b outs).eval F v = outs.map (·.eval ((Bld.fn b outs).nodes F.fn v)) := rfl
  have on : ∀ y ∈ ((Bld.fn b outs).eval F v).zip π, (y.1 ≠ 0 ↔ y.2 = true) := on_path (by simpa [ev] using lt.le) oc (by rwa [ev, ← List.map_take])
  have len : v.length = b.base := by
    obtain ⟨_, _, _, w1, w2, fine⟩ := e1
    obtain ⟨_, -, ex, -⟩ := whole_sound (pathEnv_ok t rules_ok hs) rfl rfl w1 (closeOut_some w2 fine).2.1 (fine_finish fine) ld I pw
    rw [← ex, List.length_map, nodesFrom_length]
  have rs : (results π.length outs).map (·.eval ((Bld.fn b outs).nodes F.fn v)) = (((Bld.fn b outs).eval F v).drop π.length).getLastD 0 :: (((Bld.fn b outs).eval F v).drop π.length).dropLast := by
    simp only [ev, results, List.map_cons, List.map_dropLast, List.map_drop, List.getLastD_eq_getLast?, List.getLast?_drop, List.length_map, if_neg lt.not_ge, List.getLast?_map]
    cases outs.getLast? <;> rfl
  refine ⟨_, out, _, call on, rs ▸ s2, q, (Bld.fn b outs).nodes F.fn v, fun i hi => hw i (hi.trans_eq len), ?_⟩
  rw [Fn.eval, show (Bld.fn b outs).outs = outs from rfl, ← List.map_drop, ← List.map_drop, ← List.map_take, sameNodes_iff.1 keep]

/-- On the paths, in a world F -/
theorem turn_paths {R : C.S} {P Y sums A} {F : Calls} {c : Small.Ctx} {E : Trees} {given n more lays} {u : Sum} (t : ∀ i x, F.pre i x) (hs : ∀ u ∈ sums, Sum.Holds P Y F u) (V : c.Valid A D X R F)
    (c : Reached P rules sums u (E.bt A false).paths c given (turnAims n more lays (E.bt A false)))
    {ι} {Q : List (List ℕ) → Prop} (H : ∀ ι', (∀ i < rawBase, ι' i = ι i) → ∃ out, (E.tree false (real C.p (ideal C R) ι')).Holds (ideal C R) out ∧ Q out)
    {m args v} (ld : P.Loaded m) (I : Sym.Ins m u.objs u.params args v)
    (pw : (u.params.zip args).Pairwise (PairOk u)) (giv : ∀ g ∈ given, g.Holds X ι v) :
    ∃ o out j, Edge.Call P Y u.name args m (u.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (byteWant j) out ∧ Q out ∧
      ∃ σ : ℕ → W, (∀ i < v.length, σ i = v.getD i 0) ∧ (o.drop n).take (curveWords + more) = (overlaid n more lays).map (·.eval σ) :=
  turn_ways t hs (fun π h => ⟨_, V, c π h⟩) H ld I pw giv

/-- If the checks on paths pass, the caller that lays the words answers as the tree says. -/
theorem turn_covered {R : C.S} {P T aids jobs lanes le r A} {K : Key} {means inl laws known late} {E : Trees} {given runs n more lays} {u : Sum} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Text.Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : E.bt A false = late) (h : ready D P K runs r = true)
    (c : Covered inl P rules (taken true (jobs.map (·.sum) ++ outsides D runs r)) u late.paths (context A le means laws (keyed (infos D runs r)) known) given (turnAims n more lays late))
    {ι} {Q : List (List ℕ) → Prop} (H : ∀ ι', (∀ i < rawBase, ι' i = ι i) → ∃ out, (E.tree false (real C.p (ideal C R) ι')).Holds (ideal C R) out ∧ Q out)
    {Y f J control} (O : Obeying runs Y C D R X f J control) {m args v} (ld : P.Loaded m) (I : Sym.Ins m u.objs u.params args v)
    (pw : (u.params.zip args).Pairwise (PairOk u)) (giv : ∀ g ∈ given, g.Holds (Seam.flat X D.form.limbs) ι v) :
    ∃ o out j, Edge.Call P Y u.name args m (u.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (byteWant j) out ∧ Q out ∧
      ∃ σ : ℕ → W, (∀ i < v.length, σ i = v.getD i 0) ∧ (o.drop n).take (curveWords + more) = (overlaid n more lays).map (·.eval σ) := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨fr, k⟩, low⟩ := h
  subst k e
  rw [← D.consts_key] at S
  obtain ⟨extra, mo, c⟩ := c
  obtain ⟨F, t, G', GT, GA, hs, op⟩ := world hr.symm U wf fr O
  have V := L.valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D runs _)) S rfl hl G' (hb F GT GA) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := List.all_eq_true.1 low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O.1 _ hi).1.2 x).1, ((O.1 _ hi).1.2 x).2, ev x⟩⟩
  replace V := V.also (L.inlines G') mo
  obtain ⟨o, out, j, a, b, z⟩ := turn_paths t (fun u hu => hs u (List.mem_filter.1 hu).1) V c H ld I pw giv
  exact ⟨o, out, j, a, (shows_flat (by simp [byteWant, lowArg])).1 b, z⟩

omit rt in
theorem Scene.holds {P c e w o i xc xe n input lays} (S : Scene P m c e w o i xc xe n input) (fit : layable xe.length lays = true) (L : Laid lays xc xe) :
    ∀ l ∈ lays, l.Holds #[.ptr o, .ptr c, .ptr e, .ptr w, .ptr i] m := fun l hl => by
  have f := List.all_eq_true.1 fit l hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at f
  have one {p k} {x : List W} (s : Stored m p k x) (b : l.at' + l.words.length ≤ k) (q : ∀ j < l.words.length, x.getD (l.at' + j) 0 = .ofNat 64 (l.words.getD j 0)) (small : 8 * l.at' < 2 ^ 63) :
      p.lo ≤ p.off ∧ m.room { p with off := p.off + 8 * l.at' } (8 * l.words.length) 1 = true ∧ 8 * l.at' < 2 ^ 63 ∧ ∀ j < l.words.length, Has m p.blk (p.off + 8 * (l.at' + j)) 8 (l.words.getD j 0) := by
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := ((Mem.room_iff ..).1 s.1).imp_left (Mem.ok_iff ..).1
    refine ⟨a2, (Mem.room_iff ..).2 ⟨(Mem.ok_iff ..).2 ⟨a1, by dsimp only; omega, by dsimp only; omega, a4, aligned_one a1⟩, a6⟩, small, fun j hj => ?_⟩
    have lt : l.at' + j < x.length := by rw [s.2.1]; omega
    have := s.2.2 _ _ (List.getElem?_eq_getElem lt)
    rwa [show x[l.at' + j] = _ by simpa [List.getD_eq_getElem?_getD, lt] using q j hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [List.getD_eq_getElem?_getD, hj] using f.2 _ (List.getElem_mem hj)),
      show l.words[j]?.getD 0 = l.words.getD j 0 from List.getD_eq_getElem?_getD.symm] at this
  rcases f.1 with ⟨⟨x, b⟩, small⟩ | ⟨⟨x, b⟩, small⟩
  · exact ⟨c, by rw [x]; rfl, one S.curve b (fun j hj => by
      have := L l hl j hj
      rwa [x, Nat.sub_self, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by rw [S.curve.2.1]; omega)] at this) small⟩
  · exact ⟨e, by rw [x]; rfl, one S.extra b (fun j hj => by
      have := L l hl j hj
      rwa [x, List.getD_append_right _ _ _ _ (by rw [S.curve.2.1]; omega), S.curve.2.1, show curveWords * (2 - 1) + l.at' + j - curveWords = l.at' + j by omega] at this) small⟩

omit rt in
theorem overlaid_eval {xc xe : List W} {n} {σ : ℕ → W} (lc : xc.length = curveWords) (h : ∀ k < curveWords + xe.length, σ (n + k) = (xc ++ xe).getD k 0) :
    ∀ l, layable xe.length l = true → Laid l xc xe → (overlaid n xe.length l).map (·.eval σ) = xc ++ xe
  | [], _, _ => List.ext_getElem (by simp [overlaid, lc]) fun k a b => by
    simpa [overlaid, Isa.Atom.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b] using h k (by simpa [lc] using b)
  | e :: r, fit, L => by
    simp only [layable, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
    have b : e.place + e.words.length ≤ (xc ++ xe).length := by
      rw [List.length_append, lc, Lay.place]; rcases fit.1.1 with ⟨⟨x, b⟩, -⟩ | ⟨⟨x, b⟩, -⟩ <;> simp only [x, Nat.sub_self, Nat.mul_zero, Nat.add_one_sub_one, Nat.mul_one] <;> omega
    simp only [overlaid, List.map_append, List.map_take, List.map_drop, overlaid_eval lc h r fit.2 fun x hx => L x (.tail _ hx)]
    suffices mid : (e.words.map fun w => Isa.Atom.c (.ofNat 64 w)).map (·.eval σ) = ((xc ++ xe).drop e.place).take e.words.length by
      rw [mid, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    refine List.ext_getElem (by rw [List.length_take, List.length_drop, List.length_map, List.length_map]; omega) fun j a c => ?_
    have j1 : j < e.words.length := by simpa using a
    have : (xc ++ xe).getD (e.place + j) 0 = _ := L e (.head _) j j1
    rw [List.getD_eq_getElem _ _ (show e.place + j < _ by omega), List.getD_eq_getElem _ _ j1] at this
    simpa [Isa.Atom.eval] using this.symm

omit rt in
/-- What holds of the caller that lays the words holds of the function that it calls. -/
theorem inverted' {P Y c e w o i xc xe n input lays name f F g code xs Q} (S : Scene P m c e w o i xc xe n input) (fit : layable xe.length lays = true) (L : Laid lays xc xe)
    (eg : P.funcs.lookup name = some ⟨5, 5, laying lays g (.ret (.call (.fn f) code))⟩) (ef : P.funcs.lookup f = some F) (dat : ∀ i e, lays[i]? = some e → P.data[g + i]? = some e.datum)
    (args : Wps P Y code #[.ptr o, .ptr c, .ptr e, .ptr w, .ptr i] m (fun l u k => l = xs ∧ u = #[.ptr o, .ptr c, .ptr e, .ptr w, .ptr i] ∧ k = m) fun _ _ _ => False)
    (h : let u := turnSum name n xe.length input.length; ∀ a v, Sym.Ins m u.objs u.params a v → (u.params.zip a).Pairwise (PairOk u) → v.drop (n + curveWords + xe.length + workWords) = asWords input → (v.drop n).take curveWords = xc →
      ∃ r out j, Edge.Call P Y name a m (u.Gives m a r) ∧ Shows X (r.getLastD 0 :: r.dropLast) (byteWant j) out ∧ (j ≤ n ∧ Q out) ∧
        ∃ σ : ℕ → W, (∀ i < v.length, σ i = v.getD i 0) ∧ (r.drop n).take (curveWords + xe.length) = (overlaid n xe.length lays).map (·.eval σ)) :
    Edge.Call P Y f xs m (After m w o n Q) := by
  obtain ⟨w1, w2, xw, sw⟩ := S.work
  obtain ⟨ro, old, lo, so⟩ := S.out
  have ap := S.apart
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.Pairwise.nil] at ap
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6, p7⟩, ⟨p8, p9⟩, p10⟩ := ap
  have r {p k al} (h : m.room p k al = true) := (Mem.room_iff ..).1 h
  have wl (b : Bytes) : (asWords b).length = b.length := List.length_map _
  obtain ⟨res, out, j, ⟨v, m', ran, sz, fr, y, rfl, I, st, rfl⟩, sh, ⟨jn, q⟩, σ, σv, keep⟩ := h [.ptr o, .ptr c, .ptr e, .ptr w, .ptr i] (asWords old ++ (xc ++ (xe ++ (xw ++ (asWords input ++ [])))))
    ⟨_, _, _, _, rfl, rfl, (r ro).1, fun _ => (r ro).2, fun _ => rfl, by simp [wl, lo, Sym.width], so.words, rfl,
      _, _, _, _, rfl, rfl, (r S.curve.1).1, fun _ => (r S.curve.1).2, fun _ => rfl, by simp [S.curve.2.1, Sym.width], S.curve.2.2, rfl,
      _, _, _, _, rfl, rfl, (r S.extra.1).1, fun _ => (r S.extra.1).2, fun _ => rfl, by simp [Sym.width], S.extra.2.2, rfl,
      _, _, _, _, rfl, rfl, (r sw.1).1, fun _ => (r sw.1).2, fun _ => rfl, by simp [sw.2.1, Sym.width], sw.2.2, rfl,
      _, _, _, _, rfl, rfl, S.inp.1, nofun, nofun, by simp [wl, Sym.width], S.inp.2.words, rfl, rfl⟩
    (by
      simp only [turnSum, List.zip_cons_cons, List.zip_nil_right, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.Pairwise.nil]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ <;> exact ⟨nofun, fun _ _ _ => by assumption⟩)
    (by rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp [wl, lo, S.curve.2.1, sw.2.1, Nat.add_assoc]), List.append_nil])
    (by rw [List.drop_left' (by simp [wl, lo]), List.take_left' S.curve.2.1])
  obtain ⟨_, _, yo, _, ⟨⟩, ⟨⟩, -, -, -, lyo, wo, rfl, _, _, yc, _, ⟨⟩, ⟨⟩, -, -, -, lyc, wc, rfl, _, _, ye, _, ⟨⟩, ⟨⟩, -, -, -, lye, we, rfl, _, _, yw, _, ⟨⟩, ⟨⟩, okw, opw, -, lyw, ww, rfl, rfl⟩ := I
  simp only [Sym.width, if_true, Nat.div_one, Nat.mul_div_cancel_left _ (show 0 < 8 by decide)] at lyo lyc lye lyw
  have same : yc ++ ye = xc ++ xe := by
    rw [List.append_assoc, List.drop_left' lyo, List.append_assoc, List.append_assoc, ← List.append_assoc yc, List.take_left' (by simp [lyc, lye])] at keep
    rw [keep]
    refine overlaid_eval S.curve.2.1 (fun k b => ?_) lays fit L
    rw [σv _ (by simp [wl, lo, S.curve.2.1]; omega), List.getD_append_right _ _ _ _ (by simp [wl, lo]), wl, lo, Nat.add_sub_cancel_left, ← List.append_assoc, List.getD_append _ _ _ _ (by simpa [S.curve.2.1] using b)]
  obtain ⟨rfl, rfl⟩ := List.append_inj same (lyc.trans S.curve.2.1.symm)
  refine ⟨_, m', inner eg ef ran (Comes.laying S.loaded (Comes.call args) lays g dat (S.holds fit L)), sz, fun b hb => ⟨(fr b hb).1, fun k nk => ?_⟩, ⟨yw, (Mem.room_iff ..).2 ⟨okw, opw rfl⟩, lyw, ww⟩,
    st.toNat, j, _, rfl, by simpa using lyo, (lies_of wo).1, ?_⟩
  · by_cases x1 : Within c (8 * yc.length) b k
    · exact Words.same S.curve.2.2 wc x1
    by_cases x2 : Within e (8 * ye.length) b k
    · exact Words.same S.extra.2.2 we x2
    refine (fr b hb).2 k ?_
    rintro ⟨_, _, _, _, u, x, z⟩
    simp only [turnSum, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, Param.arr.injEq, Val.ptr.injEq, List.not_mem_nil, or_false] at u x
    rcases u with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨-, -, ⟨⟩⟩, -⟩ <;> cases x
    exacts [nk (.inl z), x1 (lyc ▸ z), x2 z, nk (.inr z)]
  · simp only [turnSum, if_true, List.getLastD_concat, List.dropLast_concat, Val.nat, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq] at sh
    have t : (yo ++ (yc ++ (ye ++ (yw ++ [])))).take j = yo.take j := List.take_append_of_le_length (lyo ▸ jn)
    have lt := (lies_of wo).2
    rw [shows_bytes sh (by simp; omega) (fun x hx => lt x (List.mem_of_mem_take (t ▸ hx))), t] at q
    convert q using 2
    rw [shown, ← List.map_take, List.map_map]
    exact List.map_congr_left fun x hx => by simpa using lt x (List.mem_of_mem_take hx)

omit rt in
/-- The same, without the words of the curve -/
theorem inverted {P Y c e w o i xc xe n input lays name f F g code xs Q} (S : Scene P m c e w o i xc xe n input) (fit : layable xe.length lays = true) (L : Laid lays xc xe)
    (eg : P.funcs.lookup name = some ⟨5, 5, laying lays g (.ret (.call (.fn f) code))⟩) (ef : P.funcs.lookup f = some F) (dat : ∀ i e, lays[i]? = some e → P.data[g + i]? = some e.datum)
    (args : Wps P Y code #[.ptr o, .ptr c, .ptr e, .ptr w, .ptr i] m (fun l u k => l = xs ∧ u = #[.ptr o, .ptr c, .ptr e, .ptr w, .ptr i] ∧ k = m) fun _ _ _ => False)
    (h : let u := turnSum name n xe.length input.length; ∀ a v, Sym.Ins m u.objs u.params a v → (u.params.zip a).Pairwise (PairOk u) → v.drop (n + curveWords + xe.length + workWords) = asWords input →
      ∃ r out j, Edge.Call P Y name a m (u.Gives m a r) ∧ Shows X (r.getLastD 0 :: r.dropLast) (byteWant j) out ∧ (j ≤ n ∧ Q out) ∧
        ∃ σ : ℕ → W, (∀ i < v.length, σ i = v.getD i 0) ∧ (r.drop n).take (curveWords + xe.length) = (overlaid n xe.length lays).map (·.eval σ)) :
    Edge.Call P Y f xs m (After m w o n Q) :=
  inverted' S fit L eg ef dat args fun a v I pw e _ => h a v I pw e

end NistP.Small.Extra
