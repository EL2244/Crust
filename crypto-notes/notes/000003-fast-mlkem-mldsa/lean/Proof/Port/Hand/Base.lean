import Proof.Port.Hand.Text
import Proof.Port.Tight
/-! # What the samplers share -/
namespace PQ.Port.Hand
open NistP.Edge PQ.Dsa.C

/-- The first entries of `w` bytes are the numbers `l`. -/
def Has (w : Nat) (c : List Cell) (l : List Nat) : Prop := ∀ j (h : j < l.length), slice c (w * j) w = bytes (le w l[j])

theorem Has.push {w c l x} (h : Has w c l) (room : w * l.length + w ≤ c.length) (t : Bool) :
    Has w (splice c (w * l.length) (bytes (le w x))) (l ++ if t then [x] else []) := fun j hj => by
  by_cases e : j < l.length
  · rw [slice_splice_apart (by simpa using room) (.inl (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ e)), h j e, List.getElem_append_left e]
  · cases t
    · simp at hj; omega
    · obtain rfl : j = l.length := by simp at hj; omega
      rw [slice_splice_in (by simpa using room) (Nat.le_refl _) (by simp), Nat.sub_self, slice_all rfl (by simp)]; simp

theorem Has.take {w c l} (h : Has w c l) (n : Nat) : Has w c (l.take n) := fun j hj => by
  rw [List.getElem_take]; exact h j _

/-- Each cell is unchanged or becomes a byte. -/
def Grown (c0 c : List Cell) : Prop := c.length = c0.length ∧ ∀ i, c.getD i .unset = c0.getD i .unset ∨ ∃ x, c.getD i .unset = .byte x

theorem Grown.refl (c : List Cell) : Grown c c := ⟨rfl, fun _ => .inl rfl⟩

theorem Grown.splice {c0 c : List Cell} (h : Grown c0 c) {o : Nat} {l : List UInt8} (k : o + l.length ≤ c.length) : Grown c0 (splice c o (bytes l)) := by
  refine ⟨by rw [length_splice_le (by simpa using k), h.1], fun i => ?_⟩
  rw [← Mem.overlay_eq _ _ _ (by simpa using k), Mem.getD_overlay]
  split
  · rename_i e
    exact .inr ⟨l[i - o]'(by simpa using e.2.2), by have := e.2.2; simp at this; simp [bytes, this]⟩
  · exact h.2 i

theorem Grown.set {c0 c : List Cell} (h : Grown c0 c) {a : Bytes} {K : Nat} (k : K ≤ c.length) (e : slice c0 0 K = cells a) :
    ∃ o : Bytes, slice c 0 K = cells o := by
  refine ⟨(slice c 0 K).map fun | .byte x => x.toBitVec | _ => 0, List.ext_getElem (by simp [cells]) fun i h1 h2 => ?_⟩
  have hi : i < K := by simp [slice] at h1; omega
  have e0 := congrArg (·[i]?) e
  have la : a.length = K := by have := congrArg List.length e; simp [cells, slice] at this; have := h.1; omega
  simp only [slice, List.drop_zero, cells, List.getElem?_map, List.getElem?_take, hi, ite_true, List.getElem?_eq_getElem (la ▸ hi), Option.map_some] at e0
  have : ∃ x, c[i]'(by omega) = .byte x := by
    rcases h.2 i with e | ⟨x, e⟩
    · exact ⟨_, by simpa [List.getD_eq_getElem?_getD, e0, List.getElem?_eq_getElem (show i < c.length by omega)] using e⟩
    · exact ⟨x, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < c.length by omega)] using e⟩
  obtain ⟨x, e⟩ := this
  simp [cells, slice, e]

theorem digit_cells {c : List Cell} {K w j : Nat} {o : Bytes} (e : slice c 0 K = cells o) (k : K ≤ c.length) (h : w * j + w ≤ K) :
    slice c (w * j) w = bytes (le w (Math.Dsa.digit (8 * w) (Spec.Keccak.little o) j)) := by
  have lo : o.length = K := by have := congrArg List.length e; simp [cells, slice] at this; omega
  have : slice c (w * j) w = bytes (slice (raw o) (w * j) w) := by rw [← slice_bytes, ← cells_eq, ← e, slice_slice h, Nat.zero_add]
  rw [this, Math.Dsa.digit, ← unle_raw, Nat.mul_assoc, Nat.pow_mul 2 8, Nat.pow_mul 2 8, show 2 ^ 8 = 256 from rfl, ← unle_slice]
  conv => lhs; rw [← le_unle (slice (raw o) (w * j) w), length_slice_le (by simp; omega)]

theorem Has.digit {c : List Cell} {K w j : Nat} {o : Bytes} {l} (has : Has w c l) (e : slice c 0 K = cells o) (k : K ≤ c.length)
    (hj : j < l.length) (h : w * j + w ≤ K) : Math.Dsa.digit (8 * w) (Spec.Keccak.little o) j = l[j] % 256 ^ w := by
  have := congrArg unle (bytes_inj ((digit_cells e k h).symm.trans (has j hj)))
  rw [unle_le, unle_le, Nat.mod_eq_of_lt (by have := Math.Dsa.digit_lt (8 * w) (Spec.Keccak.little o) j; rwa [Nat.pow_mul] at this)] at this
  exact this

theorem Has.digits {c : List Cell} {K w n : Nat} {a : Bytes} (e : slice c 0 K = cells a) (k : K ≤ c.length) (h : w * n ≤ K) :
    Has w c (Math.Dsa.digits (8 * w) (Spec.Keccak.little a) n) := fun j hj => by
  have : j < n := by simpa [Math.Dsa.digits] using hj
  rw [digit_cells e k (Nat.le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this) h)]; simp [Math.Dsa.digits]

theorem pick {α} [Inhabited α] (c : List Cell) (F : Bytes → List α) {n : Nat} (h : ∀ a, (F a).length = n) :
    ∃ l : List α, l.length = n ∧ ∀ a, c = cells a → l = F a := by
  by_cases e : ∃ a, c = cells a
  · obtain ⟨a, rfl⟩ := e
    refine ⟨F a, h a, fun b e => ?_⟩
    rw [cells_eq, cells_eq] at e; rw [← cooked_raw a, bytes_inj e, cooked_raw]
  · exact ⟨F [], h _, fun a x => absurd ⟨a, x⟩ e⟩

theorem take_more {α} {l r : List α} {n : Nat} (h : n ≤ l.length) : (l ++ r).take n = l.take n := List.take_append_of_le_length h

theorem range_split {α} (f : Nat → List α) {t n : Nat} (h : t ≤ n) : ∃ r, (List.range n).flatMap f = (List.range t).flatMap f ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, by rw [List.range_add, List.flatMap_append]⟩

/-- What the call of a sampler does, with its trace. -/
def Draws (P : Program) (X : Outside) (Λ : Leak) (f : String) (cs : List Nat) (N al K k : Nat) (key : Bytes → Bytes)
    (post : Bytes → Bytes → Nat → Bytes → Nat → Prop) : Prop :=
  ∃ T : Nat → List Val → Bytes → List Event, ∀ (m : Mem) p r i n, n < 256 → m.room p N al = true → m.Holds r (raw i) → i.length = k →
    p.apart N r k = true → ∃ x c, x < 2 ^ 64 ∧ Grown (m.read p N) c ∧
      Ev P X Λ (.call f (.ptr p :: .ptr r :: (cs.map .int ++ [.int n]))) #[] m (.ok [.int x]) #[] (m.write p c)
        (T m.size (.ptr p :: .ptr r :: (cs.map .int ++ [.int n])) (key i)) ∧
      ∀ a o, slice (m.read p N) 0 K = cells a → slice c 0 K = cells o → post a i n o x

theorem draws_public {P X Λ f cs N al K k post} (hP : Program.Extends P own)
    (h : ∀ (m : Mem) p r i n, n < 256 → m.room p N al = true → m.Holds r (raw i) → i.length = k → p.apart N r k = true →
      Call own nowhere f (.ptr p :: .ptr r :: (cs.map .int ++ [.int n])) m fun v m' => ∃ x c, x < 2 ^ 64 ∧ Grown (m.read p N) c ∧ v = .int x ∧
        m' = m.write p c ∧ ∀ a o, slice (m.read p N) 0 K = cells a → slice c 0 K = cells o → post a i n o x) :
    Draws P X Λ f cs N al K k id post := by
  let Is (z : Nat) (args : List Val) (i : Bytes) (l : List Event) : Prop := ∃ m p r rest v m', m.size = z ∧ args = .ptr p :: .ptr r :: rest ∧
    m.read r k = bytes (raw i) ∧ Runs own nowhere f args m v m' l
  classical
  refine ⟨fun z args i => spell own (fun _ _ => []) (if e : ∃ l, Is z args i l then e.choose else []), fun m p r i n hn hp hd li ap => ?_⟩
  obtain ⟨_, _, run, x, c, hx, gr, rfl, rfl, po⟩ := h m p r i n hn hp hd li ap
  have rd : m.read r k = bytes (raw i) := by have := hd.2; rwa [length_raw, li] at this
  obtain ⟨_, _, run0, -⟩ := h (bare m r k) p r i n hn (by rwa [room_bare])
    ⟨by rw [ok_bare]; exact hd.1, by rw [length_raw, li, read_bare]; exact rd⟩ li ap
  obtain ⟨seen, run⟩ := run.runs
  obtain ⟨seen0, run0⟩ := run0.runs
  have blind := all_funcs (Q := own) (p := blind) (by decide)
  refine ⟨x, c, hx, gr, ?_, po⟩
  have ex : ∃ l, Is m.size (.ptr p :: .ptr r :: (cs.map .int ++ [.int n])) i l := ⟨seen, m, p, r, _, _, _, rfl, rfl, rd, run⟩
  dsimp only [id]; rw [dite_eq_left ex]
  obtain ⟨m2, _, _, _, _, _, s2, q2, e2, r2⟩ := ex.choose_spec
  cases q2
  rw [← Runs.same blind (below_bare s2.symm (rd.trans e2.symm)) run0 r2, Runs.same blind (below_bare rfl rfl) run0 run]
  exact (Ev.of_runs run).spelled (G := fun _ _ => []) hP.1 (fun _ _ _ _ h => by cases h)

theorem consts_word {m : Mem} : ∀ (cs : List Nat) (rest : List Val) l3, rest.length = cs.length + 1 →
    ((cs.map Param.const ++ [Param.word true]).zip rest).mapM (fun x => x.1.areas m x.2) = some l3 → ∃ n, n < 2 ^ 64 ∧ rest = cs.map .int ++ [.int n]
  | [], [v], _, _, e => by
    cases v with
    | int n => exact ⟨n, Nat.lt_of_not_le fun h => by simp [Param.areas, show ¬n < 18446744073709551616 by omega] at e, rfl⟩
    | _ => simp [Param.areas] at e
  | c :: cs, v :: rest, _, h, e => by
    simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, e1, _, e2, _⟩ := e
    cases v <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some] at e1
    obtain ⟨n, a, b⟩ := consts_word cs rest _ (by simpa using h) e2
    exact ⟨n, a, by rw [List.map_cons, e1.1, b]; rfl⟩

theorem Draws.steady {P X Λ f cs N al K k s pub key post} {μ : Meaning} (h : Draws P X Λ f cs N al K k key post) (hK : K ≤ N)
    (hg : μ.sig.params = .buffer N al [(0, K)] [(0, K)] [(K, N)] pub :: .buffer (k + s) 1 [(0, k), (k, k + s)] [] [] false :: (cs.map .const ++ [.word true]))
    (hs : μ.sig.status = true) (shows : ∀ i, μ.shows i = [key i[1]!]) (pre : ∀ i, μ.pre i → Spec.Keccak.little i[3]! < 256)
    (fin : ∀ a i z n o x, n < 256 → x < 2 ^ 64 → a.length = K → o.length = K → i.length = k → post a i n o x → μ.post [a, i, z, cooked (le 8 n)] [o, cooked (le 8 x)]) :
    Serves P X Λ f μ ∧ Steady P X Λ f μ := by
  obtain ⟨⟨_, _, _, _, _⟩, pre', post', shows', fails⟩ := μ
  dsimp only at hg hs shows pre fin; subst hg hs
  obtain ⟨T, h⟩ := h
  refine both (shown := fun z args s => T z args (s.getLastD [])) ?_
  rintro m args ins - ⟨len, l, e, ok, ap⟩ plain cs' hp
  match args, len with
  | v :: w :: rest, len =>
  simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨l1, e1, _, ⟨l2, e2, l3, e3, rfl⟩, rfl⟩ := e
  cases v <;> simp only [Param.areas, reduceCtorEq, Option.some.injEq] at e1
  cases w <;> simp only [Param.areas, reduceCtorEq, Option.some.injEq] at e2
  rename_i p r
  subst e1 e2
  obtain ⟨n, hn, rfl⟩ := consts_word cs rest l3 (by simpa using len) e3
  have zip : (cs.map Param.const ++ [Param.word true]).zip (cs.map Val.int ++ [Val.int n]) =
      (cs.map Param.const).zip (cs.map Val.int) ++ [(.word true, .int n)] := List.zip_append (by simp)
  have none {α : Type} (g : Param × Val → List α) (hg : ∀ c v, g (.const c, v) = []) :
      ((cs.map Param.const).zip (cs.map Val.int)).flatMap g = [] := by
    simp [List.zip_map, List.flatMap_map, hg]
  simp only [List.flatten_cons, List.cons_append, List.nil_append, List.forall_mem_cons, List.pairwise_cons, widen, Bool.false_eq_true, ite_false] at ok ap
  simp only [Sig.inCells, List.zip_cons_cons, List.flatMap_cons, zip, List.flatMap_append, List.map_nil, List.map_cons, List.nil_append] at cs'
  rw [none _ fun _ _ => rfl] at cs'
  simp only [List.append_nil, spanCells, plus, Nat.add_zero, Nat.sub_zero, List.flatMap_nil, List.nil_append, List.cons_append, encode_int, Option.getD_some] at cs'
  obtain ⟨a, i, z, u, rfl⟩ : ∃ a i z u, ins = [a, i, z, u] := by
    have := congrArg List.length cs'
    match ins, this with
    | [a, i, z, u], _ => exact ⟨a, i, z, u, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at cs'
  obtain ⟨ea, ei, -, eu⟩ := cs'
  obtain rfl : u = cooked (le 8 n) := by rw [cells_eq] at eu; rw [bytes_inj eu, cooked_raw]
  have li : i.length = k := by simpa [cells] using (congrArg List.length ei).symm
  have la : a.length = K := by simpa [cells] using (congrArg List.length ea).symm
  have room : m.room p N al = true := ok.1.2 (by simp)
  have f2 := Ly.ok_facts ok.2.1.1
  have f1 := Ly.ok_facts (Ly.room_ok room)
  have n256 : n < 256 := by have := pre _ hp; rwa [List.getElem!_cons_succ, List.getElem!_cons_succ, List.getElem!_cons_succ, List.getElem!_cons_zero, little_word hn] at this
  have apart := Ly.apart_iff.1 (ap.1.1 (by simp))
  obtain ⟨x, c, hx, gr, run, po⟩ := h m p r i n n256 room
    (Ly.holds_intro (n := k) (Ly.ok_intro f2.1 (Nat.le_refl _) ⟨f2.2.1, by omega, f2.2.2.2⟩ (Mem.aligned_one _ _ _ f2.1))
      (by rw [← cells_eq]; exact ei) (by simp [li])) li (Ly.apart_of (by omega))
  have lc : c.length = N := by simpa using gr.1
  have sa : slice (m.read p N) 0 K = cells a := by rw [slice_read m p (by omega)]; exact ea
  obtain ⟨o, so⟩ := gr.set (by omega) sa
  have lo : o.length = K := by have := congrArg List.length so; simp [cells, slice] at this; omega
  refine ⟨_, _, _, run, ?_, .inl ⟨_, fin a i z n o x n256 hx la lo li (po a o sa so), ?_, x, hx, rfl⟩, by simp, fun b => Mem.shape_write m p _ b, fun b' o' => ?_⟩
  · simp [Meaning.seen, shows]
  · simp only [Sig.outCells, List.zip_cons_cons, List.flatMap_cons, zip, List.flatMap_append, List.map_nil, List.map_cons, List.nil_append]
    rw [none _ fun _ _ => rfl]
    simp only [List.append_nil, spanCells, plus, Nat.add_zero, Nat.sub_zero, List.flatMap_nil, List.nil_append, List.cons_append, encode_int, Option.getD_some, ite_true]
    rw [Ly.read_within (by simp; omega) (by omega), Nat.sub_self, so, cells_eq (cooked _), raw_cooked]
  · rw [Mem.cell_write]
    split
    · rename_i hb
      rcases gr.2 (o' - p.off) with e | ⟨y, e⟩
      · left; rw [e, hb.1]; simp [Mem.read, List.getD_eq_getElem?_getD, show o' - p.off < N by omega, show p.off + (o' - p.off) = o' by omega]
      · refine .inr ⟨?_, .inr ⟨y, e⟩⟩
        by_cases q : o' < p.off + K
        · exact ⟨_, _, _, _, _, _, p, (0, K), List.mem_cons_self .., by simp, hb.1, by simp; omega, q⟩
        · exact ⟨_, _, _, _, _, _, p, (K, N), List.mem_cons_self .., by simp, hb.1, by simp; omega, by simp; omega⟩
    · exact .inl rfl

theorem Draws.tight {P X Λ f cs N al K k s pub key post} {μ : Meaning} (h : Draws P X Λ f cs N al K k key post) (hK : K ≤ N)
    (hg : μ.sig.tight.params = .buffer N al [(0, K)] [(0, K)] [(K, N)] pub :: .buffer k 1 [(0, k), (k, k)] [] [] false :: (cs.map .const ++ [.word true]) ∧
      μ.sig.dropped = [none, none, some s, none])
    (hs : μ.sig.status = true) (shows : ∀ i, μ.shows i = [key i[1]!]) (pre : ∀ i, μ.pre i → Spec.Keccak.little i[3]! < 256)
    (fin : ∀ a i z n o x, n < 256 → x < 2 ^ 64 → a.length = K → o.length = K → i.length = k → post a i n o x → μ.post [a, i, z, cooked (le 8 n)] [o, cooked (le 8 x)]) :
    Steady P X Λ f μ.tight :=
  (h.steady (μ := μ.tight) (s := 0) hK hg.1 hs
    (fun i => by rw [Meaning.tight, hg.2]; dsimp only; rw [shows]; rcases i with _ | ⟨_, _ | _⟩ <;> rfl)
    (fun i p => by rw [Meaning.tight, hg.2] at p; have := pre _ p; rcases i with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> exact this)
    fun a i z n o x h1 h2 h3 h4 h5 h6 => by rw [Meaning.tight, hg.2]; exact fin a i _ n o x h1 h2 h3 h4 h5 h6).2

end PQ.Port.Hand
