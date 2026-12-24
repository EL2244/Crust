import Proof.Dsa.Table
import NistP.Edge.Tactic
import NistP.Edge.Include
import Proof.Top.Interp
/-! # The helper functions of c/dsa.h, which are the same on every target up to names -/
namespace PQ.Dsa.C
open NistP.Edge

c_program helpers "narrow:domain" "helpers.c"

/-- The functions on public inputs. -/
def plain : Program := ⟨[("word_from", helpers.word_from), ("spread", helpers.spread), ("pack_hints", helpers.pack_hints),
  ("unpack_hints", helpers.unpack_hints)], []⟩

theorem all_funcs {Q : Program} {p : Code → Bool} (h : Q.funcs.all (p ·.2.body) = true) (f F) (e : Q.funcs.lookup f = some F) : p F.body = true :=
  List.all_eq_true.1 h _ (mem_of_lookup e)

def raw (b : Bytes) : List UInt8 := b.map UInt8.ofBitVec
def cooked (l : List UInt8) : Bytes := l.map (·.toBitVec)

theorem cells_eq (b : Bytes) : cells b = bytes (raw b) := by simp [cells, bytes, raw]
theorem raw_cooked (l : List UInt8) : raw (cooked l) = l := by simp [raw, cooked, Function.comp_def]
theorem cooked_raw (b : Bytes) : cooked (raw b) = b := by simp [raw, cooked, Function.comp_def]
@[simp] theorem length_raw (b : Bytes) : (raw b).length = b.length := by simp [raw]
@[simp] theorem length_cooked (l : List UInt8) : (cooked l).length = l.length := by simp [cooked]
theorem raw_getD (b : Bytes) (i : Nat) : ((raw b).getD i 0).toNat = (b.getD i 0).toNat := by
  simp only [raw, List.getD_eq_getElem?_getD, List.getElem?_map]; cases b[i]? <;> rfl
theorem unle_raw : ∀ b : Bytes, unle (raw b) = Spec.Keccak.little b
  | [] => rfl
  | x :: b => congrArg (x.toNat + 256 * ·) (unle_raw b)

theorem unle_drop : ∀ (o : Nat) (l : List UInt8), unle (l.drop o) = unle l / 256 ^ o
  | 0, _ => by simp
  | _ + 1, [] => by simp [unle]
  | o + 1, x :: l => by
    have := x.toNat_lt
    rw [List.drop_succ_cons, unle_drop o l, unle, Nat.pow_succ, Nat.mul_comm _ 256, ← Nat.div_div_eq_div_mul]; congr 1; omega

theorem unle_take : ∀ (n : Nat) (l : List UInt8), unle (l.take n) = unle l % 256 ^ n
  | 0, _ => by simp [unle, Nat.mod_one]
  | _ + 1, [] => by simp [unle]
  | n + 1, x :: l => by
    have := x.toNat_lt
    rw [List.take_succ_cons, unle, unle_take n l, unle, Nat.pow_succ, Nat.mul_comm _ 256, Nat.mod_mul,
      show (x.toNat + 256 * unle l) % 256 = x.toNat by omega, show (x.toNat + 256 * unle l) / 256 = unle l by omega]

theorem unle_slice (l : List UInt8) (o n : Nat) : unle (slice l o n) = unle l / 256 ^ o % 256 ^ n := by
  rw [slice, unle_take, unle_drop]

theorem unle_byte (l : List UInt8) (k : Nat) : unle l / 256 ^ k % 256 = (l.getD k 0).toNat := by
  have := unle_slice l k 1
  rw [Nat.pow_one] at this; rw [← this]
  by_cases h : k < l.length
  · rw [slice_one h]; rfl
  · simp [slice, List.drop_of_length_le (Nat.le_of_not_lt h), unle, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem testBit_unle (l : List UInt8) (t : Nat) : (unle l).testBit t = (l.getD (t / 8) 0).toNat.testBit (t % 8) := by
  rw [← unle_byte, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, ← Nat.pow_mul, Nat.testBit_div_two_pow,
    decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]
  congr 1; omega

theorem little_part (b : Bytes) (o n : Nat) : Spec.Keccak.little (Math.Dsa.part b o n) = unle (slice (raw b) o n) := by
  rw [← unle_raw]; simp [raw, slice, Math.Dsa.part, List.map_take, List.map_drop]

theorem little_word {x : Nat} (h : x < 2 ^ 64) : Spec.Keccak.little (cooked (le 8 x)) = x := by
  rw [← unle_raw, raw_cooked, unle_le]; exact Nat.mod_eq_of_lt h

/-- The frame of a call that writes one string. -/
theorem frame (m : Mem) (p : Ptr) (l : List UInt8) :
    (m.write p (bytes l)).size = m.size ∧ (∀ b, form (m.write p (bytes l)) b = form m b) ∧
      ∀ b o, (m.write p (bytes l)).cell b o = m.cell b o ∨
        (b = p.blk ∧ p.off ≤ o ∧ o < p.off + l.length) ∧ plainCell ((m.write p (bytes l)).cell b o) := by
  refine ⟨by simp, fun b => Mem.shape_write m p _ b, fun b o => ?_⟩
  rw [Mem.cell_write]
  split
  · rename_i h
    have hl : o - p.off < l.length := by simp [bytes] at h; omega
    refine .inr ⟨by simp [bytes] at h; omega, .inr ⟨l[o - p.off], by simp [bytes, hl]⟩⟩
  · exact .inl rfl

theorem free_of {x : Param} (h : isFree x = true) : x = .free := by
  unfold isFree at h; split at h
  · rfl
  · cases h

theorem like_params {g g' : Sig} (h : Like g g') (f : Param.free ∉ g.params) : g'.params = g.params := by
  refine List.ext_getElem h.2.1 fun i h1 h2 => ?_
  have := h.2.2 (g.params[i], g'.params[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  have nf : isFree g.params[i] = false := Bool.eq_false_iff.2 fun c => f (free_of c ▸ List.getElem_mem h2)
  simpa [nf] using this

/-- The memory in which only k bytes at r are initialized. -/
def bare (m : Mem) (r : Ptr) (k : Nat) : Mem :=
  m.mapIdx fun b x => { x with cells := x.cells.mapIdx fun o c => if b = r.blk ∧ r.off ≤ o ∧ o < r.off + k then c else .unset }

theorem cell_bare (m r k b o) : (bare m r k).cell b o = if b = r.blk ∧ r.off ≤ o ∧ o < r.off + k then m.cell b o else .unset := by
  simp only [Mem.cell, bare, Array.getElem?_mapIdx]
  cases m[b]? with
  | none => simp
  | some x => simp only [Option.map_some, Option.bind_some, Array.getElem?_mapIdx]; cases x.cells[o]? <;> split <;> simp [*]

theorem ok_bare (m r k p n a) : (bare m r k).ok p n a = m.ok p n a := by
  simp only [Mem.ok, bare, Array.getElem?_mapIdx]; cases m[p.blk]? <;> simp [Block.aligned]

theorem room_bare (m r k p n a) : (bare m r k).room p n a = m.room p n a := by
  rw [Mem.room, ok_bare, Mem.room]; simp only [bare, Array.getElem?_mapIdx]; cases m[p.blk]? <;> simp

theorem read_bare (m r k) : (bare m r k).read r k = m.read r k :=
  List.map_congr_left fun i hi => by have := List.mem_range.1 hi; rw [cell_bare, ite_eq_left ⟨rfl, by omega, by omega⟩]

theorem below_bare {m m' : Mem} {r k} (s : m.size = m'.size) (e : m.read r k = m'.read r k) : Below (bare m r k) m' :=
  ⟨by simp [bare, s], fun b o => by
    rw [cell_bare]; split
    · rename_i h
      have := congrArg (·[o - r.off]?) e
      simp only [Mem.read, List.getElem?_map, List.getElem?_range (show o - r.off < k by omega), Option.map_some, Option.some.injEq,
        show r.off + (o - r.off) = o by omega] at this
      exact .inl (h.1 ▸ this)
    · exact .inr rfl⟩

theorem consts {m : Mem} : ∀ (cs : List Nat) (rest : List Val) l3, rest.length = cs.length →
    ((cs.map Param.const).zip rest).mapM (fun x => x.1.areas m x.2) = some l3 → rest = cs.map .int
  | [], rest, _, h, _ => by simpa using h
  | c :: cs, v :: rest, _, h, e => by
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, e1, _, e2, _⟩ := e
    cases v <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some] at e1
    rw [List.map_cons, e1.1, consts cs rest _ (by simpa using h) e2]

theorem both {P X Λ f μ} {shown : Nat → List Val → List Bytes → List Event} (h : ServesWith P X Λ f μ fun n a s l => l = shown n a s) :
    Serves P X Λ f μ ∧ Steady P X Λ f μ :=
  ⟨fun m a i l fit z c p => let ⟨v, m', l, e, _, r⟩ := h m a i l fit z c p; ⟨v, m', l, e, trivial, r⟩, shown, h⟩

/-- A function with one result string, one public input string and constants. -/
theorem steadyIn {Q P X Λ f} {μ : Meaning} {n a k b : Nat} {cs : List Nat} {status : Bool} (hQ : Q.funcs.all (blind ·.2.body) = true) (hP : Program.Extends P Q)
    (hg : μ.sig.params = .output n a :: .input k b true :: cs.map .const) (hs : μ.sig.status = status) (quiet : ∀ i, μ.shows i = [])
    (h : ∀ m p r i, m.room p n a = true → m.ok r k b = true → m.Holds r (raw i) → i.length = k → p.apart n r k = true → μ.pre [i] →
      ∃ o x, o.length = n ∧ x < 2 ^ 64 ∧ Ran Q nowhere f (.ptr p :: .ptr r :: cs.map .int) m (if status then .int x else .unset) (m.write p (bytes (raw o))) ∧
        μ.post [i] (o :: if status then [cooked (le 8 x)] else [])) : Serves P X Λ f μ ∧ Steady P X Λ f μ := by
  obtain ⟨⟨_, _, _, _, _⟩, pre, post, shows, fails, hashes⟩ := μ
  dsimp only at hg hs h quiet; subst hg hs
  let Is (z : Nat) (args : List Val) (s : List Bytes) (l : List Event) : Prop := ∃ m p r i v m', m.size = z ∧ args = .ptr p :: .ptr r :: cs.map .int ∧
    s = [i] ∧ m.read r k = bytes (raw i) ∧ Runs Q nowhere f args m v m' l
  classical
  refine both (shown := fun z args s => spell Q (fun _ _ => []) (if e : ∃ l, Is z args s l then e.choose else [])) ?_
  rintro m args ins - ⟨len, l, e, ok, ap⟩ - cs' hp
  match args, len with
  | v :: w :: rest, len =>
  simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨l1, e1, _, ⟨l2, e2, l3, e3, rfl⟩, rfl⟩ := e
  cases v <;> simp only [Param.output, Param.areas, reduceCtorEq, Option.some.injEq] at e1
  cases w <;> simp only [Param.input, Param.areas, reduceCtorEq, Option.some.injEq] at e2
  rename_i p r
  subst e1 e2
  obtain rfl := consts cs rest l3 (by simpa using len) e3
  have none {α : Type} (g : Param × Val → List α) (hg : ∀ c v, g (.const c, v) = []) :
      ((cs.map Param.const).zip (cs.map Val.int)).flatMap g = [] := by
    simp [List.zip_map, List.flatMap_map, hg]
  simp only [List.flatten_cons, List.cons_append, List.nil_append, List.forall_mem_cons, List.pairwise_cons, widen, Bool.false_eq_true, ite_false] at ok ap
  simp only [Sig.inCells, List.zip_cons_cons, List.flatMap_cons, Param.output, Param.input, List.map_nil, List.map_cons, List.nil_append] at cs'
  rw [none _ fun _ _ => rfl] at cs'
  simp only [List.append_nil, spanCells, plus, Nat.add_zero, Nat.sub_zero] at cs'
  obtain ⟨i, rfl⟩ : ∃ i, ins = [i] := List.length_eq_one_iff.1 (by simpa using (congrArg List.length cs').symm)
  have ei : m.read r k = bytes (raw i) := by rw [← cells_eq]; simpa using cs'
  have li : i.length = k := by simpa [bytes] using (congrArg List.length ei).symm
  have ok2 : m.ok r k b = true := ok.2.1.1
  have room : m.room p n a = true := ok.1.2 (by simp)
  have holds (m : Mem) (ok2 : m.ok r k b = true) (ei : m.read r k = bytes (raw i)) : m.Holds r (raw i) :=
    have f := Ly.ok_facts ok2
    Ly.holds_intro (Ly.ok_intro f.1 (Nat.le_refl _) ⟨f.2.1, f.2.2.1, f.2.2.2⟩ (Mem.aligned_one _ _ _ f.1)) ei (by simp [li])
  obtain ⟨o, x, lo, hx, run, po⟩ := h m p r i room ok2 (holds m ok2 ei) li (ap.1.1 (by simp)) hp
  obtain ⟨seen, run⟩ := run.runs
  obtain ⟨_, _, -, -, run0, -⟩ := h (bare m r k) p r i (by rwa [room_bare]) (by rwa [ok_bare])
    (holds _ (by rwa [ok_bare]) (by rwa [read_bare])) li (ap.1.1 (by simp)) hp
  obtain ⟨seen0, run0⟩ := run0.runs
  have blind := all_funcs (p := blind) hQ
  have fr := frame m p (raw o)
  have f := Ly.ok_facts (Ly.room_ok room)
  refine ⟨_, _, _, (Ev.of_runs run).spelled (G := fun _ _ => []) hP.1 (fun _ _ _ _ h => by cases h), ?_,
    .inl ⟨_, po, ?_, by dsimp only; split; exacts [⟨x, hx, rfl⟩, rfl]⟩, fr.1, fr.2.1, fun b' o' => (fr.2.2 b' o').imp_right fun h => ⟨?_, h.2⟩⟩
  · have : ∀ x y z w, Meaning.seen ⟨⟨x, .output n a :: .input k b true :: cs.map .const, y, z, w⟩, pre, post, shows, fails, hashes⟩ [i] = [i] := by
      intros; simp [Meaning.seen, Sig.inPublic, Param.output, Param.input, quiet]
    rw [this]
    have ex : ∃ l, Is m.size (.ptr p :: .ptr r :: cs.map .int) [i] l := ⟨seen, m, p, r, i, _, _, rfl, rfl, rfl, ei, run⟩
    dsimp only; rw [dif_pos ex]
    obtain ⟨m2, _, _, _, _, _, s2, q2, q3, e2, r2⟩ := ex.choose_spec
    cases q2; cases q3
    rw [← Runs.same blind (below_bare rfl rfl) run0 run, Runs.same blind (below_bare s2.symm (ei.trans e2.symm)) run0 r2]
  · simp only [Sig.outCells, List.zip_cons_cons, List.flatMap_cons, Param.output, Param.input, List.map_nil, List.map_cons, List.nil_append]
    rw [none _ fun _ _ => rfl]
    simp only [List.append_nil, spanCells, plus, Nat.add_zero, Nat.sub_zero, cells_eq, List.cons_append, List.nil_append]
    congr 1
    · rw [Ly.read_within (by simp [bytes, lo]) (by simp [bytes, lo]; omega), Nat.sub_self, slice_all rfl (by simp [bytes, lo])]
    · split <;> simp [cells_eq, raw_cooked, encode_int]
  · exact ⟨_, _, _, _, _, _, p, (0, n), List.mem_cons_self .., by simp, h.1.1, h.1.2.1, by simpa [lo] using h.1.2.2⟩

theorem steady {P X Λ f} {μ : Meaning} {n a k b : Nat} {cs : List Nat} {status : Bool} (hP : Program.Extends P plain)
    (hg : μ.sig.params = .output n a :: .input k b true :: cs.map .const) (hs : μ.sig.status = status) (quiet : ∀ i, μ.shows i = [])
    (h : ∀ m p r i, m.room p n a = true → m.ok r k b = true → m.Holds r (raw i) → i.length = k → p.apart n r k = true → μ.pre [i] →
      ∃ o x, o.length = n ∧ x < 2 ^ 64 ∧ Ran plain nowhere f (.ptr p :: .ptr r :: cs.map .int) m (if status then .int x else .unset) (m.write p (bytes (raw o))) ∧
        μ.post [i] (o :: if status then [cooked (le 8 x)] else [])) : Serves P X Λ f μ ∧ Steady P X Λ f μ :=
  steadyIn (by decide) hP hg hs quiet h

end PQ.Dsa.C
