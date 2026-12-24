import TCB.Portable
import Proof.Top.BigAgree
import Proof.Top.SoundCall
/-! # Functions whose trace tells a bit of an argument -/
namespace PQ.Tells
open NistP.Edge PQ.Top

/-- If a call of `f` returns a value other than 0, its trace determines bit 0 of byte `o` of the buffer at argument `j`. -/
def Tells (P : Program) (f : String) (j o : Nat) : Prop :=
  ∃ d : List Event → Bool, ∀ X Λ m args p x v m' l, args[j]? = some (.ptr p) → m.ok (plus p o) 1 1 = true → m.cell p.blk (p.off + o) = .byte x →
    Ev P X Λ (.call f args) #[] m (.ok [v]) #[] m' l → v ≠ .int 0 → d l = x.toNat.testBit 0

/-! ## Two forms of such functions -/

def bit (j o : Nat) : Code := .bin .and u64 (.load 1 (.step 1 u64 (.get j) (.num o))) (.num 1)

/-- The function branches on the bit, and then does anything. -/
def first (j o : Nat) (yes no : Code) : Code := .ite (bit j o) yes no

/-- The function reads the bit, passes its `n` arguments to any function `g`, branches on the bit if `g` returns a value other than 0, and returns this value. -/
def last (j o n : Nat) (g : String) : Code :=
  .seq (.set n (bit j o)) (.seq (.set (n + 1) (calling g ((List.range n).map .get)))
    (.seq (.ite (.get (n + 1)) (.ite (.get n) .unset .unset) .unset) (.ret (.get (n + 1)))))

variable {P : Program} {X : Outside} {Λ : Leak} {v v' : Array Val} {m m' : Mem} {e : End} {l : List Event}

theorem get_runs {x a} (h : v[x]? = some a) (k : a ≠ .unset) : Ev P X Λ (.code (.get x)) v m (.ok [a]) v m [] :=
  Ev.op (e := .ok a) (l1 := []) (l2 := []) rfl .nil (by simp [action, act, h, k])

theorem get_inv {x} (h : Ev P X Λ (.code (.get x)) v m e v' m' l) : ∃ a, v[x]? = some a ∧ e = .ok [a] ∧ v' = v ∧ m' = m ∧ l = [] := by
  cases h with
  | op o a b =>
    cases o; cases a
    simp only [action, act, Option.map_map, Option.map_eq_some_iff, Option.filter_eq_some_iff] at b
    obtain ⟨a, ⟨h, -⟩, b⟩ := b
    cases b; exact ⟨a, h, rfl, rfl, rfl, rfl⟩
  | opJump o a => cases o; cases a
  | jump c => simp at c

theorem bit_runs {j o p x} (h : v[j]? = some (.ptr p)) (ok : m.ok (plus p o) 1 1 = true) (c : m.cell p.blk (p.off + o) = .byte x) :
    Ev P X Λ (.code (bit j o)) v m (.ok [.int (x.toNat &&& 1)]) v m [.touch p.blk (p.off + o) 1] := by
  have f := (Mem.ok_iff ..).1 ok
  simp only [plus] at f
  have s : Ev P X Λ (.code (.step 1 u64 (.get j) (.num o))) v m (.ok [.ptr (plus p o)]) v m [] :=
    Ev.op (e := .ok _) (l1 := []) (l2 := []) rfl (.cons (l1 := []) (l2 := []) (get_runs h nofun) (.cons (l1 := []) (l2 := [])
      (Ev.op (e := .ok _) (l1 := []) (l2 := []) rfl .nil rfl) .nil)) (by
        simp only [action, u64, Ty.val, Bool.false_eq_true, false_and, ite_false, Int.one_mul]
        rw [ite_eq_left (by omega)]; rfl)
  have t : Ev P X Λ (.code (.load 1 (.step 1 u64 (.get j) (.num o)))) v m (.ok [.int x.toNat]) v m [.touch p.blk (p.off + o) 1] :=
    Ev.op (c := .load 1 (.step 1 u64 (.get j) (.num o))) (e := .ok (.int x.toNat)) (l1 := []) (l2 := [_]) rfl (.cons (l1 := []) (l2 := []) s .nil) (by
      change action (.load 1 _) [.ptr (plus p o)] ⟨v, m, []⟩ = some (.ok _, ⟨v, m, [.touch p.blk (p.off + o) 1]⟩)
      simp only [action, fetch, bind_run, need, see, NistP.Edge.look, act_run, ok]
      simp [must, act_run, Mem.read, plus, c, decode, number])
  exact Ev.op (e := .ok _) (l2 := []) rfl (.cons (l2 := []) t (.cons (l1 := []) (l2 := []) (Ev.op (e := .ok _) (l1 := []) (l2 := []) rfl .nil rfl) .nil)) rfl

theorem truth_bit (x : Nat) : (Val.int (x &&& 1)).truth = some (x.testBit 0) := by
  simp only [Val.truth, Nat.and_one_is_mod, Nat.testBit_zero, Option.some.injEq]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem inside_inv {f F args} (hf : P.funcs.lookup f = some F) (h : Ev P X Λ (.call f args) v m e v' m' l) :
    ∃ e1 r v1 m1 l1, args.length = F.params ∧ F.params ≤ F.vars ∧
      Ev P X Λ (.code F.body) (args.toArray ++ Array.replicate (F.vars - F.params) .unset) m e1 v1 m1 l1 ∧ e1.value = some r ∧
      e = .ok [r.outlive m.size] ∧ l = l1 ++ [.call f []] := by
  cases h with
  | outside a => rw [hf] at a; cases a
  | inside a b c d k => rw [hf] at a; cases a; exact ⟨_, _, _, _, _, b, c, d, k, rfl, rfl⟩

theorem ite_inv {c a b x v1 m1 l1} (hc : Ev P X Λ (.code c) v m (.ok [x]) v1 m1 l1) (h : Ev P X Λ (.code (.ite c a b)) v m e v' m' l) :
    ∃ t l2, x.truth = some t ∧ Ev P X Λ (.code (if t then a else b)) v1 m1 e v' m' l2 ∧ l = l2 ++ .turn t :: l1 := by
  cases h with
  | ite p q r => obtain ⟨z, rfl, rfl, rfl⟩ := hc.det p; cases z; exact ⟨_, _, q, r, rfl⟩
  | op o => cases o
  | opJump o => cases o
  | jump c p =>
    simp only [reduceCtorEq, exists_const, Code.ite.injEq, false_or, or_false] at c
    obtain ⟨_, _, rfl, -⟩ := c
    cases (hc.det p).1

theorem seq_inv {a b} (h : Ev P X Λ (.code (.seq a b)) v m e v' m' l) : (∃ j, Ev P X Λ (.code a) v m (.error j) v' m' l) ∨
    ∃ x v1 m1 l1 l2, Ev P X Λ (.code a) v m (.ok x) v1 m1 l1 ∧ Ev P X Λ (.code b) v1 m1 e v' m' l2 ∧ l = l2 ++ l1 := by
  cases h with
  | seq p q => exact .inr ⟨_, _, _, _, _, p, q, rfl⟩
  | op o => cases o
  | opJump o => cases o
  | jump c p =>
    simp only [reduceCtorEq, exists_const, Code.seq.injEq, or_false] at c
    obtain ⟨_, rfl, -⟩ := c
    exact .inl ⟨_, p⟩

theorem one_inv {a} (h : Ev P X Λ (.list [a]) v m e v' m' l) : (∃ y, e = .ok [y] ∧ Ev P X Λ (.code a) v m (.ok [y]) v' m' l) ∨
    ∃ j, e = .error j ∧ Ev P X Λ (.code a) v m (.error j) v' m' l := by
  cases h with
  | cons p q => cases q; exact .inl ⟨_, rfl, by simpa using p⟩
  | consJump p => exact .inr ⟨_, rfl, p⟩

theorem set_inv {x a} (h : Ev P X Λ (.code (.set x a)) v m e v' m' l) : (∃ j, Ev P X Λ (.code a) v m (.error j) v' m' l) ∨
    ∃ y v1, Ev P X Λ (.code a) v m (.ok [y]) v1 m' l ∧ x < v1.size ∧ e = .ok [y] ∧ v' = v1.setIfInBounds x y := by
  cases h with
  | op o a b =>
    cases o
    obtain ⟨y, z, p⟩ | ⟨_, z, -⟩ := one_inv a <;> cases z
    rename_i v1 _ _ _ _
    by_cases c : x < v1.size <;> simp [action, bind_run, assign, act_run, pure_run, c] at b
    obtain ⟨rfl, rfl, rfl, rfl⟩ := b
    exact .inr ⟨_, _, p, c, rfl, rfl⟩
  | opJump o a =>
    cases o
    obtain ⟨y, z, p⟩ | ⟨_, z, p⟩ := one_inv a <;> cases z
    exact .inl ⟨_, p⟩
  | jump c => simp at c

theorem gets_inv : ∀ {xs : List Nat} {v m e v' m' l}, Ev P X Λ (.list (xs.map .get)) v m e v' m' l → (∃ y, e = .ok y) ∧ v' = v
  | [], _, _, _, _, _, _, h => by cases h; exact ⟨⟨_, rfl⟩, rfl⟩
  | _ :: _, _, _, _, _, _, _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons p q => obtain ⟨_, -, -, rfl, rfl, -⟩ := get_inv p; obtain ⟨⟨_, rfl⟩, rfl⟩ := gets_inv q; exact ⟨⟨_, rfl⟩, rfl⟩
    | consJump p => obtain ⟨_, -, z, -⟩ := get_inv p; cases z

theorem arguments_gets : ∀ xs : List Code, arguments (xs.foldr .arg .nil) = xs
  | [] => rfl
  | _ :: r => congrArg _ (arguments_gets r)

theorem calling_inv {g} {xs : List Nat} (h : Ev P X Λ (.code (calling g (xs.map .get))) v m e v' m' l) : (∃ y, e = .ok [y]) ∧ v' = v := by
  have fn : Ev P X Λ (.code (.fn g)) v m (.ok [.fn g]) v m [] := Ev.op (e := .ok _) (l1 := []) (l2 := []) rfl .nil rfl
  cases h with
  | call p _ q _ r =>
    obtain ⟨-, rfl, rfl, -⟩ := fn.det p
    rw [arguments_gets] at q
    obtain ⟨-, rfl⟩ := gets_inv q
    cases r <;> exact ⟨⟨_, rfl⟩, rfl⟩
  | callJump p q => obtain ⟨-, rfl, rfl, -⟩ := fn.det p; rw [arguments_gets] at q; obtain ⟨⟨_, z⟩, -⟩ := gets_inv q; cases z
  | op o => cases o
  | opJump o => cases o
  | jump c p =>
    simp only [calling, reduceCtorEq, exists_const, Code.call.injEq, false_or] at c
    obtain ⟨_, rfl, -⟩ := c
    cases (fn.det p).1

theorem frame_at {args : List Val} {j k : Nat} {a} (h : args[j]? = some a) : (args.toArray ++ Array.replicate k Val.unset)[j]? = some a := by
  rw [Array.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h).1)]; simpa using h

theorem first_tells {f n k j o yes no} (hf : P.funcs.lookup f = some ⟨n, k, first j o yes no⟩) : Tells P f j o :=
  ⟨fun l => l.reverse[2]? == some (.turn true), fun X Λ m args p x v m' l a ok c h0 _ => by
    obtain ⟨_, _, _, _, _, -, -, h, -, -, rfl⟩ := inside_inv hf h0
    obtain ⟨t, _, z, -, rfl⟩ := ite_inv (bit_runs (frame_at a) ok c) h
    rw [truth_bit] at z; cases z
    cases x.toNat.testBit 0 <;> simp⟩

theorem last_tells {f n k j o g} (hf : P.funcs.lookup f = some ⟨n, k, last j o n g⟩) : Tells P f j o :=
  ⟨fun l => l.head? == some (.turn true), fun X Λ m args p x v m' l a ok c h0 ne => by
    obtain ⟨_, r, _, _, _, -, -, h, val, e, rfl⟩ := inside_inv hf h0
    clear h0
    have b := bit_runs (P := P) (X := X) (Λ := Λ) (frame_at (k := k - n) a) ok c
    obtain ⟨_, h⟩ | ⟨_, _, _, _, _, h1, s1, rfl⟩ := seq_inv h
    · obtain ⟨_, h⟩ | ⟨_, _, -, -, z, -⟩ := set_inv h
      · cases (b.det h).1
      · cases z
    obtain ⟨_, k1⟩ | ⟨_, _, k1, lt, -, rfl⟩ := set_inv h1
    · cases (b.det k1).1
    obtain ⟨z, rfl, rfl, -⟩ := b.det k1
    cases z
    obtain ⟨_, h⟩ | ⟨_, _, _, _, _, h2, s2, rfl⟩ := seq_inv s1
    · obtain ⟨_, h⟩ | ⟨_, _, -, -, z, -⟩ := set_inv h
      · obtain ⟨⟨_, z⟩, -⟩ := calling_inv h; cases z
      · cases z
    obtain ⟨_, k2⟩ | ⟨y, _, k2, lt2, -, rfl⟩ := set_inv h2
    · obtain ⟨⟨_, z⟩, -⟩ := calling_inv k2; cases z
    obtain ⟨-, rfl⟩ := calling_inv k2
    clear h s1 h1 h2
    generalize hw : Array.setIfInBounds _ (n + 1) y = w at s2
    have w1 : w[n + 1]? = some y := by rw [← hw]; simp [Array.getElem?_setIfInBounds]; simpa using lt2
    have w0 : w[n]? = some (.int (x.toNat &&& 1)) := by rw [← hw]; simp [Array.getElem?_setIfInBounds]; simpa using lt
    have un {m} : Ev P X Λ (.code .unset) w m (.ok [.unset]) w m [] := Ev.op (e := .ok _) (l1 := []) (l2 := []) rfl .nil rfl
    have mid {m e v' m' l} (h : Ev P X Λ (.code (.ite (.get (n + 1)) (.ite (.get n) .unset .unset) .unset)) w m e v' m' l) :
        e = .ok [.unset] ∧ v' = w ∧ (y = .int 0 ∨ l.head? = some (.turn (x.toNat.testBit 0))) := by
      have : y ≠ .unset := by
        cases h with
        | ite p q => obtain ⟨_, u, z, -⟩ := get_inv p; cases z; cases w1.symm.trans u; rintro rfl; cases q
        | op o => cases o
        | opJump o => cases o
        | jump c p =>
          simp only [reduceCtorEq, exists_const, Code.ite.injEq, false_or, or_false] at c
          obtain ⟨_, _, rfl, -⟩ := c
          obtain ⟨_, -, z, -⟩ := get_inv p; cases z
      obtain ⟨t, _, z, k, rfl⟩ := ite_inv (get_runs w1 this) h
      cases t
      · obtain ⟨rfl, rfl, -⟩ := un.det k
        refine ⟨rfl, rfl, .inl ?_⟩
        cases y <;> simp_all [Val.truth]
      · obtain ⟨t, _, z, k', rfl⟩ := ite_inv (get_runs w0 nofun) k
        rw [truth_bit] at z; cases z
        rw [ite_self] at k'
        obtain ⟨rfl, rfl, -, rfl⟩ := un.det k'
        exact ⟨rfl, rfl, .inr rfl⟩
    obtain ⟨_, h⟩ | ⟨_, _, _, _, _, h3, s3, rfl⟩ := seq_inv s2
    · cases (mid h).1
    obtain ⟨-, rfl, k3⟩ := mid h3
    clear s2
    cases s3 with
    | op o a b =>
      cases o
      obtain ⟨_, z, p⟩ | ⟨_, z, -⟩ := one_inv a <;> cases z
      obtain ⟨_, u, z, -, -, rfl⟩ := get_inv p
      cases z; cases w1.symm.trans u; cases b; cases val; cases e
      rcases k3 with rfl | k3
      · exact (ne rfl).elim
      · simp only [List.append_nil, List.nil_append, List.append_assoc, List.head?_append, k3, Option.some_or]
        cases x.toNat.testBit 0 <;> rfl
    | opJump o a =>
      cases o
      obtain ⟨_, z, p⟩ | ⟨_, z, p⟩ := one_inv a <;> cases z
      obtain ⟨_, -, z, -⟩ := get_inv p; cases z
    | jump c => simp at c⟩

/-! ## Two calls with the same arguments -/

/-- A buffer of results, or an input. -/
def param (b : Bytes × Bool) : Param := if b.2 then .output b.1.length else .input b.1.length

def data (P : Program) : Mem := (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none, 0⟩ : Block)).toArray
def memory (P : Program) (l : List (Bytes × Bool)) : Mem := data P ++ (l.map fun b => (⟨(cells b.1).toArray, true, 1, none, 0⟩ : Block)).toArray
def place (P : Program) (l : List (Bytes × Bool)) (i : Nat) : Ptr := ⟨P.data.length + i, 0, l[i]!.1.length, 0⟩
def pointers (P : Program) (l : List (Bytes × Bool)) : List Val := (List.range l.length).map fun i => .ptr (place P l i)

variable {b : List (Bytes × Bool)}

theorem block {i} (h : i < b.length) : (memory P b)[P.data.length + i]? = some ⟨(cells b[i]!.1).toArray, true, 1, none, 0⟩ := by
  rw [memory, Array.getElem?_append_right (by simp [data])]; simp [data, h]

theorem cell {i k} (h : i < b.length) (hk : k < b[i]!.1.length) : (memory P b).cell (P.data.length + i) k = .byte ⟨b[i]!.1[k]⟩ := by
  simp [Mem.cell, block h, cells, hk, -List.getElem!_eq_getElem?_getD]

theorem room {i o n} (h : i < b.length) (k : o + n ≤ b[i]!.1.length) : (memory P b).room (plus (place P b i) o) n 1 = true := by
  simp only [Mem.room, Mem.ok, plus, place, block h]; simp [Block.aligned, cells, Nat.mod_one]; simpa using k

theorem zipped : (b.map param).zip (pointers P b) = (List.range b.length).map fun i => (param b[i]!, .ptr (place P b i)) :=
  List.ext_getElem (by simp [pointers]) fun i h1 h2 => by
    have : i < b.length := by simpa using h2
    simp [pointers, this]

theorem called {g : Sig} (hg : g.params = b.map param) : P.Loaded (memory P b) ∧ g.Fits (memory P b) (pointers P b) ∧
    g.Plain (memory P b) (pointers P b) ∧ g.inCells (memory P b) (pointers P b) = ((b.filter (!·.2)).map (·.1)).map cells := by
  let area (i : Nat) : Area := ⟨place P b i, b[i]!.1.length, 1, b[i]!.2⟩
  refine ⟨fun k d e => ?_, ⟨by simp [hg, pointers], (List.range b.length).map fun i => [area i], ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [memory, Array.getElem?_append_left (by simpa [data] using (List.getElem?_eq_some_iff.1 e).1)]; simp [data, e]
  · rw [hg, zipped, List.mapM_map]
    generalize List.range b.length = r
    induction r with
    | nil => rfl
    | cons i r ih =>
      rw [List.mapM_cons, ih]
      cases e : b[i]!.2 <;> simp [param, e, Param.output, Param.input, Param.areas, area, -List.getElem!_eq_getElem?_getD]
  · intro a ha
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at ha
    obtain ⟨_, ⟨i, hi, rfl⟩, ha⟩ := ha
    cases List.mem_singleton.1 ha
    have := room (P := P) (o := 0) hi (Nat.le_of_eq (Nat.zero_add _))
    exact ⟨((Mem.room_iff ..).1 this).1, fun _ => this⟩
  · rw [← List.flatMap_def, ← List.map_eq_flatMap, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h _ => by simp [Ptr.apart, area, place]; omega
  · intro n a i o j pub p hp k hk
    rw [hg, zipped] at hp
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hp
    cases (Prod.mk.inj e).2
    have : n = b[t]!.1.length := by
      have := (Prod.mk.inj e).1
      unfold param at this; split at this <;> cases this <;> rfl
    exact .inr ⟨_, by simpa [place] using cell (List.mem_range.1 ht) (this ▸ hk)⟩
  · have r : ∀ i < b.length, spanCells (memory P b) (place P b i) (0, b[i]!.1.length) = cells b[i]!.1 := fun i hi =>
      List.ext_getElem (by simp [spanCells, Mem.read, cells]) fun k h1 h2 => by
        have : k < b[i]!.1.length := by simpa [cells] using h2
        simpa [spanCells, Mem.read, cells, plus, place] using cell hi this
    rw [Sig.inCells, hg, zipped, List.flatMap_map]
    conv => rhs; rw [show b = (List.range b.length).map (b[·]!) from List.ext_getElem (by simp) fun i h _ => by simp [h]]
    generalize b.length = n at r
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih fun i hi => r i (by omega)]
      cases e : b[n]!.2 <;> simp [param, e, Param.output, Param.input, r n (by omega), -List.getElem!_eq_getElem?_getD]

/-- The inputs among the buffers. -/
def inputs (b : List (Bytes × Bool)) : List Bytes := (b.filter (!·.2)).map (·.1)

/-- A call on these inputs cannot return 0. -/
def Succeeds (μ : Meaning) (i : List Bytes) : Prop :=
  μ.pre i ∧ ¬μ.fails i ∧ ∀ o, o.map (·.length) = μ.sig.outSizes → μ.post i o → μ.sig.status = true → Spec.Keccak.little o.getLast! ≠ 0

/-- The part of the claims on leakage. -/
def Claimed (P : Program) (api : Perm → String → Meaning → Prop) : Prop := ∃ R, (∀ π, Consistent (R π)) ∧ Blind P R api

theorem claimed {B : Build} {api} (h : B.Proved api) : Claimed (linked B.text) api := let ⟨_, _, R, _, _, a, b⟩ := h; ⟨R.at, a, b⟩
theorem claimed_portable {P api} (h : Port.Proved P api) : Claimed (Port.withoutKeccak P) api := let ⟨_, R, _, _, a, b⟩ := h; ⟨R.at, a, b⟩

/-- Two round functions and two inputs with the same leakage and the same view, which differ in the bit. -/
theorem refuted {api f j o} (claim : Claimed P api) (t : Tells P f j o) {π π' : Perm} {μ μ' : Meaning}
    {b b' : List (Bytes × Bool)} (a : api π f μ) (a' : api π' f μ') (hg : μ.sig.params = b.map param) (sig : μ'.sig = μ.sig)
    (same : b'.map param = b.map param) (like : Like μ.sig μ.sig) (s : Succeeds μ (inputs b)) (s' : Succeeds μ' (inputs b'))
    (seen : μ'.seen (inputs b') = μ.seen (inputs b)) (view : @Meaning.view π' μ' (μ.seen (inputs b)) = @Meaning.view π μ (μ.seen (inputs b)))
    (hj : j < b.length) (ho : o < b[j]!.1.length) (len : b'.map (·.1.length) = b.map (·.1.length))
    (differ : b[j]!.1[o]!.toNat.testBit 0 ≠ b'[j]!.1[o]!.toNat.testBit 0) : False := by
  obtain ⟨R, ok, shown, h⟩ := claim
  obtain ⟨d, t⟩ := t
  have run {π μ b} (a : api π f μ) (hg : μ.sig.params = b.map param) (like : Like μ.sig μ.sig) (s : Succeeds μ (inputs b)) (hj : j < b.length)
      (ho : o < b[j]!.1.length) : d (shown f μ.sig (memory P b).size (pointers P b) (μ.seen (inputs b)) (@Meaning.view π μ (μ.seen (inputs b)))) =
        b[j]!.1[o]!.toNat.testBit 0 := by
    obtain ⟨-, X, Λ, k⟩ := ok π
    obtain ⟨c1, c2, c3, c4⟩ := called (P := P) hg
    obtain ⟨v, m', l, ev, rfl, res, -⟩ := h π X Λ k f μ a μ.sig like _ _ _ c1 c2 c3 c4 s.1
    refine (t X Λ _ _ (place P b j) ⟨b[j]!.1[o]⟩ v m' _ (by simp [pointers, hj]) ((Mem.room_iff ..).1 (room hj ho)).1
      (by rw [place, Nat.zero_add]; exact cell hj ho) ev ?_).trans (by rw [getElem!_pos _ o ho]; rfl)
    rintro rfl
    obtain ⟨outs, p, c, st⟩ := res.resolve_right fun x => s.2.1 x.2.1
    have sz := out_sizes c2 c st
    cases z : μ.sig.status <;> simp only [z, Bool.false_eq_true, ite_false, reduceCtorEq] at st
    refine s.2.2 outs sz p z ?_
    simp only [Sig.outCells, z, ite_true, encode_word] at c
    obtain ⟨os, u, rfl, -, o2⟩ := List.map_eq_append_iff.1 c.symm
    obtain ⟨w, rfl, hw⟩ := List.map_eq_singleton_iff.1 o2
    cases cells_inj hw
    simp; rfl
  have l : b'.length = b.length := by simpa using congrArg List.length len
  have at' (i : Nat) : b'[i]!.1.length = b[i]!.1.length := by
    have := congrArg (·[i]?) len
    by_cases c : i < b.length
    · simpa [c, l ▸ c] using this
    · simp [c, l ▸ c]
  have r' := run a' (sig ▸ same ▸ hg) (sig ▸ like) s' (l ▸ hj) (at' j ▸ ho)
  rw [sig, seen, view, show (memory P b').size = (memory P b).size by simp [memory, l],
    show pointers P b' = pointers P b by simp only [pointers, place, l, at'], run a hg like s hj ho] at r'
  exact differ r'

end PQ.Tells
