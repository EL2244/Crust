import Proof.Left.Final
import Proof.Left.Fast
import Proof.Left.Tables
import Proof.Left.Under
import Proof.Kem.Final
import Proof.Dsa.Final
import Proof.Sha3.Final
import Proof.Top.Actual
import Proof.Top.Called
import Proof.Kem.Backs
import Proof.Dsa.Backs
import Proof.Twin.KemSame
import Proof.Twin.DsaSame
/-! # From the kernel's runs of the checker to the claim on a target -/
namespace PQ.Left
open NistP.Edge PQ.Top
open Spec.Keccak (real)

/-- The routines of a target. -/
structure Table where
  a64 : Bool
  wipe : String
  rows : List (String × Row)

def Table.names (T : Table) : List String := T.wipe :: "memcmp" :: "spoil" :: T.rows.map (·.1)

def kemTable (B : Kem.Build) : Table := ⟨B.L.T.a64, B.wipe, kemRows B⟩
def dsaTable (B : Dsa.Build) : Table := ⟨B.shape.a64, B.wipe, dsaRows B⟩
def sha3Table (N : Sha3.Pair) : Table :=
  let one (f : String) (r : Nat) := (List.range' 1 12).map fun n => (f, rowOf (Keccak.oneSig N.a64 N.stack r n) noFlow)
  ⟨N.a64, "wipe", one N.a 17 ++ one N.b 21⟩

def selectBy (c : Nat) : List Nat → List (String × Row) → List Row
  | k :: u, e :: l => bif Nat.beq k c then e.2 :: selectBy c u l else selectBy c u l
  | _, _ => []

/-- `rowsOf`, with the names as numbers. -/
def Table.by (T : Table) (names : List Nat) (f : String) (a : List V) : Option (List Row) :=
  match names with
  | w :: m :: s :: l => bif Nat.beq (key f) w then rowsOf T.a64 f [] f a else bif Nat.beq (key f) m then rowsOf T.a64 "" [] "memcmp" a
    else bif Nat.beq (key f) s then rowsOf T.a64 "" [] "spoil" a else some (selectBy (key f) l T.rows)
  | _ => none

theorem beq_key {f g : String} : Nat.beq (key f) (key g) = decide (f = g) := by
  by_cases e : f = g
  · simp [e]
  · rw [decide_eq_false e]; exact Bool.eq_false_iff.2 fun z => e (key_inj (Nat.eq_of_beq_eq_true z))

theorem Table.by_eq (T : Table) : T.by (T.names.map key) = rowsOf T.a64 T.wipe T.rows := funext fun f => funext fun a => by
  have : ∀ l : List (String × Row), selectBy (key f) ((l.map (·.1)).map key) l = select f l := fun l => by
    induction l with
    | nil => rfl
    | cons e l ih => simp only [List.map, selectBy, select, beq_key, ih]; split <;> simp [*]
  simp only [Table.by, Table.names, List.map, beq_key, this, rowsOf, sized]
  by_cases a : f = T.wipe
  · simp [a]
  by_cases b : f = "memcmp"
  · simp [b, b ▸ a]
  by_cases c : f = "spoil"
  · simp [c, c ▸ a]
  · simp [a, b, c]

theorem select_named {f} : ∀ {l : List (String × Row)}, select f l ≠ [] → f ∈ l.map (·.1)
  | e :: l, h => by
    rw [select] at h; split at h
    · simp [*]
    · exact List.mem_cons_of_mem _ (select_named h)

theorem Table.named {T : Table} {f a l} (h : rowsOf T.a64 T.wipe T.rows f a = some l) (ne : l ≠ []) : f ∈ T.names := by
  by_cases c : f ∈ [T.wipe, "memcmp", "spoil"]
  · exact List.mem_append_left _ c
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at c
    simp only [rowsOf, sized, c, ite_false, Option.getD_none, Option.some.injEq] at h
    exact List.mem_append_right [_, _, _] (select_named (h ▸ ne))

def among (k : Nat) : List Nat → Bool
  | [] => false
  | x :: l => Nat.beq k x || among k l

theorem among_iff {k} : ∀ {l}, among k l = true ↔ k ∈ l
  | [] => by simp [among]
  | _ :: _ => by simp [among, among_iff]

def sameKeys : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: r => Nat.beq a b && sameKeys l r
  | _, _ => false

theorem sameKeys_ok : ∀ {l r}, sameKeys l r = true → l = r
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [sameKeys, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, sameKeys_ok h.2]

def apartKeys : List Nat → List Nat → Bool
  | [], _ => true
  | k :: l, u => !among k l && !among k u && apartKeys l u

theorem apartKeys_ok : ∀ {l u}, apartKeys l u = true → l.Nodup ∧ ∀ k ∈ l, k ∉ u
  | [], _, _ => by simp
  | k :: l, u, h => by
    simp only [apartKeys, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, among_iff] at h
    exact ⟨List.nodup_cons.2 ⟨h.1.1, (apartKeys_ok h.2).1⟩, List.forall_mem_cons.2 ⟨h.1.2, (apartKeys_ok h.2).2⟩⟩

/-- The numbers of the functions of the program and of the routines. -/
structure Keyed (P : Program) (T : Table) (funcs names : List Nat) : Prop where
  defined : P.funcs.map (key ·.1) = funcs
  listed : T.names.map key = names
  apart : apartKeys funcs names = true

/-- The functions among `reached`, callers first. -/
def chosen (P : Program) (funcs reached : List Nat) : List (Nat × Func) := ((funcs.zip (P.funcs.map (·.2))).filter (among ·.1 reached)).reverse

def envOf (P : Program) (T : Table) (names keep readers : List Nat) : Env := ⟨P.data.length, T.by names, keep, readers, 40, 400⟩

def runs (P : Program) (T : Table) (funcs names keep readers reached : List Nat) (done : List Piece) (f : String) (a : List (V × Obj)) : Bool :=
  (callsWith (envOf P T names keep readers) done (chosen P funcs reached) f (a.map (·.1)) ⟨[], a.map (·.2), [], []⟩).isSome

def piece (P : Program) (T : Table) (funcs names keep readers reached : List Nat) (d : Piece) : Bool :=
  d.check (envOf P T names keep readers) (chosen P funcs reached)

def Passes (P : Program) (T : Table) (f : String) (a : List (V × Obj)) : Prop :=
  ∃ E fs, E.data = P.data.length ∧ E.rows = rowsOf T.a64 T.wipe T.rows ∧ (∀ f ∈ T.names, P.funcs.lookup f = none) ∧ Found P fs ∧ check E fs f a = true

theorem lookup_of_nodup : ∀ {l : List (String × Func)} {e}, (l.map (key ·.1)).Nodup → e ∈ l → l.lookup e.1 = some e.2
  | x :: l, e, h, m => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 m with rfl | m
    · simp [List.lookup]
    · have : e.1 ≠ x.1 := fun z => h.1 (List.mem_map.2 ⟨e, m, congrArg key z⟩)
      rw [List.lookup, beq_false_of_ne this]; exact lookup_of_nodup h.2 m

theorem Keyed.passes {P T funcs names keep readers reached done f a} (k : Keyed P T funcs names)
    (pieces : ∀ d ∈ done, piece P T funcs names keep readers reached d = true) (h : runs P T funcs names keep readers reached done f a = true) :
    Passes P T f a := by
  obtain ⟨rfl, rfl, ap⟩ := k
  obtain ⟨nd, ap⟩ := apartKeys_ok ap
  refine ⟨envOf P T (T.names.map key) keep readers, chosen P (P.funcs.map (key ·.1)) reached, rfl, T.by_eq, fun f hf => ?_, fun e he => ?_, by rwa [runs, callsWith_eq pieces] at h⟩
  · cases z : P.funcs.lookup f with
    | none => rfl
    | some F =>
      obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 z
      exact absurd (List.mem_map_of_mem hf) (ap _ (List.mem_map.2 ⟨(f, F), by rw [e]; simp, rfl⟩))
  · refine Found.of (fun _ => lookup_of_nodup nd) e ?_
    have := (List.mem_filter.1 (List.mem_reverse.1 he)).1
    rwa [List.zip_map'] at this

theorem Passes.leaves {P T f a o} {R api : Perm → String → Meaning → Prop} {π X Λ μ g} (h : Passes P T f a) (lists : Lists (R π) (rowsOf T.a64 T.wipe T.rows))
    (one : ∀ f μ μ' m m' args, R π f μ → R π f μ' → μ.sig.Fits m args true → μ'.sig.Fits m' args true → μ = μ') (blind : Blind P R api)
    (ok : ∀ f μ, R π f μ → Obeys X f μ ∧ Shows Λ f μ ∧ Local X f μ) (ha : api π f μ) (like : Like μ.sig g) 
    (b : ∀ m args ins, g.Fits m args → g.inCells m args = ins.map cells → μ.pre ins → Begins o args g.params a) :
    Leaves P X Λ f { μ with sig := g } o :=
  let ⟨_, _, d, r, ab, fo, c⟩ := h
  Left.leaves ok one (fun _ _ k => blind.steady π k ha g like) d (r ▸ lists) (fun _ _ _ e ne => ab _ (T.named (r ▸ e) ne)) fo b c

/-! ## The three families -/

deriving instance DecidableEq for Part, Open

theorem remaining_eq (t f : String) : remaining t (f ++ t) = remaining "" f := by
  have : ∀ l : List (String × Open), (l.map fun e => (e.1 ++ t, e.2)).lookup (f ++ t) = l.lookup f := fun l => by
    induction l with
    | nil => rfl
    | cons e l ih => simp only [List.map, List.lookup, ih]; congr 1; simp [BEq.beq]
  simp only [remaining, ← this, List.map_append, List.map_map, Function.comp_def, String.append_empty]

theorem little_eq {n} (h : n < 2 ^ 64) : Spec.Keccak.little (word n) = n := by
  simp only [word, Spec.Keccak.little, List.foldr, List.range, List.range.loop, List.map, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

/-- A length that the precondition ties to its string is the size of the buffer. -/
theorem length_eq {g0 g : Sig} {m args} {ins : List Bytes} {j n} (like : Like g0 g) (r : regular g0.params = true) (fits : g.Fits m args)
    (hi : g.inCells m args = ins.map cells) (e : g.params[j]? = some (.input n)) (e' : g0.params[j + 1]? = some (.word true))
    (h : Spec.Keccak.little ins[before count g0.params j + 1]! = ins[before count g0.params j]!.length) : args[j + 1]? = some (.int n) := by
  obtain ⟨len, A, hA, -⟩ := fits_get fits
  obtain ⟨_, e1, k⟩ := like_get like e'
  cases k
  have flat : ∀ {l : List Param}, regular l = true → ∀ a ∈ l, ∀ n al i pub f c s, a ≠ .pointers n al i pub f c s := fun {l} r => by
    fun_induction regular l <;> simp_all
  have same : ∀ i, before (fun x => (inOf m x).length) (g.params.zip args) i = before count g0.params i :=
    before_congr (by simp [len, like.2.1]) fun i ⟨a, x⟩ q ha hq => by
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 ha
      obtain ⟨_, h3, k⟩ := like_get like hq
      cases h1.symm.trans h3
      obtain ⟨_, h4, h5, -⟩ := hA i a h1
      cases h2.symm.trans h4
      split at k
      · obtain ⟨_, rfl⟩ := k
        obtain ⟨_, rfl, -⟩ := areas_buffer h5
        cases free_eq ‹_›; rfl
      · subst k
        have := flat r a (List.mem_of_getElem? hq)
        cases a
        case pointers => exact absurd rfl (this _ _ _ _ _ _ _)
        all_goals cases x <;> simp_all [inOf, count, Param.areas]
  obtain ⟨x, u1, u2, -⟩ := hA j _ e
  obtain ⟨p, rfl, -⟩ := areas_buffer u2
  obtain ⟨y, v1, v2, -⟩ := hA (j + 1) _ e1
  obtain ⟨v, rfl, lt⟩ : ∃ v, y = .int v ∧ v < 2 ^ 64 := by cases y <;> simp_all [Param.areas]
  have z1 := List.getElem?_zip_eq_some.2 (show _ ∧ _ from ⟨e, u1⟩ : g.params[j]? = some (Param.input n, Val.ptr p).1 ∧ args[j]? = some (Param.input n, Val.ptr p).2)
  have z2 := List.getElem?_zip_eq_some.2 (⟨e1, v1⟩ : g.params[j + 1]? = some (Param.word true, Val.int v).1 ∧ args[j + 1]? = some (Param.word true, Val.int v).2)
  have a1 := flat_get (F := inOf m) (t := 0) z1 (by simp [inOf, Param.input])
  have a2 := flat_get (F := inOf m) (t := 0) z2 (by simp [inOf])
  have step : before count g0.params (j + 1) = before count g0.params j + 1 := by
    rw [← same, ← same]
    have : ∀ {l : List (Param × Val)} {j a}, l[j]? = some a → before (fun x => (inOf m x).length) l (j + 1) = before (fun x => (inOf m x).length) l j + (inOf m a).length :=
      fun {l} => by induction l with
        | nil => nofun
        | cons _ _ ih => intro j a e; cases j with
          | zero => cases e; cases ‹List _› <;> simp [before]
          | succ j => simp only [before, ih e, Nat.add_assoc]
    exact this z1
  rw [← inCells_eq, hi, same, Nat.add_zero, List.getElem?_map] at a1 a2
  rw [step] at a2
  simp only [inOf, Param.input, encode_word, List.map_cons, List.getElem?_cons_zero, Option.map_eq_some_iff] at a1 a2
  obtain ⟨s, b1, b2⟩ := a1
  obtain ⟨w, c1, c2⟩ := a2
  cases cells_inj c2
  have ls : s.length = n := by simpa [cells, spanCells] using congrArg List.length b2
  simp only [List.getElem!_eq_getElem?_getD, b1, c1, Option.getD_some, ls] at h
  rw [v1, ← h, little_eq lt]

def kemJob (B : Kem.Build) (s : Spec.Kem.Params) (n : Nat) : List (V × Obj) :=
  start ((MlKem.remaining s.k).getD n ("", {})).2 (B.function s n real).sig.params 0

theorem kem_remaining : ∀ s ∈ Kem.sets, ∀ n ∈ List.range 8,
    remaining "" ("fastpq_mlkem" ++ s.1 ++ "_" ++ Kem.called[n]! ++ "_") = ((MlKem.remaining s.2.k).getD n ("", {})).2 := by decide +kernel

def kemShape (B : Kem.Build) : Bool := Kem.sets.all fun s => (List.range 8).all fun n =>
  regular (B.function s.2 n real).sig.params && !(B.function s.2 n real).sig.params.any isFree

theorem kem_shapes : ∀ B ∈ [Kem.avx2Build, Kem.avx512yBuild, Kem.avx512Build, Kem.zenBuild, Kem.neonBuild, Kem.sha3Build, Kem.v2Build, Kem.appleBuild],
    kemShape B = true := by decide +kernel

theorem kem_cleared {B : Kem.Build} {asm text P C} (b : B.Backed asm) (tables : B.blunt = true ∧ plainNames B.wipe (kemRows B) = true)
    (shape : kemShape B = true)
    (stands : ∀ e ∈ called text, PQ.Build.Stands ⟨B.L.T.a64, asm, text⟩ P C e.1 e.2)
    (blind : Blind (linked text) (@Kem.Build.Routines · B) fun _ : Perm => Kem.api (Kem.keys B.L) B.name)
    (h : ∀ s ∈ Kem.sets, ∀ n ∈ List.range 8, Passes (linked text) (kemTable B) ("fastpq_mlkem" ++ s.1 ++ "_" ++ Kem.called[n]! ++ "_" ++ B.name) (kemJob B s.2 n)) :
    ∃ K, PQ.Build.Cleared ⟨B.L.T.a64, asm, text⟩ (fun _ => MlKem.api K B.name) (remaining B.name) := by
  have F := b.formed text P C
  refine ⟨_, (Build.cleared_of F (fun _ => Kem.Build.ignores tables.1) stands blind fun π X Λ ok f μ a g like => ?_).matches (Twin.Kem.raised _ _)⟩
  obtain ⟨s, hs, e, he, rfl, rfl⟩ := id a
  obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem he
  have hn : n ∈ List.range 8 := List.mem_range.2 lt
  have : (Kem.functions s.2 (Kem.keys B.L))[n].1 = Kem.called[n]! ∧ (Kem.functions s.2 (Kem.keys B.L))[n].2.sig = (B.function s.2 n real).sig := by
    match n, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact ⟨rfl, rfl⟩
  have sh := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 shape s hs) n hn)
  rw [this.1] at a ⊢
  rw [remaining_eq, kem_remaining s hs n hn]
  exact (h s hs n hn).leaves (kem_lists b.sane tables.2) (F.one π) blind ok a like fun _ _ _ _ _ _ =>
    begins (this.2 ▸ like) sh.1 fun _ _ e => absurd (List.any_eq_true.2 ⟨_, List.mem_of_getElem? e, rfl⟩) (by simpa using sh.2)

def dsaOpen : Option Dsa.Fn → Open
  | none => { before := [{ j := 1 }, { j := 3 }, { j := 5 }] }
  | some φ => (MlDsa.remaining.getD (Dsa.Fn.all.idxOf φ) ("", {})).2

def dsaJob (B : Dsa.Build) (n : Nat) (φ : Option Dsa.Fn) : List (V × Obj) := start (dsaOpen φ) (B.sig n φ).params 0

theorem dsa_remaining : ∀ i ∈ Dsa.offered, remaining "" (Dsa.nameOf "" i) = dsaOpen i.2 := by decide +kernel

/-- The place of the first string of any length among the inputs. -/
def firstText (P : Spec.Dsa.Params) : Option Dsa.Fn → Option Nat
  | none | some .verify => some 2
  | some .sign => some 1
  | some .signPrepared => some (Dsa.signerCount P)
  | some .verifyPrepared => some (Dsa.verifierCount P + 1)
  | _ => none

theorem lengths [Perm] {B : Dsa.Build} {n φ k ins} (e : firstText (Dsa.setOf n) φ = some k) (h : (B.function n φ).pre ins) : Dsa.Lengths ins k := by
  rcases φ with _ | φ
  · cases e; exact h.2
  · cases φ <;> cases e <;> first | exact h | exact h.2

def dsaShape (B : Dsa.Build) : Bool := Dsa.offered.all fun i => let g := (B.sig i.1.2 i.2).params
  regular g && g.zipIdx.all fun x => !isFree x.1 || (match g[x.2 + 1]? with | some (.word true) => true | _ => false) &&
    (firstText (Dsa.setOf i.1.2) i.2).any fun k => before count g x.2 == k || before count g x.2 == k + 2

theorem dsa_shapes : ∀ B ∈ [Dsa.avx2, Dsa.avx512y, Dsa.avx512, Dsa.zen, Dsa.neonB, Dsa.sha3, Dsa.v2, Dsa.apple], dsaShape B = true := by decide +kernel

theorem holds_tr {T K} (k : ∀ P, Twin.Dsa.Keyed P (Dsa.keys T) K) : K.HoldsTr := fun P sk i h => ⟨(k P).signer ▸ rfl, by
  rw [← (k P).Signer] at h
  rw [show i[0]! = _ from h.2.1]; simp [Math.Dsa.part, MlDsa.part, List.drop_take]⟩

theorem dsa_cleared {B : Dsa.Build} {asm text} (b : B.Backed asm) (tables : B.blunt = true ∧ plainNames B.wipe (dsaRows B) = true)
    (shape : dsaShape B = true)
    (stands : ∀ e ∈ called text, PQ.Build.Stands ⟨B.shape.a64, asm, text⟩ (fun _ => True) (fun i o => Math.Dsa.Below 2 (Dsa.small i) → B.T.C o (Dsa.small i)) e.1 e.2)
    (blind : Blind (linked text) (@Dsa.Build.Routines · B) fun _ : Perm => Dsa.api (Dsa.keys B.T) B.name)
    (h : ∀ i ∈ Dsa.offered, Passes (linked text) (dsaTable B) (Dsa.nameOf B.name i) (dsaJob B i.1.2 i.2)) :
    ∃ K : MlDsa.Keys, K.HoldsTr ∧ PQ.Build.Cleared ⟨B.shape.a64, asm, text⟩ (fun _ => MlDsa.api K B.name) (remaining B.name) := by
  have F := b.formed text
  obtain ⟨K, keyed⟩ := Twin.Dsa.keys_up (Dsa.keys_sized (T := B.T))
  refine ⟨K, holds_tr keyed, (Build.cleared_of F (fun _ => Dsa.Build.ignores tables.1) stands blind fun π X Λ ok f μ a g like => ?_).matches
    (Twin.Dsa.matching keyed _).1⟩
  obtain ⟨i, hi, rfl, rfl⟩ := Dsa.offered_all a
  have k : Dsa.nameOf B.name i = Dsa.nameOf "" i ++ B.name := by rcases i with ⟨_, _ | _⟩ <;> simp [Dsa.nameOf]
  obtain ⟨r, sh⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 shape i hi)
  have like0 : Like (B.sig i.1.2 i.2) g := B.function_sig π ▸ like
  rw [show remaining B.name (Dsa.nameOf B.name i) = dsaOpen i.2 by rw [k, remaining_eq, dsa_remaining i hi]]
  refine (h i hi).leaves (dsa_lists tables.2) (F.one π) blind ok a like fun m args ins fits hin pre => begins like0 r fun j n e e' => ?_
  have := List.all_eq_true.1 sh (_, j) (List.mem_zipIdx_iff_getElem?.2 e)
  simp only [isFree, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.any_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  obtain ⟨w, k, hk, z⟩ := this
  have := lengths hk pre
  refine length_eq like0 r fits hin e' (by split at w; assumption; cases w) ?_
  rcases z with z | z <;> rw [z]
  exacts [this.1, this.2]

/-- The state, of which the counters are equal, the string or output, and the length. -/
def sha3Job (out : Bool) : List (V × Obj) :=
  [(.ptr (.arg 0) (some 0), object { before := [{ j := 0, lo := 200, hi := some 216 }] } 0 220 true), (.text 1, ⟨0, 0, true, true, out, 0, 0⟩), (.length 1, noObject)]

theorem sha3_remaining : ∀ f ∈ ["fastpq_sha3_absorb_", "fastpq_sha3_squeeze_"],
    remaining "" f = { before := [{ j := 0, lo := 200, hi := some 216 }] } := by decide +kernel

theorem sha3_cleared {B : PQ.Build} {N : Sha3.Pair} {t P C} (F : B.Formed P C (@Sha3.Pair.Routines · N) ∧
      Blind (linked B.text) (@Sha3.Pair.Routines · N) fun _ : Perm => Sha3.api Sha3.Stands t) (stands : ∀ e ∈ called B.text, B.Stands P C e.1 e.2)
    (names : plainNames "wipe" (sha3Table N).rows = true)
    (h : Passes (linked B.text) (sha3Table N) ("fastpq_sha3_absorb_" ++ t) (sha3Job false) ∧ Passes (linked B.text) (sha3Table N) ("fastpq_sha3_squeeze_" ++ t) (sha3Job true)) :
    ∃ Is, Sha3.Proper Is ∧ B.Cleared (fun _ => Sha3.api Is t) (remaining t) := by
  refine ⟨_, Sha3.stands_proper, Build.cleared_of F.1 (fun _ => N.ignores) stands F.2 fun π X Λ ok f μ a g like => ?_⟩
  have lists : Lists N.Routines (rowsOf N.a64 "wipe" (sha3Table N).rows) := lists_of names fun _ _ ⟨n, hn, r⟩ => .inl <| by
    have m : n ∈ List.range' 1 12 := List.mem_range'_1.2 (by omega)
    rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem m), rfl, rfl, noFlow_ok _⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem m), rfl, rfl, noFlow_ok _⟩
  have begin : ∀ {f out x y args n}, f ∈ ["fastpq_sha3_absorb_", "fastpq_sha3_squeeze_"] → x = (if out then .output n else .input n) →
      y = .word true ∨ y = .const n → args[2]? = some (.int n) → Begins (remaining t (f ++ t)) args [Sha3.object, x, y] (sha3Job out) :=
    fun {f out x y args n} hf hx hy hn => remaining_eq .. ▸ sha3_remaining f hf ▸ ⟨rfl, fun
    | 0, _, _, p, q => by cases p; cases q; exact ⟨rfl, fun _ => partMask_among, .inl ⟨rfl, nofun⟩, rfl, by simp, fun _ => object_starts⟩
    | 1, _, _, p, q => by
      cases p; cases q; subst hx
      cases out <;> exact ⟨rfl, by simp, .inr ⟨rfl, hn⟩, rfl, by simp, fun i d => absurd (.inr ⟨rfl, Nat.zero_le _⟩) d⟩
    | 2, _, _, p, q => by cases p; cases q; rcases hy with rfl | rfl <;> exact ⟨rfl, by simp [noObject], .inr ⟨_, rfl, rfl⟩⟩⟩
  have three : ∀ {a b c}, μ.sig.params = [a, b, c] → isFree a = false → isFree c = false → ∃ y, g.params = [a, y, c] ∧ if isFree b then ∃ n, y = .input n else y = b :=
    fun {a b c} e p q => by
      obtain ⟨_, h0, k0⟩ := like_get like (i := 0) (a := a) (by rw [e]; rfl)
      obtain ⟨y, h1, k1⟩ := like_get like (i := 1) (a := b) (by rw [e]; rfl)
      obtain ⟨_, h2, k2⟩ := like_get like (i := 2) (a := c) (by rw [e]; rfl)
      simp only [p, q, Bool.false_eq_true, ite_false] at k0 k2
      subst k0 k2
      have len := like.2.1.trans (congrArg List.length e)
      match g.params, len, h0, h1, h2 with
      | [_, _, _], _, h0, h1, h2 => cases h0; cases h1; cases h2; exact ⟨_, rfl, k1⟩
  rcases id a with ⟨rfl, rfl⟩ | ⟨rfl, n, -, rfl⟩
  · obtain ⟨y, e, n, rfl⟩ := three rfl rfl rfl
    exact h.1.leaves lists (F.1.one π) F.2 ok a like fun m args ins fits hin pre =>
      e ▸ begin (.head _) rfl (.inl rfl) (length_eq like rfl fits hin (j := 1) (by rw [e]; rfl) rfl pre.2)
  · obtain ⟨y, e, k⟩ := three rfl rfl rfl
    obtain rfl : y = .output n := by simpa [Param.output, isFree] using k
    exact h.2.leaves lists (F.1.one π) F.2 ok a like fun m args ins fits _ _ =>
      e ▸ begin (.tail _ (.head _)) rfl (.inr rfl) (fits.const (i := 2) (by rw [e]; rfl))

/-! ## Commands -/

set_option maxRecDepth 100000 in
kernelize runs
set_option maxRecDepth 100000 in
kernelize piece
kernelize apartKeys

/-- The offsets of the counters that `start` sets, except the first, which only grows. -/
def counters : Code → List Nat
  | .seq a b => counters a ++ counters b
  | .store 8 (.step 1 _ (.get 0) (.num o)) (.num _) => [o]
  | _ => []

def readers : List String := ["message_state", "absorb_at", "squeeze_at"]

def apart (f : String) : Bool := f.startsWith "attempt"

open Lean Elab Command Meta

/-- `left_keys N P T` proves `N : Keyed (linked P) T N.funcs N.names`. -/
elab "left_keys " N:ident P:ident T:term:max : command => do
  let n := (← getCurrNamespace) ++ N.getId
  liftTermElabM <| deep do
    let p ← unsafe evalExpr Program (mkConst ``Program) (mkConst (← realizeGlobalConstNoOverload P))
    let t ← unsafe evalExpr Table (mkConst ``Table) (← instantiateMVars (← Term.elabTermEnsuringType T (mkConst ``Table)))
    Isa.Kernel.M.run do
      discard <| Isa.Kernel.addPlain (n ++ `funcs) (toTypeExpr (List Nat)) (toExpr ((linked p).funcs.map (key ·.1)))
      discard <| Isa.Kernel.addPlain (n ++ `names) (toTypeExpr (List Nat)) (toExpr (t.names.map key))
  elabCommand (← `(theorem $N : Keyed (linked $P) $T $(mkIdent (n ++ `funcs)) $(mkIdent (n ++ `names)) := 
    ⟨sameKeys_ok (by kernel_rfl), sameKeys_ok (by kernel_rfl), apartKeys.k_eq ▸ show apartKeys.k _ _ = true by kernel_rfl⟩))

deriving instance ToExpr for Left.Ref
deriving instance ToExpr for Left.V
deriving instance ToExpr for Left.Obj
deriving instance ToExpr for Left.Fact
deriving instance ToExpr for Left.S
deriving instance ToExpr for Left.Res
deriving instance ToExpr for Left.Piece

/-- Like `callsWith`; the calls of the functions `apart` are recorded. -/
unsafe def recording (E : Env) (apart : List Nat) (log : IO.Ref (List Piece)) : List (Nat × Func) → Calls
  | [], f, a, s => calls E [] f a s
  | (g, F) :: r, f, a, s => if key f != g then recording E apart log r f a s else
    if !apart.contains g then body E (recording E apart log r) g F a s else
      (body E (callsWith E [] r) g F a s).map fun o => unsafeBaseIO do log.modify (⟨g, a, s, o⟩ :: ·); return o

/-- `left_run N P T K f a` runs the checker in the kernel and proves `N : Passes (linked P) T f a`. Attempts at signing are run one by one. -/
elab "left_run " N:ident P:ident T:term:max K:ident f:str a:term:max : command => do
  let n := (← getCurrNamespace) ++ N.getId
  let k ← liftTermElabM (realizeGlobalConstNoOverload K)
  let count ← liftTermElabM <| deep do
    let p := linked (← unsafe evalExpr Program (mkConst ``Program) (mkConst (← realizeGlobalConstNoOverload P)))
    let t ← unsafe evalExpr Table (mkConst ``Table) (← instantiateMVars (← Term.elabTermEnsuringType T (mkConst ``Table)))
    let ty ← Term.elabType (← `(List (V × Obj)))
    let x ← unsafe evalExpr (List (V × Obj)) ty (← instantiateMVars (← Term.elabTermEnsuringType a ty))
    let step (l : List String) := (l ++ allFns (p.funcs.filter (l.contains ·.1))).eraseDups
    let reached := (Nat.repeat step 12 [f.getString]).filter fun f => (p.funcs.lookup f).isSome
    let keep := (p.funcs.filter fun e => reached.contains e.1 && e.1.startsWith "start").flatMap fun e => (counters e.2.body).tail
    let log ← IO.mkRef []
    let ok := unsafe recording (envOf p t (t.names.map key) keep (readers.map key)) ((reached.filter apart).map key) log
      (chosen p (p.funcs.map (key ·.1)) (reached.map key)) f.getString (x.map (·.1)) ⟨[], x.map (·.2), [], []⟩
    if ok.isNone then throwError "the checker refuses {f.getString}"
    let done := (← log.get).foldl (fun l d => if (recall d.g d.a d.s l).isSome then l else d :: l) []
    Isa.Kernel.M.run do
      for (x, l) in [(`reached, reached.map key), (`readers, readers.map key), (`keep, keep)] do
        discard <| Isa.Kernel.addPlain (n ++ x) (toTypeExpr (List Nat)) (toExpr l)
      for (d, i) in done.zipIdx do discard <| Isa.Kernel.addPlain (n ++ .mkSimple s!"piece{i}") (mkConst ``Piece) (toExpr d)
    return done.length
  let id (x : Name) := mkIdent (n ++ x)
  let common := #[← `(linked $P), T, mkIdent (k ++ `funcs), mkIdent (k ++ `names), id `keep, id `readers, id `reached]
  let pieces := (List.range count).toArray.map fun i => id (.mkSimple s!"piece{i}")
  let mut all ← `(nofun)
  for i in (List.range count).reverse do
    let name := mkIdent (N.getId ++ .mkSimple s!"ran{i}")
    elabCommand (← `(theorem $name : piece $common* $(pieces[i]!) = true := piece.k_eq ▸ show piece.k $common* $(pieces[i]!) = true by kernel_rfl))
    all ← `(List.forall_mem_cons.2 ⟨$name, $all⟩)
  elabCommand (← `(theorem $N : Passes (linked $P) $T $f $a :=
    Keyed.passes (done := [$pieces,*]) $K $all (runs.k_eq ▸ show runs.k $common* [$pieces,*] $f $a = true by kernel_rfl)))

end PQ.Left
