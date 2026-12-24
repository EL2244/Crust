import NistP.Small.Text.Survey
import NistP.Small.Port.Sound
/-! # What calls that read a seed clear on the portable machine (statement, check and soundness) -/
namespace NistP.Small.Port
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.Small.Text
open Rust (onceWords workSize peerRoom)

/-- Place e.1 of the results holds the input or constant e.2. -/
def Hold (l : List (ℕ × Atom)) (x y : List W) : Prop := ∀ e ∈ l, y[e.1]? = some (e.2.eval (x.getD · 0))
/-- The call ends for all inputs with the results always, and if it fails also those of refused. -/
def Clears (P : Program) (Y : Outside) (u : Sum) (always refused : List (ℕ × Atom)) : Prop := ∀ m args x, P.Loaded m → Sym.Ins m u.objs u.params args x →
  (u.params.zip args).Pairwise (PairOk u) → ∃ y, Edge.Call P Y u.name args m (u.Gives m args y) ∧ Hold always x y ∧ (y.getLast? ≠ some 0 → Hold refused x y)

def zeros (first n : ℕ) : List (ℕ × Atom) := (List.range' first n).map (·, .c 0)
/-- n results from first on are the inputs from at' on. -/
def same (first at' n : ℕ) : List (ℕ × Atom) := (List.range n).map fun j => (first + j, .n (at' + j))
/-- Under Rust.caller, the results are the output and the work area: the tables of a point seen once, then the memory and the other words (Rust.stretches). -/
def workOut (D : Dump) (a : ℕ) : ℕ := cellsOf (outBytes D.form.size a)
def workIn (D : Dump) (a : ℕ) : ℕ := 89 + (tableWords D a).1
/-- The words behind the memory are as they were. -/
def rest (D : Dump) (a : ℕ) : List (ℕ × Atom) := let n := onceWords + memoryWords; same (workOut D a + n) (workIn D a + n) (workSize - n)
def ecdhPaths : List (List Bool) := [[true, true, true, true], [true, true, true, false], [true, true, false], [true, false], [false]]
/-- After ecdh slots, digits and scratch are zero, and the words behind the tables and the memory are as they were. -/
def afterEcdh (D : Dump) : List (ℕ × Atom) := let n := Seam.words D 2; zeros (workOut D 1 + onceWords) fieldAt ++ same (workOut D 1 + n) (workIn D 1 + n) (onceWords - n) ++ rest D 1
/-- ecdh_prepared, with a peer of the curve's field or of another. -/
def prepared (D : Dump) (curve programs : List ℕ) (pad skew : ℕ) (valid : Bool) (objects : ℕ) : String :=
  (Rust.caller D curve programs pad skew 5 0 true objects).replace "in[63]);" s!"{valid.toNat});"
/-- The tables of a point seen once are as they were; slots, digits and scratch are zero, or, for another field, all is as it was. -/
def afterPrepared (D : Dump) (valid : Bool) : List (ℕ × Atom) :=
  (if valid then zeros (workOut D 5 + onceWords) fieldAt ++ same (workOut D 5) (workIn D 5) onceWords else same (workOut D 5) (workIn D 5) (onceWords + memoryWords)) ++ rest D 5
/-- prepare_peer on words that are inputs behind the seed.  Behind the results lie the work area up to the end of the memory, and these words. -/
def showing (D : Dump) (curve programs : List ℕ) (pad skew objects : ℕ) : String :=
  let k := Seam.words D 3 + 18
  ((Rust.preparer D curve programs pad skew 3 objects).replace "  int status = " s!"  copy(tables, in + {Prep.seedAt D 3 + 4}, {peerRoom});\n  int status = ").replace
    "  return status;" s!"  copy(out + {k}, fastp_at(W, B, w), {onceWords}), copy(out + {k + onceWords}, fastp_at(W, B, w + {8 * onceWords}), {memoryWords}), copy(out + {k + onceWords + memoryWords}, tables, {peerRoom});\n  return status;"
def shownPeer (D : Dump) : Sum := let u := Prep.entry D 3; { u with objs := u.objs.map fun h => { h with len := h.len + 8 * (peerRoom + if h.out then onceWords + memoryWords else 0) } }
/-- The tables of a point seen once are as they were; the memory is zero; the peer's words but for tables, from start on, and seed are as they were. -/
def afterPeer (D : Dump) (start : ℕ) : List (ℕ × Atom) :=
  let (n, s) := (Seam.words D 3, Prep.seedAt D 3 + 4)
  let o := n + 18 + onceWords + memoryWords
  same (n + 18) (36 + n) onceWords ++ zeros (n + 18 + onceWords) memoryWords ++ same o s start ++ same (o + start + n) (s + start + n) (peerTables - n) ++ same (o + start + (peerTables + 4)) (s + start + (peerTables + 4)) (7 - start)
/-- The tables are as they were too, and the words of the seed are zero. -/
def asBefore (D : Dump) (start : ℕ) : List (ℕ × Atom) :=
  let o := Seam.words D 3 + 18 + onceWords + memoryWords + start
  same o (Prep.seedAt D 3 + 4 + start) (Seam.words D 3) ++ zeros (o + peerTables) 4

/-- l from place k of all on; it begins anew where the places fall. -/
def holding (all : List Atom) (n : ℕ) : List (ℕ × Atom) → ℕ → List Atom → Bool
  | [], _, _ => true
  | e :: r, k, l => match (bif Nat.ble k e.1 then l.drop (e.1 - k) else all.drop e.1) with
    | a :: t => bif a.same e.2 && below n [e.2] then holding all n r (e.1 + 1) t else false
    | [] => false
theorem holding_get {all n} : ∀ {r k}, holding all n r k (all.drop k) = true → ∀ e ∈ r, all[e.1]? = some e.2 ∧ e.2.lt n = true
  | [], _, _ => nofun
  | e :: r, k, h => by
    have d : (bif Nat.ble k e.1 then (all.drop k).drop (e.1 - k) else all.drop e.1) = all.drop e.1 := by
      cases c : Nat.ble k e.1
      · rfl
      · rw [cond_true, List.drop_drop, Nat.add_sub_cancel' (Nat.le_of_ble_eq_true c)]
    rw [holding, d] at h
    split at h <;> [skip; cases h]
    rename_i a t q
    rw [Bool.cond_eq_ite] at h
    split at h <;> [skip; cases h]
    rename_i c
    rw [Bool.and_eq_true, same_iff] at c
    refine List.forall_mem_cons.2 ⟨⟨by simpa [q, c.1] using (List.getElem?_drop (xs := all) (i := e.1) (j := 0)).symm, by simpa using below_all c.2⟩, holding_get (k := e.1 + 1) ?_⟩
    rwa [← List.drop_drop, q]
def leafOk (always refused : List (ℕ × Atom)) (w : Way) : Bool :=
  let o := w.outs.drop w.π.length
  holding o w.base always 0 o && (lastWord o == some 0 || holding o w.base refused 0 o)

theorem clears_ways {P T jobs u always refused} (U : Units P T jobs) (c : Walks P rules (jobs.map (·.sum)) u (fans 0 0 (fun _ => true) (leafOk always refused))) (Y) : Clears P Y u always refused := by
  obtain ⟨F, t, -, hs⟩ := U.world
  refine fans_call t (hs Y) c (R := fun x y => Hold always x y ∧ (y.getLast? ≠ some 0 → Hold refused x y)) fun w k x _ => ?_
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at k
  have ev : (w.fn.eval F x).drop w.π.length = (w.outs.drop w.π.length).map (·.eval (w.at F x)) := by simp [Fn.eval, Way.fn, Way.at, List.map_drop]
  have hold {l} (q : holding (w.outs.drop w.π.length) w.base l 0 (w.outs.drop w.π.length) = true) : Hold l x ((w.fn.eval F x).drop w.π.length) := fun e he => by
    obtain ⟨a, b⟩ := holding_get (k := 0) q e he
    rw [ev, List.getElem?_map, a]
    cases hh : e.2 with
    | c _ => rfl
    | n i => exact congrArg some (Fn.nodes_in F w.fn x i (show i < w.base by simpa [hh, Atom.lt] using b))
  refine ⟨hold k.1, fun n => k.2.elim (fun q => absurd ?_ n) hold⟩
  unfold lastWord at q
  split at q <;> cases q
  rw [ev, List.getLast?_map, ‹List.getLast? _ = _›]; rfl
def clearsOk (P : Program) (T : Table) (jobs : List Edge.Sym.Job) (u : Sum) (l : List (List Bool)) (always refused : List (ℕ × Atom)) : Bool :=
  unitsOk P T jobs && runWays P rules (jobs.map (·.sum)) u [l] Plot.fan (fans 0 0 (fun _ => true) (leafOk always refused))
theorem clears {P T jobs u l always refused} (c : clearsOk P T jobs u l always refused = true) (Y) : Clears P Y u always refused :=
  clears_ways (.of (Bool.and_eq_true_iff.1 c).1) (.of (Bool.and_eq_true_iff.1 c).2) Y

/-- ecdh, with the seed at the inputs from word 9 on, behind d -/
def seeded (D : Dump) (curve programs : List ℕ) (pad skew objects : ℕ) : String := (Rust.caller D curve programs pad skew 1 0 true objects).replace "unpack(s, in + 45," "unpack(s, in + 9,"
/-- The end of the elements that the program of ecdh clears -/
def swept (D : Dump) : ℕ := ((D.programs.getD 1 []).filter (· % 256 == 17)).foldl (fun m x => max m (x / 2 ^ 16 % 2 ^ 16 + x / 256 % 256 * D.form.limbs)) 0
/-- prepare_peer, with the seed at the first four inputs and the point at the last; the work area lies behind the results. -/
def seededPeer (D : Dump) (curve programs : List ℕ) (pad skew objects : ℕ) : String :=
  let s := Prep.seedAt D 3
  ((((Rust.preparer D curve programs pad skew 3 objects).replace "unpack(p, in," s!"unpack(p, in + {s + 4},").replace "in + 9," s!"in + {s + 13},").replace s!"in + {s}, 32" "in, 32").replace
    "  return status;" s!"  {Rust.ofWork s!"out + {Seam.words D 3 + 18}"};\n  return status;"
def peerEntry (D : Dump) : Sum := let u := Prep.entry D 3; { u with objs := u.objs.map fun h => { h with len := h.len + 8 * if h.out then workSize else 18 } }
def leavesOk (P : Program) (T : Table) (jobs : List Edge.Sym.Job) (u : Sum) (l : List (List Bool)) (k first : ℕ) (but : ℕ → Bool) : Bool :=
  unitsOk P T jobs && (Text.spanned (fun π => pathFn (pathEnv P rules (jobs.map (·.sum)) u π) u 1000000) l k first but 9 []).isSome

theorem leaves {P T jobs u l k first but} (c : leavesOk P T jobs u l k first but = true) (Y) : Forgets P Y u k first but := by
  simp only [leavesOk, Bool.and_eq_true, Option.isSome_iff_exists] at c
  obtain ⟨F, t, -, hs⟩ := units_sound c.1
  obtain ⟨g, e⟩ := c.2
  obtain ⟨-, -, φ, h1, h2, -⟩ := spanned_sound (F := F) (Q := fun x y => ∀ m args, P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Edge.Call P Y u.name args m (u.Gives m args y))
    (fun π g x e o m args ld I pw => pathFn_sound t rules_ok (hs Y) e ld I pw fun z hz => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      obtain ⟨p, q⟩ := List.getElem?_zip_eq_some.1 hi
      simpa [List.getD_eq_getElem?_getD, p] using o i _ q) _ _ _ e
  exact ⟨φ, fun m args x => h1 x nofun m args, fun x x' s => h2 x x' s nofun nofun⟩

end NistP.Small.Port
