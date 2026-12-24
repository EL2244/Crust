import Refine.Aggregate.Proof.Unpack.Rows
/-! # The terms of a packed list -/

namespace Refine.Aggregate.Unpack

open Packed Packed.Dec Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Kernel.Files

variable (T : Tabs) (A : Aux)

def litR (x : Record) (κ : Record → Bool) : Bool := litI x.1 fun a => litI x.2.1 fun b => litI x.2.2 fun c => κ (a, b, c)

theorem litR_eq (x κ) : litR x κ = κ x := by simp only [litR, litI_eq]

/-- Hands on the list with no work left in it. -/
def spine {α : Type} : List α → (List α → Bool) → Bool
  | [], κ => κ []
  | a :: l, κ => spine l fun r => κ (a :: r)

theorem spine_eq {α : Type} : ∀ (l : List α) κ, spine l κ = κ l
  | [], _ => rfl
  | _ :: l, _ => spine_eq l _

noncomputable section

def setK' (k i : Nat) (κ : Nat → Bool) : Bool := risingK T 18 19 i fun rev j => eqL rev.reverse (T.sets.getD k []) && κ j

def newK (ch : Nat) (signed : Bool) (i : Nat) (κ : Record → Nat → Bool) : Bool :=
  zK T (ch + 1) i fun a i => zK T (ch + 2) i fun b i =>
    cond signed (zK T (ch + 3) i fun c j => κ (a, b, c) j) (rdK T (ch + 3) i fun c j => κ (a, b, .ofNat c) j)

def mtfK (l : List Record) (ch : Nat) (signed : Bool) (i : Nat) (κ : Record → List Record → Nat → Bool) : Bool :=
  rdK T ch i fun m i => cond (Nat.beq m 16) (newK T ch signed i fun x j => spine (toFront l x m) fun l => κ x l j)
    (litR (l.getD m (0, 0, 0)) fun x => spine (toFront l x m) fun l => κ x l i)

def startK (w : Walk) (i : Nat) (κ : Record → List Record → List Record → Nat → Bool) : List Record → Bool
  | q :: _ => mtfK T w.near 24 true i fun x l j => litR (q.1 + x.1, q.2.1 + x.2.1, q.2.2 + x.2.2) fun a => κ a l w.far j
  | [] => mtfK T w.far 28 false i fun x l j => litR (w.r0 + x.1, w.r0 + x.1 + (w.off + x.2.1), x.2.2) fun a => κ a w.near l j

def stridesK (kind i : Nat) (κ : Nat → Nat → Nat → Bool) : Bool :=
  cond (Nat.beq kind 0) (κ 0 0 i) (cond (Nat.beq kind 1) (κ 1 1 i) (cond (Nat.beq kind 2) (κ 1 0 i) (cond (Nat.beq kind 3) (κ 0 1 i)
    (rdK T 32 i fun a i => rdK T 32 i fun b j => κ a b j))))

def runCoefK (h i : Nat) (κ : Nat → Nat → Bool) : Bool :=
  cond (Nat.ble 8 h) (rdK T 33 i fun c j => lit (coAt T c) fun n => κ n j) (κ 1 i)

/-- Term p of the plain list, as a key. -/
def keyAt (p : Nat) : List Nat :=
  lit (T.term p) fun w => [f16 w 0, f16 w 16, f16 w 32, f16 w 48, f16 w 64, f16 w 80, f16 w 96, (unp (A.val (f16 w 112))).1,
    (unp (A.val (f16 w 112))).2.1, (unp (A.val (f16 w 112))).2.2.1, (unp (A.val (f16 w 112))).2.2.2]

def emitK (tpl r0 sr c0 sc len n : Nat) (κ : Nat → Bool) : List Nat → Nat → Bool
  | [], q => κ q
  | ty :: set, q => lit (T.ord q) fun p => lit (T.term p) fun w =>
      eqL [ty, tpl, r0, sr, c0, sc, len, n] [f16 w 0, f16 w 16, f16 w 32, f16 w 48, f16 w 64, f16 w 80, f16 w 96, A.val (f16 w 112)] &&
        lit (q + 1) (emitK tpl r0 sr c0 sc len n κ set)

/-- The count of keys, the walk and the count of reads. -/
abbrev Far := Nat × Walk × Nat

def runK' (set : List Nat) (tpl _k : Nat) (x : List Record × List Record × Far) (κ : List Record × List Record × Far → Bool) : Bool :=
  rdK T 23 x.2.2.2.2 fun h i => startK T x.2.2.2.1 i (fun a near far i => stridesK T (h % 8) i fun sr sc i => runCoefK T h i fun n j =>
    litI (a.2.1 - a.1) fun off => emitK T A tpl a.1.toNat sr a.2.1.toNat sc a.2.2.toNat n
      (fun q => nest (κ (a :: x.1, x.2.1.tail, q, ⟨near, far, a.1, off⟩, j))) set x.2.2.1) x.2.1

def blockK (tpl _k : Nat) (x : List Record × Far) (κ : List Record × Far → Bool) : Bool :=
  rdK T 21 x.2.2.2 fun si i => rdK T 22 i fun n i => loopK (runK' T A (T.sets.getD si []) tpl) n 0 ([], x.1, x.2.1, x.2.2.1, i) fun y =>
    κ (y.1.reverse, y.2.2)

def blocksK (k : Nat) (x : Far) (κ : Far → Bool) : Bool :=
  rdK T 20 x.2.2 fun n i => lit (k % 2 ^ 32) fun tpl => loopK (blockK T A tpl) n 0 ([], x.1, x.2.1, i) fun y => κ y.2

def eqFar (a b : Far) : Bool :=
  Nat.beq a.1 b.1 && (Nat.beq a.2.2 b.2.2 && decide ((a.2.1.near, a.2.1.far, a.2.1.r0, a.2.1.off) = (b.2.1.near, b.2.1.far, b.2.1.r0, b.2.1.off)))

def orderK (q : Nat) : Bool := lit (T.ord q) fun p => Nat.blt p T.M && Nat.beq (T.back p) q
def sortedK (p : Nat) : Bool := lit (p + 1) fun p' => leL (keyAt T A p) (keyAt T A p')

end

theorem eqFar_eq (a b : Far) (h : eqFar a b = true) : a = b := by
  obtain ⟨_, ⟨_, _, _, _⟩, _⟩ := a
  obtain ⟨_, ⟨_, _, _, _⟩, _⟩ := b
  simp only [eqFar, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, Prod.mk.injEq] at h
  simp [h]

/-- The sets of tables as the decoder holds them. -/
def setsOf (T : Tabs) : Array (Array Nat) := tab (fun k => (T.sets.getD k []).toArray) T.sets.length

theorem setsOf_getD (i : Nat) : (setsOf T).getD i #[] = (T.sets.getD i []).toArray := by
  rw [setsOf, tab_getD]
  by_cases c : i < T.sets.length
  · rw [blt_of c]; rfl
  · rw [blt_false c, List.getD_eq_default _ _ (by omega)]; rfl

/-- The first q keys that the decoder makes. -/
noncomputable def keysTo (q : Nat) : Array (List Nat) := tab (fun q => keyAt T A (T.ord q)) q

variable {T A}

theorem emit_sim {tpl r0 sr c0 sc len n κ} : ∀ {set q}, emitK T A tpl r0 sr c0 sc len n κ set q = true → ∃ q',
    set.foldl (fun (t : Array (List Nat)) x => t.push (List.set [0, tpl, r0, sr, c0, sc, len, (unp n).1, (unp n).2.1, (unp n).2.2.1, (unp n).2.2.2] 0 x))
      (keysTo T A q) = keysTo T A q' ∧ κ q' = true
  | [], q, h => ⟨q, rfl, h⟩
  | ty :: set, q, h => by
    rw [emitK, lit_eq, lit_eq, Bool.and_eq_true, lit_eq] at h
    have e := eqL_eq h.1
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨q', r, h⟩ := emit_sim h.2
    refine ⟨q', ?_, h⟩
    rw [List.foldl_cons, ← r, keysTo, keysTo, ← tab_push, keyAt, lit_eq, ← e.1, ← e.2.1, ← e.2.2.1, ← e.2.2.2.1, ← e.2.2.2.2.1,
      ← e.2.2.2.2.2.1, ← e.2.2.2.2.2.2.1, ← e.2.2.2.2.2.2.2]
    rfl

variable {s : Cd} (g : Good T.num s T.N)
include g

theorem set_returns : Returns T s (setK' T) (readRising 18 19) fun k => (T.sets.getD k []).toArray := fun k i κ h => by
  obtain ⟨rev, j, r, h⟩ := rising_sim g h
  rw [Bool.and_eq_true] at h
  exact ⟨j, by rw [r, eqL_eq h.1], h.2⟩

theorem mtf_sim {l ch signed i κ} (h : mtfK T l ch signed i κ = true) :
    ∃ x l' j, mtf l ch signed (at' T.num s i) = (x, l', at' T.num s j) ∧ κ x l' j = true := by
  obtain ⟨m, i', e, h⟩ := rd g h
  by_cases c : m = 16
  · rw [c, Nat.beq_refl, cond_true] at h
    obtain ⟨a, _, e₁, h⟩ := rz g h
    obtain ⟨b, _, e₂, h⟩ := rz g h
    cases signed
    · rw [cond_false] at h
      obtain ⟨d, j, e₃, h⟩ := rd g h
      exact ⟨_, _, j, by simp [mtf, newRecord, e, e₁, e₂, e₃, c], (spine_eq _ _).symm.trans h⟩
    · rw [cond_true] at h
      obtain ⟨d, j, e₃, h⟩ := rz g h
      exact ⟨_, _, j, by simp [mtf, newRecord, e, e₁, e₂, e₃, c], (spine_eq _ _).symm.trans h⟩
  · rw [beq_false c, cond_false, litR_eq, spine_eq] at h
    exact ⟨_, _, i', by simp only [mtf, e, if_neg c], h⟩

theorem start_sim {w : Walk} {before : List Record} {k i κ} (h : startK T w i κ (before.drop k) = true) : ∃ a near far j,
    readStart w before.toArray k (at' T.num s i) = (a, ⟨near, far, w.r0, w.off⟩, at' T.num s j) ∧ κ a near far j = true := by
  by_cases c : k < before.length
  · rw [List.drop_eq_getElem_cons c, startK] at h
    obtain ⟨x, l, j, e, h⟩ := mtf_sim g h
    exact ⟨_, l, w.far, j, by simp [readStart, c, e], (litR_eq _ _).symm.trans h⟩
  · rw [List.drop_of_length_le (by omega), startK] at h
    obtain ⟨x, l, j, e, h⟩ := mtf_sim g h
    exact ⟨_, w.near, l, j, by simp [readStart, c, e], (litR_eq _ _).symm.trans h⟩

theorem strides_sim {kind i κ} (h : stridesK T kind i κ = true) :
    ∃ a b j, readStrides kind (at' T.num s i) = ((a, b), at' T.num s j) ∧ κ a b j = true := by
  simp only [stridesK, Bool.cond_eq_ite, Nat.beq_eq] at h
  unfold readStrides
  split_ifs at h ⊢
  iterate 4 exact ⟨_, _, _, rfl, h⟩
  obtain ⟨a, _, e₁, h⟩ := rd g h
  obtain ⟨b, j, e₂, h⟩ := rd g h
  exact ⟨a, b, j, by simp only [e₁, e₂], h⟩

theorem runCoef_sim {h i κ} (e : runCoefK T h i κ = true) :
    ∃ n j, readRunCoef (coefs T) (decide (8 ≤ h)) (at' T.num s i) = (unp n, at' T.num s j) ∧ κ n j = true := by
  simp only [runCoefK, Bool.cond_eq_ite, Nat.ble_eq] at e
  split_ifs at e with c
  · obtain ⟨x, j, r, e⟩ := rd g e
    exact ⟨_, j, by simp [readRunCoef, c, r, coefAt_eq], e⟩
  · exact ⟨1, i, by simp only [readRunCoef, c, decide_false, Bool.false_eq_true, if_false]; rfl, e⟩

omit g in
/-- The state of the decoder at a count of keys, a walk and a count of reads. -/
noncomputable def farOf (T : Tabs) (A : Aux) (s : Cd) (x : Far) : Dec.St := (keysTo T A x.1, x.2.1, at' T.num s x.2.2)

theorem run_follows (set : List Nat) (before : List Record) (tpl : Nat) :
    Follows (runK' T A set tpl) (runStep (coefs T) set.toArray before.toArray tpl)
      fun k x t => x.2.1 = before.drop k ∧ t = (x.1.reverse.toArray, farOf T A s x.2.2) := by
  rintro k ⟨block, _, q, w, i⟩ _ κ ⟨rfl, rfl⟩ h
  obtain ⟨hd, _, e₁, h⟩ := rd g h
  obtain ⟨a, near, far, _, e₂, h⟩ := start_sim g h
  obtain ⟨sr, sc, _, e₃, h⟩ := strides_sim g h
  obtain ⟨n, j, e₄, h⟩ := runCoef_sim g h
  rw [litI_eq] at h
  obtain ⟨q', r, h⟩ := emit_sim h
  refine ⟨_, ⟨by simp, ?_⟩, (nest_eq _).symm.trans h⟩
  simp only [runStep, farOf, readRun, e₁, e₂, e₃, e₄, forTypes]
  rw [iter_all (fun x (t : Array (List Nat)) => t.push (List.set _ 0 x)) 0 set, ← r]
  simp

theorem block_follows (tpl : Nat) : Follows (blockK T A tpl) (readBlock (setsOf T) (coefs T) tpl)
    fun _ x t => t = (x.1.toArray, farOf T A s x.2) := by
  rintro k ⟨before, q, w, i⟩ _ κ rfl h
  obtain ⟨si, _, e₁, h⟩ := rd g h
  obtain ⟨n, i', e₂, h⟩ := rd g h
  obtain ⟨y, ⟨-, r⟩, h⟩ := loop_sim (run_follows g (T.sets.getD si []) before tpl) n 0 _ (#[], farOf T A s (q, w, i')) _ ⟨rfl, rfl⟩ h
  exact ⟨_, by simp only [readBlock, farOf, e₁, e₂, setsOf_getD]; exact r, h⟩

theorem blocks_follows : Follows (blocksK T A) (fun j t => readBlocks (setsOf T) (coefs T) (j % 2 ^ 32) t)
    fun _ x t => t = farOf T A s x := by
  rintro k ⟨q, w, i⟩ _ κ rfl h
  obtain ⟨n, i', e, h⟩ := rd g h
  obtain ⟨y, r, h⟩ := loop_sim (block_follows g (k % 2 ^ 32)) n 0 _ (#[], farOf T A s (q, w, i')) _ rfl h
  exact ⟨_, by simp only [readBlocks, farOf, e]; exact congrArg Prod.snd r, h⟩

omit g

theorem keys_sorted (o : Upto (orderK T) T.M) (u : Upto (sortedK T A) (T.M - 1)) :
    sortKeys (keysTo T A T.M) = tab (keyAt T A) T.M := by
  refine sortKeys_eq ?_ (pairwise_range fun p hp => leL_le (u p hp))
  have := (perm_range (ord := T.ord) (back := T.back) fun q hq => by
    have := o q hq
    rwa [orderK, lit_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this).map (keyAt T A)
  rwa [List.map_map] at this

end Refine.Aggregate.Unpack
