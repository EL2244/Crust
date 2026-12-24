import Proof.Keccak.Statement
import Proof.Keccak.Library
/-! # The results of the routines as terms -/
namespace PQ.Keccak
open Isa Isa.Sym PQ.Spec PQ.Spec.Keccak

def atoms (start n : Nat) : List Atom := (List.range n).map fun i => .n (start + i)

def Pool.slot (q : Pool) (j : Nat) : Term := .load ((List.range 25).map fun i => .n (q.place i j))

def Pool.term (q : Pool) (r count j : Nat) : Nat → Term
  | 0 => q.slot j
  | b + 1 => (Term.absorb (q.term r count j b) (if j < 2 then atoms (q.size + r * (count * j + b)) r else [])).permute

def Pool.want (q : Pool) (r n count : Nat) (places : List Nat) : List Out :=
  places.map fun p => match q.find n p with
    | some (j, i) => .lane (q.term r count j count) i
    | none => .word (.n p) 0

def runWant (q : Pool) (n : Nat) (lost : List Nat) (count step : Nat) : List Out :=
  q.want 17 n count (q.without lost) ++
  (List.range n).flatMap fun j => (List.range ((step * (count - 1) + 168) / 8)).map fun w =>
    let b := min (8 * w / step) (count - 1)
    .lane (q.term 17 count j (b + 1)) (w - b * (step / 8))

def chainWant (q : Pool) (n : Nat) (lost : List Nat) (count : Nat) : List Out :=
  q.want 17 n count (q.without lost) ++ (List.range n).flatMap fun j => (List.range 8).map fun w => .lane (q.term 17 count j count) w

def oneWant (a64 : Bool) (r count : Nat) : List Out := (lone a64).want r 1 count (List.range 25)

def seedWant (w a rate mask : Nat) : List Out :=
  (List.range (25 * w)).map fun p =>
    if mask.testBit (p % w) then
      .word (if p / w < a then .n (25 * w + 1 + p / w) else if p / w = a then .n (25 * w + 1 + a + p % w) else .c 0)
        (if 8 * (p / w) + 8 = rate then 0x8000000000000000 else 0)
    else .word (.n p) 0

def seedFrames (w a : Nat) : List Term :=
  (List.range w).map fun j => .absorb ((sideBySide w).slot j) (atoms (25 * w + 1) a ++ [.n (25 * w + 1 + a + j)])

variable (x : List W)

theorem atomAt_map (f : Nat → Nat) (n k : Nat) :
    atomAt (x.getD · 0) ((List.range n).map fun i => .n (f i)) k = ((List.range n).map fun i => x.getD (f i) 0).getD k 0 := by
  simp only [atomAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.range n)[k]? <;> rfl

theorem term_eval (q : Pool) (r count j : Nat) : ∀ b, (q.term r count j b).eval (x.getD · 0) = q.after r count x j b
  | 0 => by
    simp only [Pool.term, Pool.slot, Term.eval, Pool.after, Pool.state]
    exact List.map_congr_left fun k hk => by rw [atomAt_map, range_getD _ (List.mem_range.1 hk)]
  | b + 1 => by
    rw [Pool.term, Term.eval_permute, Term.eval, term_eval q r count j b, Pool.after, xorIn]
    congr 2; funext k; congr 1
    split
    · exact atomAt_map x _ r k
    · rfl

theorem want_eval (q : Pool) (r n count places) : (q.want r n count places).map (Out.eval (x.getD · 0)) = q.final r n count x places := by
  simp only [Pool.want, Pool.final, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp]
  rcases q.find n p with _ | ⟨j, i⟩ <;> simp only [Out.eval, term_eval, Atom.eval]
  exact BitVec.xor_zero

theorem run_eval (q : Pool) (n lost count step) : (runWant q n lost count step).map (Out.eval (x.getD · 0)) = runResult q n lost count step x := by
  simp only [runWant, runResult, List.map_append, want_eval, List.map_flatMap, List.map_map, Function.comp_def, Out.eval, term_eval]

theorem chain_eval (q : Pool) (n lost count) : (chainWant q n lost count).map (Out.eval (x.getD · 0)) = chainResult q n lost count x := by
  simp only [chainWant, chainResult, List.map_append, want_eval, List.map_flatMap, List.map_map, Function.comp_def, Out.eval, term_eval]

theorem one_eval (a64 r count) : (oneWant a64 r count).map (Out.eval (x.getD · 0)) = oneResult a64 r count x := want_eval ..

theorem seed_eval (w a rate mask) : (seedWant w a rate mask).map (Out.eval (x.getD · 0)) = seedResult w a rate mask x := by
  simp only [seedWant, seedResult, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp]
  split
  · simp only [Out.eval, seeded]; congr 1; split; rfl; split <;> rfl
  · exact BitVec.xor_zero

theorem restate {p name g} {want : List Out} {f : List W → List W}
    (h : Routine p name g (fun _ => True) fun x y => y = want.map (Out.eval (x.getD · 0)))
    (e : ∀ x, want.map (Out.eval (x.getD · 0)) = f x) : Routine p name g (fun _ => True) fun x y => y = f x :=
  h.mono (fun _ h => h) fun x _ _ h => h.trans (e x)

/-! ## Inputs that are skipped -/

def Term.drop (bad : Atom → Bool) : Term → Term
  | .load l => .load l
  | .absorb t l => .absorb (t.drop bad) (if l.all bad then [] else l)
  | .round t c => .round (t.drop bad) c

theorem Term.eval_drop {bad : Atom → Bool} {α : Nat → W} (h : ∀ a, bad a = true → a.eval α = 0) : ∀ t : Term, (t.drop bad).eval α = t.eval α
  | .load _ => rfl
  | .round t _ => by rw [Term.drop, Term.eval, eval_drop h t, Term.eval]
  | .absorb t l => by
    rw [Term.drop, Term.eval, eval_drop h t, Term.eval]
    split
    · refine List.map_congr_left fun k _ => congrArg _ ?_
      unfold atomAt
      rw [List.getD_eq_getElem?_getD (l := l)]
      cases e : l[k]? with
      | none => rfl
      | some a => exact (h a (List.all_eq_true.1 ‹_› a (List.mem_of_getElem? e))).symm
    · rfl

def zeroAt (q : Pool) (count : Nat) (skipped : List Nat) : Atom → Bool
  | .n i => skipped.any fun j => decide (q.size + 17 * count * j ≤ i) && decide (i < q.size + 17 * count * j + 17 * count)
  | _ => false

def skipWant (q : Pool) (n : Nat) (skipped : List Nat) (count step : Nat) : List Out :=
  (runWant q n [] count step).map fun | .lane t k => .lane (t.drop (zeroAt q count skipped)) k | o => o

theorem restate_skip {p name g q n skipped count step}
    (h : Routine p name g (fun _ => True) fun x y => y = (skipWant q n skipped count step).map (Out.eval (x.getD · 0))) :
    Routine p name g (fun x => ∀ j ∈ skipped, Zeros q count x j) fun x y => y = runResult q n [] count step x := by
  refine h.mono (fun _ _ => trivial) fun x _ z h => h.trans ?_
  rw [← run_eval, skipWant, List.map_map]
  refine List.map_congr_left fun o _ => ?_
  cases o with
  | word => rfl
  | lane t k =>
    refine congrArg (List.getD · k 0) (Term.eval_drop (fun a ha => ?_) t)
    cases a with
    | c => cases ha
    | n i =>
      simp only [zeroAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨j, hj, h1, h2⟩ := ha
      have := z j hj (i - (q.size + 17 * count * j)) (by omega)
      rwa [Nat.add_sub_cancel' h1] at this

/-! ## All values of a mask -/

def plainly : Out → V
  | .word (.c _) c => .c c
  | .word a c => .nm (.atom a) 0 c
  | _ => .none

def checkMasks (prog : List Desc) (fn : Fn) (n w a rate : Nat) (hs : Nat → List Hint) (i : Nat) : Bool :=
  (List.range' (16 * i) 16).all fun m =>
    check [] ⟨prog, inputs [(25 * w, maskWord rate m)] n, (seedWant w a rate m).map plainly⟩ fn (hs m) &&
    decide (((seedWant w a rate m).map plainly).map (outOf .nil) = (seedWant w a rate m).map some)

kernelize PQ.Keccak.checkMasks

/-- The masks below 16 k pass. -/
def Masks (prog : List Desc) (fn : Fn) (n w a rate : Nat) (hs : Nat → List Hint) : Nat → Prop
  | 0 => True
  | k + 1 => checkMasks.k prog fn n w a rate hs k = true ∧ Masks prog fn n w a rate hs k

theorem Masks.at {prog fn n w a rate hs} : ∀ {k}, Masks prog fn n w a rate hs k → ∀ i < k, checkMasks prog fn n w a rate hs i = true
  | _ + 1, h, i, lt => (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (h.2.at i) fun e => e ▸ checkMasks.k_eq ▸ h.1

theorem outOf_plainly (T : Trie Term) (o : Out) : outOf T (plainly o) = outOf .nil (plainly o) := by
  unfold plainly; split <;> rfl

theorem masks_sound {p j c fn prog w a rate hs} (ok : Sym.check p j = some (c, fn)) (hb : below 0 fn.body = true)
    (h : Masks prog fn (seedSig w a).size w a rate hs ((2 ^ w + 15) / 16)) (ho : ordered prog 0 = true) (hl : fn.outs.length = 25 * w)
    (hw : 25 * w < (seedSig w a).size) (x : List W) (m : Nat) (hm : m < 2 ^ w)
    (hx : ((seedSig w a).words x).getD (25 * w) 0 = maskWord rate m) :
    fn.eval noCalls x = seedResult w a rate m ((seedSig w a).words x) := by
  have := List.all_eq_true.1 (h.at (m / 16) (by omega)) m (List.mem_range'_1.2 (by omega))
  rw [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [← seed_eval]
  refine (Library.nil.claim ok hb (check.k_eq ▸ this.1) ho ?_ (by simp [seedWant, hl]) x fun e he => ?_).2
  · rw [← this.2, List.map_map, List.map_map]; exact List.map_congr_left fun o _ => outOf_plainly _ o
  · cases List.mem_singleton.1 he
    simpa [Sig.words, List.getD_eq_getElem?_getD, hw] using hx

end PQ.Keccak
