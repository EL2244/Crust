import Freshet.Dealing.Witness.Layout
import Freshet.Dealing.Proof.Tests
/-! # A run of the preparation in which all guards are met (proof of `HonestRun`)

Under fixed values `g` of the oracles, a step of an honest process evaluates to one value, computed here as plain functions
of `g` (`lotOf`, `sealedOf`, `holdOf`, `hdOf`, …). The run has fifteen phases: deals, the corrupt submission of zeros, takes and
the take of that submission, echoes of the deal, spares, echoes of the plan, openings of keys and masters, the key, the table, vouches, the columns to
party 3, its decode, notarize votes and finalize votes. Each phase holds an invariant `AtH` that names every honest process.
The guards that read other parties (quorums of echoes, the notarize checks behind a finalize vote) follow from it; the
checks agree because every party's column is the interpolation of the base rows at its own point (`column_eq`). -/
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

theorem tiny_N : tiny.N = 4 := rfl
theorem tiny_f : tiny.f = 1 := by simp [tiny, RangeKeys.Setting.f]
theorem tiny_D : tiny.D = 2 := by simp [tiny, RangeKeys.Setting.D, RangeKeys.Setting.f]
theorem tiny_V : tiny.V = 2 := rfl

/-- The tiny setting meets the sizes of the claims. -/
theorem tiny_valid : tiny.Valid := by
  refine ⟨by simp [tiny], by simp [tiny], by rw [tiny_f]; rfl, by simp [tiny], by simp [tiny], by simp [tiny],
    by simp [tiny, RangeKeys.Setting.f, Common.q], by simp [tiny], fun x y h => congrFun h 0, fun a => ?_,
    layOf_rows 2 1 (1 * 2)⟩
  show (PMF.uniformOfFintype Unit).map (fun _ => (0 : Pair)) = if a.val < 1 then PMF.pure 0 else PMF.pure 0
  rw [show (fun _ : Unit => (0 : Pair)) = Function.const Unit 0 from rfl, PMF.map_const]; split <;> rfl

/-! ## Runs under fixed functions -/
section Fixed
variable {Z α β : Type} {V : Z → Type}
theorem fixed_bind' (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun x => fixed g (f x) := by
  induction p with
  | ret x => exact (PMF.pure_bind x fun x => fixed g (f x)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fixed_then {g : (z : Z) → V z} {p : Prog Z V α} {x : α} (h : fixed g p = .pure x) (f : α → Prog Z V β) :
    fixed g (p >>= f) = fixed g (f x) := by rw [fixed_bind', h, PMF.pure_bind]
theorem fixed_each {g : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, fixed_then (h 0), fixed_then (ih fun i => h i.succ)]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_via' {Z' : Type} {V' : Z' → Type} (g : (z : Z') → V' z) {h : (z : Z) → Prog Z' V' (V z)}
    {u : (z : Z) → V z} (e : ∀ z, fixed g (h z) = .pure (u z)) (p : Prog Z V α) : fixed g (p.via h) = fixed u p := by
  induction p with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact (fixed_bind' g (h z) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem each_some {n : ℕ} (v : Fin n → α) : (each n fun i => (some (v i) : Option α)) = some v := by
  induction n with
  | zero => exact congrArg some (Subsingleton.elim _ _)
  | succ n ih =>
    show (do let x ← some (v 0); let w ← each n fun i => some (v i.succ); pure (Fin.cons x w)) = some v
    rw [ih fun i => v i.succ]
    exact congrArg some (Fin.cons_self_tail v)
end Fixed

variable {G : Setting}
theorem Runs.append {g : Oracles G} {a : Rho × Mat} {x y : List (Move G)} {s s' s'' : State G}
    (h : Runs g a x s s') (h' : Runs g a y s' s'') : Runs g a (x ++ y) s s'' := by
  induction h with
  | nil s => exact h'
  | cons r h1 h2 _ ih => exact .cons r h1 h2 (ih h')
/-- One move is answered and leads from `s` to `s'`. -/
def One (g : Oracles G) (a : Rho × Mat) (x : Move G) (s s' : State G) : Prop :=
  ∃ r, fixed (answers g) (host a x s) = .pure (r, s') ∧ Answered x r
theorem One.runs {g : Oracles G} {a : Rho × Mat} {x : Move G} {s s' : State G} (h : One g a x s s') :
    Runs g a [x] s s' := by
  obtain ⟨r, h1, h2⟩ := h; exact .cons r h1 h2 (.nil _)
/-- A phase: the moves `f i` for `i` in `ls`, in order, each answered while the invariant `I` holds of the moves done. -/
theorem phase {ι : Type} {g : Oracles G} {a : Rho × Mat} (f : ι → Move G) (I : (ι → Prop) → State G → Prop)
    (ls : List ι) (nd : ls.Nodup)
    (step : ∀ done i s, i ∈ ls → ¬ done i → I done s → ∃ s', One g a (f i) s s' ∧ I (fun j => j = i ∨ done j) s')
    (done : ι → Prop) (hd : ∀ i ∈ ls, ¬ done i) (s : State G) (hs : I done s) :
    ∃ s', Runs g a (ls.map f) s s' ∧ I (fun j => j ∈ ls ∨ done j) s' := by
  induction ls generalizing done s with
  | nil => exact ⟨s, .nil s, by simpa using hs⟩
  | cons i ls ih =>
    obtain ⟨s₁, ⟨r, o1, o2⟩, h1⟩ := step done i s List.mem_cons_self (hd i List.mem_cons_self) hs
    obtain ⟨hi, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨s₂, rs, h2⟩ := ih nd' (fun d j s hj => step d j s (List.mem_cons_of_mem _ hj)) _
      (fun j hj => not_or.2 ⟨fun e : j = i => hi (e ▸ hj), hd j (List.mem_cons_of_mem _ hj)⟩) s₁ h1
    refine ⟨s₂, .cons r o1 o2 rs, ?_⟩
    convert h2 using 2
    simp only [List.mem_cons]; tauto
/-- A request to an honest party is answered as the party's step gives. -/
theorem fixed_ask (g : Oracles G) (a : Rho × Mat) {κ : Fin G.U} {l : Party G} {x : Ask G} {s : State G} (hl : l ∉ G.C) :
    fixed (answers g) (host a (.ask κ l x) s) = fixed g (act s κ l a x) := by
  simp only [host, if_neg hl]; exact fixed_via' _ (fun _ => rfl) _


/-! ## What honest dealers deal, under fixed values -/
section Values
variable (g : Oracles tiny) (a : Rho × Mat)
/-- The coins of dealer `i`. -/
def coinsOf (i : Party tiny) : Coins tiny := g (.coins 0 i)
/-- The draw of lot `b` of dealer `i` from its seed. -/
def drawOf (i : Party tiny) (b : Lot tiny) : tiny.Bits × Op := g (.draw (0, i, b) ((coinsOf g i).seed b).1)
/-- The short vector and opening of lot `b` of dealer `i`. -/
def lotOf (i : Party tiny) (b : Lot tiny) : Pair × Op := (tiny.shape b (drawOf g i b).1, (drawOf g i b).2)
/-- The commitment's answer at lot `b` of dealer `i`. -/
def commitOf (i : Party tiny) (b : Lot tiny) : Dig × RangeKeys.Cover tiny.toSetting :=
  g (.commit (0, i, b) (lotOf g i b).2)
/-- The digest and body of lot `b` of dealer `i`. -/
def sealedOf (i : Party tiny) (b : Lot tiny) : Dig × RangeKeys.Cover tiny.toSetting :=
  ((commitOf g i b).1, RangeKeys.content (G := tiny.toSetting) a.2 b (lotOf g i b).1 + (commitOf g i b).2)
/-- The listed opening of lot `b` of dealer `i`. -/
def listedOf (i : Party tiny) (b : Lot tiny) : Op :=
  if b.val < tiny.ks then 0 else (lotOf g i b).2 + g (.list 0 i (coinsOf g i).master.1 b)
/-- What honest dealer `i` deals to party `l`. -/
def holdOf (i l : Party tiny) : Holding tiny :=
  ⟨fun b => poly ((coinsOf g i).seed b).1 ((coinsOf g i).seed b).2 l,
    fun b => if b.val < tiny.ks then poly (lotOf g i b).2 ((coinsOf g i).opCoef b) l else 0,
    poly (coinsOf g i).master.1 (coinsOf g i).master.2 l, fun v k => Locks.evalRow ((coinsOf g i).rows v k) (tiny.x l),
    fun b => Packed.share (modq (lotOf g i b).1.1) ((coinsOf g i).extra b) l, []⟩
/-- The root of what dealer `i` deals to party `l`. -/
def rootAt (i l : Party tiny) : Dig := g (.root 0 i l (g (.salt 0 i l)) (holdOf g i l) ((coinsOf g i).maskAt l))
/-- The header digest of honest dealer `i`. -/
def hdOf (i : Party tiny) : Dig :=
  g (.header 0 i (fun b => (sealedOf g a i b).1) (fun b => (sealedOf g a i b).2) (listedOf g i, []) (rootAt g i))
/-- The weights of the tests of honest dealer `i`. -/
def wOf (i : Party tiny) : Weights tiny := g (.weights 0 i (hdOf g a i))
/-- The scores that honest dealer `i` publishes. -/
def scOf (i : Party tiny) : Scores tiny := fun j => (holdOf g i j).scores (wOf g a i) ((coinsOf g i).maskAt j)
end Values

theorem fixed_lot (g : Oracles tiny) (i : Party tiny) (b : Lot tiny) :
    fixed g (lot 0 i (coinsOf g i) b) = .pure (lotOf g i b) := rfl
theorem fixed_sealed (g : Oracles tiny) (a : Rho × Mat) (i : Party tiny) (b : Lot tiny) :
    fixed g (sealed a.2 0 i (coinsOf g i) b) = .pure (sealedOf g a i b) := rfl
theorem fixed_listed (g : Oracles tiny) (i : Party tiny) (b : Lot tiny) :
    fixed g (listed 0 i (coinsOf g i) b) = .pure (listedOf g i b) := by
  unfold listed listedOf; split <;> rfl
theorem fixed_holding (g : Oracles tiny) (i l : Party tiny) :
    fixed g (holding 0 i (coinsOf g i) l) = .pure (holdOf g i l) :=
  fixed_then (fixed_each fun b => fixed_lot g i b) _
theorem fixed_root (g : Oracles tiny) (i l : Party tiny) :
    fixed g (rootOf 0 i (holdOf g i l) l ((coinsOf g i).maskAt l)) = .pure (rootAt g i l) := rfl

/-- **Deal.** A party that has not dealt deals. -/
theorem deal_step (g : Oracles tiny) (a : Rho × Mat) {s : State tiny} {l : Party tiny} (hd : ¬ s.dealt 0 l) : ∃ r, fixed g (act s 0 l a .deal) =
      .pure (some r, { s with dealt := update s.dealt 0 (update (s.dealt 0) l True) }) := by
  simp only [act, if_neg hd]
  rw [fixed_then (show fixed g (read (.coins 0 l)) = .pure (coinsOf g l) from rfl),
    fixed_then (fixed_each fun b => fixed_sealed g a l b), fixed_then (fixed_each fun b => fixed_listed g l b),
    fixed_then (fixed_each fun j => fixed_holding g l j), fixed_then (fixed_each fun j => fixed_root g l j)]
  exact ⟨_, rfl⟩

/-! ## The corrupt dealer, the deal and the plan -/
/-- A holding of zeros. -/
def zeroHold : Holding tiny := ⟨0, 0, 0, 0, 0, []⟩
section Values
variable (g : Oracles tiny) (a : Rho × Mat)
/-- The corrupt party 0 submits zeros, with the roots of zero holdings: a dealing that passes every test. -/
def sub0 : Submission tiny := ⟨0, 0, 0, fun l => g (.root 0 0 l (g (.salt 0 0 l)) zeroHold 0), fun _ => zeroHold, 0, 0, []⟩
/-- Its header digest. -/
def hd0 : Dig := g (.header 0 0 (sub0 g).cm (sub0 g).bodies ((sub0 g).listed, []) (sub0 g).roots)
/-- What party `l` takes from dealer `i`: header digest with scores, lot digests, holding, and a pass. -/
def gotAll (l i : Party tiny) : Option ((Dig × Scores tiny) × (Lot tiny → Dig) × Holding tiny × Bool) :=
  if i ∈ tiny.C then some ((hd0 g, 0), (sub0 g).cm, zeroHold, true)
  else some ((hdOf g a i, scOf g a i), fun b => (sealedOf g a i b).1, holdOf g i l, true)
/-- The deal: all four dealers counted, lot 0 for the key and lot 1 as the nonce lot. -/
def dealOf : Deal tiny :=
  ⟨univ, fun i => if i ∈ tiny.C then (hd0 g, 0) else (hdOf g a i, scOf g a i),
    fun i => if i ∈ tiny.C then (sub0 g).cm else fun b => (sealedOf g a i b).1, fun _ _ => 0, fun _ _ => 1⟩
end Values

/-- The passing dealers 1, 2 and 3. -/
def passing : Fin 3 ↪ Party tiny :=
  ⟨fun i => ⟨i.val + 1, by have := i.isLt; show _ < 4; omega⟩, fun i j h => Fin.ext (by
    have := congrArg Fin.val h; simp only at this; omega)⟩
/-- The key's dealers 1 and 2. -/
def keyDealers : Fin tiny.D ↪ Party tiny :=
  ⟨fun i => ⟨i.val + 1, by have := i.isLt; have := tiny_D; show _ < 4; omega⟩, fun i j h => Fin.ext (by
    have := congrArg Fin.val h; simp only at this; omega)⟩
theorem keyDealers_honest (i : Fin tiny.D) : keyDealers i ∉ tiny.C := by
  intro h
  have e : (keyDealers i).val = 0 :=
    congrArg Fin.val (Finset.mem_singleton.1 (h : keyDealers i ∈ ({0} : Finset (Party tiny))))
  have : (keyDealers i).val = i.val + 1 := rfl
  omega

section Values
variable (g : Oracles tiny) (a : Rho × Mat)
/-- The plan: the deal, the passing dealers, the key's dealers, the key's claimed sum of bodies, no rotations. -/
def planOf : Plan tiny :=
  ⟨dealOf g a, 2, passing, fun _ => keyDealers, fun _ => ∑ i, (sealedOf g a (keyDealers i) 0).2.1, 0⟩
/-- The key that honest parties form. -/
def keyOf' : Vec 6 Fq := (planOf g a).sum 0 - ∑ i, (commitOf g (keyDealers i) 0).2.1
/-- The table: the first view gets nonce 0, the second is left to lists. -/
def entriesOf : Fin tiny.V → Option (Fin tiny.V × Vec 6 (ZMod 16)) := fun v => if v.val = 0 then some (v, 0) else none
/-- The digest of the plan and the key. -/
def pdOf : Dig := g (.tab 0 (planOf g a) fun _ => keyOf' g a)
/-- The table's digest. -/
def tabOf : Dig := g (.g (.table (List.ofFn (pdOf g a) ++ []) (tiny.ents 0 entriesOf)))
end Values

theorem base_of {d : Deal tiny} (h : d.counted = univ) : d.base = {0, 1, 2} := by
  unfold Deal.base; rw [h]; decide
theorem quorum_all {p : Party tiny → Prop} (h : ∀ j ∉ tiny.C, p j) : Quorum p := by
  unfold Quorum
  have e : (univ.filter fun j : Party tiny => j ∉ tiny.C ∧ p j) = univ.filter fun j => j ∉ tiny.C := by
    ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨And.left, fun hj => ⟨hj, h j hj⟩⟩
  rw [e]; decide
theorem dealOf_ok (g : Oracles tiny) (a : Rho × Mat) : (dealOf g a).Ok := by
  refine ⟨?_, fun _ => ⟨fun _ => ?_, fun k k' _ => ?_, fun _ => le_rfl, fun n hn n' hn' _ => ?_⟩⟩
  · show tiny.N - tiny.f ≤ #(univ : Finset (Party tiny)); decide
  · show (0 : Fin 2).val < 1; decide
  · have h1 : k.val < 1 := k.isLt; have h2 : k'.val < 1 := k'.isLt; exact Fin.ext (by omega)
  · have h1 : n < 1 := hn; have h2 : n' < 1 := hn'; omega
theorem planOf_ok (g : Oracles tiny) (a : Rho × Mat) : (planOf g a).Ok :=
  ⟨fun _ => mem_univ _, fun _ i => ⟨⟨i.val, by have := i.isLt; have := tiny_D; show _ < 3; omega⟩, Fin.ext rfl⟩⟩
theorem planOf_size (g : Oracles tiny) (a : Rho × Mat) : (planOf g a).size = 1 := by
  unfold Plan.size; rw [tiny_D]; show min 2 ((2 + 1) * 1 / 2) = 1; rfl
theorem entries_ok (g : Oracles tiny) (a : Rho × Mat) : (planOf g a).Entries entriesOf := by
  refine ⟨fun v n w h => ?_, fun v v' n n' w w' hv h h' => ?_⟩
  · unfold entriesOf at h; split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); rw [planOf_size]; exact ⟨by omega, rfl⟩
    · exact absurd h (by simp)
  · unfold entriesOf at h h'
    by_cases e : v.val = 0
    · by_cases e' : v'.val = 0
      · exact absurd (Fin.ext (e.trans e'.symm)) (ne_of_lt hv)
      · rw [if_neg e'] at h'; exact absurd h' (by simp)
    · rw [if_neg e] at h; exact absurd h (by simp)
theorem score_zero {A K : Type} [Fintype A] [Fintype K] (w : (A → Fq) × (K → Fq)) :
    RangeKeys.Progress.score w 0 (fun _ _ => 0) = 0 := by
  unfold RangeKeys.Progress.score; simp only [mul_zero, Finset.sum_const_zero, add_zero]
theorem degF_zero : zeroHold.degF = fun _ _ => 0 := by
  funext x c
  rcases x with (⟨b, _ | _⟩ | _) | ⟨v, k⟩
  all_goals simp [Holding.degF, zeroHold]
theorem low_zero : zeroHold.low = fun _ _ => 0 := by
  funext x c
  unfold Holding.low
  rw [degF_zero]
  cases tiny.lay x c <;> rfl
theorem passes_zero (w : Weights tiny) (l : Party tiny) : Passes w 0 zeroHold 0 l := by
  refine ⟨⟨fun r => ⟨0, 0, fun j => ?_⟩, fun r => ⟨0, fun j => ?_⟩⟩, ?_⟩
  · simp [poly]
  · simp [packedAt]
  · show (fun r => RangeKeys.Progress.score (w.f r) 0 zeroHold.low, fun r => RangeKeys.Progress.score (w.e r) 0
      fun _ _ => 0) = ((0 : Fin tiny.reps → Fq), (0 : Fin tiny.repsE → Fq))
    rw [low_zero]
    exact Prod.ext (funext fun r => score_zero _) (funext fun r => score_zero _)

/-! ## The processes of honest parties along the run -/
section Values
variable (g : Oracles tiny) (a : Rho × Mat)
/-- After the deals: each dealer taken. -/
def P1 (l : Party tiny) : Process tiny := { Process.empty with got := gotAll g a l }
/-- After the echoes of the deal. -/
def P2 (l : Party tiny) : Process tiny := { P1 g a l with deal := some (dealOf g a) }
/-- After the echoes of the plan. -/
def P3 (l : Party tiny) : Process tiny := { P2 g a l with plan := some (planOf g a) }
/-- After the key. -/
def P4 (l : Party tiny) : Process tiny := { P3 g a l with keys := fun _ => some (keyOf' g a) }
/-- After the table. -/
def P5 (l : Party tiny) : Process tiny := { P4 g a l with table := some (tabOf g a, entriesOf) }
/-- Party 3's inbox after parties 1 and 2 sent it their columns. -/
def inbox3 : Party tiny → Option (Fin tiny.V → Fin 4 → tiny.F) :=
  update (update (fun _ => none) 1 (some fun v k => (P5 g a 1).column (dealOf g a) v k (tiny.x 3))) 2
    (some fun v k => (P5 g a 2).column (dealOf g a) v k (tiny.x 3))
/-- Before the votes: party 3, outside the base, with its inbox and the rows `ρ` that it decoded. -/
def P7 (ρ : Fin tiny.V → Fin 4 → Row tiny) (l : Party tiny) : Process tiny :=
  if l = 3 then { P5 g a 3 with inbox := inbox3 g a, rows := some ρ } else P5 g a l
/-- The digest of the block `[]` of view 0 under the table. -/
def digOf : Dig := g (.g (.digest (List.ofFn (tabOf g a) ++ [])))
/-- The multipliers of that digest. -/
def alphaOf : Fin 2 → tiny.F := g (.g (.mult (digOf g a)))
/-- The row of dealer `b` for polynomial `k` of view `v`: its dealt row if honest, zero if corrupt. -/
def rowAll (b : Party tiny) (v : Fin tiny.V) (k : Fin 4) : Row tiny := if b ∈ tiny.C then 0 else (coinsOf g b).rows v k
/-- The interpolation at `y`, over the base, of the base dealers' rows. -/
def comb (y : tiny.F) (v : Fin tiny.V) (k : Fin 4) : Row tiny :=
  fun τ => ∑ b ∈ (dealOf g a).base, Locks.lag tiny.x (dealOf g a).base b y * rowAll g b v k τ
/-- The polynomial of the first lock's checks for the block: `Φ(0, Y)`. -/
def phiOf : Row tiny := fun τ => mix (alphaOf g a) fun k => comb g a 0 0 k τ
/-- The check that party `l` sends in its notarize vote. -/
def chkOf (l : Party tiny) : Fin 32 → Fin 256 :=
  g (.g (.check (digOf g a) l (mix (alphaOf g a) fun k => (P5 g a l).column (dealOf g a) 0 k 0)))
/-- After the notarize votes. -/
def P8 (ρ : Fin tiny.V → Fin 4 → Row tiny) (l : Party tiny) : Process tiny :=
  { P7 g a ρ l with v1 := update (P7 g a ρ l).v1 0 (some ([], digOf g a, chkOf g a l)) }
/-- After the finalize votes. -/
def P9 (ρ : Fin tiny.V → Fin 4 → Row tiny) (l : Party tiny) : Process tiny :=
  { P8 g a ρ l with v3 := update (P8 g a ρ l).v3 0 (some []) }
end Values

section Algebra
variable (g : Oracles tiny) (a : Rho × Mat)
theorem evalRow_add_mul (p q r : Row tiny) (α β : tiny.F) (y : tiny.F) :
    Locks.evalRow (fun τ => p τ + α * q τ + β * r τ) y = Locks.evalRow p y + α * Locks.evalRow q y + β * Locks.evalRow r y := by
  simp only [Locks.evalRow, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem mix_evalRow (α : Fin 2 → tiny.F) (c : Fin 4 → Row tiny) (y : tiny.F) :
    mix α (fun k => Locks.evalRow (c k) y) = Locks.evalRow (fun τ => mix α fun k => c k τ) y := by
  simp only [mix]; rw [evalRow_add_mul]
theorem got_row (l b : Party tiny) (v : Fin tiny.V) (k : Fin 4) :
    ((gotAll g a l b).map fun t => t.2.2.1.rows v k).getD 0 = Locks.evalRow (rowAll g b v k) (tiny.x l) := by
  by_cases hb : b ∈ tiny.C
  · simp [gotAll, rowAll, hb, zeroHold, Locks.evalRow]
  · simp [gotAll, rowAll, hb, holdOf]
/-- **A party's column is the interpolation of the base rows at its own point.** -/
theorem column_eq (p : Process tiny) (l : Party tiny) (hg : p.got = gotAll g a l) (v : Fin tiny.V) (k : Fin 4)
    (y : tiny.F) : p.column (dealOf g a) v k y = Locks.evalRow (comb g a y v k) (tiny.x l) := by
  simp only [Process.column, Process.pt, hg, got_row, comb, Locks.evalRow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun τ _ => by ring
end Algebra

/-! ## States along the run -/
/-- The state's session has these dealings and submissions, and its honest parties have these processes. -/
def AtH (D : Party tiny → Prop) (S : Party tiny → Option (Submission tiny)) (P : Party tiny → Process tiny)
    (s : State tiny) : Prop :=
  s.dealt 0 = D ∧ s.sub 0 = S ∧ ∀ l ∉ tiny.C, s.proc 0 l = P l
theorem AtH.put {D S P} {s : State tiny} (h : AtH D S P s) (l : Party tiny) (p : Process tiny) :
    AtH D S (update P l p) (s.put 0 l p) := by
  refine ⟨h.1, h.2.1, fun j hj => ?_⟩
  simp only [State.put, update_self]
  by_cases e : j = l
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e, h.2.2 j hj]
theorem AtH.congr {D S P P'} {s : State tiny} (h : AtH D S P s) (e : ∀ l ∉ tiny.C, P l = P' l) : AtH D S P' s :=
  ⟨h.1, h.2.1, fun l hl => (h.2.2 l hl).trans (e l hl)⟩
theorem at_empty : AtH (fun _ => False) (fun _ => none) (fun _ => .empty) (.empty : State tiny) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩
/-- The honest parties. -/
def honest : List (Party tiny) := [1, 2, 3]
theorem honest_nodup : honest.Nodup := by decide
theorem mem_honest {l : Party tiny} : l ∈ honest ↔ l ∉ tiny.C := by
  revert l; decide
theorem proc_at {D S P} {s : State tiny} (h : AtH D S P s) {l : Party tiny} (hl : l ∉ tiny.C) : s.proc 0 l = P l :=
  h.2.2 l hl
theorem update_if {P P' : Party tiny → Process tiny} (done : Party tiny → Prop) (i : Party tiny) :
    update (fun j => if done j then P' j else P j) i (P' i) = fun j => if j = i ∨ done j then P' j else P j := by
  funext j; by_cases e : j = i
  · subst e; simp
  · simp [e]
/-- **A sweep.** Each honest party in turn makes its move, which changes its process alone from `P` to `P'`. -/
theorem sweep {g : Oracles tiny} {a : Rho × Mat} {D S} {P P' : Party tiny → Process tiny} (f : Party tiny → Move tiny)
    (step : ∀ (done : Party tiny → Prop) l s, l ∉ tiny.C → ¬ done l → AtH D S (fun j => if done j then P' j else P j) s →
      ∃ s', One g a (f l) s s' ∧ AtH D S (update (fun j => if done j then P' j else P j) l (P' l)) s')
    {s : State tiny} (hs : AtH D S P s) : ∃ s', Runs g a (honest.map f) s s' ∧ AtH D S P' s' := by
  obtain ⟨s', r, h⟩ := phase (g := g) (a := a) f (fun done s => AtH D S (fun j => if done j then P' j else P j) s)
    honest honest_nodup (fun done l s hl hd h => by
      obtain ⟨s', o, h'⟩ := step done l s (mem_honest.1 hl) hd h
      rw [update_if] at h'
      exact ⟨s', o, h'.congr fun j _ => by congr⟩) (fun _ => False) (fun _ _ => id) s (hs.congr fun _ _ => by simp)
  exact ⟨s', r, h.congr fun l hl => by simp [mem_honest.2 hl]⟩

/-! ## The steps -/
section Steps
variable (g : Oracles tiny) (a : Rho × Mat)
theorem one_ask {s s' : State tiny} {l : Party tiny} {x : Ask tiny} (hl : l ∉ tiny.C) (r : x.Value)
    (h : fixed g (act s 0 l a x) = .pure (some r, s')) : One g a (.ask 0 l x) s s' :=
  ⟨some r, by rw [fixed_ask g a hl, h], rfl⟩
theorem one_ask' {s s' : State tiny} {l : Party tiny} {x : Ask tiny} (hl : l ∉ tiny.C)
    (h : ∃ r, fixed g (act s 0 l a x) = .pure (some r, s')) : One g a (.ask 0 l x) s s' :=
  let ⟨r, h⟩ := h; one_ask g a hl r h
/-- What party `l` records when it takes honest dealer `i`, with the verdict of its test. -/
def gotTake (l i : Party tiny) : Option ((Dig × Scores tiny) × (Lot tiny → Dig) × Holding tiny × Bool) :=
  some ((hdOf g a i, scOf g a i), fun b => (sealedOf g a i b).1, holdOf g i l, decide (Passes (wOf g a i)
    (fun j => (holdOf g i j).scores (wOf g a i) ((coinsOf g i).maskAt j)) (holdOf g i l) ((coinsOf g i).maskAt l) l))
theorem gotTake_eq {l i : Party tiny} (hi : i ∉ tiny.C) : gotTake g a l i = gotAll g a l i := by
  rw [gotTake, decide_eq_true (honestPasses tiny tiny_valid (wOf g a i) (coinsOf g i) (holdOf g i) ⟨lotOf g i, fun j => rfl⟩ l)]
  simp only [gotAll, if_neg hi]
/-- **Take.** Party `l` takes an honest dealer's dealing, which passes its test (`honestPasses`). -/
theorem take_step {s : State tiny} {l i : Party tiny} (hi : i ∉ tiny.C) (hd : s.dealt 0 i)
    (hg : (s.proc 0 l).got i = none) : fixed g (act s 0 l a (.take i)) =
      .pure (some (), s.put 0 l { s.proc 0 l with got := update (s.proc 0 l).got i (gotAll g a l i) }) := by
  rw [← gotTake_eq g a hi]
  simp only [act]; rw [if_pos ⟨hi, hd, hg⟩]
  rw [fixed_then (show fixed g (read (.coins 0 i)) = .pure (coinsOf g i) from rfl),
    fixed_then (fixed_each fun b => fixed_sealed g a i b), fixed_then (fixed_each fun b => fixed_listed g i b),
    fixed_then (fixed_each fun j => fixed_holding g i j), fixed_then (fixed_each fun j => fixed_root g i j)]
  rfl
/-- **Give.** Party `l` takes the corrupt dealer's submission of zeros, which passes its test. -/
theorem give_step {s : State tiny} {l : Party tiny} (hs : s.sub 0 0 = some (sub0 g)) (hg : (s.proc 0 l).got 0 = none) :
    fixed g (act s 0 l a (.give 0)) =
      .pure (some (), s.put 0 l { s.proc 0 l with got := update (s.proc 0 l).got 0 (gotAll g a l 0) }) := by
  have h0 : (0 : Party tiny) ∈ tiny.C := Finset.mem_singleton_self _
  have e : gotAll g a l 0 = some ((hd0 g, 0), (sub0 g).cm, zeroHold, decide (g (.root 0 0 l (g (.salt 0 0 l)) zeroHold 0) =
      (sub0 g).roots l ∧ Passes (g (.weights 0 0 (hd0 g))) 0 zeroHold 0 l)) := by
    rw [decide_eq_true ⟨rfl, passes_zero _ l⟩]; simp only [gotAll, if_pos h0]
  rw [e]; simp only [act, hs]; rw [if_pos ⟨h0, hg⟩]; rfl
/-- **Submit.** The corrupt dealer's submission is taken. -/
theorem submit_step (s : State tiny) : fixed (answers g) (host a (.submit 0 0 (sub0 g)) s) =
    .pure (true, { s with sub := update s.sub 0 (update (s.sub 0) 0 (some (sub0 g))) }) := by
  simp only [host]; rw [if_pos (show (0 : Party tiny) ∈ tiny.C from Finset.mem_singleton_self _)]; rfl
/-- **Echo of the deal.** A party that took every dealer with a pass echoes the deal. -/
theorem echoDeal_step {s : State tiny} {l : Party tiny} (hp : (s.proc 0 l).deal = none) (hg : (s.proc 0 l).got = gotAll g a l) :
    fixed g (act s 0 l a (.echoDeal (dealOf g a))) =
      .pure (some (), s.put 0 l { s.proc 0 l with deal := some (dealOf g a) }) := by
  simp only [act]
  rw [if_pos ⟨hp, dealOf_ok g a, fun i _ => ⟨if i ∈ tiny.C then zeroHold else holdOf g i l, by
    rw [hg]; by_cases hi : i ∈ tiny.C <;> simp [gotAll, dealOf, hi]⟩⟩]
  rfl
/-- All honest parties echoed this deal. -/
theorem holdsDeal_of {s : State tiny} {l : Party tiny} {d : Deal tiny} (hl : l ∉ tiny.C)
    (h : ∀ j ∉ tiny.C, (s.proc 0 j).deal = some d) : s.HoldsDeal 0 l d := ⟨h l hl, quorum_all h⟩
theorem holdsPlan_of {s : State tiny} {l : Party tiny} {π : Plan tiny} (hl : l ∉ tiny.C)
    (h : ∀ j ∉ tiny.C, (s.proc 0 j).plan = some π) : s.HoldsPlan 0 l π := ⟨h l hl, quorum_all h⟩
/-- **Spares.** A holder shows the spare lots (there are none here). -/
theorem spares_step {s : State tiny} {l : Party tiny} (hp : (s.proc 0 l).deal = some (dealOf g a))
    (hq : s.HoldsDeal 0 l (dealOf g a)) : ∃ r, fixed g (act s 0 l a .spares) = .pure (some r, s) := by
  simp only [act, hp]; rw [if_pos hq]
  have two : ∀ b : Lot tiny, b ≠ 0 → b ≠ 1 → False := by decide
  have e : ∀ (i : Party tiny) (b : Lot tiny), ¬ (i ∉ tiny.C ∧ (dealOf g a).Spare i b) := fun i b ⟨_, _, h1, h2⟩ =>
    two b (h1 0) (h2 0 (by show 0 < 1; omega))
  simp only [e, ↓reduceIte]
  rw [fixed_then (fixed_each (v := fun _ _ => none) fun i => fixed_each (v := fun _ => none) fun b => rfl)]
  exact ⟨_, rfl⟩
/-- **Echo of the plan.** -/
theorem echoPlan_step {s : State tiny} {l : Party tiny} (hp : (s.proc 0 l).plan = none)
    (hq : s.HoldsDeal 0 l (dealOf g a)) : fixed g (act s 0 l a (.echoPlan (planOf g a))) =
      .pure (some (), s.put 0 l { s.proc 0 l with plan := some (planOf g a) }) := by
  simp only [act]; rw [if_pos ⟨hp, hq, planOf_ok g a⟩]; rfl
/-- **Openings of the key's lots.** -/
theorem openKeys_step {s : State tiny} {l : Party tiny} (hp : (s.proc 0 l).plan = some (planOf g a))
    (hq : s.HoldsPlan 0 l (planOf g a)) : ∃ r, fixed g (act s 0 l a .openKeys) = .pure (some r, s) := by
  simp only [act, hp]; rw [if_pos hq]; exact ⟨_, rfl⟩
/-- **Masters.** -/
theorem openMasters_step {s : State tiny} {l : Party tiny} (hp : (s.proc 0 l).plan = some (planOf g a))
    (hq : s.HoldsPlan 0 l (planOf g a)) : ∃ r, fixed g (act s 0 l a .openMasters) = .pure (some r, s) := by
  simp only [act, hp]; rw [if_pos hq]; exact ⟨_, rfl⟩
/-- **The key**, from the true openings of the key's lots. -/
theorem key_step {s : State tiny} {l : Party tiny} (hp : (s.proc 0 l).plan = some (planOf g a))
    (hq : s.HoldsPlan 0 l (planOf g a)) (hk : (s.proc 0 l).keys 0 = none) :
    fixed g (act s 0 l a (.key 0 fun i => (lotOf g (keyDealers i) 0).2)) =
      .pure (some (), s.put 0 l { s.proc 0 l with keys := update (s.proc 0 l).keys 0 (some (keyOf' g a)) }) := by
  simp only [act, hp]; rw [if_pos ⟨hq, hk⟩]
  rw [fixed_then (fixed_each fun i => (rfl : fixed g (read (.commit (0, (planOf g a).place (.inl 0) i)
    (lotOf g (keyDealers i) 0).2)) = .pure (commitOf g (keyDealers i) 0)))]
  rw [if_pos fun i => by
    show (commitOf g (keyDealers i) 0).1 = (if keyDealers i ∈ tiny.C then (sub0 g).cm else fun b => (sealedOf g a (keyDealers i) b).1) 0
    rw [if_neg (keyDealers_honest i)]; rfl]
  rfl
/-- **The table.** -/
theorem table_step {s : State tiny} {l : Party tiny} (hp : (s.proc 0 l).plan = some (planOf g a))
    (hq : s.HoldsPlan 0 l (planOf g a)) (hk : (s.proc 0 l).keys = fun _ => some (keyOf' g a)) (ht : (s.proc 0 l).table = none) :
    fixed g (act s 0 l a (.table entriesOf [])) =
      .pure (some (), s.put 0 l { s.proc 0 l with table := some (tabOf g a, entriesOf) }) := by
  simp only [act, hp]; rw [if_pos ⟨hq, fun k => by rw [hk]; simp, ht, entries_ok g a⟩, hk]; rfl
/-- **The vouch** for the key. -/
theorem vouch_step {s : State tiny} {l : Party tiny} (hk : (s.proc 0 l).keys 0 = some (keyOf' g a))
    (ht : (s.proc 0 l).table = some (tabOf g a, entriesOf)) : ∃ r, fixed g (act s 0 l a (.vouch 0)) =
      .pure (some r, { s with vouched := (l, tiny.str (PK.of a (keyOf' g a)) (List.ofFn (tabOf g a) ++ tiny.terms 0 0)) :: s.vouched }) := by
  simp only [act, hk, ht]; exact ⟨_, rfl⟩
end Steps

section Steps2
variable (g : Oracles tiny) (a : Rho × Mat)
theorem three_out : (3 : Party tiny) ∉ (dealOf g a).base := by rw [base_of rfl]; decide
/-- The checks that the finalize request lists: `G(dig, j, φ(x_j))` for each party. -/
def chksOf (j : Party tiny) : Fin 32 → Fin 256 := g (.g (.check (digOf g a) j (Locks.evalRow (phiOf g a) (tiny.x j))))
/-- **An honest party's notarize check is the one that `φ` gives.** -/
theorem chk_eq (j : Party tiny) : chkOf g a j = chksOf g a j := by
  have e : (mix (alphaOf g a) fun k => (P5 g a j).column (dealOf g a) 0 k 0) = Locks.evalRow (phiOf g a) (tiny.x j) := by
    rw [show (fun k => (P5 g a j).column (dealOf g a) 0 k 0) = fun k => Locks.evalRow (comb g a 0 0 k) (tiny.x j) from
      funext fun k => column_eq g a _ j rfl 0 k 0, mix_evalRow]; rfl
  exact congrArg (fun y : tiny.F => g (.g (.check (digOf g a) j y))) e
/-- **Columns.** A holder sends party 3, outside the base, its column at party 3's point. -/
theorem columns_step {s : State tiny} {l : Party tiny} {p3 pl : Process tiny} (e3 : s.proc 0 3 = p3)
    (el : s.proc 0 l = pl) (hd : pl.deal = some (dealOf g a)) (hq : s.HoldsDeal 0 l (dealOf g a)) :
    fixed g (act s 0 l a (.columns 3)) = .pure (some none, s.put 0 3
      { p3 with inbox := update p3.inbox l (some fun v k => pl.column (dealOf g a) v k (tiny.x 3)) }) := by
  simp only [act, el, hd]; rw [if_pos ⟨hq, three_out g a⟩, if_neg (by decide : (3 : Party tiny) ∉ tiny.C), e3]; rfl
/-- **Decode.** Party 3 fits its rows to its own column and those of parties 1 and 2. -/
theorem decode_step {s : State tiny} (hd : (s.proc 0 3).deal = some (dealOf g a)) (hq : s.HoldsDeal 0 3 (dealOf g a))
    (hr : (s.proc 0 3).rows = none) (hg : (s.proc 0 3).got = gotAll g a 3)
    (h1 : (s.proc 0 3).inbox 1 = some fun v k => (P5 g a 1).column (dealOf g a) v k (tiny.x 3))
    (h2 : (s.proc 0 3).inbox 2 = some fun v k => (P5 g a 2).column (dealOf g a) v k (tiny.x 3)) :
    ∃ ρ, fixed g (act s 0 3 a (.decode {1, 2} fun _ _ _ => 0)) =
      .pure (some (), s.put 0 3 { s.proc 0 3 with rows := some ρ }) := by
  have hin : ∀ j ∈ ({1, 2} : Finset (Party tiny)), j ∉ tiny.C → j ≠ 3 → ((s.proc 0 3).inbox j).isSome := by
    intro j hj _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp only [h1, Option.isSome_some]
    · simp only [h2, Option.isSome_some]
  have hfit : ∀ j ∈ insert (3 : Party tiny) ({1, 2} : Finset (Party tiny)), ∀ v k,
      Locks.evalRow (comb g a (tiny.x 3) v k) (tiny.x j) = (if j = 3 then fun v k => (s.proc 0 3).column (dealOf g a) v k (tiny.x 3)
        else if j ∈ tiny.C then (fun _ _ _ => 0 : Party tiny → Fin tiny.V → Fin 4 → tiny.F) j
        else ((s.proc 0 3).inbox j).getD 0 + (fun _ _ _ => 0 : Party tiny → Fin tiny.V → Fin 4 → tiny.F) j) v k := by
    intro j hj v k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [if_pos rfl, column_eq g a _ 3 hg]
    · rw [if_neg (by decide), if_neg (by decide), h1]
      simp only [Option.getD_some, Pi.add_apply, add_zero]
      exact (column_eq g a _ 1 rfl v k _).symm
    · rw [if_neg (by decide), if_neg (by decide), h2]
      simp only [Option.getD_some, Pi.add_apply, add_zero]
      exact (column_eq g a _ 2 rfl v k _).symm
  simp only [act, hd]
  rw [if_pos ⟨hq, three_out g a, hr, by decide, hin, ⟨fun v k => comb g a (tiny.x 3) v k, hfit⟩⟩]
  exact ⟨_, rfl⟩
/-- The row that `ownRow` reads, for a party in the base or out of it. -/
theorem ownRow_base {s : State tiny} {l : Party tiny} (hb : l ∈ (dealOf g a).base) (v : Fin tiny.V) (k : Fin 4) :
    fixed g (ownRow s 0 l (dealOf g a) v k) = .pure (some ((coinsOf g l).rows v k)) := by
  simp only [ownRow, if_pos hb]; rfl
theorem ownRow_out {s : State tiny} {l : Party tiny} (hb : l ∉ (dealOf g a).base) {ρ : Fin tiny.V → Fin 4 → Row tiny}
    (hr : (s.proc 0 l).rows = some ρ) (v : Fin tiny.V) (k : Fin 4) :
    fixed g (ownRow s 0 l (dealOf g a) v k) = .pure (some (ρ v k)) := by
  simp only [ownRow, if_neg hb, hr]; rfl
/-- **Notarize** the empty block in view 0. -/
theorem notarize_step {s : State tiny} {l : Party tiny} (hd : (s.proc 0 l).deal = some (dealOf g a))
    (ht : (s.proc 0 l).table = some (tabOf g a, entriesOf)) (hq : s.HoldsDeal 0 l (dealOf g a))
    (hv : (s.proc 0 l).v1 0 = none) (hg : (s.proc 0 l).got = gotAll g a l) (R : Fin 4 → Row tiny)
    (hrow : ∀ k, fixed g (ownRow s 0 l (dealOf g a) 0 k) = .pure (some (R k))) :
    ∃ r, fixed g (act s 0 l a (.notarize 0 [])) = .pure (some r, s.put 0 l
      { s.proc 0 l with v1 := update (s.proc 0 l).v1 0 (some ([], digOf g a, chkOf g a l)) }) := by
  have hc : (fun k => (P5 g a l).column (dealOf g a) 0 k 0) = fun k => (s.proc 0 l).column (dealOf g a) 0 k 0 :=
    funext fun k => by rw [column_eq g a _ l rfl, column_eq g a _ l hg]
  unfold chkOf; rw [hc]
  simp only [act, hd, ht]
  rw [if_pos ⟨hq, by simp [entriesOf], by simp [tiny, Setting.global], hv⟩, fixed_then (fixed_each hrow)]
  exact ⟨_, rfl⟩
/-- **Finalize** the empty block in view 0, on the notarization by parties 1, 2 and 3 with the polynomial `φ`. -/
theorem finalize_step {s : State tiny} {l : Party tiny} (hd : (s.proc 0 l).deal = some (dealOf g a))
    (ht : (s.proc 0 l).table = some (tabOf g a, entriesOf)) (hp : (s.proc 0 l).plan = some (planOf g a))
    (hk : (s.proc 0 l).keys (keyOf 0) = some (keyOf' g a)) (hq : s.HoldsDeal 0 l (dealOf g a))
    (hv : (s.proc 0 l).v3 0 = none) (hn : ∀ j ∉ tiny.C, (s.proc 0 j).v1 0 = some ([], digOf g a, chkOf g a j))
    (R : Row tiny) (hrow : fixed g (ownRow s 0 l (dealOf g a) 0 3) = .pure (some R)) :
    ∃ r, fixed g (act s 0 l a (.finalize 0 [] (phiOf g a) {1, 2, 3} (chksOf g a))) =
      .pure (some r, s.put 0 l { s.proc 0 l with v3 := update (s.proc 0 l).v3 0 (some []) }) := by
  have he : entriesOf (0 : Fin tiny.V) = some (0, 0) := by simp [entriesOf]
  simp only [act, hd, ht, hp, hk, he]
  rw [if_pos ⟨hq, by simp [tiny, Setting.global], hv⟩,
    fixed_then (show fixed g (read (.g (.digest (List.ofFn (tabOf g a) ++ [])))) = .pure (digOf g a) from rfl),
    fixed_then (fixed_each (v := fun j => decide (chksOf g a j = chksOf g a j)) fun j => rfl),
    if_pos ⟨by decide, fun j _ => decide_eq_true rfl, fun j _ hj => by rw [hn j hj, chk_eq]⟩, fixed_then hrow]
  exact ⟨_, rfl⟩
end Steps2

/-! ## The run -/
section Run
variable (g : Oracles tiny) (a : Rho × Mat)
theorem AtH.deal {D S P} {s : State tiny} (h : AtH D S P s) (l : Party tiny) :
    AtH (fun j => j = l ∨ D j) S P { s with dealt := update s.dealt 0 (update (s.dealt 0) l True) } := by
  refine ⟨?_, h.2.1, h.2.2⟩
  show update (s.dealt 0) l True = _
  rw [h.1]; funext j; by_cases e : j = l
  · subst e; simp
  · simp [e]
theorem AtH.sub {D S P} {s : State tiny} (h : AtH D S P s) (x : Submission tiny) :
    AtH D (update S 0 (some x)) P { s with sub := update s.sub 0 (update (s.sub 0) 0 (some x)) } := by
  refine ⟨h.1, ?_, h.2.2⟩
  show update (s.sub 0) 0 (some x) = _
  rw [h.2.1]
/-- A sweep whose moves change no process. -/
theorem sweep_same {D S P} (f : Party tiny → Move tiny)
    (step : ∀ l s, l ∉ tiny.C → AtH D S P s → ∃ s', One g a (f l) s s' ∧ AtH D S P s')
    {s : State tiny} (hs : AtH D S P s) : ∃ s', Runs g a (honest.map f) s s' ∧ AtH D S P s' := by
  obtain ⟨s', r, h⟩ := phase (g := g) (a := a) f (fun _ s => AtH D S P s) honest honest_nodup
    (fun _ l s hl _ h => step l s (mem_honest.1 hl) h) (fun _ => False) (fun _ _ => id) s hs
  exact ⟨s', r, h⟩
/-- The dealings of the honest parties. -/
def dealtAll : Party tiny → Prop := fun j => j ∈ honest ∨ False
/-- The corrupt party's submission. -/
def subAll : Party tiny → Option (Submission tiny) := update (fun _ => none) 0 (some (sub0 g))
/-- Party `l` with the dealers that meet `T` taken. -/
def gotP (l : Party tiny) (T : Party tiny → Prop) : Process tiny :=
  { Process.empty with got := fun i => if T i then gotAll g a l i else none }
/-- The pairs of a taker and a dealer, dealer 0 last. -/
def pairs : List (Party tiny × Party tiny) := honest.flatMap fun l => [(l, 1), (l, 2), (l, 3), (l, 0)]
/-- A request to take an honest dealing, or to take the corrupt dealer's submission. -/
def gotMove (x : Party tiny × Party tiny) : Move tiny :=
  if x.2 ∈ tiny.C then .ask 0 x.1 (.give x.2) else .ask 0 x.1 (.take x.2)
theorem deal_phase : ∃ s, Runs g a (honest.map fun l => .ask 0 l .deal) .empty s ∧
    AtH dealtAll (fun _ => none) (fun _ => .empty) s := by
  obtain ⟨s, r, h⟩ := phase (g := g) (a := a) (fun l => .ask 0 l .deal)
    (fun done s => AtH done (fun _ => none) (fun _ => .empty) s) honest honest_nodup
    (fun done l s hl hd h => ⟨_, one_ask' g a (mem_honest.1 hl) (deal_step g a (by rw [h.1]; exact hd)), h.deal l⟩)
    (fun _ => False) (fun _ _ => id) .empty at_empty
  exact ⟨s, r, h⟩
theorem submit_phase {s : State tiny} (h : AtH dealtAll (fun _ => none) (fun _ => .empty) s) :
    ∃ s', Runs g a [.submit 0 0 (sub0 g)] s s' ∧ AtH dealtAll (subAll g) (fun _ => .empty) s' :=
  ⟨_, (show One g a (.submit 0 0 (sub0 g)) s _ from ⟨true, submit_step g a s, rfl⟩).runs, h.sub _⟩
theorem pairs_nodup : pairs.Nodup := by decide
theorem mem_pairs {l i : Party tiny} (hl : l ∉ tiny.C) : (l, i) ∈ pairs := by
  revert l i; decide
theorem honest_of_pairs {x : Party tiny × Party tiny} (h : x ∈ pairs) : x.1 ∉ tiny.C := by
  revert x; decide
theorem gotP_update (done : Party tiny × Party tiny → Prop) (l i : Party tiny) :
    update (fun l' => gotP g a l' fun i' => done (l', i')) l
      { gotP g a l (fun i' => done (l, i')) with got := update (gotP g a l fun i' => done (l, i')).got i (gotAll g a l i) } =
    fun l' => gotP g a l' fun i' => (l', i') = (l, i) ∨ done (l', i') := by
  funext l'
  by_cases e : l' = l
  · subst e; simp only [update_self, gotP]
    congr 1; funext i'; by_cases e' : i' = i
    · subst e'; simp
    · simp [e']
  · rw [update_of_ne e]; simp only [gotP]
    congr 1; funext i'; simp [e]
theorem got_phase {s : State tiny} (h : AtH dealtAll (subAll g) (fun _ => .empty) s) :
    ∃ s', Runs g a (pairs.map gotMove) s s' ∧ AtH dealtAll (subAll g) (P1 g a) s' := by
  obtain ⟨s', r, h'⟩ := phase (g := g) (a := a) gotMove
    (fun done s => AtH dealtAll (subAll g) (fun l => gotP g a l fun i => done (l, i)) s) pairs pairs_nodup
    (fun done x s hx hd hs => by
      obtain ⟨l, i⟩ := x
      have hl : l ∉ tiny.C := honest_of_pairs hx
      have e : s.proc 0 l = gotP g a l fun i => done (l, i) := proc_at hs hl
      have hg : (s.proc 0 l).got i = none := by rw [e]; simp [gotP, hd]
      by_cases hi : i ∈ tiny.C
      · obtain rfl : i = 0 := Finset.mem_singleton.1 (hi : i ∈ ({0} : Finset (Party tiny)))
        refine ⟨s.put 0 l { s.proc 0 l with got := update (s.proc 0 l).got 0 (gotAll g a l 0) }, ?_, ?_⟩
        · have o := one_ask' g a hl ⟨_, give_step g a (by rw [hs.2.1]; rfl) hg⟩
          simp only [gotMove, if_pos hi]; exact o
        · refine (hs.put l { s.proc 0 l with got := update (s.proc 0 l).got 0 (gotAll g a l 0) }).congr fun l' _ => ?_
          rw [e]; exact congrFun (gotP_update g a done l 0) l'
      · have hd' : s.dealt 0 i := by rw [hs.1]; exact .inl (mem_honest.2 hi)
        refine ⟨s.put 0 l { s.proc 0 l with got := update (s.proc 0 l).got i (gotAll g a l i) }, ?_, ?_⟩
        · have o := one_ask' g a hl ⟨_, take_step g a hi hd' hg⟩
          simp only [gotMove, if_neg hi]; exact o
        · refine (hs.put l { s.proc 0 l with got := update (s.proc 0 l).got i (gotAll g a l i) }).congr fun l' _ => ?_
          rw [e]; exact congrFun (gotP_update g a done l i) l')
    (fun _ => False) (fun _ _ => id) s (h.congr fun l _ => by simp [gotP, Process.empty])
  refine ⟨s', r, h'.congr fun l hl => ?_⟩
  simp only [gotP, P1]; congr 1; funext i; simp [mem_pairs hl]
end Run

section Run2
variable (g : Oracles tiny) (a : Rho × Mat)
theorem deal_at {P : Party tiny → Process tiny} {s : State tiny} {D S} (h : AtH D S P s)
    (hP : ∀ j ∉ tiny.C, (P j).deal = some (dealOf g a)) {l : Party tiny} (hl : l ∉ tiny.C) : s.HoldsDeal 0 l (dealOf g a) :=
  holdsDeal_of hl fun j hj => by rw [proc_at h hj]; exact hP j hj
theorem plan_at {P : Party tiny → Process tiny} {s : State tiny} {D S} (h : AtH D S P s)
    (hP : ∀ j ∉ tiny.C, (P j).plan = some (planOf g a)) {l : Party tiny} (hl : l ∉ tiny.C) : s.HoldsPlan 0 l (planOf g a) :=
  holdsPlan_of hl fun j hj => by rw [proc_at h hj]; exact hP j hj
theorem echoDeal_phase {s : State tiny} (h : AtH dealtAll (subAll g) (P1 g a) s) : ∃ s',
    Runs g a (honest.map fun l => .ask 0 l (.echoDeal (dealOf g a))) s s' ∧ AtH dealtAll (subAll g) (P2 g a) s' :=
  sweep _ (fun done l s hl hd hs => by
    have e : s.proc 0 l = P1 g a l := by rw [proc_at hs hl, if_neg hd]
    refine ⟨_, one_ask' g a hl ⟨_, echoDeal_step g a (by rw [e]; rfl) (by rw [e]; rfl)⟩, ?_⟩
    rw [e]; exact hs.put l (P2 g a l)) h
theorem spares_phase {s : State tiny} (h : AtH dealtAll (subAll g) (P2 g a) s) : ∃ s',
    Runs g a (honest.map fun l => .ask 0 l .spares) s s' ∧ AtH dealtAll (subAll g) (P2 g a) s' :=
  sweep_same g a _ (fun l s hl hs => ⟨s, one_ask' g a hl (spares_step g a (by rw [proc_at hs hl]; rfl)
    (deal_at g a hs (fun _ _ => rfl) hl)), hs⟩) h
theorem echoPlan_phase {s : State tiny} (h : AtH dealtAll (subAll g) (P2 g a) s) : ∃ s',
    Runs g a (honest.map fun l => .ask 0 l (.echoPlan (planOf g a))) s s' ∧ AtH dealtAll (subAll g) (P3 g a) s' :=
  sweep _ (fun done l s hl hd hs => by
    have e : s.proc 0 l = P2 g a l := by rw [proc_at hs hl, if_neg hd]
    refine ⟨_, one_ask' g a hl ⟨_, echoPlan_step g a (by rw [e]; rfl)
      (deal_at g a hs (fun j _ => by split <;> rfl) hl)⟩, ?_⟩
    rw [e]; exact hs.put l (P3 g a l)) h
theorem openKeys_phase {s : State tiny} (h : AtH dealtAll (subAll g) (P3 g a) s) : ∃ s',
    Runs g a (honest.map fun l => .ask 0 l .openKeys) s s' ∧ AtH dealtAll (subAll g) (P3 g a) s' :=
  sweep_same g a _ (fun l s hl hs => ⟨s, one_ask' g a hl (openKeys_step g a (by rw [proc_at hs hl]; rfl)
    (plan_at g a hs (fun _ _ => rfl) hl)), hs⟩) h
theorem openMasters_phase {s : State tiny} (h : AtH dealtAll (subAll g) (P3 g a) s) : ∃ s',
    Runs g a (honest.map fun l => .ask 0 l .openMasters) s s' ∧ AtH dealtAll (subAll g) (P3 g a) s' :=
  sweep_same g a _ (fun l s hl hs => ⟨s, one_ask' g a hl (openMasters_step g a (by rw [proc_at hs hl]; rfl)
    (plan_at g a hs (fun _ _ => rfl) hl)), hs⟩) h
theorem keys_one : ∀ k : Fin tiny.K, k = 0 := by decide
theorem key_phase {s : State tiny} (h : AtH dealtAll (subAll g) (P3 g a) s) : ∃ s',
    Runs g a (honest.map fun l => .ask 0 l (.key 0 fun i => (lotOf g (keyDealers i) 0).2)) s s' ∧
      AtH dealtAll (subAll g) (P4 g a) s' :=
  sweep _ (fun done l s hl hd hs => by
    have e : s.proc 0 l = P3 g a l := by rw [proc_at hs hl, if_neg hd]
    refine ⟨_, one_ask' g a hl ⟨_, key_step g a (by rw [e]; rfl)
      (plan_at g a hs (fun j _ => by split <;> rfl) hl) (by rw [e]; rfl)⟩, ?_⟩
    have ek : update (P3 g a l).keys 0 (some (keyOf' g a)) = fun _ => some (keyOf' g a) := by
      funext k; rw [keys_one k]; simp
    rw [e, ek]; exact hs.put l (P4 g a l)) h
theorem table_phase {s : State tiny} (h : AtH dealtAll (subAll g) (P4 g a) s) : ∃ s',
    Runs g a (honest.map fun l => .ask 0 l (.table entriesOf [])) s s' ∧ AtH dealtAll (subAll g) (P5 g a) s' :=
  sweep _ (fun done l s hl hd hs => by
    have e : s.proc 0 l = P4 g a l := by rw [proc_at hs hl, if_neg hd]
    refine ⟨_, one_ask' g a hl ⟨_, table_step g a (by rw [e]; rfl)
      (plan_at g a hs (fun j _ => by split <;> rfl) hl) (by rw [e]; rfl) (by rw [e]; rfl)⟩, ?_⟩
    rw [e]; exact hs.put l (P5 g a l)) h
theorem vouch_phase {s : State tiny} (h : AtH dealtAll (subAll g) (P5 g a) s) : ∃ s',
    Runs g a (honest.map fun l => .ask 0 l (.vouch 0)) s s' ∧ AtH dealtAll (subAll g) (P5 g a) s' :=
  sweep_same g a _ (fun l s hl hs => ⟨_, one_ask' g a hl (vouch_step g a (by rw [proc_at hs hl]; rfl)
    (by rw [proc_at hs hl]; rfl)), hs⟩) h
/-- Party `j`'s column at party 3's point. -/
def colTo3 (j : Party tiny) : Fin tiny.V → Fin 4 → tiny.F := fun v k => (P5 g a j).column (dealOf g a) v k (tiny.x 3)
/-- Party 3 after party 1's columns. -/
def Q61 : Process tiny := { P5 g a 3 with inbox := update (P5 g a 3).inbox 1 (some (colTo3 g a 1)) }
/-- Party 3 after the columns of parties 1 and 2. -/
def Q62 : Process tiny := { Q61 g a with inbox := update (Q61 g a).inbox 2 (some (colTo3 g a 2)) }
theorem columns_phase {s : State tiny} (h : AtH dealtAll (subAll g) (P5 g a) s) : ∃ s',
    Runs g a [.ask 0 1 (.columns 3), .ask 0 2 (.columns 3)] s s' ∧
      AtH dealtAll (subAll g) (update (update (P5 g a) 3 (Q61 g a)) 3 (Q62 g a)) s' := by
  have h1 : (1 : Party tiny) ∉ tiny.C := by decide
  have h2 : (2 : Party tiny) ∉ tiny.C := by decide
  have h3 : (3 : Party tiny) ∉ tiny.C := by decide
  obtain ⟨r1, f1, n1⟩ := one_ask' g a h1 ⟨_, columns_step g a (s := s) (proc_at h h3) (proc_at h h1) rfl
    (deal_at g a h (fun _ _ => rfl) h1)⟩
  have a1 := h.put 3 (Q61 g a)
  have d1 : ∀ j ∉ tiny.C, (update (P5 g a) 3 (Q61 g a) j).deal = some (dealOf g a) := fun j _ => by
    by_cases e : j = 3
    · subst e; rw [update_self]; rfl
    · rw [update_of_ne e]; rfl
  obtain ⟨r2, f2, n2⟩ := one_ask' g a h2 ⟨_, columns_step g a (s := s.put 0 3 (Q61 g a))
    (by rw [proc_at a1 h3, update_self]) (by rw [proc_at a1 h2, update_of_ne (by decide)]) rfl
    (deal_at g a a1 d1 h2)⟩
  exact ⟨_, .cons r1 f1 n1 (.cons r2 f2 n2 (.nil _)), a1.put 3 (Q62 g a)⟩
end Run2

section Run3
variable (g : Oracles tiny) (a : Rho × Mat)
theorem decode_phase {s : State tiny} (h : AtH dealtAll (subAll g) (update (update (P5 g a) 3 (Q61 g a)) 3 (Q62 g a)) s) :
    ∃ ρ s', Runs g a [.ask 0 3 (.decode {1, 2} fun _ _ _ => 0)] s s' ∧ AtH dealtAll (subAll g) (P7 g a ρ) s' := by
  have h3 : (3 : Party tiny) ∉ tiny.C := by decide
  have e3 : s.proc 0 3 = Q62 g a := by rw [proc_at h h3, update_self]
  have d : ∀ j ∉ tiny.C, (update (update (P5 g a) 3 (Q61 g a)) 3 (Q62 g a) j).deal = some (dealOf g a) := fun j _ => by
    by_cases e : j = 3
    · subst e; rw [update_self]; rfl
    · rw [update_of_ne e, update_of_ne e]; rfl
  obtain ⟨ρ, hρ⟩ := decode_step g a (s := s) (by rw [e3]; rfl) (deal_at g a h d h3) (by rw [e3]; rfl) (by rw [e3]; rfl)
    (by rw [e3]; simp only [Q62, Q61]; rw [update_of_ne (by decide : (1 : Party tiny) ≠ 2), update_self]; rfl)
    (by rw [e3]; simp only [Q62, Q61]; rw [update_self]; rfl)
  refine ⟨ρ, _, (one_ask' g a h3 ⟨_, hρ⟩).runs, (h.put 3 { s.proc 0 3 with rows := some ρ }).congr fun j hj => ?_⟩
  by_cases e : j = 3
  · subst e; rw [update_self, e3, P7, if_pos rfl]; rfl
  · rw [update_of_ne e, update_of_ne e, update_of_ne e, P7, if_neg e]
theorem P7_facts (ρ : Fin tiny.V → Fin 4 → Row tiny) (j : Party tiny) : (P7 g a ρ j).deal = some (dealOf g a) ∧
    (P7 g a ρ j).table = some (tabOf g a, entriesOf) ∧ (P7 g a ρ j).got = gotAll g a j ∧ (P7 g a ρ j).v1 = (fun _ => none) ∧
    (P7 g a ρ j).plan = some (planOf g a) ∧ (P7 g a ρ j).keys = (fun _ => some (keyOf' g a)) ∧
    (P7 g a ρ j).v3 = fun _ => none := by
  unfold P7; split
  · rename_i h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem base_honest : ∀ l : Party tiny, l ∉ tiny.C → l ≠ 3 → l ∈ ({0, 1, 2} : Finset (Party tiny)) := by decide
/-- The rows that party `l` reads for view 0. -/
def rowsAt (ρ : Fin tiny.V → Fin 4 → Row tiny) (l : Party tiny) (k : Fin 4) : Row tiny :=
  if l = 3 then ρ 0 k else (coinsOf g l).rows 0 k
theorem ownRow_at {ρ : Fin tiny.V → Fin 4 → Row tiny} {s : State tiny} {l : Party tiny} (hl : l ∉ tiny.C)
    (hr : (s.proc 0 l).rows = (P7 g a ρ l).rows) (k : Fin 4) :
    fixed g (ownRow s 0 l (dealOf g a) 0 k) = .pure (some (rowsAt g ρ l k)) := by
  by_cases e : l = 3
  · subst e
    rw [ownRow_out g a (three_out g a) (hr.trans (by rw [P7, if_pos rfl]))]
    simp [rowsAt]
  · rw [ownRow_base g a (by rw [base_of rfl]; exact base_honest l hl e)]
    simp only [rowsAt, if_neg e]
theorem notarize_phase {ρ : Fin tiny.V → Fin 4 → Row tiny} {s : State tiny} (h : AtH dealtAll (subAll g) (P7 g a ρ) s) :
    ∃ s', Runs g a (honest.map fun l => .ask 0 l (.notarize 0 [])) s s' ∧ AtH dealtAll (subAll g) (P8 g a ρ) s' :=
  sweep _ (fun done l s hl hd hs => by
    have e : s.proc 0 l = P7 g a ρ l := by rw [proc_at hs hl, if_neg hd]
    have hP := P7_facts g a ρ l
    obtain ⟨r, hr⟩ := notarize_step g a (s := s) (l := l) (by rw [e]; exact hP.1) (by rw [e]; exact hP.2.1)
      (deal_at g a hs (fun j _ => by split <;> exact (P7_facts g a ρ j).1) hl) (by rw [e, hP.2.2.2.1])
      (by rw [e]; exact hP.2.2.1) (rowsAt g ρ l) (ownRow_at g a hl (by rw [e]))
    refine ⟨_, one_ask g a hl r hr, ?_⟩
    rw [e]; exact hs.put l (P8 g a ρ l)) h
theorem finalize_phase {ρ : Fin tiny.V → Fin 4 → Row tiny} {s : State tiny} (h : AtH dealtAll (subAll g) (P8 g a ρ) s) :
    ∃ s', Runs g a (honest.map fun l => .ask 0 l (.finalize 0 [] (phiOf g a) {1, 2, 3} (chksOf g a))) s s' ∧
      AtH dealtAll (subAll g) (P9 g a ρ) s' :=
  sweep _ (fun done l s hl hd hs => by
    have e : s.proc 0 l = P8 g a ρ l := by rw [proc_at hs hl, if_neg hd]
    have hP := P7_facts g a ρ l
    have hn : ∀ j ∉ tiny.C, (s.proc 0 j).v1 0 = some ([], digOf g a, chkOf g a j) := fun j hj => by
      rw [proc_at hs hj]; split <;> exact update_self (f := (P7 g a ρ j).v1) (0 : Fin tiny.V) (some ([], digOf g a, chkOf g a j))
    obtain ⟨r, hr⟩ := finalize_step g a (s := s) (l := l) (by rw [e]; exact hP.1) (by rw [e]; exact hP.2.1)
      (by rw [e]; exact hP.2.2.2.2.1) (by rw [e]; show (P7 g a ρ l).keys _ = _; rw [hP.2.2.2.2.2.1])
      (deal_at g a hs (fun j _ => by split <;> exact (P7_facts g a ρ j).1) hl)
      (by rw [e]; show (P7 g a ρ l).v3 0 = none; rw [hP.2.2.2.2.2.2]) hn (rowsAt g ρ l 3) (ownRow_at g a hl (by rw [e]; rfl) 3)
    refine ⟨_, one_ask g a hl r hr, ?_⟩
    rw [e]; exact hs.put l (P9 g a ρ l)) h
end Run3

/-! ## The moves -/
section Moves
variable (g : Oracles tiny) (a : Rho × Mat)
/-- The moves of the run, by phase. -/
def segs : List (List (Move tiny)) := [
  honest.map (fun l => .ask 0 l .deal),
  [.submit 0 0 (sub0 g)],
  pairs.map gotMove,
  honest.map (fun l => .ask 0 l (.echoDeal (dealOf g a))),
  honest.map (fun l => .ask 0 l .spares),
  honest.map (fun l => .ask 0 l (.echoPlan (planOf g a))),
  honest.map (fun l => .ask 0 l .openKeys),
  honest.map (fun l => .ask 0 l .openMasters),
  honest.map (fun l => .ask 0 l (.key 0 fun i => (lotOf g (keyDealers i) 0).2)),
  honest.map (fun l => .ask 0 l (.table entriesOf [])),
  honest.map (fun l => .ask 0 l (.vouch 0)),
  [.ask 0 1 (.columns 3), .ask 0 2 (.columns 3), .ask 0 3 (.decode {1, 2} fun _ _ _ => 0)],
  honest.map (fun l => .ask 0 l (.notarize 0 [])),
  honest.map (fun l => .ask 0 l (.finalize 0 [] (phiOf g a) {1, 2, 3} (chksOf g a)))]
/-- The moves of the run. -/
def movesOf : List (Move tiny) := (segs g a).flatten
end Moves


/-- **The run reaches finalize votes.** -/
theorem honest_run : HonestRun := by
  refine ⟨tiny_valid, fun g a => ?_⟩
  obtain ⟨s1, r1, h1⟩ := deal_phase g a
  obtain ⟨s2, r2, h2⟩ := submit_phase g a h1
  obtain ⟨s3, r3, h3⟩ := got_phase g a h2
  obtain ⟨s4, r4, h4⟩ := echoDeal_phase g a h3
  obtain ⟨s5, r5, h5⟩ := spares_phase g a h4
  obtain ⟨s6, r6, h6⟩ := echoPlan_phase g a h5
  obtain ⟨s7, r7, h7⟩ := openKeys_phase g a h6
  obtain ⟨s8, r8, h8⟩ := openMasters_phase g a h7
  obtain ⟨s9, r9, h9⟩ := key_phase g a h8
  obtain ⟨s10, r10, h10⟩ := table_phase g a h9
  obtain ⟨s11, r11, h11⟩ := vouch_phase g a h10
  obtain ⟨s12, r12, h12⟩ := columns_phase g a h11
  obtain ⟨ρ, s13, r13, h13⟩ := decode_phase g a h12
  obtain ⟨s14, r14, h14⟩ := notarize_phase g a h13
  obtain ⟨s15, r15, h15⟩ := finalize_phase g a h14
  have hrun : Runs g a (movesOf g a) .empty s15 :=
    r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append
      (r11.append (r12.append (r13.append (r14.append (r15.append (.nil _)))))))))))))))
  have mem : ∀ {x : Move tiny} {L : List (Move tiny)}, L ∈ segs g a → x ∈ L → x ∈ movesOf g a :=
    fun hL hx => List.mem_flatten.2 ⟨_, hL, hx⟩
  have fin : ∀ l ∉ tiny.C, (s15.proc 0 l).keys (keyOf 0) = some (keyOf' g a) ∧ (s15.proc 0 l).v3 0 = some [] :=
    fun l hl => by
      rw [proc_at h15 hl]
      refine ⟨?_, by simp [P9]⟩
      show (P7 g a ρ l).keys _ = _; rw [(P7_facts g a ρ l).2.2.2.2.2.1]
  refine ⟨movesOf g a, s15, keyOf' g a, hrun, fun k => ?_, fun l hl => fin l hl, ?_⟩
  · cases k
    · exact ⟨.ask 0 1 .deal, mem (List.mem_cons_self) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨.ask 0 1 (.take 1), mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
        (List.mem_map.2 ⟨(1, 1), by decide, by rw [gotMove, if_neg (by decide)]⟩), rfl⟩
    · exact ⟨.ask 0 1 (.give 0), mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
        (List.mem_map.2 ⟨(1, 0), by decide, by rw [gotMove, if_pos (by decide)]⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))) List.mem_cons_self, rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))) (List.mem_map.2 ⟨1, by decide, rfl⟩), rfl⟩
  · have sub : (univ.filter fun l : Party tiny => l ∉ tiny.C) ⊆ s15.finalizers a (PK.of a (keyOf' g a)) [] := by
      intro l hl
      simp only [mem_filter, mem_univ, true_and] at hl
      simp only [State.finalizers, mem_filter, mem_univ, true_and]
      exact ⟨hl, 0, 0, keyOf' g a, by simp [tiny, Setting.global], (fin l hl).1, rfl, (fin l hl).2⟩
    exact le_trans (by decide) (card_le_card sub)

end Freshet.Dealing.Witness
