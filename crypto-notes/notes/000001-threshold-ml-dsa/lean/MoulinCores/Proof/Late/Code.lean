import MoulinCores.Proof.Plan
import MoulinCores.Proof.Cells

/-! # The vault as code on cells

Each secret is a cell. In the first form the dither and the hidden piece of a mask are cells. In the *late* form the arc and the
masked number take their place, and the dither and the hidden piece follow from them. -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Finset Function Classical
variable (p : Profile)

/-- The value of a cell. Each kind of cell fills one field. -/
structure Val where
  x : Vec 5 ℤ := 0
  f : Fp := 0
  n : ℕ := 0
  core : Vec 6 Fq × p.Coins := (0, default)
  w : High := 0
  y : Pair := 0
inductive Cell
  | x (n : Name) | hid (κ : Name) | coin (κ : Name) | core (b : Block p) (v : p.Named) | dit (a : Name) | arc (a : Name)
  | noi (a : Name) (π : Plan p) (u : Vec 5 ℝ) (x : Vec 5 ℤ) (Ω : Vec 6 Fq)
abbrev OnCells := Prog (Cell p) fun _ => Val p
abbrev Cells := Cell p → Option (Val p)
/-- The record, with the error before the rounding and the values named at the rounding. -/
structure Pub where
  seen : Seen p := {}
  base : Name → Vec 6 Fq := fun _ => 0
  grid : Name → Vec 6 ℕ × p.Named := fun _ => (0, default)

variable {p} (N : Counts) (key : Key)
/-- The residues of a block with their coins. -/
def coreLaw (v : p.Named) : PMF (Vec 6 Fq × p.Coins) := (unif (Vec 6 Fq)).bind fun ξ => (p.coins v ξ).map (ξ, ·)
/-- The summed noise on the coset of `Ω`. -/
def noiseLaw (π : Plan p) (u : Vec 5 ℝ) (x : Vec 5 ℤ) (Ω : Vec 6 Fq) : PMF Pair :=
  (smoothed p.k (π.offset u) x).bind fun z => given (π.rest z) (image key.1.2 · = Ω)
def Cell.law : Cell p → PMF (Val p)
  | .x _ => table.map fun v => { x := v }
  | .hid _ => (unif Fp).map fun v => { f := v }
  | .coin _ => (MoulinCores.coin p.k).map fun v => { n := v }
  | .core _ v => (coreLaw v).map fun c => { core := c }
  | .dit _ | .arc _ => (unif High).map fun v => { w := v }
  | .noi _ π u v Ω => (noiseLaw key π u v Ω).map fun c => { y := c }
def cell (z : Cell p) : OnCells p (Val p) := call z
/-- Reads a cell and ignores its value. -/
def touch (z : Cell p) : OnCells p Unit := (fun _ => ()) <$> cell z

namespace Pub
variable (s : Pub p)
def note (x : Ask p) (r : x.Reply) : Pub p :=
  let s' := s.seen.note x r
  { seen := s'
    base := match (generalizing := false) x with | .enter a .. => update s.base a (s'.error a) | _ => s.base
    grid := match (generalizing := false) x with | .round a J _ v => update s.grid a (J, v) | _ => s.grid }
/-- The cell of a block. -/
def blockCell (b : Block p) : Cell p := .core b ((s.seen.births b).getD default)
def coreCell (a : Name) (b : p.Slot) : Cell p := s.blockCell ((s.seen.plan a).born b, b)
def cores (a : Name) (S : Finset p.Slot) : OnCells p (p.Slot → Val p) := readAll (s.coreCell a) (· ∈ S) {}
def residue (cs : p.Slot → Val p) : Vec 6 Fq := fun i => (cs (p.slot i)).core.1 i
/-- `ψ'`, from the blocks. -/
def low (a : Name) (cs : p.Slot → Val p) (c : Chal) : Vec 6 Fq :=
  (fun i => residue cs i + 16 * p.moved (s.grid a).1 i) - 16 * scale c (modq key.2.2)
/-- `υ` less the lift: the arc less the dither. -/
def gap (a : Name) (cs : p.Slot → Val p) : High := fun i => (s.seen.turn a).getD 0 i -
  p.lift ((s.seen.births ((s.seen.plan a).block i)).getD default) (s.grid a).2 (s.grid a).1 (cs (p.slot i)).core.1 (cs (p.slot i)).core.2 i
def known (κ : Name) : Pieces Fp := (s.seen.pools κ).getD 0
def nonce (a : Name) (x : Vec 5 ℤ) : Nonce :=
  ⟨s.seen.cover a, x, (fun i => (cross x key.2.1 i : Short)) - ∑ U, (s.seen.cover a).known U - (s.seen.cover a).reply⟩
def xCell (a : Name) : Cell p := .x (s.seen.plan a).nonce
def stat (a : Name) (x : Vec 5 ℤ) (c : Chal) : Fp := statistic p.k key.2.1 (s.nonce key a x) c
def noiseCell (a : Name) (x : Vec 5 ℤ) (U : Dither) (cs : p.Slot → Val p) : Cell p :=
  .noi a (s.seen.plan a) (s.seen.moves a) x (s.base a - fun i => (U.modq i - residue cs i) * 16⁻¹)

def dither (a : Name) (cs : p.Slot → Val p) : Bool → OnCells p Dither
  | false => (·.w) <$> cell (.dit a)
  | true => (·.w - s.gap a cs) <$> cell (.arc a)
def arc (a : Name) : Bool → OnCells p High
  | false => do let cs ← s.cores a univ; (·.w + s.gap a cs) <$> cell (.dit a)
  | true => (·.w) <$> cell (.arc a)
/-- `D` in the first form. -/
def masked (a : Name) (v : View) : OnCells p Fp := do
  let x ← cell (s.xCell a); let h ← cell (.hid v.kit)
  pure (s.stat key a x.x v.chal + (∑ U, s.known v.kit U + h.f))
def hidden (a : Name) (v : View) (x : Vec 5 ℤ) : Bool → OnCells p Fp
  | false => (·.f) <$> cell (.hid v.kit)
  | true => pure (v.mask - s.stat key a x v.chal - ∑ U, s.known v.kit U)
def newMask (a : Name) (v : View) : Bool → OnCells p Fp
  | false => s.masked key a v
  | true => sample (unif Fp)
def trueMask (a : Name) (v : View) : Bool → OnCells p Prop
  | false => (v.mask = ·) <$> s.masked key a v
  | true => pure (s.seen.masks a = some (v.kit, v.chal, v.mask))
/-- The reply to an allowed call. -/
def body (late : Bool) : (x : Ask p) → OnCells p x.Reply
  | .key => pure (some key.pub)
  | .nonce .. => sample (unif (Fin 256 → Short))
  | .kit .. | .block .. | .start .. | .round .. => pure ()
  | .enter .. => sample (unif (Vec 6 Fq))
  | .spoilBlock b => (·.core) <$> cell (s.blockCell b)
  | .spoilDither a => (·.w) <$> cell (.dit a)
  | .top a slots => onSlots slots <$> s.arc a late
  | .settle a _ => s.arc a late
  | .low a slots c => (fun cs => onSlots slots (s.low key a cs c)) <$> s.cores a slots
  | .mask a v => s.newMask key a v late
  | .check a v => do
    let w ← s.arc a late; let cs ← s.cores a univ; let U ← s.dither a cs late
    pure (v.Early (p := p) w (s.low key a cs v.chal), if ∀ i, p.Inside i (s.low key a cs v.chal i) then some U else none)
  | .truth a v => do
    let w ← s.arc a late; let cs ← s.cores a univ; let t ← s.trueMask key a v late
    pure (v.top = w ∧ v.low = s.low key a cs v.chal ∧ t)
  | .verdict a v => do
    let x ← cell (s.xCell a); let E ← cell (.coin v.kit); let h ← s.hidden key a v x.x late
    if (Kit.mk (s.known v.kit) h E.n).Passes p.k v.mask then do
      let cs ← s.cores a univ; let U ← s.dither a cs late; let y ← cell (s.noiseCell a x.x U cs)
      pure (some (modq (y.y.1 + scale v.chal key.2.1)))
    else pure none
end Pub

/-- The vault on cells, with reads before and after each reply whose values are ignored. -/
def coded (late : Bool) (pre post : Ask p → Pub p → OnCells p Unit) (x : Ask p) (s : Pub p) : OnCells p (x.Reply × Pub p) :=
  if s.seen.Allows N x then do
    pre x s
    let r ← s.body key late x
    post x (s.note x r)
    pure (r, s.note x r)
  else pure (x.refuse, s)
/-- The same as a host. -/
abbrev onCells (late : Bool) (pre post : Ask p → Pub p → OnCells p Unit) :
    (x : Ask p) → Pub p × Cells p → PMF (x.Reply × Pub p × Cells p) := under (ro (Cell.law key)) (coded N key late pre post)

/-- Each secret is drawn where the vault draws it. -/
def atBirth : Ask p → Pub p → OnCells p Unit
  | .nonce n _, _ => touch (.x n)
  | .kit κ _, _ => do touch (.hid κ); touch (.coin κ)
  | .block b v, _ => touch (.core b v)
  | .start a _, _ => touch (.dit a)
  | _, _ => pure ()
def atLastEntry : Ask p → Pub p → OnCells p Unit
  | .enter a .., s => if s.seen.entered a = (s.seen.plan a).honest then do
      let x ← cell (s.xCell a); let cs ← s.cores a univ; let U ← cell (.dit a); touch (s.noiseCell a x.x U.w cs)
    else pure ()
  | _, _ => pure ()
/-- Nonces and blocks are drawn at their birth, and the cell `z a` at the first call after the message. -/
def atMessage (z : Name → Cell p) : Ask p → Pub p → OnCells p Unit
  | .nonce n _, _ => touch (.x n)
  | .block b v, _ => touch (.core b v)
  | .top a _, _ | .settle a _, _ | .low a .., _ | .mask a _, _ => touch (z a)
  | _, _ => pure ()
def atRounding : Ask p → Pub p → OnCells p Unit
  | .round a .., _ => touch (.arc a)
  | _, _ => pure ()
def never : Ask p → Pub p → OnCells p Unit := fun _ _ => pure ()

theorem coded_blur (late : Bool) (pre post : Ask p → Pub p → OnCells p Unit) (x : Ask p) (s : Pub p) :
    Blur (Cell.law key) (coded N key late pre post x s) (coded N key late never never x s) := by
  unfold coded
  split_ifs
  · exact (Blur.drop _ _).trans ((Blur.right _ fun r => (Blur.drop _ _).trans (Blur.drop _ _).symm).trans (Blur.drop _ _).symm)
  · exact Blur.refl _
/-- The ignored reads do not matter. -/
theorem onCells_under (late : Bool) (pre post pre' post' : Ask p → Pub p → OnCells p Unit) (s : Pub p) (T : Cells p) :
    Under (onCells N key late pre post) (s, T) (onCells N key late pre' post') (s, T) :=
  Blur.run (fun x s => (coded_blur N key late pre post x s).trans (coded_blur N key late pre' post' x s).symm) s T

/-- One allowed call, step by step. -/
theorem onCells_allowed (late : Bool) (pre post : Ask p → Pub p → OnCells p Unit) {x : Ask p} {s : Pub p} (T : Cells p)
    (h : s.seen.Allows N x) : onCells N key late pre post x (s, T) =
      (lawWith (ro (Cell.law key)) (pre x s) T).bind fun t => (lawWith (ro (Cell.law key)) (s.body key late x) t.2).bind fun r =>
        (lawWith (ro (Cell.law key)) (post x (s.note x r.1)) r.2).map fun t' => (r.1, s.note x r.1, t'.2) := by
  simp only [onCells, under, coded, if_pos h, lawWith_seq, PMF.map_bind]
  refine congrArg _ (funext fun t => congrArg _ (funext fun r => congrArg _ (funext fun t' => ?_)))
  exact PMF.pure_map ..
theorem onCells_refused (late : Bool) (pre post : Ask p → Pub p → OnCells p Unit) {x : Ask p} {s : Pub p} (T : Cells p)
    (h : ¬ s.seen.Allows N x) : onCells N key late pre post x (s, T) = .pure (x.refuse, s, T) := by
  simp only [onCells, under, coded, if_neg h]; exact PMF.pure_map ..

/-! ## Reads -/
theorem cell_some {z : Cell p} {T : Cells p} {v : Val p} (h : T z = some v) : lawWith (ro (Cell.law key)) (cell z) T = .pure (v, T) := by
  rw [cell, lawWith_call, ro_some _ h]
theorem cell_none {z : Cell p} {T : Cells p} (h : T z = none) :
    lawWith (ro (Cell.law key)) (cell z) T = (z.law key).map fun v => (v, update T z (some v)) := by
  rw [cell, lawWith_call, ro_none _ h]
theorem touch_some {z : Cell p} {T : Cells p} (h : T z ≠ none) : lawWith (ro (Cell.law key)) (touch z) T = .pure ((), T) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  rw [touch, lawWith_map, cell_some key hv, PMF.pure_map]
theorem touch_none {z : Cell p} {T : Cells p} (h : T z = none) :
    lawWith (ro (Cell.law key)) (touch z) T = (z.law key).map fun v => ((), update T z (some v)) := by
  rw [touch, lawWith_map, cell_none key h, PMF.map_comp]; rfl
/-- The values of the blocks of an attempt in a table. -/
def Pub.held (s : Pub p) (T : Cells p) (a : Name) : p.Slot → Val p := fun b => (T (s.coreCell a b)).getD {}
theorem cores_drawn {s : Pub p} {T : Cells p} {a : Name} (h : ∀ b, T (s.coreCell a b) ≠ none) :
    lawWith (ro (Cell.law key)) (s.cores a univ) T = .pure (s.held T a, T) := by
  rw [Pub.cores, readAll_drawn _ _ _ _ _ fun b _ => h b]; simp only [mem_univ, if_true]; rfl

end MoulinCores.Late
