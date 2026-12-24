import Refine.Nilas.Proof.RawBlock
import Refine.Nilas.Proof.Game.Rows
import Common.Hops.Proof.ExpandA.Exact
/-! # A win on bytes is a win in the model -/
noncomputable section
namespace Refine.Nilas.Raw
open Common Rust Classical Function MeasureTheory
open Refine.Nilas.Code hiding Move Adversary host game chance relay Counted Moves
open Common.Hop (play)
open scoped ENNReal

/-! ## Games beside a further family of oracles -/
section Beside
variable {I Q Z N α β σ : Type} {R : Q → Type} {V : Z → Type} {U : N → Type}
def lft (p : Prog Z V α) : Prog (Z ⊕ N) (Two V U) α := p.via fun z => call (R := Two V U) (.inl z)
def side (h : (x : Q) → σ → Prog Z V (R x × σ)) : (x : Q ⊕ N) → σ → Prog (Z ⊕ N) (Two V U) (Two R U x × σ)
  | .inl x, s => lft (h x s)
  | .inr n, s => .ask (.inr n) fun v => .ret (v, s)
def pin (r : (n : N) → U n) : (x : Q ⊕ N) → Prog Q R (Two R U x) | .inl x => call x | .inr n => pure (r n)
def both (g : (z : Z) → V z) (r : (n : N) → U n) : (c : Z ⊕ N) → Two V U c | .inl z => g z | .inr n => r n
def wide (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β) (B : I → Prog (Q ⊕ N) (Two R U) α) :
    Prog (Z ⊕ N) (Two V U) β := play (lft f) (side h) (fun a s => lft (l a s)) B
variable (ν : (n : N) → PMF (U n))
theorem lft_keeps (p : Prog Z V α) (T) : (lft p).serve (keeps ν) T = p.bind fun a => .ret (a, T) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_side (h : (x : Q) → σ → Prog Z V (R x × σ)) (B : Prog (Q ⊕ N) (Two R U) α) (s T) :
    (B.serve (side h) s).serve (keeps ν) T = ((B.serve (keeps ν) T).serve h s).bind fun e => .ret ((e.1.1, e.2), e.1.2) := by
  induction B generalizing s T with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s T)
  | ask x k ih =>
    rcases x with x | n
    · show Prog.serve _ (Prog.bind (lft (h x s)) _) T = Prog.bind (Prog.bind (h x s) _) _
      rw [serve_bind, lft_keeps, bind_bind, bind_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2 T)
    · show Prog.bind (keeps ν (.inr n) T) _ = Prog.bind (Prog.serve h (Prog.bind (keeps ν (.inr n) T) _) s) _
      simp only [keeps]
      split
      · exact ih _ s T
      · exact congrArg (Prog.draw _) (funext fun v => ih v s _)
theorem aside_wide (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β) (B) :
    aside ν (wide f h l B) = play f h l fun i => aside ν (B i) := by
  show Prog.bind (Prog.serve _ (Prog.bind _ _) _) _ = Prog.bind _ _
  rw [serve_bind, lft_keeps, bind_bind, bind_bind]
  refine congrArg _ (funext fun y => ?_)
  show Prog.bind (Prog.serve _ (Prog.bind _ _) _) _ = Prog.bind (Prog.serve _ (Prog.bind _ _) _) _
  rw [serve_bind, serve_side, serve_bind, bind_bind, bind_bind, bind_bind]
  refine congrArg _ (funext fun e => ?_)
  show Prog.bind (Prog.serve _ (lft _) _) _ = l e.1.1 e.2
  rw [lft_keeps, bind_bind]
  exact bind_pure (l e.1.1 e.2)
theorem fixed_via {u : (z : Z) → V z} {w : (x : Q) → R x} {k : (x : Q) → Prog Z V (R x)} (e : ∀ x, Common.fixed u (k x) = .pure (w x))
    (p : Prog Q R α) : Common.fixed u (p.via k) = Common.fixed w p := by
  induction p with
  | ret a => rfl
  | draw l c ih => exact congrArg (PMF.bind l) (funext ih)
  | ask x c ih => exact (fixed_bind ..).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_lft (g : (z : Z) → V z) (r : (n : N) → U n) (p : Prog Z V α) : Common.fixed (both g r) (lft p) = Common.fixed g p :=
  fixed_via (fun _ => rfl) p
/-- Two routings that act alike under the host. -/
theorem fixed_routes {Q' : Type} {R' : Q' → Type} {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {k k' : (x : Q') → Prog Q R (R' x)} (e : ∀ x s, Common.fixed g ((k x).serve h s) = Common.fixed g ((k' x).serve h s))
    (p : Prog Q' R' α) (s) : Common.fixed g ((p.via k).serve h s) = Common.fixed g ((p.via k').serve h s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw l c ih => exact congrArg (PMF.bind l) (funext fun b => ih b s)
  | ask x c ih =>
    show Common.fixed g (Prog.serve _ (Prog.bind _ _) _) = Common.fixed g (Prog.serve _ (Prog.bind _ _) _)
    rw [serve_bind, serve_bind, fixed_bind, fixed_bind, e]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem fixed_wide (g : (z : Z) → V z) (r : (n : N) → U n) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V β) (B) : Common.fixed (both g r) (wide f h l B) = Common.fixed g (play f h l fun i => (B i).via (pin r)) := by
  have mid (p : Prog (Q ⊕ N) (Two R U) α) (s) :
      Common.fixed (both g r) (p.serve (side h) s) = Common.fixed g ((p.via (pin r)).serve h s) := by
    induction p generalizing s with
    | ret a => rfl
    | draw l c ih => exact congrArg (PMF.bind l) (funext fun b => ih b s)
    | ask x c ih =>
      rcases x with x | n
      · show Common.fixed _ (Prog.bind (lft _) _) = Common.fixed g (Prog.bind (h x s) _)
        rw [fixed_bind, fixed_bind, fixed_lft]
        exact congrArg _ (funext fun e => ih e.1 e.2)
      · exact ih _ s
  show Common.fixed _ (Prog.bind _ _) = Common.fixed g (Prog.bind _ _)
  rw [fixed_bind, fixed_bind, fixed_lft]
  refine congrArg _ (funext fun y => ?_)
  show Common.fixed _ (Prog.bind _ _) = Common.fixed g (Prog.bind _ _)
  rw [fixed_bind, fixed_bind, mid]
  exact congrArg _ (funext fun e => fixed_lft ..)
theorem via_via {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (k : (x : Q) → Prog Q' R' (R x)) (k' : (x : Q') → Prog Q'' R'' (R' x))
    (p : Prog Q R α) : (p.via k).via k' = p.via fun x => (k x).via k' := by
  induction p with
  | ret a => rfl
  | draw l c ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x c ih => exact (Code.via_bind ..).trans (congrArg _ (funext ih))
theorem via_same (p : Prog Q R α) : p.via (fun x => call x) = p := by
  induction p with
  | ret a => rfl
  | draw l c ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x c ih => exact congrArg (Prog.ask x) (funext ih)
theorem lazy_drawn [∀ z, Countable (V z)] (μ : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    letI : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
    lazy μ p (fun _ => none) True = ∫⁻ g, Common.fixed g p True ∂Measure.infinitePi fun z => (μ z).toMeasure := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  exact (mean_ind_true _).symm.trans ((Common.drawn _ _ _ μ p ind).trans (lintegral_congr fun _ => mean_ind_true _))
end Beside

/-! ## The model's game, as one host -/
variable {Y : Setting}
abbrev Inner (Y : Setting) := ((Rho × Mat) × List (Y.I.PK × Y.I.SK)) × Notes × Nilas.State Y.P Y.I
def start (Y : Setting) (n : ℕ) : Nilas.Code Bytes Y.row.b (Input Y × Inner Y) := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => Nilas.onH Y.P Y.I Y.I.keygen)
  pure ((a, keys.map (·.1)), (a, keys), ⟨[], fun _ => none, 0, []⟩, ⟨keys, [], fun _ => none, 0, []⟩)
def inner (x : Code.Move Y) (s : Inner Y) : Nilas.Code Bytes Y.row.b (x.Reply × Inner Y) :=
  (((Code.relay x s.2.1).serve (Nilas.host Y.P Y.I s.1.1) s.2.2).via (Nilas.signing Y.P Y.I s.1.2)).bind
    fun e => .ret (e.1.1, s.1, e.1.2, e.2)
def judged (mat : Rho × Mat → Rho → Mat) (o : Output) (s : Inner Y) : Nilas.Code Bytes Y.row.b Prop :=
  Nilas.wins Y.P Y.I s.1.1 (o.read (mat s.1.1)) s.2.2
theorem serve_inner {α : Type} (p : Prog (Code.Move Y) Code.Move.Reply α) (κ t m) : p.serve inner (κ, t, m) =
    (((p.serve Code.relay t).serve (Nilas.host Y.P Y.I κ.1) m).via (Nilas.signing Y.P Y.I κ.2)).bind fun e => .ret (e.1.1, κ, e.1.2, e.2) := by
  induction p generalizing t m with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b t m)
  | ask x k ih =>
    show Prog.bind (Prog.bind _ _) _ = Prog.bind (Prog.via _ (Prog.serve _ (Prog.bind _ _) _)) _
    rw [serve_bind, Code.via_bind, bind_bind, bind_bind]
    exact congrArg _ (funext fun e => ih e.1.1 e.1.2 e.2)
theorem game_play (mat n) (B : Code.Adversary Y) :
    Nilas.game Y.P Y.I n (toModel mat B) = play (start Y n) inner (judged mat) B := by
  show Prog.bind _ _ = Prog.bind (Prog.bind _ _) _
  rw [bind_bind]
  refine congrArg _ (funext fun a => ?_)
  show Prog.bind _ _ = Prog.bind (Prog.bind _ _) _
  rw [bind_bind]
  refine congrArg _ (funext fun ks => ?_)
  show Prog.bind (Prog.via _ (Prog.serve _ (Prog.bind _ _) _)) _ = Prog.bind (Prog.serve inner _ (_, _, _)) _
  rw [serve_inner, serve_bind, Code.via_bind, bind_bind, bind_bind]
  rfl

/-! ## Tables and blocks -/
theorem spot_inj {z z' : Nilas.Point Bytes Y.row.b} (h : Coded Y z) (h' : Coded Y z') (e : spot Y.set z = spot Y.set z') : z = z' :=
  have same (z : Nilas.Point Bytes Y.row.b) : asked Y.set z = spot Y.set z := by cases z <;> rfl
  formsApart _ _ _ _ h.1 h'.1 ((same z).trans (e.trans (same z').symm))
/-- The values of a table inside the blocks. -/
def fill (g : Y.Table) (r : Spot → Block) (x : Spot) : Block :=
  if h : ∃ z, Coded Y z ∧ spot Y.set z = x then if Fits x (r x) then mend h.choose (g h.choose) (r x) else r x else r x
theorem fill_spot (g r) {z} (h : Coded Y z) : fill g r (spot Y.set z) =
    if Fits (spot Y.set z) (r (spot Y.set z)) then mend z (g z) (r (spot Y.set z)) else r (spot Y.set z) := by
  have e : ∃ z', Coded Y z' ∧ spot Y.set z' = spot Y.set z := ⟨z, h, rfl⟩
  rw [fill, dif_pos e, spot_inj e.choose_spec.1 h e.choose_spec.2]
theorem read_coded (t r) {z} (h : Coded Y z) : read t r z = value z (stream (r (spot Y.set z))) := (if_pos h).trans (ans_value _ _ h.2)
theorem fill_read (t : Y.Table) (r) : fill (read t r) r = r := funext fun x => by
  by_cases h : ∃ z, Coded Y z ∧ spot Y.set z = x
  · obtain ⟨z, hz, rfl⟩ := h
    rw [fill_spot _ _ hz, read_coded _ _ hz, mend_own, ite_self]
  · exact dif_neg h
abbrev Pts (Y : Setting) := {z // Coded Y z}
abbrev Rest (Y : Setting) := {z // ¬ Coded Y z} ⊕ {x : Spot // ¬ ∃ z, Coded Y z ∧ spot Y.set z = x}
abbrev RestV : Rest Y → Type := Two (fun z => z.1.Ans) fun _ => Block
abbrev Pairs : Rest Y ⊕ Pts Y → Type := Two RestV fun z => z.1.Ans × Block
abbrev Halves : Rest Y ⊕ Pts Y ⊕ Pts Y → Type := Two RestV (Two (fun z => z.1.Ans) fun _ => Block)
def guard (z : Nilas.Point Bytes Y.row.b) (v : z.Ans) (f : Block) : Block := if Fits (spot Y.set z) f then mend z v f else f
/-- A point and its block are read from one cell. -/
def merged : (c : Nilas.Point Bytes Y.row.b ⊕ Spot) → Prog (Rest Y ⊕ Pts Y) Pairs (Cell Y c)
  | .inl z => if h : Coded Y z then .ask (.inr ⟨z, h⟩) fun p => .ret p.1 else .ask (.inl (.inl ⟨z, h⟩)) .ret
  | .inr x => if h : ∃ z, Coded Y z ∧ spot Y.set z = x then .ask (.inr ⟨h.choose, h.choose_spec.1⟩) fun p => .ret (guard _ p.1 p.2)
      else .ask (.inl (.inr ⟨x, h⟩)) .ret
def swap : (c : Rest Y ⊕ Pts Y) → Pairs c → Pairs c
  | .inl _, v => v
  | .inr z, p => (value z.1 (stream p.2), guard z.1 p.1 p.2)
def place : Rest Y ⊕ Pts Y ⊕ Pts Y → Nilas.Point Bytes Y.row.b ⊕ Spot
  | .inl (.inl z) => .inl z.1 | .inl (.inr x) => .inr x.1 | .inr (.inl z) => .inl z.1 | .inr (.inr z) => .inr (spot Y.set z.1)
def same : (c : Rest Y ⊕ Pts Y ⊕ Pts Y) → Cell Y (place c) → Halves c
  | .inl (.inl _), v | .inl (.inr _), v | .inr (.inl _), v | .inr (.inr _), v => v
theorem place_inj : Injective (place (Y := Y)) := by
  rintro ((z | x) | z | z) ((z' | x') | z' | z') e <;> simp only [place, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · rw [Subtype.ext e]
  · exact absurd (e ▸ z'.2) z.2
  · rw [Subtype.ext e]
  · exact absurd ⟨z'.1, z'.2, e.symm⟩ x.2
  · exact absurd (e ▸ z.2) z'.2
  · rw [Subtype.ext e]
  · exact absurd ⟨z.1, z.2, e⟩ x'.2
  · rw [Subtype.ext (spot_inj z.2 z'.2 e)]
theorem guard_guard (z : Nilas.Point Bytes Y.row.b) (v f) : guard z (value z (stream f)) (guard z v f) = f := by
  unfold guard
  by_cases c : Fits (spot Y.set z) f
  · rw [if_pos c, if_pos (fits_mend v c), mend_twice, mend_own]
  · rw [if_neg c, if_neg c]
def restLaw : (c : Rest Y) → PMF (RestV c) := laws (fun z => Nilas.Point.law z.1) fun x => Spot.law x.1
def pairLaw : (c : Rest Y ⊕ Pts Y) → PMF (Pairs c) :=
  laws restLaw fun z => (Nilas.Point.law z.1).bind fun y => (Spot.law (spot Y.set z.1)).map (y, ·)
theorem swap_law (hb : Y.row.b ≤ 16) (c : Rest Y ⊕ Pts Y) : (pairLaw c).map (swap c) = pairLaw c := by
  rcases c with c | ⟨z, hz⟩
  · exact PMF.map_id _
  obtain ⟨_, _, u⟩ : ∃ (_ : Fintype z.Ans) (_ : Nonempty z.Ans), Nilas.Point.law z = unif z.Ans := by cases z <;> exact ⟨inferInstance, inferInstance, rfl⟩
  let φ (p : z.Ans × {f // Fits (spot Y.set z) f}) : z.Ans × {f // Fits (spot Y.set z) f} :=
    (value z (stream p.2.1), ⟨mend z p.1 p.2.1, fits_mend _ p.2.2⟩)
  have inv : Involutive φ := fun p => Prod.ext (value_mend hb hz.2 _ p.2.2) (Subtype.ext ((mend_twice ..).trans (mend_own ..)))
  have e : pairLaw (.inr ⟨z, hz⟩) = (unif (z.Ans × {f // Fits (spot Y.set z) f})).map fun p => (p.1, p.2.1) := by
    show PMF.bind _ _ = _
    rw [u, unif_prod, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    show PMF.map _ (PMF.map _ _) = _
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [e, PMF.map_comp]
  conv_rhs => rw [← unif_map_equiv inv.toPerm, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun p => Prod.ext rfl (if_pos p.2.2))
instance (c) : Countable (Cell Y c) := by
  rcases c with z | x
  · cases z <;> infer_instance
  · infer_instance
/-- The table read from uniform blocks, with these blocks, is a uniform table put into uniform blocks. -/
theorem exchange (hb : Y.row.b ≤ 16) (P : Prog (Nilas.Point Bytes Y.row.b ⊕ Spot) (Cell Y) Prop) :
    letI : ∀ c, MeasurableSpace (Cell Y c) := fun _ => ⊤
    let μ := Measure.infinitePi fun c => (laws Nilas.Point.law Spot.law c : PMF (Cell Y c)).toMeasure
    ∃ P₁ P₂ : Prog (Nilas.Point Bytes Y.row.b ⊕ Spot) (Cell Y) Prop,
      (∀ u, Common.fixed u P₁ = Common.fixed (both (read (fun z => u (.inl z)) fun x => u (.inr x)) fun x => u (.inr x)) P) ∧
      (∀ u, Common.fixed u P₂ = Common.fixed (both (fun z => u (.inl z)) (fill (fun z => u (.inl z)) fun x => u (.inr x))) P) ∧
      ∫⁻ u, Common.fixed u P₁ True ∂μ = ∫⁻ u, Common.fixed u P₂ True ∂μ := by
  let out (p : Prog (Rest Y ⊕ Pts Y) Pairs Prop) : Prog (Nilas.Point Bytes Y.row.b ⊕ Spot) (Cell Y) Prop :=
    (p.via Hop.halved).via fun c => same c <$> call (place c)
  have law (p) : lazy (laws Nilas.Point.law Spot.law) (out p) (fun _ => none) = lazy pairLaw p fun _ => none :=
    (Hop.tables.1 _ _ _ Halves (Cell Y) (laws restLaw (laws (fun z => Nilas.Point.law z.1) fun z => Spot.law (spot Y.set z.1))) _ place same _
      place_inj (by rintro ((z | x) | z | z) <;> exact PMF.map_id _)).trans (Hop.tables.2.2.1 _ _ _ _ _ _ _ _ _ p)
  let cell (u : (c : _) → Cell Y c) : (c : Rest Y ⊕ Pts Y) → Pairs c
    | .inl (.inl z) => u (.inl z.1) | .inl (.inr x) => u (.inr x.1) | .inr z => (u (.inl z.1), u (.inr (spot Y.set z.1)))
  have at_out (u p) : Common.fixed u (out p) = Common.fixed (cell u) p :=
    (fixed_via (w := fun c => same c (u (place c))) (fun _ => rfl) _).trans (fixed_via (by rintro ((z | x) | z) <;> rfl) p)
  refine ⟨out ((P.via merged).via fun c => swap c <$> call c), out (P.via merged), fun u => ?_, fun u => ?_, ?_⟩
  · rw [at_out, fixed_via (w := fun c => swap c (cell u c)) fun _ => rfl]
    refine fixed_via (fun c => ?_) P
    rcases c with z | x <;> simp only [merged] <;> split
    · next h => exact congrArg PMF.pure (read_coded (fun z => u (.inl z)) (fun x => u (.inr x)) h).symm
    · next h => exact congrArg PMF.pure (if_neg h).symm
    · next h => exact congrArg PMF.pure ((guard_guard ..).trans (congrArg (fun x => u (.inr x)) h.choose_spec.2))
    · rfl
  · rw [at_out]
    refine fixed_via (fun c => ?_) P
    rcases c with z | x <;> simp only [merged] <;> split
    · rfl
    · rfl
    · next h =>
      have e := fill_spot (fun z => u (.inl z)) (fun x => u (.inr x)) h.choose_spec.1
      exact congrArg PMF.pure (e.symm.trans (congrArg _ h.choose_spec.2))
    · next h => exact congrArg PMF.pure (show fill (fun z => u (.inl z)) (fun x => u (.inr x)) x = u (.inr x) from dif_neg h).symm
  · rw [← lazy_drawn, ← lazy_drawn, law, law]
    exact congrFun (congrArg DFunLike.coe (Hop.tables.1 _ _ _ Pairs Pairs pairLaw pairLaw id swap _ injective_id (swap_law hb))) True

/-! ## The calls at given blocks -/
/-- The table inside the blocks, where a block that does not fit counts as zeros. -/
def fitted (g : Y.Table) (r : Spot → Block) : Spot → Block := fill g fun x => if Fits x (r x) then r x else 0
theorem read_fitted (hb : Y.row.b ≤ 16) (O g r) {z} (h : Coded Y z) : ans (onBytes O (fitted g r)) Y.set Y.row.b z = g z := by
  have fit : Fits (spot Y.set z) (if Fits (spot Y.set z) (r (spot Y.set z)) then r (spot Y.set z) else 0) := by
    split
    · assumption
    · exact zero_fits _
  rw [ans_value _ _ h.2, fitted, fill_spot _ _ h, if_pos fit, value_mend hb h.2 _ fit]
def at_ (hb : Y.row.b ≤ 16) (C : Calls Y) (o : Open C.toOutside) (r : Spot → Block) : Calls Y where
  O g a := onBytes (C.O g a) (fitted g r)
  X := C.X
  runs g a := o g a _
  tables g a z hz := by
    by_cases h : ∀ x, z ≠ .h x
    · exact read_fitted hb _ g r ⟨hz, h⟩
    · obtain ⟨x, e⟩ := not_forall.1 h
      obtain rfl := not_not.1 e
      exact C.tables g a _ hz
  matrix g a := by
    have e : (onBytes (C.O g a) (fitted g r)).g (label "nilas/rho") = (C.O g a).g (label "nilas/rho") := funext fun _ => by simp only [onBytes, if_true]
    have := C.matrix g a
    unfold aOf at this ⊢
    rw [e]; exact this
  mat := C.mat
  own := C.own
  keys := C.keys
  vouch := C.vouch
  stock := C.stock
  wider := C.wider
theorem serve_pin {α : Type} (X O) (r : Spot → Block) (p : Prog (Move Y) Reply α) (s) :
    p.serve (host X O r) s = (p.via (pin r)).serve (Code.host X O) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg (Prog.bind _) (funext fun e => ih e.1 e.2)
    · exact ih _ s
theorem game_at (hb) (C : Calls Y) (o t r n) (A : Adversary Y) (fit : ∀ x, Fits x (r x)) :
    game C.toOutside (read t r) r n A = Code.game (at_ hb C o r).toOutside (read t r) n fun i => (A i).via (pin r) := by
  have e (a) : (at_ hb C o r).O (read t r) a = onBytes (C.O (read t r) a) r := by
    show onBytes _ (fitted _ _) = _
    rw [fitted, show (fun x => if Fits x (r x) then r x else 0) = r from funext fun x => if_pos (fit x), fill_read]
  unfold game Code.game
  refine congrArg (Prog.bind _) (funext fun a => ?_)
  rw [e a]
  simp only [serve_pin]
  rfl
theorem relay_pin (g : Y.Table) (r) (x : Move Y) (s : Inner Y) :
    Common.fixed g (((relay x).via (pin r)).serve inner s) = Common.fixed g ((pin (fill g r) x).serve inner s) := by
  rcases x with x | x
  · rfl
  · show Common.fixed g (Prog.serve inner (Prog.via _ (dite _ _ _)) s) = PMF.pure (fill g r x, s)
    unfold fill
    split <;> rfl
theorem below (hc : Code.Carried) (C : Calls Y) (n) (A : Adversary Y) (ok : Y.Ok) (o : Open C.toOutside) :
    chance C.toOutside n A ≤ ENNReal.ofReal (Nilas.chance Y.P Y.I n (toModel C.mat (plain A))) + n / 2 ^ 256 := by
  have hb : Y.row.b ≤ 16 := (show ∀ w ∈ ShortLived.rows, w.b ≤ 16 by unfold ShortLived.rows; decide) _ (List.mem_of_find?_eq_some ok)
  let _ : ∀ c, MeasurableSpace (Cell Y c) := fun _ => ⊤
  obtain ⟨P₁, P₂, e₁, e₂, e⟩ := exchange hb (wide (start Y n) inner (judged C.mat) A)
  have fits : ∀ᵐ u : (c : _) → Cell Y c ∂Measure.infinitePi fun c => (laws Nilas.Point.law Spot.law c : PMF (Cell Y c)).toMeasure,
      ∀ x, Fits x (u (.inr x)) := ae_all_iff.2 fun x =>
    (measurePreserving_eval_infinitePi (fun c => (laws Nilas.Point.law Spot.law c : PMF (Cell Y c)).toMeasure) (.inr x)).quasiMeasurePreserving.ae
      (p := Fits x) ((PMF.toMeasure_apply_eq_zero_iff _ MeasurableSpace.measurableSet_top).2 (Set.disjoint_left.2 fun f hf c => by
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
        exact c y.2))
  have right : ENNReal.ofReal (Nilas.chance Y.P Y.I n (toModel C.mat (plain A))) = ∫⁻ u, Common.fixed u P₂ True
      ∂Measure.infinitePi fun c => (laws Nilas.Point.law Spot.law c : PMF (Cell Y c)).toMeasure := by
    rw [Nilas.chance, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), game_play]
    refine (congrArg (fun p => lazy Nilas.Point.law p (fun _ => none) True)
      (aside_wide Spot.law (start Y n) inner (judged C.mat) fun i => (A i).via relay).symm).trans ?_
    rw [ExpandA.Swap.lazy_aside]
    refine (lazy_drawn (V := Cell Y) _ _).trans (lintegral_congr fun u => ?_)
    rw [e₂, fixed_wide]
    conv_lhs => rw [show u = both (fun z => u (.inl z)) fun x => u (.inr x) from funext fun c => by cases c <;> rfl, fixed_wide]
    refine congrArg (fun p : PMF Prop => p True) ?_
    show Common.fixed _ (Prog.bind _ _) = Common.fixed _ (Prog.bind _ _)
    rw [fixed_bind, fixed_bind]
    refine congrArg _ (funext fun y => ?_)
    show Common.fixed _ (Prog.bind _ _) = Common.fixed _ (Prog.bind _ _)
    beta_reduce
    rw [fixed_bind, fixed_bind, via_via, fixed_routes (relay_pin _ _)]
  rw [right, ← e]
  refine (lintegral_mono_ae (g := fun u => Common.fixed u P₁ True + n / 2 ^ 256) (fits.mono fun u fit => ?_)).trans_eq ?_
  · dsimp only
    rw [game_at hb C o _ _ n A fit, e₁, fixed_wide, ← game_play]
    exact (hc Y (at_ hb C o _) n _ ok).1 _
  · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
theorem plays : Plays := fun Y C ok o r fit =>
  have hb : Y.row.b ≤ 16 := (show ∀ w ∈ ShortLived.rows, w.b ≤ 16 by unfold ShortLived.rows; decide) _ (List.mem_of_find?_eq_some ok)
  ⟨at_ hb C o r, fun t n A => (game_at hb C o t r n _ fit).trans (congrArg _ (funext fun i =>
    (via_via ..).trans (via_same (A i))))⟩

/-! ## Counts -/
theorem relay_kept (o : Move Y → Bool) (o' : Code.Move Y → Bool) (h1 : ∀ x, o' x = o (.inl x)) (h2 : ∀ x z, o' (.point z) = o (.inr x))
    (x : Move Y) (T) : ((relay x).serve (keeps Spot.law) T).Calls o' (o x).toNat := by
  rcases x with x | x
  · exact ⟨(congrArg Bool.toNat (h1 x)).le, fun _ => trivial⟩
  · have rest (f : Block) (T') : (Prog.serve (keeps (V := Code.Move.Reply) Spot.law) (if h : ∃ z, Coded Y z ∧ spot Y.set z = x then
        (fun v => if Fits x f then mend h.choose v f else f) <$> call (R := Reply) (.inl (.point h.choose)) else pure f) T').Calls o'
        (o (.inr x)).toNat := by
      split
      · exact ⟨(congrArg Bool.toNat (h2 x _)).le, fun _ => trivial⟩
      · trivial
    show (Prog.bind (keeps (V := Code.Move.Reply) Spot.law (.inr x) T) _).Calls _ _
    simp only [keeps]
    split
    · exact rest _ _
    · exact fun _ => rest _ _
def step (x : Move Y) (T : Spot → Option Block) := (relay x).serve (keeps Spot.law) T
theorem plain_eq (A : Adversary Y) (i) : plain A i = Prod.fst <$> (A i).serve step fun _ => none := by
  have (p : Prog (Move Y) Reply Output) (T) : (p.via relay).serve (keeps Spot.law) T = p.serve step T := by
    induction p generalizing T with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b T)
    | ask x k ih => exact (serve_bind ..).trans (congrArg _ (funext fun e => ih e.1 e.2))
  rw [plain, aside, this]
theorem calls_plain {o o' m} (h1 : ∀ x, o' x = o (.inl x)) (h2 : ∀ x z, o' (.point z) = o (.inr x)) {A : Adversary Y} {i}
    (h : (A i).Calls o m) : (plain A i).Calls o' m := by
  rw [plain_eq]
  simpa using (Prog.Calls.serve (k := 1) (fun x s => by simpa [step] using relay_kept o o' h1 h2 x s) h _).map
def layer (Y : Setting) : Layer (Input Y) (Reply (Y := Y)) Output (Input Y) (Code.Move.Reply (Y := Y)) Output :=
  ⟨Unit, Spot, fun _ => Block, Spot.law, fun i => pure (i, ()), fun x s => (·, s) <$> relay x, fun o _ => pure o⟩
theorem run_layer (A : Adversary Y) : (layer Y).run A = plain A := funext fun i => by
  have (p : Prog (Move Y) Reply Output) : (p.serve (fun x (s : Unit) => (·, s) <$> relay x) ()).bind (fun r => pure r.1) = p.via relay := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask x k ih =>
      show Prog.bind (Prog.bind (Prog.bind _ _) _) _ = Prog.bind _ _
      rw [bind_bind, bind_bind]
      exact congrArg _ (funext ih)
  exact congrArg (aside _) (this _)
theorem bounds (A : Adversary Y) (v : Rules) (h : v.Bounds isOracle A) : (v.under (· + 1) 0).Bounds Code.Move.isOracle (plain A) := by
  rw [← run_layer]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (layer Y) isOracle Code.Move.isOracle (· + 1) (fun x s hx => ⟨relay x, rfl, fun k => ?_⟩) ⟨()⟩ A v 0
    (fun i => ?_) h
  · rcases x with x | x
    · exact ⟨hx, Nat.le_succ _, fun _ => trivial⟩
    · have (f : Block) : Hop.Weigh (V := fun _ : Spot => Block) Code.Move.isOracle k (if h : ∃ z, Coded Y z ∧ spot Y.set z = x then
          (fun v => if Fits x f then mend h.choose v f else f) <$> call (R := Reply) (.inl (.point h.choose)) else pure f) k := by
        split
        · exact ⟨rfl, le_rfl, fun _ => trivial⟩
        · trivial
      exact ⟨Nat.le_add_left .., this⟩
  · show (layer Y).Mine _ _ (A i) () 0
    induction A i with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x k ih =>
      show ite _ _ _
      split_ifs with hx
      · exact fun r => ih r
      · rcases x with x | x
        swap; · exact absurd rfl hx
        rw [Bool.not_eq_true] at hx
        refine ⟨?_, fun r => Hop.Pass.mine_mono (ih r) (Nat.zero_le _)⟩
        show (Code.Move.isOracle x).toNat ≤ 0
        rw [show Code.Move.isOracle x = false from hx]; rfl

theorem carried_of (hc : Code.Carried) : Carried := fun _ A =>
  have sigs {w i} (h : Leaves (fun o : Output => o.sigs.length ≤ w) (A i)) : Leaves (fun o => o.sigs.length ≤ w) (plain A i) :=
    plain_eq A i ▸ leaves_serve _ _ (fun _ l => l) _ h _
  ⟨fun C n ok o => below hc C n A ok o, fun _ _ _ h =>
    have a (i) := calls_plain (o' := fun x => !x.isOracle) (fun _ => rfl) (fun _ _ => rfl) (h i).1
    have b (i) := calls_plain (o' := Code.Move.isOffer) (fun _ => rfl) (fun _ _ => rfl) (h i).2.1
    ⟨fun i => ⟨a i, b i, sigs (h i).2.2⟩, fun _ hq i => ⟨calls_plain (fun _ => rfl) (fun _ _ => rfl) (hq i), a i, b i, sigs (h i).2.2⟩⟩,
  bounds A⟩
theorem secure_of (h : Carried) (hb : Nilas.Bound) (hv : Nilas.BoundRules) (hr : ShortLived.RowsFit) : Secure :=
  fun Y C n qS U w qI A ok hI o hA =>
    have fit := (hr Y.row (List.mem_of_find?_eq_some ok) Y.row.cap).1
    ⟨fun q hq hN hU => ((h Y A).1 C n ok o).trans (add_le_add_left (ENNReal.ofReal_le_ofReal
      ((hb Y.P Y.I _ _ _ n q qS U w qI _ fit hI (counted _ _ (((h Y A).2.1 _ _ _ hA).2 q hq))).trans (classical_le ok n U _ hN hU))) _),
    fun v hv' => ((h Y A).1 C n ok o).trans (add_le_add_left (ENNReal.ofReal_le_ofReal
      (hv Y.P Y.I _ _ _ n qS U w qI _ _ fit hI (moves_toModel _ _ ((h Y A).2.1 _ _ _ hA).1) (bounds_toModel _ _ _ ((h Y A).2.2 v hv')))) _)⟩
end Refine.Nilas.Raw
