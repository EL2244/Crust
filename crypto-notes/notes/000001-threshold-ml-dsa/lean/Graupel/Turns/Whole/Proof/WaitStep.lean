import Graupel.Proof.UpTool
import Graupel.Turns.Whole.Proof.WaitBase
/-! Graupel with tokens: one step on secrets, with the share of w computed early or at its opening. -/
open Common.Hop Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Wait
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Up (val_call)
open Common.Hop (val)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Values handing)
open Graupel.Proof.Up.Wait (Reads leaves_fixed padAt fixed_among among_via lot_le opens_le test_stage lowCell Streams handle_kind)
open scoped ENNReal
variable {E : Sign.Engine} {S : Up.Setup E} (R : Rosters S) (N : Links S) {C : Caps}

abbrev Both (C : Caps) (E : Sign.Engine) := Private ⊕ Sign.Top ⊕ Commit.Own (seals C E)
abbrev Both.Ans (S : Up.Setup E) : Both C E → Type := Two (Private.Ans S) (Low (seals C E))
variable (g : (z : Both C E) → z.Ans S)
def low (z : Sign.Top ⊕ Commit.Own (seals C E)) : Low (seals C E) z := g (.inr z)
def early := Up.beside (fun z => g (.inl z)) fun x s => fixed (low g) (lastHost (seals C E) x s)
def cells : (z : Cells C E) → z.Ans S
  | .inl c => g (.inl (.inl c)) | .inr (.inl (.inl z)) => g (.inr (.inl z))
  | .inr (.inl (.inr c)) => g (.inl (.inr (.inr c))) | .inr (.inr z) => g (.inr (.inr z))
def spots (c : Spot × Graupel.Party × Graupel.Party) : Pads := g (.inl (.inr (.inl c)))
def late := Up.beside (R' := fun _ : Input S × Graupel.Party => Pads) (cells g) fun c (m : List (Input S)) =>
  fixed (V := fun _ => Pads) (spots g) ((·, c.1 :: m) <$> among call (c.1.spot N) (c.1.hon R) c.2)
def top (z : Sign.Top) : z.Ans E := g (.inr (.inl z))
def draws (c : Draws) : c.Ans := g (.inl (.inl c))
def blinds (c : Offsets.Cell 128) : S.Share × Values := g (.inl (.inr (.inr c)))
def padding (x : Input S) (j : Graupel.Party) : Pads := padAt (x.spot N) (x.hon R) j (spots g)
theorem serves_early : Serves (early g) (fun z => sealing (.ora (.inl z))) (fun c => call (Sum.inr (Sum.inl c)))
    (fun c => call (Sum.inr (Sum.inr (Sum.inr c)))) (fun x => among (fun c => call (Sum.inr (Sum.inr (Sum.inl c)))) (x.spot N) (x.hon R))
    (fun _ s => s) (top g) (draws g) (blinds g) (padding R N g) := by
  refine ⟨fun _ _ _ => (val_call ..).trans (avg_pure ..), fun _ _ _ => (val_call ..).trans (avg_pure ..),
    fun _ _ _ => (val_call ..).trans (avg_pure ..), fun x j F s => ?_⟩
  have u : Reads (V := fun _ => Pads) (early g) (fun c => call (Sum.inr (Sum.inr (Sum.inl c)))) (spots g) :=
    fun _ _ _ => (val_call ..).trans (avg_pure ..)
  rw [← among_via, u.via, fixed_among, avg_pure]; rfl
theorem serves_late : Serves (late R N g) Middle.up Middle.draw Middle.read Middle.pad (· :: ·) (top g) (draws g) (blinds g)
    (padding R N g) := by
  refine ⟨fun _ _ _ => (val_call ..).trans (avg_pure ..), fun _ _ _ => (val_call ..).trans (avg_pure ..),
    fun _ _ _ => (val_call ..).trans (avg_pure ..), fun x j F s => ?_⟩
  refine (val_call ..).trans ?_
  simp only [late, Up.beside, fixed_map, fixed_among, PMF.pure_map, avg_pure]; rfl
theorem val_sealing (x : Commit.Call (seals C E)) (F s) :
    Hop.val (early g) F (sealing x) s = avg (fixed (low g) (lastHost _ x s)) fun r => F r.1 r.2 := val_call ..
def down : (z : Sign.Top ⊕ Commit.Own (seals C E)) → Middle C S (Low (seals C E) z)
  | .inl z => Middle.up z | .inr z => call (Sum.inr (Sum.inr (Sum.inr z)))
theorem reads_low : Reads (late R N g) down (low g) := by rintro (_ | _) _ _ <;> exact (val_call ..).trans (avg_pure ..)
section
variable (σ : State (seals C E))
theorem late_read (st n F m) : Hop.val (late R N g) F (σ.read Middle.cell st n) m = avg (fixed (low g) (σ.read lowCell st n)) (F · m) :=
  (congrArg (Hop.val _ F · m) (read_via down σ lowCell st n)).symm.trans ((reads_low R N g).via ..)
theorem late_test (st c n F m) :
    Hop.val (late R N g) F (σ.test Middle.cell true st c n) m = avg (fixed (low g) (σ.test lowCell true st c n)) (F · m) :=
  (congrArg (Hop.val _ F · m) (test_via down σ lowCell true st c n)).symm.trans ((reads_low R N g).via ..)
theorem late_lot (h st b F m) :
    Hop.val (late R N g) F (σ.lot (unif Dig) h st b) m = avg (fixed (low g) (σ.lot (unif Dig) h st b)) (F · m) :=
  (congrArg (Hop.val _ F · m) (lot_via down σ _ h st b)).symm.trans ((reads_low R N g).via ..)
theorem late_opens (h x F m) : Hop.val (late R N g) F (σ.opens h x) m = avg (fixed (low g) (σ.opens h x)) (F · m) :=
  (congrArg (Hop.val _ F · m) (opens_via down σ h x)).symm.trans ((reads_low R N g).via ..)
variable (f : Up.Wait.Streams C E)
theorem early_read (y F) : Hop.val (α := Value (seals C E)) (early g) F (sealing (.ora (.inr y))) (σ, f) =
    avg (fixed (low g) (σ.read lowCell y.1 y.2)) (F · (σ, f)) :=
  (val_sealing g (.ora (.inr y)) _ _).trans ((congrArg (avg · _) (fixed_map ..)).trans (Hyb.avg_map ..))
theorem early_test (st c n F) : Hop.val (α := Option (Dig × Rounded)) (early g) F (sealing (.test st c n)) (σ, f) =
    avg (fixed (low g) (σ.test lowCell true st c n)) fun r => F r.1 (r.2, f) :=
  (val_sealing g (.test st c n) _ _).trans ((congrArg (avg · _) (fixed_map ..)).trans (Hyb.avg_map ..))
theorem early_opens (h F) : Hop.val (α := Option Seed) (early g) F (sealing (.opens h)) (σ, f) =
    avg ((f h).elim (unif _) .pure) fun x => avg (fixed (low g) (σ.opens h x)) fun r => F r.1 (r.2, f) := by
  refine (val_sealing g (.opens h) _ _).trans ?_
  simp only [lastHost, lateHost, fixed_bind, Hyb.avg_bind', fixed_map, Hyb.avg_map]
  cases f h
  exacts [congrArg (avg · _) (PMF.bind_pure _), rfl]
end

variable (T : Table E)
abbrev Holds (d : Store S) := Tied (C := C) (digitsAt N (draws g) (padding R N g) T d.share) d
theorem step (s1 : Vec 5 Fq) (x : Op C S) {d σ f k l m} (t : Holds R N g T d σ f k l m) (need : Needs (.inl x) d) (F F')
    (grown : ∀ r d' σ f k l m, Holds R N g T d' σ f k l m → Grows d d' → Gives (.inl x) r d' →
      F (r, d', l) (σ, f) ≤ F' (r, d', σ, k) m) :
    Hop.val (early g) F (sending R N s1 T x (d, l)) (σ, f) ≤ Hop.val (late R N g) F' (waiting R N s1 T x (d, σ, k)) m := by
  have a := serves_early R N g; have b := serves_late R N g
  have le (r σ f k l m t) := grown r d σ f k l m t .rfl
  rcases x with (z | y) | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | ⟨st, c, n⟩ | ⟨u, B⟩ | ⟨u, W, w⟩ | ⟨u, W, r, o⟩ | ⟨u, W, r, o, ls, l'⟩ |
    ⟨u, W, r, o, ls, y⟩ | x <;>
    simp only [sending, waiting]
  · rw [val_map, val_map]; exact (a.up ..).trans_le (le_trans (by exact le _ _ _ _ _ _ t trivial) (b.up ..).ge)
  · rw [val_map, val_map, late_read]
    exact (early_read ..).trans_le (avg_le_avg fun _ _ => le _ _ _ _ _ _ t trivial)
  · rcases e : Option.filter _ (handle (C := C) (E := E) none r) with _ | h <;> simp only [Option.elim]
    · rw [val_pure, val_pure]; exact le _ _ _ _ _ _ t nofun
    · obtain ⟨e, s⟩ := Option.filter_eq_some_iff.1 e
      rw [val_map, val_map, val_sealing, late_lot]
      refine (congrArg (avg · _) (fixed_map ..)).trans_le ((Hyb.avg_map ..).trans_le
        (lot_le (le _ _ _ _ _ _ t fun _ => s) fun c y o => ?_))
      cases y; exacts [le _ _ _ _ _ _ (t.coined (handle_kind e) ..) fun _ => s, by cases o]
  · rcases e : handle (C := C) (E := E) none r with _ | h <;> simp only [Option.elim]
    · rw [val_pure, val_pure]; exact le _ _ _ _ _ _ t trivial
    · have o : f h = none := by rw [t.kept, t.coin h (handle_kind e)]; rfl
      rw [val_map, val_bind, val_sample]
      refine (early_opens ..).trans_le ?_
      simp only [o, Option.elim, val_map, late_opens]
      exact avg_le_avg fun x _ => opens_le (le _ _ _ _ _ _ t trivial) fun _ _ _ => le _ _ _ _ _ _ (t.opened ..) trivial
  · rw [val_map, val_map, late_test]
    exact (early_test ..).trans_le (avg_le_avg fun y o =>
      le _ _ _ _ _ _ (t.stages fun _ _ _ _ e => leaves_fixed (test_stage ..) y o ▸ e) trivial)
  · rcases e : u.handle (C := C) with _ | h <;> simp only [Option.elim]
    · rw [val_pure, val_pure]; exact le _ _ _ _ _ _ t trivial
    · rw [val_bind, val_digits N T d.share u a, val_map, val_map, val_sealing, late_lot]
      refine (congrArg (avg · _) (fixed_map ..)).trans_le ((Hyb.avg_map ..).trans_le (lot_le
        (le _ _ _ _ _ _ (t.logs _ _ (fun _ => .tail _) fun _ => .inl) trivial) fun c y o => ?_))
      cases y; exacts [(by cases o), le _ _ _ _ _ _ (t.fixed (by rw [handle_kind e]; simp) _ _ need _) trivial]
  · rcases e : u.handle (C := C) with _ | h <;> simp only [Option.elim]
    · rw [val_pure, val_pure]; exact le _ _ _ _ _ _ t trivial
    · rw [val_map]
      refine (early_opens ..).trans_le ?_
      have o := t.kept h
      rcases e' : k h with _ | y <;> rw [e'] at o <;> simp only [o, Option.elim, Option.map]
      · have no (st c) : σ.stage h ≠ .sealed st c := fun s => t.body h st c (by rw [handle_kind e]; simp) s e'
        simp only [opens_no no, val_pure, fixed_pure, avg_pure, avg_const]
        exact le _ _ _ _ _ _ t trivial
      · have t' := t.logs l (.w y.2.1 y.1.i :: m) (fun _ => id) fun x i =>
          (List.mem_cons.1 i).elim (fun i => .inr (i ▸ (t.named h y e').1)) .inl
        rw [val_bind, val_digits N T d.share y.1 b, val_map, late_opens, avg_pure]
        exact opens_le (le _ _ _ _ _ _ t' trivial) fun _ _ _ => le _ _ _ _ _ _ (t'.opened ..) trivial
  · obtain ⟨v, e⟩ := val_told N (top g) (draws g) (blinds g) (padding R N g) (added T d.1.e) d.share u W r o
    rw [val_map, val_map, e _ _ _ _ _ _ _ _ _ a, e _ _ _ _ _ _ _ _ _ b]
    exact le _ _ _ _ _ _ (t.logs _ _ (fun _ => .tail _) fun x i => by simp at i ⊢; tauto) trivial
  · obtain ⟨v, e⟩ := val_closed N (top g) (draws g) (blinds g) (padding R N g) (added T d.1.e) d.share u W r o ls l'
    rw [val_map, val_map, e _ _ _ _ _ _ _ _ _ a, e _ _ _ _ _ _ _ _ _ b]
    exact le _ _ _ _ _ _ (t.logs _ _ (fun _ => .tail _) fun x i => by simp at i ⊢; tauto) trivial
  · obtain ⟨ok, e⟩ := val_accepts (top g) (draws g) (blinds g) (padding R N g) u W y
    obtain ⟨v, e'⟩ := val_responded R N (top g) (draws g) (blinds g) (padding R N g) (added T d.1.e) d.share u s1 W r o ls
    rw [val_bind, val_bind, e _ _ _ _ _ _ _ _ _ a, e _ _ _ _ _ _ _ _ _ b]
    split_ifs
    · rw [val_map, val_map, e' _ _ _ _ _ _ _ _ _ a, e' _ _ _ _ _ _ _ _ _ b]
      exact le _ _ _ _ _ _ (t.logs _ _ (fun _ => .tail _) fun x i => by simp at i ⊢; tauto) trivial
    · rw [val_pure, val_pure]; exact le _ _ _ _ _ _ t trivial
  · rw [val_map, val_map, val_pass R T a, val_pass R T b]
    refine avg_le_avg fun y o => ?_
    have u : Grows d y.2 := leaves_fixed (leaves_pass R _ _ _ _ _ x d) y o
    exact grown _ _ _ _ _ _ _ (t.grown u fun _ _ s => digitsAt_share N _ _ _ _ _ (u.share s)) u trivial
end Graupel.Proof.Two.Whole.Wide.Tokens.Wait
