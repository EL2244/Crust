import Graupel.Moves.Proof.SumGap
import Graupel.Moves.Proof.SumTied
/-! # Across resharing under adaptive corruption: the answers of the simulator and of the ideal signer, as means -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Proof.Up (Reads still maskOf multOf streamsOf tauOf fixed_still reads_still host_on)
open Graupel.Proof.Up.Sums (heldOf opened)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Falls.Sums (signer rest_ne each_shift real_lock)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 500
variable {L : Line} {k : Kind}

/-! ## The simulator -/
/-- The remainders and the known part of each centre, on the shares of st. -/
def known (st : Deal.Stock L) (y : Family L k) (H : Finset Party) :=
  near k H fun i => ∑ j ∈ H, y.part j (st.share (y.c, j)) i - ∑ j ∈ y.S, y.part j 0 i
theorem known_eq (s : Held L) (y : Family L k) (H) : s.known y H = known s.stock y H := rfl
theorem mean_draw (st l W m) (y : Family L k) (H e c F) : mean (Held.draw ⟨st, l, W, m⟩ y H e c) F =
    mean (each k.n fun i => gauss (k.rest H) (c i)) fun r => F (r, ⟨st, ⟨k, y, H, e, fun i => r i - c i⟩ :: l, W, m⟩) := mean_map ..
section
variable {E : Evaluator} {key : RQ} {y : Family L k} {r : Deal.Record L}
/-- Enough signers, and each honest one holds a share. -/
def Able (r : Deal.Record L) (c : L.Place) (S : Finset Party) : Prop := L.t c ≤ #S ∧ ∀ j ∈ S \ r.fallen c, r.held (c, j)
theorem val_close {t} (fit : ∃ ℓ, Fits key y t ℓ) (a : Able r y.c y.S) (T l W o st D F) : let H := y.S \ r.fallen y.c
    val (withCoins (flooded E key)) F (ask (.close k y t)) (T, (r.fallen, l, W), (o, r, st), D) = mean (known st y H) fun e =>
      mean (each k.n fun i => k.veil (t i + e.2 i)) fun c => mean (each k.n fun i => gauss (k.rest H) (c i)) fun z =>
        F (fun i => z i % k.m) (T, (r.fallen, ⟨k, y, H, e.1, fun i => z i - c i⟩ :: l, W), (o, r, st), D) := by
  intro H
  have e : gain y fit.choose H (∑ j ∈ H, lagrange y.S j • st.share (y.c, j) - 0) =
      fun i => ∑ j ∈ H, y.part j (st.share (y.c, j)) i - ∑ j ∈ y.S, y.part j 0 i :=
    funext fun i => (gain_eq fit.choose_spec sdiff_subset _ _ i).trans (by rw [map_zero, Pi.zero_apply, zero_add])
  refine (val_left ..).trans ((avg_under ..).trans ((val_bind ..).trans ((Up.val_call ..).trans ((avg_under ..).trans ?_))))
  refine (val_pure ..).trans ?_
  erw [if_pos a]
  simp only [Option.elim, dif_pos fit, val_sample, Common.avg_eq_mean, mean_bind, mean_map]
  erw [e]; rfl
/-- A sum with no hidden part and integer plaintexts z. -/
theorem val_plain {z : Fin k.n → ℤ} (fit : ∃ ℓ, Fits key y (fun i => z i) ℓ) (bare : ∀ c, k.veil c = .pure c) (a : Able r y.c y.S)
    (ne : (y.S \ r.fallen y.c).Nonempty) (T l W o st D F) : let H := y.S \ r.fallen y.c
    val (withCoins (flooded E key)) F (ask (.close k y fun i => z i)) (T, (r.fallen, l, W), (o, r, st), D) = mean (known st y H) fun e =>
      mean (each k.n fun i => gauss (k.rest H) (e.2 i)) fun v =>
        F (fun i => (v i + z i) % k.m) (T, (r.fallen, ⟨k, y, H, e.1, fun i => v i - e.2 i⟩ :: l, W), (o, r, st), D) := by
  intro H
  refine (val_close fit a ..).trans (congrArg _ (funext fun e => ?_))
  simp only [bare, Lock.each_pmf_pure, mean_pure, add_comm (z _ : ℝ), each_shift (rest_ne ne), Pi.add_apply, Int.cast_add,
    add_sub_add_right_eq_sub]
  rfl
/-- A part of the nonce, whose hidden part is an integer z. -/
theorem val_nonce {t} (fit : ∃ ℓ, Fits key y t ℓ) (whole : ∀ c, k.veil c = (gauss k.hidden c).map Int.cast) (a : Able r y.c y.S)
    (ne : (y.S \ r.fallen y.c).Nonempty) (T l W o st D F) : let H := y.S \ r.fallen y.c
    val (withCoins (flooded E key)) F (ask (.close k y t)) (T, (r.fallen, l, W), (o, r, st), D) = mean (known st y H) fun e =>
      mean (each k.n fun i => gauss k.hidden (t i + e.2 i)) fun z => mean (each k.n fun i => gauss (k.rest H) ((0 : Fin k.n → ℝ) i)) fun v =>
        F (fun i => (v i + z i) % k.m) (T, (r.fallen, ⟨k, y, H, e.1, fun i => v i - (0 : Fin k.n → ℝ) i⟩ :: l, W), (o, r, st), D) := by
  intro H
  refine (val_close fit a ..).trans (congrArg _ (funext fun e => ?_))
  simp only [whole, Lock.each_pmf_map, mean_map]
  refine congrArg _ (funext fun z => ?_)
  have := each_shift (rest_ne (k := k) ne) 0 z fun v =>
    F (fun i => v i % k.m) (T, (r.fallen, ⟨k, y, H, e.1, fun i => v i - z i⟩ :: l, W), (o, r, st), D)
  simpa only [Pi.zero_apply, zero_add, Pi.add_apply, Int.cast_add, add_sub_cancel_right, sub_zero] using this
theorem val_falls {m} (a : r.Falls m) (T l W T₀ st D F) :
    val (withCoins (flooded E key)) F (ask (.fall m)) (T, (r.fallen, l, W), (some T₀, r, st), D) =
      val (drawn Deal.Cell.law) (fun u D => avg (links E m (st.share m) l W) fun c =>
        F (st.share m, c.2) (T, ((r.fall m).fallen, c), (some T₀, r.fall m, u), D)) (st.fall T₀ call r m) D := by
  refine (val_left ..).trans ((avg_under ..).trans ((val_bind ..).trans ((Up.val_call ..).trans ((avg_under ..).trans ?_))))
  simp only [Box.host, if_pos a]
  exact (val_map ..).trans (congrArg (val _ · _ _) (funext₂ fun _ _ => (val_map ..).trans (val_sample ..)))
theorem val_deals (x) (T C T₀ st D F) :
    val (withCoins (flooded E key)) F (ask (.deal x)) (T, C, (some T₀, r, st), D) = val (drawn Deal.Cell.law)
      (fun a D => F a.1 (T, C, (some T₀, a.2), D)) (Deal.serve T₀ call (some fun _ => sample Deal.flooding) x (r, st)) D := by
  refine (val_left ..).trans ((avg_under ..).trans ?_)
  simp only [toBox]
  refine (val_map ..).trans ((Up.val_call _ (Box.Call.deal x) ..).trans ((avg_under ..).trans ?_))
  simp only [Box.host, Option.map]
  exact val_map ..
end

/-! ## The ideal signer -/
variable (g : (z : Top) → z.Ans engine) (rel : Bool)
variable {h : Sign.Holder × GeneratorSeed} {u : Sign.Tries engine.Block} {s : Signer.Strings} (T : Coins L) (D : Cells L)
theorem reads_signer : Reads g (split (L := L) (signer g rel)) fun z => below (.ora z) := fun _ _ => by
  refine (lawWith_call ..).trans ?_
  exact (congrArg (PMF.map _) (host_on ..)).trans (PMF.pure_map ..)
theorem val_below (x fin) : val (split (signer g rel)) fin (below x) (T, D, h, (u, ()), s) =
    val (still g) (fun r _ => fin r.1 (T, D, h, r.2))
    (Signer.serve caps (Sign.signing caps engine h) (Signer.real caps engine (fun z => call (Sum.inl (Sum.inl z))) h.1.D) h.1.pk x
      ((u, ()), s)) () :=
  (split_left ..).trans ((congrArg (avg · _) (host_on ..)).trans ((fixed_still ..).trans (val_map ..)))
theorem signer_more {x : Batch} (room : u.blocks.length + x.nb < caps.blocks) (fin) :
    val (split (signer g rel)) fin (below (.more x)) (T, D, h, (u, ()), s) = avg (unif Dig) fun d => fin (some d) (T, D, h, ({ u with
      blocks := u.blocks ++ List.ofFn fun b => engine.generate h.2 (streamsOf g (tauOf g (x.pre ++ List.ofFn d ++ x.post)) x.nb b) }, ()), s) :=
  (val_below ..).trans ((val_map ..).trans ((Two.Up.Sums.val_below caps g (.more x) fun r w => fin r (T, D, h, w.2, s)).symm.trans
    (Two.Up.Sums.box_more caps g room _)))
theorem signer_moment {x : Sign.Open} {b} (r : Sign.Ready caps x u b) (fin) :
    val (split (signer g rel)) fin (below (.moment x)) (T, D, h, (u, ()), s) = avg (Sign.dither engine x b) fun y =>
      let a := heldOf g h.1 x b y; let u' := opened g u h.1.pk x a
      fin (some (Common.image h.1.pk.A y, a.map (·.2.1.v))) (T, D, h, (u', ()), { s with
        record := ⟨update s.record.mu x.τ (u'.mus.headD []), s.record.freed⟩ }) := by
  refine (val_below ..).trans ((val_map ..).trans ((Two.Up.Sums.val_below caps g (.use (.moment x)) fun r w => fin r (T, D, h, w.2, { s with
    record := s.record.next (Z := Top) (γ := Batch) u w.2.1 (.use (.moment x)) })).symm.trans ((Two.Up.Sums.box_moment caps g r _).trans ?_)))
  simp only [Release.Freed.next, r.2.1]
theorem signer_seal {τ H c a z} (e : u.stage τ = .ready c a z) (e' : s.sealed τ = none) (ne : H.Nonempty) (fin) :
    val (split (signer g rel)) fin (below (.round (.seal τ H))) (T, D, h, (u, ()), s) = avg (unif (Party → Key)) fun sd =>
      fin (some (raised z + ∑ j, if j ∈ H then maskOf g τ j (sd j) else 0)) (T, D, h, (u, ()), { s with
        sealed := update s.sealed τ (some (H, sd)) }) := by
  refine (val_below ..).trans ((val_map ..).trans ?_)
  simp only [Signer.Last.serve, e, e', if_pos ne]
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun sd => ?_)))
  refine (Sign.Yields.each (ev := (val _ _ · ())) (w := fun j => if j ∈ H then maskOf g τ j (sd j) else 0) (fun j => ?_) _).trans (val_pure ..)
  split_ifs
  exacts [(reads_still (g := g)).yields _ _ _, .pure _]
theorem signer_string {τ j H sd} (e : s.sealed τ = some (H, sd)) (a : j ∈ H ∧ ∃ i ∈ H.erase j, i ∉ s.shown τ) (fin) :
    val (split (signer g rel)) fin (below (.round (.string τ j))) (T, D, h, (u, ()), s) =
      fin (some (sd j)) (T, D, h, (u, ()), { s with shown := update s.shown τ (insert j (s.shown τ)) }) := by
  refine (val_below ..).trans ((val_map ..).trans ?_)
  simp only [Signer.Last.serve, e, if_pos a]
  exact val_pure ..
theorem signer_lock {τ l' S H H' sd c a z} (e : u.stage τ = .ready c a z) (e' : s.sealed τ = some (H, sd)) (b : ¬ s.locked τ ∧ H' ⊆ H) (fin) :
    val (split (signer g rel)) fin (below (.round (.lock τ l' S H'))) (T, D, h, (u, ()), s) =
      avg (each (64 * 256) fun _ => realError (2 ^ caps.bits)) fun w =>
        fin (some (Falls.Sums.answer caps (Lock.mask (multOf g τ c l') h.1.D (a.delta l') (a.rejected l')) w S H' sd)) (T, D, h, (u, ()), { s with
        locked := update s.locked τ true
        record := if Signer.Opens (c, a, z) l' then { s.record with freed := s.record.mu τ :: s.record.freed } else s.record }) :=
  (val_below ..).trans ((val_map ..).trans (real_lock caps g e e' b _))
end Graupel.Reshare.Moves.Sums
