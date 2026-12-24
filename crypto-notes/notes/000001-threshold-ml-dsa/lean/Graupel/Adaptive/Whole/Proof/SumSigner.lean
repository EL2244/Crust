import Graupel.Adaptive.Whole.Proof.SumCentre
import Graupel.Adaptive.Whole.Proof.SumSound
import Graupel.Adaptive.Whole.Proof.SumVeil
import Graupel.Proof.TwoUpMoreSign
import Graupel.Proof.UpJoinAdd
import Graupel.Proof.UpMoreTied
/-! # Graupel under adaptive corruption: the answers of the ideal signer and of the simulator, as means -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Up (Reads still maskOf multOf streamsOf tauOf fixed_still reads_still yields_mult val_yields host_on)
open Graupel.Proof.Up.Sums (heldOf opened)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 500
variable {α β γ δ ε : Type} {k : Kind}

/-! ## Draws -/
theorem reorder (A : PMF α) (B : PMF β) (C : PMF γ) (D : γ → PMF δ) (G : PMF ε) (Φ : α → β → γ → δ → ε → ℝ≥0∞) :
    (mean A fun a => mean B fun b => mean C fun c => mean (D c) fun d => mean G fun e => Φ a b c d e) =
      mean C fun c => mean B fun b => mean G fun e => mean A fun a => mean (D c) fun d => Φ a b c d e := by
  refine ((congrArg _ (funext fun a => mean_comm ..)).trans (mean_comm ..)).trans (congrArg _ (funext fun c => ?_))
  exact (mean_comm ..).trans (congrArg _ (funext fun b => (congrArg _ (funext fun a => mean_comm ..)).trans (mean_comm ..)))
theorem each_pick {n : ℕ} (p : PMF α) (c : Fin n → Prop) [DecidablePred c] (F : (Fin n → α) → ℝ≥0∞) : mean (each n fun _ => p) F =
    mean (each n fun _ => p) fun a => mean (each n fun _ => p) fun b => F fun i => if c i then a i else b i := by
  have e (i) : p = p.bind fun a => p.map fun b => if c i then a else b := by
    split_ifs
    · exact (PMF.bind_pure p).symm.trans (congrArg _ (funext fun a => (PMF.map_const ..).symm))
    · exact ((PMF.bind_const ..).trans (PMF.map_id p)).symm
  refine (congrArg (fun f => mean (each n f) F) (funext e)).trans ?_
  simp only [Lock.each_bind, mean_bind, Lock.each_pmf_map, mean_map]
/-- The width of a sum's draw. -/
abbrev Kind.rest (k : Kind) (H : Finset Party) : ℝ := left k.width k.hidden #H
theorem rest_ne {H : Finset Party} (ne : H.Nonempty) : k.rest H ≠ 0 :=
  (left_pos ((veil_eq k).2 ▸ (hid_lt k.noise).1) ((veil_eq k).2 ▸ (hid_lt k.noise).2) (card_pos.2 ne)).ne'
theorem each_shift {n : ℕ} {w : ℝ} (p : w ≠ 0) (c : Fin n → ℝ) (z : Fin n → ℤ) (F : (Fin n → ℤ) → ℝ≥0∞) :
    mean (each n fun i => gauss w (c i + z i)) F = mean (each n fun i => gauss w (c i)) fun r => F (r + z) := by
  simp only [← Gauss.gauss_map_add p, Lock.each_pmf_map, mean_map]; rfl
/-- The state with one more chain. -/
def Held.add (s : Held) (y : Family k) (H : Finset Party) (e : Party → Fin k.n → ℤ) (d : Fin k.n → ℝ) : Held :=
  { s with chains := ⟨k, y, H, e, d⟩ :: s.chains }
theorem mean_draw (s : Held) (y : Family k) (H e c F) : mean (s.draw y H e c) F =
    mean (each k.n fun i => gauss (k.rest H) (c i)) fun r => F (r, s.add y H e fun i => r i - c i) := mean_map ..
theorem val_close {E n key} {y : Family k} {t} (good : Good n key k y t) {s : Held} {C} (e : ∀ j, s.share j = none ↔ j ∉ C) (T F) :
    val (withCoins (simBox E n key)) F (ask (.close k y t)) (T, s) = mean (s.known y (y.S \ C)) fun e =>
      mean (each k.n fun i => k.veil (t i + e.2 i)) fun c => mean (each k.n fun i => gauss (k.rest (y.S \ C)) (c i)) fun r =>
        F (fun i => r i % k.m) (T, s.add y (y.S \ C) e.1 fun i => r i - c i) := by
  have h : ({j ∈ y.S | s.share j = none} : Finset Party) = y.S \ C := by ext j; simp [e]
  refine (val_left ..).trans ?_
  simp only [simBox, if_pos good, h, Common.avg_eq_mean, mean_bind, mean_map, mean_draw]
/-- A sum with no hidden part and integer plaintexts z. -/
theorem val_plain {E n key} {y : Family k} {z : Fin k.n → ℤ} (good : Good n key k y fun i => z i) (bare : ∀ c, k.veil c = .pure c)
    {s : Held} {C} (e : ∀ j, s.share j = none ↔ j ∉ C) (ne : (y.S \ C).Nonempty) (T F) :
    val (withCoins (simBox E n key)) F (ask (.close k y fun i => z i)) (T, s) = mean (s.known y (y.S \ C)) fun e =>
      mean (each k.n fun i => gauss (k.rest (y.S \ C)) (e.2 i)) fun r =>
        F (fun i => (r i + z i) % k.m) (T, s.add y (y.S \ C) e.1 fun i => r i - e.2 i) := by
  rw [val_close good e]
  refine congrArg _ (funext fun e => ?_)
  simp only [bare, Lock.each_pmf_pure, mean_pure, add_comm (z _ : ℝ), each_shift (rest_ne ne), Pi.add_apply, Int.cast_add, add_sub_add_right_eq_sub]
/-- A part of the nonce, whose hidden part is an integer z. -/
theorem val_nonce {E n key} {y : Family k} {t} (good : Good n key k y t) (whole : ∀ c, k.veil c = (gauss k.hidden c).map Int.cast)
    {s : Held} {C} (e : ∀ j, s.share j = none ↔ j ∉ C) (ne : (y.S \ C).Nonempty) (s₀ : Held) (e₀ : s.share = s₀.share) (T F) :
    val (withCoins (simBox E n key)) F (ask (.close k y t)) (T, s) = mean (s₀.known y (y.S \ C)) fun e =>
      mean (each k.n fun i => gauss k.hidden (t i + e.2 i)) fun z => mean (each k.n fun i => gauss (k.rest (y.S \ C)) ((0 : Fin k.n → ℝ) i)) fun r =>
        F (fun i => (r i + z i) % k.m) (T, s.add y (y.S \ C) e.1 fun i => r i - (0 : Fin k.n → ℝ) i) := by
  rw [val_close good e, show s.known y (y.S \ C) = s₀.known y (y.S \ C) by unfold Held.known; rw [e₀]]
  refine congrArg _ (funext fun e => ?_)
  simp only [whole, Lock.each_pmf_map, mean_map]
  refine congrArg _ (funext fun z => ?_)
  have := each_shift (rest_ne (k := k) ne) 0 z fun r => F (fun i => r i % k.m) (T, s.add y (y.S \ C) e.1 fun i => r i - z i)
  simpa only [Pi.zero_apply, zero_add, Pi.add_apply, Int.cast_add, add_sub_cancel_right, sub_zero] using this
theorem raised_modq (a : Vec 5 ℤ) : Up.fine (fun i => 2 ^ 8 * a i) = raised (modq a) := funext fun i => by
  simp only [Up.fine, raised, modq]
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff', Nat.cast_mul, Nat.cast_mul, ZMod.val_intCast]
  push_cast
  omega
theorem real_centres (C : Sign.Caps) (g : (z : Top) → z.Ans engine) {D τ l' h} (fin) :
    val (still g) fin ((Signer.real C engine (fun z => call (Sum.inl (Sum.inl z))) D).centres τ h l') () =
      avg (Centre.masked (Sign.setup C engine) (Signer.whole l') (Lock.mask (multOf g τ h.1 l') D (h.2.1.delta l') (h.2.1.rejected l')))
        (fin · ()) := by
  have a {β : Type} (K : (Fin 5 → LockMatrix) → PMF β) (fin) : val (still g) fin (Up.multipliers call τ h.1 l' >>= fun a =>
      sample (K a)) () = avg (K (multOf g τ h.1 l')) (fin · ()) :=
    (yields_mult ((reads_still (g := g)).yields _ _) τ h.1 l' _).trans (val_sample ..)
  simp only [Signer.real]
  exact a ..
theorem real_lock (C : Sign.Caps) (g : (z : Top) → z.Ans engine) {D stage} {s : Signer.Strings} {τ l' S H H' sd c a z}
    (e : stage τ = .ready c a z) (e' : s.sealed τ = some (H, sd)) (b : ¬ s.locked τ ∧ H' ⊆ H) (fin) :
    val (still g) fin ((Signer.real C engine (fun z => call (Sum.inl (Sum.inl z))) D).serve stage (.lock τ l' S H') s) () =
      avg (each (64 * 256) fun _ => realError (2 ^ C.bits)) fun w =>
        fin (some (answer C (Lock.mask (multOf g τ c l') D (a.delta l') (a.rejected l')) w S H' sd), { s with
        locked := update s.locked τ true
        record := if Signer.Opens (c, a, z) l' then { s.record with freed := s.record.mu τ :: s.record.freed } else s.record }) () := by
  simp only [Signer.Last.serve, e, e', if_pos b]
  rw [val_map, real_centres, Common.avg_eq_mean, Common.avg_eq_mean]
  exact mean_answer C engine l' _ S H' sd fun Y => fin (some Y, _) ()

/-! ## The ideal signer -/
variable (g : (z : Top) → z.Ans engine) (rel : Bool)
/-- The ideal signer at the table g. -/
abbrev signer := ((Signer.sign caps engine rel).fix g).host
variable {h : Sign.Holder × GeneratorSeed} {u : Sign.Tries engine.Block} {s : Signer.Strings} (T : Tab Place.Ans)
theorem reads_signer : Reads g (withCoins (signer g rel)) fun z => below (.ora z) := fun _ _ => by
  refine (lawWith_call ..).trans ?_
  exact (congrArg _ ((lawWith_map ..).trans (congrArg _ ((lawWith_call ..).trans (host_on ..))))).trans
    ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..))
theorem val_below (x fin) : val (withCoins (signer g rel)) fin (below x) (T, h, (u, ()), s) = val (still g) (fun r _ => fin r.1 (T, h, r.2))
    (Signer.serve caps (Sign.signing caps engine h) (Signer.real caps engine (fun z => call (Sum.inl (Sum.inl z))) h.1.D) h.1.pk x
      ((u, ()), s)) () :=
  (val_left ..).trans ((congrArg (avg · _) (host_on ..)).trans ((fixed_still ..).trans (val_map ..)))
theorem signer_more {x : Batch} (room : u.blocks.length + x.nb < caps.blocks) (fin) :
    val (withCoins (signer g rel)) fin (below (.more x)) (T, h, (u, ()), s) = avg (unif Dig) fun d => fin (some d) (T, h, ({ u with
      blocks := u.blocks ++ List.ofFn fun b => engine.generate h.2 (streamsOf g (tauOf g (x.pre ++ List.ofFn d ++ x.post)) x.nb b) }, ()), s) :=
  (val_below ..).trans ((val_map ..).trans ((Two.Up.Sums.val_below caps g (.more x) fun r w => fin r (T, h, w.2, s)).symm.trans
    (Two.Up.Sums.box_more caps g room _)))
theorem signer_moment {x : Sign.Open} {b} (r : Sign.Ready caps x u b) (fin) :
    val (withCoins (signer g rel)) fin (below (.moment x)) (T, h, (u, ()), s) = avg (Sign.dither engine x b) fun y =>
      let a := heldOf g h.1 x b y; let u' := opened g u h.1.pk x a
      fin (some (Common.image h.1.pk.A y, a.map (·.2.1.v))) (T, h, (u', ()), { s with
        record := ⟨update s.record.mu x.τ (u'.mus.headD []), s.record.freed⟩ }) := by
  refine (val_below ..).trans ((val_map ..).trans ((Two.Up.Sums.val_below caps g (.use (.moment x)) fun r w => fin r (T, h, w.2, { s with
    record := s.record.next (Z := Top) (γ := Batch) u w.2.1 (.use (.moment x)) })).symm.trans ((Two.Up.Sums.box_moment caps g r _).trans ?_)))
  simp only [Release.Freed.next, r.2.1]
theorem signer_seal {τ H c a z} (e : u.stage τ = .ready c a z) (e' : s.sealed τ = none) (ne : H.Nonempty) (fin) :
    val (withCoins (signer g rel)) fin (below (.round (.seal τ H))) (T, h, (u, ()), s) = avg (unif (Party → Key)) fun sd =>
      fin (some (raised z + ∑ j, if j ∈ H then maskOf g τ j (sd j) else 0)) (T, h, (u, ()), { s with
        sealed := update s.sealed τ (some (H, sd)) }) := by
  refine (val_below ..).trans ((val_map ..).trans ?_)
  simp only [Signer.Last.serve, e, e', if_pos ne]
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun sd => ?_)))
  refine (Sign.Yields.each (ev := (val _ _ · ())) (w := fun j => if j ∈ H then maskOf g τ j (sd j) else 0) (fun j => ?_) _).trans (val_pure ..)
  split_ifs
  exacts [(reads_still (g := g)).yields _ _ _, .pure _]
theorem signer_string {τ j H sd} (e : s.sealed τ = some (H, sd)) (a : j ∈ H ∧ ∃ i ∈ H.erase j, i ∉ s.shown τ) (fin) :
    val (withCoins (signer g rel)) fin (below (.round (.string τ j))) (T, h, (u, ()), s) =
      fin (some (sd j)) (T, h, (u, ()), { s with shown := update s.shown τ (insert j (s.shown τ)) }) := by
  refine (val_below ..).trans ((val_map ..).trans ?_)
  simp only [Signer.Last.serve, e, if_pos a]
  exact val_pure ..
theorem signer_lock {τ l' S H H' sd c a z} (e : u.stage τ = .ready c a z) (e' : s.sealed τ = some (H, sd)) (b : ¬ s.locked τ ∧ H' ⊆ H) (fin) :
    val (withCoins (signer g rel)) fin (below (.round (.lock τ l' S H'))) (T, h, (u, ()), s) =
      avg (each (64 * 256) fun _ => realError (2 ^ caps.bits)) fun w =>
        fin (some (answer caps (Lock.mask (multOf g τ c l') h.1.D (a.delta l') (a.rejected l')) w S H' sd)) (T, h, (u, ()), { s with
        locked := update s.locked τ true
        record := if Signer.Opens (c, a, z) l' then { s.record with freed := s.record.mu τ :: s.record.freed } else s.record }) :=
  (val_below ..).trans ((val_map ..).trans (real_lock caps g e e' b _))
end Graupel.Falls.Sums
