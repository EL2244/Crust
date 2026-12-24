import Graupel.Proof.TwoWholeSplitPlan
import Graupel.Proof.UpSumBase
import Graupel.Proof.UpTool
open Common.Hop Graupel.Proof.Commit Graupel.Proof.Sign Graupel.Proof.Up
/-! # Graupel: the game below the layer, at fixed tables

Each call of the layer changes the memory of public work, the list of the pads' inputs, the commitments' seeds and the
kept draws. The lemmas give the answer and the next state of each call. -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common
open Graupel.Proof.Games
open Graupel (Key)
open Common (Nothing)
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof Graupel.Proof.Two.Up Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Draws Listed Pads Stem Seeds Pick Keys Table avg_under beside host_on seals signed val_call val_yields handle position halves joined spread fine tauOf streamsOf hashOf steerOf multOf maskOf yields_hash yields_mask yields_mult yields_streams yields_steer)
open Graupel.Proof.Whole (memo setAt update_eq setAt_ne)
open Graupel.Proof.Sign (Top Yields Caps Output raised)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (added forging)
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {α β δ Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Means under hosts -/
/-- Under the host H and from the state s, the code p gives a and changes nothing. -/
def Gives (H : (x : Q) → σ → PMF (R x × σ)) (s : σ) (p : Prog Q R α) (a : α) : Prop :=
  ∀ (δ : Type) (F : δ → σ → ℝ≥0∞), Yields (Hop.val H F · s) p a
theorem val_serve (H : (y : Q') → τ → PMF (R' y × τ)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (F) (s t) :
    Hop.val H F (p.serve h s) t = Hop.val (fun x (u : σ × τ) => (lawWith H (h x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2))
      (fun a u => F (a, u.1) u.2) p (s, t) := by
  induction p generalizing s t with
  | ret a => exact (val_pure ..).trans (val_pure _ (fun a (u : σ × τ) => F (a, u.1) u.2) a (s, t)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s t)).trans (val_draw ..).symm)
  | ask x k ih =>
    refine (val_bind ..).trans (Eq.trans ?_ ((val_ask ..).trans (Hyb.avg_map ..)).symm)
    exact congrArg _ (funext fun r => ih _ _ _)
theorem law_fixed {Z : Type} {V : Z → Type} {H : (x : Q) → σ → PMF (R x × σ)} {r : (z : Z) → Prog Q R (V z)} {g : (z : Z) → V z}
    (h : ∀ z s, lawWith H (r z) s = .pure (g z, s)) (p : Prog Z V β) (fin : β → σ → ℝ≥0∞) (s : σ) :
    Hop.val H fin (p.via r) s = avg (fixed g p) fun b => fin b s := by
  induction p with
  | ret a => exact (val_pure ..).trans (avg_pure a fun b => fin b s).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext ih)).trans (Hyb.avg_bind' ..).symm)
  | ask z k ih => exact (val_bind ..).trans ((congrArg (avg · _) (h z s)).trans ((avg_pure ..).trans (ih _)))

/-! ## The tables, and the states -/
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Caps}
/-- The tables of the game below, with its keys, its shares, the cap H on lists and the streams that were read. -/
structure Low (C : Caps) (S : Two.Up.Setup E) where
  (R : Rosters S) (N : Wide.Links S) (ora : (z : Ora (seals C E)) → z.Ans) (spot : Place → Pads)
  (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point S) (keys : Up.Keys E) (store : Wide.Store S)
  (H : ℕ) (reads : List (Unit × Keyed' × Offsets.Cell 128))
/-- The parts of the state below that change. -/
structure Floor (C : Caps) (S : Two.Up.Setup E) where
  (mem : Wide.Memory S) (inputs : List (Wide.Input S)) (lots : Lots C E) (drawn : Tab Up.Draws.Ans)
namespace Low
variable (G : Low C S)
abbrev top (z : Sign.Top) : z.Ans E := G.ora (.inl z)
abbrev lot (st : Stem) (s : Seed) : Dig × Dig × Rounded := G.ora (.inr (st, s))
abbrev T : Table E := added G.keys.table G.store.1.e
def cells : (z : Beside C E) → z.Ans C | .inl z => G.ora z | .inr c => G.spot c
def ops := ((streams' S true).fix G.stream).under (Two.Whole.store C G.R G.N G.H (fun (a : Output) _ _ => a) forging) G.cells
/-- The games below the layer, at the tables of G. -/
def beneath := G.ops.under (Reductions.control G.R G.N C Output) fun e => e.elim
def mid (w : Floor C S) : G.ops.σ := (((G.keys, G.store, w.inputs), w.lots, w.drawn), G.reads)
def up (w : Floor C S) : G.beneath.σ := ((G.keys.table, w.mem), G.mid w)
/-- The mean of F after the call x from the state w. -/
def ask (x : Wide.Call C S) (F : x.Reply → G.beneath.σ → ℝ≥0∞) (w : Floor C S) : ℝ≥0∞ :=
  avg (G.beneath.host x (G.up w)) fun r => F r.1 r.2
abbrev Inner (C : Caps) (E : Two.Sign.Engine) := (Lots C E × Tab Up.Draws.Ans) × List (Unit × Keyed' × Offsets.Cell 128)
def base := Up.beside G.cells ((streams' S true).fix G.stream).host
/-- The host of the steps on secrets. -/
def inner (y : Commit.Call (seals C E) ⊕ Wide.Private) (u : Inner C E) :
    PMF (Two (Commit.Call.Reply _) (Wide.Private.Ans S) y × Inner C E) :=
  (lawWith G.base (serving' y u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
def above : (y : Wide.Op C S ⊕ Empty) → G.ops.σ → PMF (Two Wide.Op.Reply Nothing y × G.ops.σ) :=
  Up.beside (fun e => e.elim) G.ops.host
variable {G} {w : Floor C S}
theorem val_request (x : Wide.Call C S) (F) : G.ask x F w = Hop.val G.above (fun r o => F r.1 ((G.keys.table, r.2), o))
      (Wide.answer G.R G.N (added G.keys.table (w.mem.e.getD 0)) x w.mem) (G.mid w) :=
  (avg_under ..).trans (val_map ..)
theorem val_op (x : Wide.Op C S) (F) : Hop.val G.above F (Wide.op x) (G.mid w) =
    Hop.val G.inner (fun r u => F r.1 (((G.keys, r.2), u.1), u.2))
      (Wide.sending G.R G.N G.keys.table x (G.store, w.inputs)) ((w.lots, w.drawn), G.reads) :=
  (val_call G.above (Sum.inl x) ..).trans ((avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans (val_map ..))))

/-! ## Calls of the inner host -/
variable {u : Inner C E}
theorem val_seal (x : Commit.Call (seals C E)) (F) : Hop.val G.inner F (Wide.sealing x) u =
    avg (fixed G.ora (realHost _ x u.1.1)) fun r => F r.1 ((r.2, u.1.2), u.2) :=
  (val_call G.inner (Sum.inl x) ..).trans ((Hyb.avg_map ..).trans ((val_map G.base
    (fun (r : x.Reply × Lots C E × Tab Up.Draws.Ans) t => F r.1 (r.2, t)) _ _ _).trans
      (law_fixed (H := G.base) (r := fun z => call (Sum.inr (Sum.inl z))) (g := G.ora) (fun _ _ => PMF.pure_bind ..) ..)))
theorem gives_seal {x : Commit.Call (seals C E)} {y} (h : fixed G.ora (realHost _ x u.1.1) = .pure (y, u.1.1)) :
    Gives G.inner u (Wide.sealing x) y := fun _ _ k => by
  show Hop.val _ _ _ _ = _; rw [val_bind, val_seal, h, avg_pure]
theorem gives_top (z : Sign.Top) : Gives G.inner u (Wide.sealing (.ora (.inl z))) (G.top z) := gives_seal rfl
theorem val_lot {h : Handle (seals C E)} {st : Stem} (new : u.1.1 h = .new) (kind : st.kind = h.1) (x) (F) :
    Hop.val G.inner F (Wide.sealing (.lot h st x)) u = avg (unif Seed) fun seed =>
      F (some ((G.lot st seed).1, x.map ((G.lot st seed).2 + ·))) ((setAt u.1.1 h (.sealed seed), u.1.2), u.2) := by
  rw [val_seal, realHost, new]
  simp only [if_pos kind, update_eq]
  exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun seed => avg_pure ..))
theorem val_opens {h : Handle (seals C E)} {seed} (e : u.1.1 h = .sealed seed) (F) :
    Hop.val G.inner F (Wide.sealing (.opens h)) u = F (some seed) ((setAt u.1.1 h .opened, u.1.2), u.2) := by
  rw [val_seal, realHost, e]
  simp only [update_eq]
  exact avg_pure ..
theorem val_memo (c : Draws) (F) : Hop.val G.inner F (call (Sum.inr (Sum.inl c))) u =
    Hop.val G.base (fun r t => F r.1 ((u.1.1, r.2), t)) (memo Draws.dist c u.1.2) u.2 :=
  (val_call G.inner (Sum.inr (Sum.inl c)) ..).trans ((Hyb.avg_map ..).trans
    (val_map G.base (fun (r : c.Ans × Lots C E × Tab Up.Draws.Ans) t => F r.1 (r.2, t)) _ _ _))
theorem val_new {c : Draws} {l T n} (e : T c = none) (F) : Hop.val G.inner F (call (Sum.inr (Sum.inl c))) ((l, T), n) =
    avg c.dist fun d => F d ((l, setAt T c (some d)), n) := by
  rw [val_memo]; simp only [memo, e]; exact (val_map ..).trans (val_sample ..)
theorem gives_old {c : Draws} {d l T n} (e : T c = some d) : Gives G.inner ((l, T), n) (call (Sum.inr (Sum.inl c))) d := fun _ _ k => by
  show Hop.val _ _ _ _ = _; rw [val_bind, val_memo]; simp only [memo, e]; exact val_pure ..
theorem gives_spot (c : Place) : Gives G.inner u (call (Sum.inr (Sum.inr (Sum.inl c)))) (G.spot c) := fun _ _ k => by
  show Hop.val _ _ _ _ = _
  rw [val_bind]
  refine (val_call G.inner (Sum.inr (Sum.inr (Sum.inl c))) ..).trans ((Hyb.avg_map ..).trans ?_)
  exact (val_map G.base (fun (r : Pads × Lots C E × Tab Up.Draws.Ans) t => Hop.val _ _ (k r.1) (r.2, t)) _ _ _).trans
    ((val_call G.base (Sum.inr (Sum.inr c)) ..).trans (avg_pure ..))
/-- The pad of party j among the honest parties of an input. -/
def among (G : Low C S) (x : Wide.Input S) (j : Party) : Pads := ∑ k, signed j k
  (if j ∈ x.hon G.R ∧ k ∈ (x.hon G.R).erase j then G.spot (x.spot G.N, min j k, max j k) else 0)
theorem gives_among (x : Wide.Input S) (j : Party) : Gives G.inner u (Up.among (fun c => call (Sum.inr (Sum.inr (Sum.inl c))))
    (x.spot G.N) (x.hon G.R) j) (G.among x j) := fun _ _ => .map _ (.each fun k => by
  by_cases m : j ∈ x.hon G.R ∧ k ∈ (x.hon G.R).erase j
  · rw [if_pos m, if_pos m]; exact gives_spot _ _ _
  · rw [if_neg m, if_neg m]; exact .pure _)

/-! ## Calls of oracles and tests -/
theorem gives_op {x : Wide.Op C S} {y} (h : Gives G.inner ((w.lots, w.drawn), G.reads) (Wide.sending G.R G.N
    G.keys.table x (G.store, w.inputs)) (y, G.store, w.inputs)) : Gives G.above (G.mid w) (Wide.op x) y :=
  fun _ _ k => by show Hop.val _ _ _ _ = _; rw [val_bind, val_op, val_yields (h _ _)]; rfl
theorem gives_asking (z : Sign.Top) : Gives G.above (G.mid w) (Wide.asking z) (G.top z) :=
  gives_op fun _ _ => (gives_top z _ _).map _
/-- The streams under the listed seeds, if each gives its commitment. -/
def opening (G : Low C S) (P : Finset Party) (st : Party → Stem) (L : Listed Dig) (x : Listed Seed) : Option (Party → Dig × Rounded) :=
  if ∀ k ∈ P, (G.lot (st k) ((x k).getD 0)).1 = (L k).getD 0 then
    some fun k => if k ∈ P then (G.lot (st k) ((x k).getD 0)).2 else 0 else none
theorem gives_tested (P st L x) : Gives G.above (G.mid w) (Wide.tested P st L x) (G.opening P st L x) := fun _ F => by
  have := Yields.map (ev := (Hop.val G.above F · (G.mid w)))
    (fun y : Party → Option (Dig × Rounded) => if ∀ k ∈ P, (y k).isSome then some fun k => (y k).getD 0 else none)
    (.each (w := fun k => if k ∈ P then passes (S := seals C E) ((L k).getD 0) (G.lot (st k) ((x k).getD 0)) else none)
      (f := fun k => if k ∈ P then Wide.op (.test (st k) ((L k).getD 0) ((x k).getD 0)) else pure none) fun k => by
      split_ifs; exacts [gives_op (fun _ _ => (gives_seal rfl _ _).map _) _ _, .pure _])
  refine (?_ : _ = G.opening P st L x) ▸ this
  by_cases a : ∀ k ∈ P, (G.lot (st k) ((x k).getD 0)).1 = (L k).getD 0
  · rw [opening, if_pos a, if_pos fun k m => by simp [m, passes, a k m]]
    congr 1; funext k
    by_cases m : k ∈ P <;> simp [m, passes, a k]
  · rw [opening, if_neg a, if_neg fun b => a fun k m => by simpa [m, passes] using b k m]
end Low
end Graupel.Mirror
