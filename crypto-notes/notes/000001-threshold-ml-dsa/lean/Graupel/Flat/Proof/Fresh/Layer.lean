import Graupel.Flat.Proof.Fresh.Code
import Graupel.LockHides.Proof.Layer
import Graupel.Proof.Signer.WCSetBase
import Graupel.Proof.Gauss.Core.CallNear
import Common.OracleGames.Proof.WholeTop
/-! # Flat Graupel: the attempts over the game that redraws values of H -/
noncomputable section
namespace Graupel.Flat.Signer.Anew
open Classical Function Common Common.Hop
open Common.Hop.Redraw (write)
open Graupel.Proof.Sign (Caps Cover Held values Yields)
open Graupel.Lock (with_bind with_map with_pure with_sample with_call)
variable {α δ : Type} (C : Caps)
attribute [local irreducible] bestOffset offsetPoint firstGood

abbrev Boxed := Redraw.Call Bytes Try
abbrev Below := Boxed ⊕ Inner
abbrev Below.Ans : Below → Type := Two (Redraw.Call.Reply Out) Inner.Ans
def asking : (z : Inner) → Prog Below Below.Ans z.Ans
  | .inl (.H y) => call (Sum.inl (Redraw.Call.ask y))
  | z => call (Sum.inr z)
def askH (y : Bytes) : Prog Below Below.Ans Out := asking (.inl (.H y))
/-- The ranked points of the drawn key, with the data. -/
def listed (P : Given) (μ : Bytes) (W : Rounded) (p : PMF Try) : PMF (List Bytes × Try) :=
  p.map fun d => ((List.finRange 16).map (points P μ W d.gk), d)
def setAt (p : PMF (List Bytes × Try)) (d : Try) : Prog Below Below.Ans Try :=
  (fun z : Option (List Bytes × Try) => z.elim d Prod.snd) <$> call (Sum.inl (Redraw.Call.set p))
def after (k : Holder) (μ : Bytes) (W : Rounded) (d : Try) : Prog Below Below.Ans (GateKey × Slot Try × Unit) :=
  (fun h => (d.gk, sure { d with μ := μ, W := W, held := h }, ())) <$>
    (each 16 (fun j => askH (points k.toGiven μ W d.gk j)) >>= picked k askH { d with μ := μ, W := W })
/-- The steps in which the game below draws the data at the opening, and may set new values at the ranked points. -/
def boxing (k : Holder) : Code Below.Ans Inner.Ans PlainBlock (Fin 8) (Fin 8 → Seed) (Slot Try) Unit where
  ora z s := (·, s) <$> asking z
  hash _ := askH
  more := fresh C fun _ => Rejection.idealBlock
  fixes x b _ := sample (ahead k.toGiven x b)
  opens d μ W _ := setAt (listed k.toGiven μ W d.2) d.1 >>= after k μ W
  tells d r _ := Option.map (fun y => (y.1, sure y.2)) <$> telling (repicked k askH) d.1 r
  closes x d s := (digits C k x d.1 s).via asking
  frees x d := Released x d.1
def toRedraw (k : Holder) : Layer Given InReply Output Unit (Redraw.Call.Reply (X := Bytes) (S := Try) Out) Bool where
  σ := Tries PlainBlock (Slot Try) × Unit
  Z := Inner
  V := Inner.Ans
  ν := Inner.dist
  first _ := pure (k.toGiven, .start, ())
  host := (boxing C k).serve C k.pk
  last := (boxing C k).forges k.pk

abbrev Both := Inner ⊕ Bytes
abbrev Both.Ans : Both → Type := Two Inner.Ans fun _ => Out
abbrev Tables := (z : Both) → z.Ans
def place : Inner → Both | .inl (.H y) => .inr y | z => .inl z
def back : (z : Inner) → (place z).Ans → z.Ans | .inl (.H _) => id | .inl (.last ..) => id | .inr _ => id
def merged (g : Tables) (z : Inner) : z.Ans := back z (g (place z))
variable (g : Tables) (new : Bool)
def low : (y : Below) → ℕ × Cover → PMF (y.Ans × ℕ × Cover)
  | .inr z, t => .pure (g (.inl z), t)
  | .inl (.ask y), t => .pure (seen (merged g) t.2 y, t)
  | .inl (.set p), t => if t.1 < C.tries ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal eKey then
      p.bind fun z => (unif (Fin z.1.length → Out)).map fun y => (some z, t.1 + 1, if new then write t.2 z.1 y else t.2)
    else .pure (none, t)
abbrev down (t : ℕ × Cover) (p : Prog Below Below.Ans α) : PMF (α × ℕ × Cover) := lawWith (low C g new) p t
theorem yields_ask (t z) : Yields (down (α := δ) C g new t) (asking z) (look (merged g) t.2 z) := fun k => by
  rcases z with (y | _) | _ <;> exact PMF.pure_bind ..
theorem yields_hash (t y) : Yields (down (α := δ) C g new t) (askH y) (seen (merged g) t.2 y) := yields_ask C g new t _
theorem down_of {t} {p : Prog Below Below.Ans α} {a} (h : Yields (down (α := α) C g new t) p a) :
    down C g new t p = .pure (a, t) := (congrArg _ (bind_pure p).symm).trans (h pure)
theorem unif_put (T : Cover) (c : Fin 16 → Bytes) (F : Cover → α) :
    (unif (Fin ((List.finRange 16).map c).length → Out)).map (fun v => F (write T ((List.finRange 16).map c) v)) =
      values.map fun o => F (T.put c o) := by
  have e := congrArg (PMF.map F) (Proof.Signer.W.Chain.SetAt.unif_write T c)
  rw [PMF.map_comp, PMF.map_comp] at e
  rw [values, ← Lock.unif_each]; exact e
theorem down_set {P : Given} {p : PMF Try} (room : Roomy P p) (μ W d) {n : ℕ} (h : n < C.tries) (T : Cover) :
    down C g new (n, T) (setAt (listed P μ W p) d) = p.bind fun d => values.map fun o =>
      (d, n + 1, if new then T.put (points P μ W d.gk) o else T) := by
  have room' (y) : ((listed P μ W p).map fun z => y ∈ z.1) True ≤ .ofReal eKey := by
    rw [← mean_ind_true, mean_map, listed, mean_map]
    simpa only [List.mem_map, List.mem_finRange, true_and] using room μ W y
  refine (with_map ..).trans ((congrArg _ ((with_call ..).trans (if_pos ⟨h, room'⟩))).trans ?_)
  simp only [PMF.map_bind, listed, PMF.bind_map, comp_def, PMF.map_comp]
  exact congrArg _ (funext fun d => unif_put T _ fun T' => (d, n + 1, if new then T' else T))
theorem down_after (t k μ W d) : down C g new t (after k μ W d) =
    .pure ((d.gk, sure (openedOf k μ W (seen (merged g) t.2) d), ()), t) :=
  down_of C g new (((Yields.each fun _ => yields_hash C g new t _).bind (yields_picked k (yields_hash C g new t) _ _)).map _)
/-- Code that does not read H runs on the private oracles. -/
theorem down_quiet (t) {p : Prog Inner Inner.Ans α} (h : Law.Calls isH p 0) :
    down C g new t (p.via asking) = (fixed (merged g) p).map (·, t) := by
  refine PMF.ext fun a => ?_
  induction p with
  | ret c => exact congrArg (· a) (PMF.pure_map (·, t) c).symm
  | draw q k ih =>
    refine Eq.trans ?_ (congrArg (· a) (PMF.map_bind ..).symm)
    refine (PMF.bind_apply ..).trans (Eq.trans (tsum_congr fun b => ?_) (PMF.bind_apply ..).symm)
    by_cases u : b ∈ q.support
    · exact congrArg _ (ih b (h b u))
    · rw [(PMF.apply_eq_zero_iff q b).2 u, zero_mul, zero_mul]
  | ask z k ih =>
    refine (congrArg (· a) (yields_ask C g new t z fun v => (k v).via asking)).trans ?_
    rcases z with (y | _) | _
    · cases h.1
    all_goals exact ih _ (h.2 _)

theorem fixed_route (p : Prog Inner Inner.Ans α) : fixed g (p.via fun z => back z <$> call (place z)) = fixed (merged g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem place_injective : Injective place := by
  rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl
theorem back_law (z : Inner) : (laws Inner.dist (fun _ : Bytes => unif Out) (place z)).map (back z) = Inner.dist z := by
  rcases z with (_ | _) | _ <;> exact PMF.map_id _
def box : (x : Boxed) → ℕ × Cover → Common.P (Redraw.Call.Reply Out x × ℕ × Cover) := Proof.Hops.Core.Anew.low C.tries eKey new
theorem fixed_under (p : Prog Below Below.Ans α) (t) : fixed g (p.serve (under Inner.Ans (box C new)) t) = down C g new t p := by
  refine (fixed_serve ..).trans (congrArg (lawWith · p t) (funext fun y => funext fun t => ?_))
  rcases y with (y | p) | z
  · simp only [under, box, Proof.Hops.Core.Anew.low, low, seen]
    cases t.2 y <;> rfl
  · simp only [under, box, Proof.Hops.Core.Anew.low, low]
    split_ifs <;> rfl
  · rfl
end Graupel.Flat.Signer.Anew
