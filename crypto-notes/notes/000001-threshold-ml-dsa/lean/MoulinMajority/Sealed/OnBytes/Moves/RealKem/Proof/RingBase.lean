import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Spread
import MoulinMajority.Sealed.OnBytes.Moves.Proof.TablesHalvesNamed
/-! # The solver over the game of the KEM, as one host at fixed seeds -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} (K : MoulinMajority.Kem)

abbrev RingAt (G : Setup) := (Oracle G ⊕ Own G) ⊕ Empty
abbrev RingAns (G : Setup) : RingAt G → Type := Two (Two (Oracle.Ans G) Own.Ans) Nothing
abbrev ringLaw (G : Setup) : (z : RingAt G) → PMF (RingAns G z) := laws (laws (Oracle.law G) Own.law) fun e => e.elim
abbrev Rings (G : Setup) := Prog (RingAt G) (RingAns G)
abbrev Ringed (G : Setup) := Held G × KemState G
abbrev below (m : ℕ) (own : Bool) := Hop.under (Z := Empty) (V := Nothing) (Two (Oracle.Ans G) (Own.Ans (G := G))) (KemCall.answer (kit K G m) true fun _ => own)
def ringHost (named : Bool) (m : ℕ) (own : Bool) : (z : Prim G) → Ringed G → Rings G (z.Ans × Ringed G) := Law.nest (servingHost K named) (below K m own)
/-- The seeds of honest machines from a, and those of corrupt ones from b. -/
def mixed (a b : Party G → Dig) : Party G → Dig := fun j => if j ∈ G.corrupt then b j else a j
theorem avg_mixed (F : (Party G → Dig) → ℝ≥0∞) :
    avg (unif (Party G → Dig)) (fun a => avg (unif (Party G → Dig)) fun b => F (mixed a b)) = avg (unif (Party G → Dig)) F := by
  let e : (Party G → Dig) × (Party G → Dig) ≃ (Party G → Dig) × (Party G → Dig) := Function.Involutive.toPerm (fun y => (mixed y.1 y.2, mixed y.2 y.1)) fun y =>
    Prod.ext (funext fun j => by by_cases c : j ∈ G.corrupt <;> simp [mixed, c]) (funext fun j => by by_cases c : j ∈ G.corrupt <;> simp [mixed, c])
  have h (φ : (Party G → Dig) × (Party G → Dig) → ℝ≥0∞) := Shared.Gauss.Tool.Hyb.avg_prod φ
  refine (h fun y => F (mixed y.1 y.2)).symm.trans (Eq.trans ?_ ((h fun y => F y.1).trans (congrArg _ (funext fun a => avg_const _ (F a)))))
  simp only [avg, unif, PMF.uniformOfFintype_apply]
  exact e.tsum_eq fun y => _ * F y.1
theorem ring_eq (named m own) (C : View G → Prims G Bool) : (ring K G m own).chance ((serving K G named).run C) =
    (avg (unif (Party G → Dig)) fun a => avg (unif (Party G → Dig)) fun b => lazy (ringLaw G)
      ((C (view K (mixed a b))).serve (ringHost K named m own) ({ spare := 0, seed := b }, a, []) >>= fun r => pure r.1) (fun _ => none) true).toReal := by
  rw [ring, KemHyb.hybrid, comp_on, chance_on]
  refine congrArg ENNReal.toReal ((lazy_drawn _ _ _).trans (congrArg _ (funext fun a => (lazy_drawn _ _ _).trans (congrArg _ (funext fun b => ?_)))))
  have e : view K (mixed a b) = (fun j => if j ∈ G.corrupt then publicKeys K b j else (K.gen (a j)).1, masked b) :=
    Prod.ext (funext fun j => by by_cases c : j ∈ G.corrupt <;> simp [view, publicKeys, mixed, c]) (funext fun j => by by_cases c : j ∈ G.corrupt <;> simp [view, masked, mixed, c])
  rw [e]; rfl
/-- The secret that the solver gets for the ciphertext c to j. -/
def secretAt (s : Ringed G) (j : Party G) (c : Ct) : Short := if j ∈ G.corrupt then decaps K (s.1.seed j) c else fun n =>
  (((s.2.2.find? fun y => y.1 = j ∧ y.2.1 = List.ofFn c).map (·.2.2)).getD (List.ofFn (decaps K (s.2.1 j) c))).getD n 0
variable {m : ℕ} {own : Bool}
theorem serve_secret (s : Ringed G) (j c) (f : Short → Solving G α) :
    (s.1.secret K j c >>= f).serve (below K m own) s.2 = (f (secretAt K s j c)).serve (below K m own) s.2 := by
  unfold Held.secret secretAt; split_ifs
  · rfl
  · show (f fun n : Fin 32 => List.getD (Option.getD (Option.map (fun y : Party G × Bytes × Bytes => y.2.2) (Option.filter (fun _ => true)
      (List.find? (fun y : Party G × Bytes × Bytes => decide (y.1 = j ∧ y.2.1 = List.ofFn c)) s.2.2))) _) n 0).serve _ s.2 = _
    rw [show ∀ o : Option (Party G × Bytes × Bytes), o.filter (fun _ => true) = o from fun o => by cases o <;> rfl]; rfl
def ringAsk (z : Oracle G) : Rings G (Oracle.Ans G z) := .ask (.inl (.inl z)) .ret
def ringOwn (z : Own G) : Rings G z.Ans := .ask (.inl (.inr z)) .ret
def ringAt (k : Dig) (h : Option (Handle G)) (R : Finset (Party G)) (u : Locked G) : Rings G u.Ans :=
  u.read (fun x => ringAsk (.inl (.inr x))) (fun x => ringAsk (.inr x)) k h R
def ringHalf (s : Ringed G) (a b : Party G) (h : Handle G) : Rings G Dig := ringAsk (.inr (.half (secretAt K s b (h.from a b)) a b h))
variable {named : Bool} (s : Ringed G)
theorem ring_half (a b h) : ringHost K named m own (.half a b h) s = (·, s) <$> ringHalf K s a b h := by
  show _ <$> Prog.serve _ (s.1.secret K b _ >>= _) s.2 = _
  rw [serve_secret]; rfl
theorem ring_open (h u R) : ringHost K false m own (.eval (some h) u R) s = (·, s) <$> (do
    let a ← ringHalf K s u.pair.1 u.pair.2 h; let b ← ringHalf K s u.pair.2 u.pair.1 h; ringAt (fun n => a n ^^^ b n) (some h) R u) := by
  show _ <$> Prog.serve _ (s.1.key K false u.pair.1 u.pair.2 (some h) >>= _) s.2 = _
  rw [Held.key, if_neg fun c => Bool.false_ne_true c.1, LawfulMonad.bind_assoc, serve_secret]
  refine congrArg (Prog.ask _) (funext fun a => ?_)
  show _ <$> Prog.serve _ ((s.1.secret K _ _ >>= _) >>= _) s.2 = _
  rw [LawfulMonad.bind_assoc, serve_secret]; rcases u with (_ | _ | _) | _ <;> rfl
theorem ring_named (h u R) : ringHost K true m own (.eval (some h) u R) s = (·, s) <$> (do ringAt (← ringOwn (.key (some h) u.pair)) (some h) R u) := by
  rcases u with (_ | _ | _) | _ <;> rfl
theorem ring_spare (u R) : ringHost K named m own (.eval none u R) s = (·, s) <$> (do ringAt (← ringOwn (.key none u.pair)) none R u) := by
  rcases u with (_ | _ | _) | _ <;> rfl
theorem ring_again {i u t j c} (e : s.1.sent.lookup (i, u, t, j) = some c) : ringHost K named m own (.send i u t j) s = pure (c, s) := by
  show _ <$> Prog.serve _ (Held.serve K named i (.send u t j) s.1) s.2 = _
  rw [Held.serve, e]; rfl
def Ringed.sent (x : Party G × Source × Deal G × Party G) (c : Ct) (l : List (Party G × Bytes × Bytes)) : Ringed G :=
  ({ s.1 with sent := (x, c) :: s.1.sent }, s.2.1, s.2.2 ++ l)
theorem ring_corrupt {i u t j} (e : s.1.sent.lookup (i, u, t, j) = none) (c : j ∈ G.corrupt) : ringHost K named m own (.send i u t j) s =
    .draw (unif Short) fun y => .ret ((encaps K (K.gen (s.1.seed j)).1 y).1, s.sent (i, u, t, j) (encaps K (K.gen (s.1.seed j)).1 y).1 []) := by
  show _ <$> Prog.serve _ (Held.serve K named i (.send u t j) s.1) s.2 = _
  rw [Held.serve, e]; dsimp only; rw [if_pos c]; simp only [Ringed.sent, List.append_nil]; rfl
theorem ring_challenge {i u t j} (e : s.1.sent.lookup (i, u, t, j) = none) (c : j ∉ G.corrupt) (l : s.2.2.length < m) : ringHost K named m own (.send i u t j) s =
    .draw (unif (Short × Short)) fun y => let z := K.enc (K.gen (s.2.1 j)).1 y.1
      .ret (asCt z.1, s.sent (i, u, t, j) (asCt z.1) [(j, z.1, List.ofFn (if own then z.2 else y.2))]) := by
  show _ <$> Prog.serve _ (Held.serve K named i (.send u t j) s.1) s.2 = _
  rw [Held.serve, e]; dsimp only; rw [if_neg c]
  show _ <$> (second (KemCall.answer (kit K G m) true (fun _ => own) (.enc j) s.2) >>= _) = _
  rw [KemCall.answer, if_pos ⟨l, rfl⟩]; rfl
end MoulinMajority.Sealed.OnBytes.Moves.RealKem
