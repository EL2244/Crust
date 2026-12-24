import Rime.Estimates.Repair.Proof.LongDigest.Gen
import Rime.Estimates.Repair.Proof.LongDigest.Spec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen.Toss
open scoped ENNReal
variable {G : Setting} {T : Signer G}
abbrev Low₀ (T : Signer G) := Ora T ⊕ Cell G
abbrev low (T : Signer G) : (z : Low₀ T) → PMF (Below T z) := laws Ora.law Cell.law
theorem countable_low (hc : ∀ x, Countable (T.A x)) (z : Low₀ T) : Countable (Below T z) := by
  rcases z with (x | _ | x | _) | x
  · cases x <;> try infer_instance
    all_goals (rename_i x; cases x <;> infer_instance)
  · infer_instance
  · exact hc x
  · infer_instance
  · cases x <;> try infer_instance
    all_goals first | (rename_i x; cases x <;> infer_instance) | (rename_i st _; cases st <;> infer_instance)

theorem take_glue (y : Dig) (v : Key) : B.take 64 (glue y v) = y := by
  funext i; have := i.2; simp [B.take, B.slice, glue, show i.val < 96 by omega]
theorem drop_glue (y : Dig) (v : Key) : B.drop 64 32 (glue y v) = v := by
  funext i; have := i.2; simp [B.drop, B.slice, glue, show 64 + i.val < 96 by omega]
theorem glue_parts (d : Coin) : glue (B.take 64 d) (B.drop 64 32 d) = d := by
  funext i; have := i.2
  by_cases h : i.val < 64
  · simp [B.take, B.slice, glue, h]
  · simp [B.drop, B.slice, glue, h, show 64 + (i.val - 64) = i.val by omega]
theorem xor_cancel {n : ℕ} (a m : B n) : xor (xor a m) m = a := by
  funext i; simp [xor]
theorem xor_cancel_left {n : ℕ} (a m : B n) : xor a (xor a m) = m := by
  funext i; simp [xor]

abbrev Tossed (G : Setting) := Key × Dig × (Party G → Key) × (Party G → Coin)
def start (y : Key × Dig × Mat) : Box' T := ⟨y.1, y.2.1, y.2.2, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none,
  fun _ _ => none, [], [], [], none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩
def ending (c : Win) (o : Option Dealt.Output) (s : Box' T) : Low T Bool := if s.won then pure true else if s.lost then pure false else
  match o, s.group with
  | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
  | _, _ => pure false
variable (C' : PieceSet G) (ld : Party G) (c : Win) (B : Caller T)
def run (lv : ℕ) (s : Box' T) : Low T Bool := (B ()).serve (answer C' ld lv) s >>= fun r => ending c r.1 r.2
theorem chance_boxed (lv : ℕ) : (boxed C' ld lv T c).chance B =
    (avg (unif (Key × Dig × Mat)) fun y => pr (low T) (run C' ld c B lv (start y))).toReal := by
  refine (chance_on ..).trans (congrArg _ ?_)
  refine (bind_true _ _).trans (congrArg _ (funext fun y => rfl))

def quiet : Low₀ T → Prop
  | .inl (.a _) | .inl (.h (.coin ..)) | .inl (.h (.rho ..)) | .inr (.rho ..) | .inr (.toss ..) => False | _ => True
def framed : Op T → Prop | .pub _ | .toss .. | .seen _ => False | _ => True
abbrev reset (y : Key × Dig × Mat) (t : Option (Tossed G)) (s : Box' T) : Box' T :=
  { s with rho₀ := y.1, sid₀ := y.2.1, A₀ := y.2.2, toss := t }
def Kept (x : Op T) (s s' : Box' T) : Prop := s'.toss = s.toss ∧ match x with
  | .make _ _ p _ => s'.pid = some p ∧ ∀ q ∈ s.pid, q = p
  | _ => s'.pid = s.pid ∧ s'.mine = s.mine
def ok (t : Option (Tossed G)) : Low₀ T → Prop | .inr (.rho ..) => t.isSome | _ => True

def formed : (z : Low₀ T) → Prog (Masks G ⊕ Low₀ T) (Two Masks.Ans (Below T)) (Below T z)
  | .inl (.h (.coin p j k)) => if Honest j then call (Sum.inr (Sum.inl (Ora.h (.coin p j k)))) else
      .ask (.inl (.inl (p, j, k))) fun y => .ask (.inl (.inr ((), y))) fun m => .ret (glue y (xor k m))
  | z => call (Sum.inr z)
variable (f : (z : Masks G) → z.Ans) (y : Key × Dig × Mat)
def formOf (x : Point G) : Coin := glue (f (.inl x)) (xor x.2.2 (f (.inr ((), f (.inl x)))))
def opening (cs : Party G → Key) (ds : Party G → Coin) (j : Party G) : Key :=
  if Honest j then cs j else xor ((ds j).drop 64 32) (f (.inr ((), (ds j).take 64)))
def listed (t : Tossed G) : Place G := (t.2.1, update (opening f t.2.2.1 t.2.2.2) G.W.h 0)
def held : (z : Low₀ T) → Low T (Below T z)
  | .inl (.h (.coin p j k)) => if Honest j then base (.h (.coin p j k)) else pure (formOf f (p, j, k))
  | z => call z
theorem formed_pin (z : Low₀ T) : (formed z).via (pin f) = held f z := by
  rcases z with (x | _ | _ | _) | _ <;> try rfl
  cases x <;> try rfl
  simp only [formed, held]; split <;> rfl

abbrev Far (T : Signer G) : (Bool × Place G) ⊕ Low₀ T → Type := Two (fun _ => Key × Dig) (Below T)
abbrev far (T : Signer G) : (z : (Bool × Place G) ⊕ Low₀ T) → PMF (Far T z) := laws (fun _ => unif _) (low T)
def route (t : Option (Tossed G)) : (z : Low₀ T) → Prog _ (Far T) (Below T z)
  | .inl (.h (.coin p j k)) => if Honest j then call (Sum.inr (Sum.inl (Ora.h (.coin p j k)))) else pure (formOf f (p, j, k))
  | .inl (.h (.rho V k)) => call (Sum.inl (false, V, k))
  | .inl (.a rho) => if rho = y.1 then pure y.2.2 else call (Sum.inr (Sum.inl (Ora.a rho)))
  | .inr (.rho V k) => if t.map (listed f) = some (V, k) then pure (y.1, y.2.1) else call (Sum.inl (true, V, k))
  | z => call (Sum.inr z)
def routed (s : Box' T) : Prog _ (Far T) Bool :=
  (B ()).serve (fun x s => (answer C' ld 10 x s).via (route f y s.toss)) s >>= fun r => (ending c r.1 r.2).via (route f y r.2.toss)
def settle : (z : Spot G ⊕ Low₀ T) → Prog _ (Far T) (Two Spot.Ans (Below T) z)
  | .inl (.inl m) => pure (f m) | .inl (.inr a) => call (Sum.inl a) | .inr z => call (Sum.inr z)
abbrev nested (C' : PieceSet G) (ld : Party G) := Law.nest (host (T := T)) (Hop.under Spot.Ans (answer C' ld 11))
def layered : Prog (Spot G ⊕ Low₀ T) (Two Spot.Ans (Below T)) Bool :=
  (B ()).serve (nested C' ld) ((0, none), start y) >>= fun r => second (ending c r.1 r.2.2)
theorem chance_layered : (boxed C' ld 11 T c).chance ((digest T).run B) =
    (pr (laws (digest T).ν (low T)) (.draw (unif (Key × Dig × Mat)) (layered C' ld c B))).toReal :=
  (comp_on ..).trans ((chance_on ..).trans rfl)
end Rime.Estimates.Repair.Still.Keygen.Cd
