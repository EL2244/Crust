import RangeKeys.Proof.Plan
import Common.Hops.Proof.On
/-! # The run of the common frame, written out -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Q' Z σ I' α' α : Type} {R' : Q' → Type} {V : Z → Type}

/-- Identity keys, then the adversary under the steps: its output, the keys, the last state and the state of `meet`. -/
def middle (h : Bytes → Under R' V Out) (start : σ) (meet : Meet G R' V σ) (𝒜 : Adversary G) (a : Rho × Mat) :
    Under R' V (Keys G × (Forgery G × State G) × σ) := do
  let k ← each G.N fun _ => G.Γ.keygen.via h
  ((fun j => (k j).1), ·) <$> ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).serve (meetAll h meet a.2 k) start
theorem around_code (ν : (z : Z) → PMF (V z)) (src : I' → Under R' V (Rho × Mat)) (h : Bytes → Under R' V Out) (start : σ)
    (meet : Meet G R' V σ) (last : Rho × Mat → Keys G → Forgery G → State G → Under R' V α') (𝒜 : Adversary G) (i : I') :
    let L := around ν src h start meet last
    (L.first i >>= fun y => (𝒜 y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2) =
      src i >>= fun a => middle h start meet 𝒜 a >>= fun r => last a r.1 r.2.1.1 r.2.1.2 := by
  intro L
  have key (c : (Rho × Mat) × Pairs G) (p : Prog (Move G) Move.Reply (Forgery G)) (u : State G × σ) :
      p.serve L.host (c, u) = (fun r => (r.1, c, r.2)) <$> p.serve (Law.nest (host c.1) (meetAll h meet c.1.2 c.2)) u :=
    (serve_abs (fun u => (c, u)) (fun _ _ => rfl) p u).symm
  refine (Law.bind_assoc ..).trans (congrArg (src i).bind (funext fun a => ?_))
  refine (Law.bind_assoc ..).trans (Eq.trans (congrArg (Prog.bind _) (funext fun k => ?_)) (Law.bind_assoc ..).symm)
  refine (congrArg (Prog.bind · _) (key (a, k) _ (.empty, start))).trans ((Law.map_bind ..).trans ?_)
  refine Eq.trans ?_ (Law.map_bind ..).symm
  rw [serve_serve_pair]
  refine Eq.trans ?_ (Law.map_bind _ _ _).symm
  rfl
theorem around_run (ν : (z : Z) → PMF (V z)) (src : I' → Under R' V (Rho × Mat)) (h : Bytes → Under R' V Out) (start : σ)
    (meet : Meet G R' V σ) (last : Rho × Mat → Keys G → Forgery G → State G → Under R' V α') (𝒜 : Adversary G) (i : I') :
    (around ν src h start meet last).run 𝒜 i =
      aside ν (src i >>= fun a => middle h start meet 𝒜 a >>= fun r => last a r.1 r.2.1.1 r.2.1.2) :=
  congrArg (aside ν) (around_code ν src h start meet last 𝒜 i)
/-- The probability of a win in a game of this frame. -/
theorem judged_chance (ν : (z : Z) → PMF (V z)) (h : Bytes → Under Nothing V Out) (start : σ) (meet : Meet G Nothing V σ)
    (b : Bool) (𝒜 : Adversary G) : Game.chance (judged ν h start meet b) 𝒜 =
      (lazy ν (raise (sample (unif (Rho × Mat)) >>= fun a => middle h start meet 𝒜 a >>= fun r =>
        (fun x => decide (Core b a r.2.1.1 x r.2.1.2)) <$> (facts a r.1 r.2.1.1).via h)) (fun _ => none) true).toReal := by
  rw [Game.chance, odds, judged, around_run, fixed_aside]
/-- The last state of the steps meets the invariant. -/
theorem middle_inv (h : Bytes → Under R' V Out) (start : σ) (meet : Meet G R' V σ) (𝒜 : Adversary G) (a : Rho × Mat) :
    Leaves (fun r => Inv a r.2.1.2) (middle h start meet 𝒜 a) :=
  leaves_any _ fun _ => RangeKeys.leaves_bind (leaves_serve (leaves_serve_inv (I := Inv a)
    (fun x _ h => leaves_mono (host_inv x h) fun _ => And.left) _ inv_empty) _ _) fun _ h => h
end RangeKeys
