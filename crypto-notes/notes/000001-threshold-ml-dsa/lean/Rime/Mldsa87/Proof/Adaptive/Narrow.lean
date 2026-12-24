import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.Adaptive.Event
import Rime.Mldsa87.Proof.Adaptive.NarrowSpec
import Rime.Mldsa87.Proof.Game.Face
import Rime.Mldsa87.Proof.Game.MovePass
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Narrow
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β γ δ : Type}

theorem map_map {Q : Type} {R : Q → Type} (f : γ → δ) (g : β → γ) (p : Prog Q R β) : f <$> (g <$> p) = (fun a => f (g a)) <$> p :=
  Law.bind_assoc ..
theorem via_each {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) {n : ℕ} (p : Fin n → Prog Q R β) :
    (each n p).via g = each n fun i => (p i).via g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih]; rfl

theorem judged_route (Φ Φ' : Face (signer ρ W)) (r : (z : Φ.Z) → Prog Φ'.Z Φ'.V (Φ.V z))
    (keep : ∀ p : Prog Φ.Z Φ.V Bool, lazy Φ'.ν (p.via r) (fun _ => none) = lazy Φ.ν p fun _ => none)
    (text : ∀ z, (Φ.text z).via r = Φ'.text z) (e : Φ.O → Φ'.O) (back : (o : Φ.O) → Φ'.Rep (e o) → Φ.Rep o)
    (shown : ∀ o, (Φ.shown o).via r = back o <$> Φ'.shown (e o)) (x : Tests) (E) (A : Player Φ (Output ρ W)) :
    (judged Φ x E).chance A = (judged Φ' x E).chance (seenBy e back A) := by
  have code {β : Type} (p : X (signer ρ W) β) : (p.via Φ.text).via r = p.via Φ'.text :=
    (Small.via_via ..).trans (congrArg (p.via ·) (funext text))
  have step : (fun y s => (host Φ x y s).via r) =
      fun y s => (fun a => (seenBack e back y a.1, a.2)) <$> host Φ' x (seenCall e y) s := by
    funext y s
    rcases y with o | y
    · show (((·, s) <$> Φ.shown o)).via r = (fun a => (back o a.1, a.2)) <$> ((·, s) <$> Φ'.shown (e o))
      rw [Hop.via_map, shown, map_map, map_map]
    · exact (code _).trans (Small.map_same _).symm
  unfold judged
  rw [← on_via r keep, chance_on, chance_on, step, code]
  simp only [play, seenBy, Small.serve_renamed, code]

variable (C : Whole.Coding (signer ρ W))
theorem whole_eq (x : Tests) (E) (A : Player (both C false) (Output ρ W)) :
    (judged (both C false) x E).chance A = (judged (both C true) x E).chance (wholeOf C A) :=
  judged_route (both C false) (both C true) (fun z => call z) (fun p => congrArg (lazy _ · _) (Small.via_call p))
    (fun z => Small.via_call ((both C true).text z)) id (mask C) (fun | .inl _ => rfl | .inr _ => rfl) x E A

theorem calls_named {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (e : Q → Q') (back : (x : Q) → R' (e x) → R x)
    {o : Q → Bool} {o' : Q' → Bool} (same : ∀ x, o' (e x) = o x) (p : Prog Q R α) :
    ∀ n, Law.Calls o p n → Law.Calls o' (p.via fun x => .ask (e x) fun r => .ret (back x r)) n := by
  induction p with
  | ret x => exact fun _ _ => trivial
  | draw l k ih => exact fun n c y hy => ih y n (c y hy)
  | ask x k ih =>
    intro n c
    show (o' (e x)).toNat ≤ n ∧ ∀ r, Law.Calls _ _ (n - (o' (e x)).toNat)
    rw [same]; exact ⟨c.1, fun r => ih _ _ (c.2 _)⟩
theorem keeps {O O' : Type} {Rep : O → Type} {Rep' : O' → Type} (e : O → O') (back : (o : O) → Rep' (e o) → Rep o)
    (A : Keys ρ W → Prog (O ⊕ Act ρ W) (Two Rep Act.Reply) α) : Keeps A (seenBy e back A) := by
  have same (y : O ⊕ Act ρ W) : (seenCall e y).isLeft = y.isLeft := by cases y <;> rfl
  have named : seenBy e back A = Moves.named (seenCall e) (seenBack e back) id A := funext fun vk => (id_map _).symm
  exact ⟨fun v hv => named ▸ Moves.named_bounds _ _ _ same A v hv, fun N hN => named ▸ Moves.named_sends _ _ _ same A N hN,
    fun q hq i => calls_named _ _ same (A i) q (hq i)⟩
theorem passes : Passes := fun _ _ C _ => keeps _ (mask C)

theorem via_expand {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → Prog Z' V' (V z))
    (read : Wide.Spot → Prog Z V Wide.Stream) (rho : Key) :
    (Wide.expandA read rho).via g = Wide.expandA (fun p => (read p).via g) rho := by
  unfold Wide.expandA
  rw [via_each]
  refine congrArg _ (funext fun r => ?_)
  rw [via_each]
  exact congrArg _ (funext fun s => Hop.via_map ..)
theorem calls_shown (z : Whole.Hash) : (byCalls C.L z).via (both C true).shown = Wide.bytes C z := by
  rcases z with y | rho
  · rfl
  · rw [byCalls, Wide.bytes]
    exact (via_expand (V := Seen C.L) (both C true).shown (fun p => .ask (.inl p) .ret) rho).trans
      (congrArg (Wide.expandA · rho) (funext fun p => show _ = Wide.shake p from rfl))
theorem whole_runs (z : Ora (signer ρ W)) : (text C z).via (both C true).shown = (both C true).text z :=
  (Small.via_via ..).trans (congrArg ((C.text z).via ·) (funext (calls_shown C)))
theorem both_steady (whole : Bool) : (both C whole).Steady := by
  refine ⟨?_, ?_, fun z => Small.drawless_via (Small.text_drawless _ z) (Small.bytes_drawless _)⟩
  · rintro (_ | z)
    · exact inferInstanceAs (Countable Wide.Stream)
    · exact Small.hash_countable _ z
  · rintro (_ | _) <;> exact fun _ => trivial
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Narrow
