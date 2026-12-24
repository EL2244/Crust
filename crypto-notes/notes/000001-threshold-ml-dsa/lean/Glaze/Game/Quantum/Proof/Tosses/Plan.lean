import Glaze.Game.Quantum.Statement.Tosses
import Glaze.Game.Quantum.Proof.Sessions.HopsTools
/-! # Tosses against calls in superposition: the games between the real host and the ideal one -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
variable {P : Plan} {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (σ : Source P V)

/-! ## The hosts -/
/-- Late commitments are uniform, and `G` is set to fit them at the opening. Nothing is written at totals. -/
def veiled : (x : Call P) → State P → Prog Z V (x.Ans × State P)
  | .reveal s j k, z => match z.vowed (s, j) with
    | some (_, some r) => pure (r, z)
    | some (c, none) => do let r ← sample (Common.unif P.Rnd); let pad ← sample (Common.unif P.W); pure (r, shown z s j k c r pad)
    | none => pure (default, z)
  | x, z => host σ false x z
/-- Some late holder of the list has opened, and `r` opens its fingerprint with another secret. -/
def twice (z : State P) (s : P.S) (r : P.Id → P.Rnd) : List P.Id → Prog Z V Prop
  | [] => pure False
  | j :: l => match z.vowed (s, j) with
    | some (c, some r') => if j ∈ P.late s ∧ r j ≠ r' then do let y ← σ.com (s, j) (r j); (y.1 = c.1 ∨ ·) <$> twice z s r l else twice z s r l
    | _ => twice z s r l
/-- `veiled`, with a flag for a second opening that a reader is given. -/
def flagged : (x : Call P) → State P × Prop → Prog Z V (x.Ans × State P × Prop)
  | .read s k r, z => do
    let b ← twice σ z.1 s r ((P.who s).sort (· ≤ ·)); (fun y => (y.1, y.2, z.2 ∨ b)) <$> veiled σ (.read s k r) z.1
  | x, z => (fun y => (y.1, y.2, z.2)) <$> veiled σ x z.1
/-- The total and the pad of the last opening, if the other pieces sum to `o`. -/
def named (c : P.Fp × P.W) (o : P.M) (m : P.M) : P.W := c.2 - P.enc (m - o)
/-- A late opening. The last one draws the total and derives the pad. The value is drawn and written if `a` holds, the matrices if `b` holds, and else they are read from `G`. -/
def settling (a b : Bool) (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (z : State P) : Prog Z V (P.Rnd × State P) := do
  let r ← sample (Common.unif P.Rnd)
  if Settles (shown z s j k c r 0) s k then
    let o ← pieces σ z s k (((P.who s).erase j).sort (· ≤ ·))
    let m ← sample (Common.unif P.M)
    let z := shown z s j k c r (named c o m)
    let v ← if a then sample P.μ else answer σ z (.toss s m)
    let u ← if P.seeded s then if b then sample P.ν else answer σ z (.crs m) else pure default
    pure (r, { z with toss := if a then update z.toss (s, m) (some v) else z.toss
                      crs := if b ∧ P.seeded s ∧ z.crs m = none then update z.crs m (some u) else z.crs
                      done := update z.done s (some (k, v, u)) })
  else (fun pad => (r, shown z s j k c r pad)) <$> sample (Common.unif P.W)
def staged (a b : Bool) : (x : Call P) → State P → Prog Z V (x.Ans × State P)
  | .reveal s j k, z => match z.vowed (s, j) with
    | some (_, some r) => pure (r, z)
    | some (c, none) => settling σ a b s j k c z
    | none => pure (default, z)
  | x, z => host σ false x z

/-! ## The games -/
variable (P)
def game₁ : Game Unit (Call.Ans P) Bool := Hop.box (hashLaw P) (.init P) (veiled (direct P)) fun _ => True
def game₂ : Game Unit (Call.Ans P) Bool := Hop.box (hashLaw P) (.init P, False) (flagged (direct P)) (¬ ·.2)
def game₃ : Game Unit (Call.Ans P) Bool := Hop.box (Point.law P) (.init P, False) (flagged (points P)) (¬ ·.2)
def gameAt (a b : Bool) : Game Unit (Call.Ans P) Bool := Hop.box (Point.law P) (.init P) (staged (points P) a b) fun _ => True
def gameIn (a b : Bool) : Game Unit (Call.Ans P) Bool := Hop.box (Bundle.law P) (.init P) (staged (bundles P) a b) fun _ => True

/-! ## The parts -/
/-- `Hop.KeysApart` with one handle for each rest, on any set of rests. -/
def KeysAll : Prop := ∀ (N X : Type) (Y : X → Type) [Fintype N] [Nonempty N] [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x))
  (B : Caller (Keyed.Call.Reply (N := N) (H := X) Y Eq)) (v : Gains), v.Bounds (· matches .ask ..) B → let μ : ℝ := 1 / Fintype.card N
  Near ((Keyed.early Eq ν).chance B) ((Keyed.late Eq ν).chance B) (v.hideX 1 0 μ) (v.hideE 1 0 μ)
/-- A claim for each caller with gains `v` and `n` steps, where `t` bounds the calls of honest parties. -/
def ForCallers (claim : ∀ (P : Plan) (_ : Caller (Call.Ans P)) (_ : Gains) (_n _t : ℕ), Prop) : Prop :=
  ∀ (P : Plan) [Countable P.V] [Countable P.U] (B : Caller (Call.Ans P)) (v : Gains) (n : ℕ), v.Bounds isG B → Sends isG B n →
    claim P B v n (2 * (P.N + 1) * (n + 2))
def Secrets : Prop := ForCallers fun P B v _ t => let μ : ℝ := 1 / Fintype.card P.Rnd
  Near ((realGame P).chance B) ((game₁ P).chance B) (v.hideX 1 t μ) (v.hideE 1 t μ)
def Seconds : Prop := ForCallers fun P B v _ t => (game₁ P).chance B ≤ (game₂ P).chance B + v.collide 1 t (1 / Fintype.card P.Fp)
def Prints : Prop := ForCallers fun P B v _ t => (game₂ P).chance B ≤ (game₃ P).chance B + v.factor 1 t (Fintype.card P.Fp)
def Settled : Prop := ForCallers fun P B _ _ _ => (game₃ P).chance B ≤ (gameAt P false false).chance B
def Packed : Prop := ∀ (P : Plan) a b B, (gameAt P a b).chance B = (gameIn P a b).chance B
def Values : Prop := ForCallers fun P B v _ t => let μ : ℝ := 1 / Fintype.card P.M
  Near ((gameIn P false false).chance B) ((gameIn P true false).chance B) (v.hideX 1 t μ) (v.hideE 1 t μ)
def Strings : Prop := ForCallers fun P B v n t => let μ : ℝ := n / Fintype.card P.M
  Near ((gameIn P true false).chance B) ((gameIn P true true).chance B) (v.hideX 1 t μ) (v.hideE 1 t μ + n ^ 2 / (2 * Fintype.card P.M))
def Arrived : Prop := ForCallers fun P B _ _ _ => (gameAt P true true).chance B ≤ (idealGame P).chance B

/-! ## All code is natural in its source -/
variable {P}
instance [Countable P.V] [Countable P.U] (x : Hash P) : Countable x.Ans := by cases x <;> infer_instance
instance [Countable P.V] [Countable P.U] (x : Point P) : Countable x.Ans := by cases x <;> infer_instance
instance [Countable P.V] [Countable P.U] (x : Bundle P) : Countable x.Ans := by cases x <;> infer_instance
def Source.via (ρ : (z : Z) → Prog Z' V' (V z)) : Source P V' :=
  ⟨fun a r => (σ.com a r).via ρ, fun a f => (σ.pad a f).via ρ, fun s m => (σ.toss s m).via ρ, fun m => (σ.crs m).via ρ⟩
variable (ρ : (z : Z) → Prog Z' V' (V z))
theorem via_answer (z : State P) (x : Hash P) : (answer σ z x).via ρ = answer (σ.via ρ) z x := by
  cases x <;> simp only [answer]
  · cases z.com _ <;> rfl
  · cases z.toss _ <;> rfl
  · cases z.crs _ <;> rfl
theorem via_commit (z : State P) (s j r) : Prog.via (α := P.Fp × P.W) ρ (answer σ z (.commit s j r)) = answer (σ.via ρ) z (.commit s j r) := via_answer σ ρ z _
theorem via_toss (z : State P) (s m) : Prog.via (α := P.V) ρ (answer σ z (.toss s m)) = answer (σ.via ρ) z (.toss s m) := via_answer σ ρ z _
theorem via_crs (z : State P) (m) : Prog.via (α := P.U) ρ (answer σ z (.crs m)) = answer (σ.via ρ) z (.crs m) := via_answer σ ρ z _
theorem via_draw {β : Type} (p : PMF β) : (sample p : Prog Z V β).via ρ = sample p := rfl
theorem via_if {β : Type} (c : Prop) [Decidable c] (p q : Prog Z V β) : (if c then p else q).via ρ = if c then p.via ρ else q.via ρ := by split_ifs <;> rfl
theorem via_vow (s j) (z : State P) : (vow σ s j z).via ρ = vow (σ.via ρ) s j z := by
  simp only [vow, Common.via_bind, via_commit, via_draw, Common.via_pure]
theorem via_total (z : State P) (s k r) : ∀ l m, (total σ z s k r l m).via ρ = total (σ.via ρ) z s k r l m
  | [], _ => rfl
  | j :: l, m => by simp only [total, Common.via_bind, via_commit, via_if, Common.via_pure, via_total z s k r l]
theorem via_expand (z : State P) (s m) : (expand σ z s m).via ρ = expand (σ.via ρ) z s m := by
  simp only [expand, Common.via_bind, via_toss, via_if, Common.via_map, via_crs, Common.via_pure]
theorem via_piece (z : State P) (s k j) : (piece σ z s k j).via ρ = piece (σ.via ρ) z s k j := by
  simp only [piece, Common.via_map]
  cases ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r) <;> rfl
theorem via_pieces (z : State P) (s k) : ∀ l, (pieces σ z s k l).via ρ = pieces (σ.via ρ) z s k l
  | [] => rfl
  | j :: l => by simp only [pieces, Common.via_bind, Common.via_map, via_piece, via_pieces z s k l]
theorem via_opening (s j k c v u) (z : State P) : (opening σ s j k c v u z).via ρ = opening (σ.via ρ) s j k c v u z := by
  simp only [opening, Common.via_bind, via_draw, via_if, via_pieces, Common.via_pure]
theorem via_host (b : Bool) (x : Call P) (z : State P) : (host σ b x z).via ρ = host (σ.via ρ) b x z := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact (Common.via_map ..).trans (congrArg _ (via_answer σ ρ z x))
  · simp only [host]
    rcases z.vowed (s, j) with _ | c
    · dsimp only; split_ifs; exacts [via_vow σ ρ s j z, rfl]
    · rfl
  · simp only [host]
    rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [rfl, congrArg (Prog.draw _) (funext fun v => congrArg (Prog.draw _) (funext fun u => via_opening σ ρ s j k c v u z)), rfl]
  · refine (Common.via_map ..).trans (congrArg _ ?_)
    rw [Common.via_bind, via_total]
    refine congrArg _ (funext fun y => ?_)
    rcases y with _ | m
    · rfl
    rcases z.done s with _ | ⟨k', v⟩
    · dsimp only; rw [Common.via_map, via_expand]
    · dsimp only; split_ifs; exacts [rfl, by rw [Common.via_map, via_expand]]
theorem via_veiled (x : Call P) (z : State P) : (veiled σ x z).via ρ = veiled (σ.via ρ) x z := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact via_host σ ρ false (.G x) z
  · exact via_host σ ρ false (.commit s j) z
  · simp only [veiled]; rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩ <;> rfl
  · exact via_host σ ρ false (.read s k r) z
theorem via_twice (z : State P) (s r) : ∀ l, (twice σ z s r l).via ρ = twice (σ.via ρ) z s r l
  | [] => rfl
  | j :: l => by
    unfold twice
    rcases z.vowed (s, j) with _ | ⟨c, _ | r'⟩
    iterate 2 exact via_twice z s r l
    simp only [via_if, Common.via_bind, Common.via_map, via_twice z s r l]; rfl
theorem via_flagged (x : Call P) (z : State P × Prop) : (flagged σ x z).via ρ = flagged (σ.via ρ) x z := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  iterate 3 exact (Common.via_map ..).trans (congrArg _ (via_veiled σ ρ _ z.1))
  refine (Common.via_bind ..).trans ?_
  rw [via_twice]
  exact congrArg _ (funext fun b => (Common.via_map ..).trans (congrArg _ (via_veiled σ ρ _ z.1)))
theorem via_settling (a b s j k c) (z : State P) : (settling σ a b s j k c z).via ρ = settling (σ.via ρ) a b s j k c z := by
  simp only [settling, Common.via_bind, via_draw, via_if, via_pieces, Common.via_pure, via_toss, via_crs, Common.via_map]
theorem via_staged (a b : Bool) (x : Call P) (z : State P) : (staged σ a b x z).via ρ = staged (σ.via ρ) a b x z := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact via_host σ ρ false (.G x) z
  · exact via_host σ ρ false (.commit s j) z
  · simp only [staged]; rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [rfl, via_settling σ ρ a b s j k c z, rfl]
  · exact via_host σ ρ false (.read s k r) z
end Glaze.Game.Quantum.Tossing
