import Fips.Twin
import Signer.Spec
import Routines.Proof.Rep
import Orc.Under
/-! The specification under an oracle function. -/
namespace MlDsa.PPf
open MlDsa.Lang MlDsa.Pf MlDsa.Signer MlDsa.Signer.Spec Classical
open Problems (Mat tab polysQ abar)
open Sig.Polys (toq matVec)
variable (O : Oracle)

def rowsA (ρ : Bytes) : List (List Nat) := tab 56 fun n => (Fips.coeffs (stream O .shake128 (ρ ++ [n % 7, n / 7]) 1008)).take 256
def ballO (ct : Bytes) : (Nat → Int) × Nat :=
  let s := stream O .shake256 ct 384
  Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8) 196 fun _ => 0
theorem matA_eq (ρ : Bytes) : matA O ρ = Fips.matrix (rowsA O ρ) := rfl
theorem sib_eq (ct : Bytes) : sib O ct = .ofCoeffs (ballO O ct).1 := rfl
def streamsS (ρ : Bytes) : List Bytes := tab 15 fun r => stream O .shake256 (ρ ++ [r, 0]) 512
noncomputable def keygenO (ξ : Bytes) : Lang.Events :=
  let x := stream O .shake256 (ξ ++ [8, 7]) 128
  let ss := streamsS O ((x.drop 32).take 64)
  let shown : Lang.Events := .reveal (x.take 32) :: ss.map fun s => .reveal (pattern s)
  if Short (rowsA O (x.take 32)) ∨ Short (ss.map Fips.halves) then shown ++ [.reply [] []] else
  let t := flat (abar (matA O (x.take 32)) (polysQ (secret ss)))
  let pk := pkOf (x.take 32) t
  shown ++ [.reveal (pk.drop 32), .reply pk (skOf (x.take 32) (x.drop 96) (stream O .shake256 pk 64) (secret ss) t)]
def maskO (ρ : Bytes) (κ : Nat) : Nat → Int :=
  unpacked 20 524288 (tab 7 fun r => stream O .shake256 (ρ ++ [(κ + r) % 256, (κ + r) / 256]) 640).flatten 0
noncomputable def passO (A : Mat) (s t₀ : Nat → Int) (μ ρ : Bytes) (κ : Nat) : Pass :=
  let y := maskO O ρ κ
  let w := matVec A (polysQ y)
  let ct := stream O .shake256 (μ ++ high w) 64
  let c := toq (sib O ct)
  let z := cent fun l => polysQ y l + c * polysQ s l
  let r := fun i => w i - c * polysQ s (7 + i)
  let ct₀ := fun i => c * polysQ t₀ i
  ⟨ct, decide (256 ≤ (ballO O ct).2), !(failZ 0 z).or, !(failR r).or, decide (hintOk ct₀ r), z, hint ct₀ r⟩
def upToO {α : Type} (stops : α → Bool) (f : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, κ => if stops (f κ) then [f κ] else f κ :: upToO stops f n (κ + 7)
theorem passO_weight {A s t₀ μ ρ κ} (a : (passO O A s t₀ μ ρ κ).accepts = true) :
    Sig.Encode.weight (passO O A s t₀ μ ρ κ).h ≤ Standards.Fips204.ω := (of_decide_eq_true (Bool.and_eq_true_iff.1 a).2).2
theorem mem_upToO {α : Type} {stops : α → Bool} {f : Nat → α} {p : α} : ∀ {n κ}, p ∈ upToO stops f n κ → ∃ k, p = f k
  | n + 1, κ, m => by
    rw [upToO] at m
    split at m
    · exact ⟨_, List.mem_singleton.1 m⟩
    · exact (List.mem_cons.1 m).elim (⟨_, ·⟩) mem_upToO
noncomputable def passesO (sk μ rnd : Bytes) : List Pass :=
  upToO Pass.stops (passO O (matA O (sk.take 32)) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 1568) μ
    (stream O .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64)) 1024 0
noncomputable def signMuO (quick : Bool) (sk μ rnd : Bytes) : Lang.Events :=
  if Short (rowsA O (sk.take 32)) then [.reveal (sk.take 32), .reply [] []] else
  .reveal (sk.take 32) :: events quick (passesO O sk μ rnd)
noncomputable def signO (quick ext : Bool) (sk M rnd : Bytes) : Lang.Events :=
  if ext then if M.length = 64 then signMuO O quick sk M rnd else [.reply [] []]
  else if M = [] then [.reply [] []] else signMuO O quick sk (stream O .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd

attribute [local irreducible] stream hash Fips.coeffs Sig.sibLoop Fips.matrix
theorem gives_bind {α β : Type} {T : Orc α} {f : α → Orc β} {a : α} {b : β} (h : Gives O T a) (k : Gives O (f a) b) :
    Gives O (T >>= f) b := Gives.bind h k
theorem gives_pure {α : Type} (a : α) : Gives O (pure a : Orc α) a := rfl
theorem gives_streams (d : Dom) (n k : Nat) (x : Nat → Bytes) :
    Gives O ((List.range k).mapM fun r => hash d (x r) n) (tab k fun r => stream O d (x r) n) :=
  Orc.gives_mapM _ fun _ _ => hash_gives O ..
theorem gives_expandA (ρ : Bytes) : Gives O (Fips.expandA ρ) (rowsA O ρ) := by
  rw [Fips.expandA_eq]; unfold rowsA tab
  refine Orc.gives_mapM _ fun n _ => ?_
  rw [Fips.rejNTTPoly_eq]
  exact gives_bind O (hash_gives O ..) (gives_pure O _)
theorem gives_ball (ct : Bytes) : Gives O (Fips.sampleInBall ct) (ballO O ct) := by
  rw [Fips.sampleInBall_eq]; unfold ballO
  exact gives_bind O (hash_gives O ..) (gives_pure O _)
attribute [local irreducible] Fips.expandA Fips.sampleInBall rowsA ballO
theorem gives_keygen (ξ : Bytes) : Gives O (keygen ξ) (keygenO O ξ) := by
  unfold keygen keygenO streamsS
  refine gives_bind O (hash_gives O ..) (gives_bind O (gives_expandA O _) (gives_bind O (gives_streams O ..) ?_))
  dsimp only
  split
  · exact gives_pure O _
  · rw [matA_eq]; exact gives_bind O (hash_gives O ..) (gives_pure O _)
theorem gives_mask (ρ : Bytes) (κ : Nat) : Gives O (mask ρ κ) (maskO O ρ κ) := by
  unfold mask maskO
  exact gives_bind O (gives_streams O ..) (gives_pure O _)
attribute [local irreducible] mask maskO high cent failZ failR hint hintOk toq polysQ matVec sib
theorem gives_pass (A : Mat) (s t₀ : Nat → Int) (μ ρ : Bytes) (κ : Nat) : Gives O (pass A s t₀ μ ρ κ) (passO O A s t₀ μ ρ κ) := by
  unfold pass passO
  refine gives_bind O (gives_mask O ρ κ) ?_
  dsimp only
  refine gives_bind O (hash_gives O ..) (gives_bind O (gives_ball O _) ?_)
  rw [sib_eq]
  exact gives_pure O _
theorem gives_upTo {α : Type} {stops : α → Bool} {f : Nat → Orc α} {g : Nat → α} (h : ∀ κ, Gives O (f κ) (g κ)) (n κ : Nat) :
    Gives O (upTo stops f n κ) (upToO stops g n κ) := by
  induction n generalizing κ with
  | zero => rfl
  | succ n ih =>
    refine Gives.bind (h κ) ?_
    unfold upToO
    split
    · rfl
    · exact Gives.bind (ih _) rfl
attribute [local irreducible] upTo upToO pass passO
theorem gives_signMu (quick : Bool) (sk μ rnd : Bytes) : Gives O (signMu quick sk μ rnd) (signMuO O quick sk μ rnd) := by
  unfold signMu signMuO passesO
  refine gives_bind O (gives_expandA O _) ?_
  split
  · exact gives_pure O _
  · rw [matA_eq]
    exact gives_bind O (hash_gives O ..) (gives_bind O (gives_upTo O (gives_pass O _ _ _ _ _) _ _) (gives_pure O _))
attribute [local irreducible] signMu signMuO
theorem gives_sign (quick ext : Bool) (sk M rnd : Bytes) : Gives O (sign quick ext sk M rnd) (signO O quick ext sk M rnd) := by
  unfold sign signO
  split
  · split
    · exact gives_signMu O ..
    · exact gives_pure O _
  · split
    · exact gives_pure O _
    · exact gives_bind O (hash_gives O ..) (gives_signMu O ..)
end MlDsa.PPf
