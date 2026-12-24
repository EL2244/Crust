import Ml87.Glaze.Centred.Game.Statement.EngineWire
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.JoinCalls
import Ml87.Fips204.ReadsOn.Proof.Threshold
-- A copy of `Glaze.Centred.ReadsOn.Proof.Wire` at the constants of ML-DSA-87.
/-! The engine and its channels call no oracle of the later game. -/
noncomputable section
namespace Glaze.Game.OnWire
open Common hiding Vec
open Common.Channels _root_.ReadsOn
open Moulin.Engine (Setup Face After Top inTop)
open MoulinUnaided.EngineWire (Suite parties toPrf constants)
open MoulinUnaided.EngineWire.Join (mark weight calls_wire)
open MoulinUnaided.Joined (Cnt cnt_mode cnt_real cnt_settle)

/-- A host with a price for each of two marks. -/
theorem calls_two {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {c : Z → Bool} {o o' : Q → Bool} {h : (x : Q) → σ → Prog Z V (R x × σ)} {w q m : ℕ}
    (hh : ∀ x s, Law.Calls c (h x s) ((o x).toNat + w * (o' x).toNat)) {p : Prog Q R α} (hq : Law.Calls o p q) (hm : Law.Calls o' p m) (s) :
    Law.Calls c (p.serve h s) (q + w * m) := by
  induction p generalizing q m s with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (hq b hb) (hm b hb) s
  | ask x f ih =>
    refine calls_le (hh x s) (fun r => ih r.1 (hq.2 _) (hm.2 _) r.2) ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm.1
    have := hq.1
    rw [Nat.add_sub_cancel_left, mul_add]; omega
variable {G : Setup} {F : Face G} {Φ : Suite G} {α : Type} (ρ : Moulin.Engine.Rules G) {K : After F α}
def atTop (b : F.Q → Bool) : Top F → Bool | .base y => b y | _ => false
def atMove (b : F.Q → Bool) : MoulinUnaided.EngineWire.Move F Φ → Bool | .base y => b y | _ => false
theorem cnt_parties {b : F.Q → Bool} (box : ∀ j v, Cnt (atTop b) (inTop F (F.box none (.toss j v))) 0) (s) (x : MoulinUnaided.EngineWire.Op F) (h) :
    Cnt (atTop b) (parties ρ s x h) (mark (Γ := Φ) b false (.inl x)).toNat := by
  cases x with
  | base x => simp only [parties, Moulin.Engine.answer]; exact .map _ (.ite (.map _ (.call le_rfl)) trivial)
  | look => trivial
  | start j t W => exact .map _ (cnt_mode (fun _ _ => rfl) box ρ _ (cnt_real (fun _ _ => rfl) ρ _) (.start j t) nofun _)
  | step c r held v y =>
    simp only [parties]
    repeat' first | exact trivial | exact .map _ (cnt_settle (fun _ _ => rfl) ..) | split
  | pass c v =>
    simp only [parties]
    repeat' first | exact trivial | exact .map _ (cnt_real (fun _ _ => rfl) ..) | split
attribute [local irreducible] constants Moulin.Engine.crs in
/-- The calls of the run on real messages, where the later game answers a call marked by b at the price 1 and one marked by b' at the price w. -/
theorem calls_run {c : K.Z → Bool} {b b' : F.Q → Bool} {w t q m : ℕ} {A : MoulinUnaided.EngineWire.Attacker F Φ α}
    (box : ∀ j v, Cnt (atTop b) (inTop F (F.box none (.toss j v))) 0) (box' : ∀ j v, Cnt (atTop b') (inTop F (F.box none (.toss j v))) 0)
    (init : Law.Calls c K.init 0) (answer : ∀ y s, Law.Calls c (K.answer y s) ((b y).toNat + w * (b' y).toNat))
    (enter : ∀ v e s, Law.Calls c (K.enter v e s) 0) (last : ∀ a s, Law.Calls c (K.last a s) t)
    (hq : ∀ x, Law.Calls (atMove b) (A x) q) (hm : ∀ x, Law.Calls (atMove b') (A x) m) :
    Law.Calls c (Prod.fst <$> (toPrf K (openGame ρ K A)).serve (underKeys Φ.F) fun _ => none) (q + w * m + t) := by
  have up {β : Type} {p : Prog K.Z K.V β} {n} (h : Law.Calls c p n) :
      Law.Calls (Sum.elim c fun _ => false) (p.via fun y => .ask (.inl y) .ret : MoulinUnaided.EngineWire.Open K Φ β) n :=
    calls_through (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h
  have wires {b : F.Q → Bool} {n} (h : ∀ x, Law.Calls (atMove b) (A x) n) (x) : Law.Calls (mark b false) (wired A x) n :=
    zero_map (calls_host (fun y s => Law.calls_mono (calls_wire limits _ y s).law (by cases y <;> exact le_rfl)) (h x) _)
  refine zero_map (calls_host (o := Sum.elim c fun _ => false) (fun y T => ?_) (calls_through (o := Sum.elim c fun _ => false) (fun y => ?_) ?_) _)
  · cases y
    exacts [zero_map (calls_call _ le_rfl), zero_map (by unfold Suite.lookup; split; exacts [trivial, zero_map (calls_sample _)])]
  · cases y <;> exact ⟨le_rfl, fun _ => trivial⟩
  refine zero_bind ?_ fun s => zero_bind (up init) fun y => calls_add (calls_two (fun x z => ?_) (wires hq _) (wires hm _) _) fun y => zero_map (up (last ..))
  · unfold constants
    exact zero_bind (calls_through (o := fun _ => false) (fun | .hash _ => trivial | .gauss .. | .pick _ => calls_sample _) (Prog.Calls.none _ 0).law)
      fun _ => zero_bind (calls_sample _) fun _ => trivial
  · rcases x with x | x
    · refine zero_map (up (calls_two (fun y s => ?_) (cnt_parties (Φ := Φ) ρ box _ x _) (cnt_parties (Φ := Φ) ρ box' _ x _) _))
      cases y
      exacts [answer .., zero_map (calls_sample _), enter ..]
    · exact zero_map (Law.calls_mono (calls_through (o := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none _ 0).law) (Nat.zero_le _))
end Glaze.Game.OnWire
