import Graupel.Proof.SignLabelReal
import Graupel.Proof.TwoLockCount
import Graupel.Proof.TwoSignPlan
open Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Batch Caps Given Holder Inner Mid MidReply Output Tries code hosting real)
export Graupel (GeneratorSeed)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Labels
export Graupel.Proof.Sign.Labels (Made Up after closing inward trying)
end Graupel.Proof.Two.Sign.Labels
noncomputable section
namespace Graupel.Proof.Two.Sign.Labels
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops (Tools)
open Common.Hop (Tables)
open Common (Gains Game Layer onBelow)
open Graupel.Lock (told told_map told_via fixed_told fixed_serve own_of calls_none)
open Common (via_call via_sample via_each)
variable {Q Z γ ρ σ : Type} {R : Q → Type} {V : Z → Type} (C : Caps) (E : Engine)

variable (up : (z : Inner) → Prog Q R z.Ans) (ora : σ → (z : Z) → Prog Q R (V z))
  (more : γ → ℕ → σ → Prog Q R (Option (ρ × List E.Block × σ))) (k : Holder)
variable {up} {a : (x : Q) → PMF (R x)} {G : (z : Inner) → z.Ans} (h : ∀ z, told a (up z) = .pure (G z))
include h
omit h

def played (ora : σ → (z : Mid) → Prog Mid Sign.Mid.Ans z.Ans)
    (more : GeneratorSeed → Batch → ℕ → σ → Prog Mid Sign.Mid.Ans (Option (Dig × List E.Block × σ))) (s : σ) : Game Given MidReply Output :=
  let code (k : Holder × GeneratorSeed) := real C E (fun z => call (Sum.inl z)) ora (more k.2) k.1
  .on Mid.dist (do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), Sign.Tries.start, s))
    (hosting C code (·.1.pk)) fun o s => (code s.1).forges s.1.1.pk o s.2
def outside : Layer Given MidReply Output Unit Sign.Labels.Lab.Reply Bool where
  σ := (Holder × GeneratorSeed) × Tries E.Block
  Z := Inner
  V := Sign.Inner.Ans
  ν := Inner.dist
  first _ := do let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), Sign.Tries.start)
  host
    | .ora (.inl z), s => (·, s) <$> inward z
    | .ora (.inr z), s => (·, s) <$> (call (Sum.inl (Sum.inl z)) : Up z.Ans)
    | .more x, s => (fun | some r => (some r.1, s.1, { s.2 with blocks := s.2.blocks ++ List.ofFn fun b => E.generate s.1.2 (r.2 b) })
                         | none => (none, s)) <$> (call (Sum.inl (Sum.inr x)) : Up (Made x))
    | .use u, s => (fun r => (r.1, s.1, after s.2 r.2.1)) <$> (trying C E s.1.1 u s.2).via inward
  last o s := (closing C E s.1.1 o s.2).via inward
theorem outside_bounds (T : Tools) (B) (v : Gains) (b : v.Bounds Sign.Call.isOra B) :
    (v.under (max · 1) 0).Bounds Sum.isLeft ((outside C E).run B) := by
  have prof : (outside C E).Profile Sign.Call.isOra Sum.isLeft (max · 1) := fun x s hx => by
    rcases x with (z | z) | _ | _
    · exact ⟨_, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨_, rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    all_goals cases hx
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) (n) : Law.Calls (onBelow Sum.isLeft) (p.via inward) n :=
    Law.calls_mono (Lock.calls_none (r := inward) (fun _ => ⟨le_rfl, fun _ => trivial⟩) p) (Nat.zero_le _)
  refine (T.passes _ _ _ _ _ _ _ _ (outside C E) _ _ _ prof).1 ⟨⟨((holders E).support_nonempty.some, 0), .start⟩⟩ B v 0
    (own_of (outside C E) _ _ (fun _ => 0) 0 (fun _ _ _ _ _ => le_rfl) (fun x s n hx _ => ?_) (fun _ _ _ => none ..) B) b
  rcases x with _ | x | u
  · exact (hx rfl).elim
  · exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · exact Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
end Graupel.Proof.Two.Sign.Labels
