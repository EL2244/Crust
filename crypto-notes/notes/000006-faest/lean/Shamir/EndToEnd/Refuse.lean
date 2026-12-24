import Shamir.EndToEnd.Defs
/-! Members that stop after the set-up realise every box. -/
namespace Faest.Shamir.E2E.Refuse
open Rep3 (Output Program)
open Prog hiding pure bind
variable {n : Nat}

def Mute {α} (p : Proc n α) : Prop := ∀ q r, (p.run q).status ≠ .output r

theorem mute_round {α a b} {k : (Fin n → Msg) → Proc n α} (h : ∀ x, Mute (k x)) : Mute (.round a b k) := fun q r => by
  simp only [Proc.run]; split
  · exact h _ _ _
  · nofun

theorem net_mute {α} (c) {code : Fin n → Bits → Input → Proc n α} (hc : ∀ i d x, Mute (code i d x)) (h : List (Action n)) :
    ∀ i p, (h.foldl (fun (N : Net n α) a => N.act c code a) {}).proc i = some p → Mute p := by
  refine List.foldlRecOn (motive := fun N : Net n α => ∀ i p, N.proc i = some p → Mute p) h _ nofun fun N ih a _ => ?_
  cases a with
  | join j d x =>
    intro i p e
    simp only [Net.act] at e
    have := hc j d x
    cases hj : N.proc j <;> grind
  | send c' j m => simp only [Net.act]; split <;> exact ih
  | deliver i j => simp only [Net.act]; cases ((N.trace i).sent j)[(N.arrived i j).length]? <;> exact ih

theorem never (E : Setting n) (ids h i r) : (play E ids (fun _ => .stop) h).status i ≠ .output r := fun e => by
  simp only [play, viewAfter, Net.view, Net.trace] at e
  generalize hp : Net.proc _ i = p at e
  cases p with
  | none => cases e
  | some p =>
    refine absurd e (net_mute _ (fun _ _ _ => ?_) _ i p hp _ _)
    refine mute_round fun _ => mute_round fun _ => ?_
    split <;> exact fun _ _ => nofun

theorem same (E : Setting n) (ids σ σ') (R : Roles n) (P : Program) (coins) :
    E.real (fun _ _ _ _ => .stop) ids σ = ideal E.corrupt R P coins (refusing ids E σ') := by
  funext h
  have e : play E ids (fun _ => .stop) (h.map Action.hide) = E.real (fun _ _ _ _ => .stop) ids σ h := by
    simp only [play, Setting.real, viewAfter, List.foldl_map]
    congr 2; funext N a; cases a <;> rfl
  have m := never E ids (h.map Action.hide)
  simp only [ideal, refusing, e] at m ⊢
  generalize E.real _ ids σ h = v at m
  obtain ⟨a, s⟩ := v
  congr 1; funext i
  have := m i
  cases e : s i <;> simp_all

theorem realises (Φ : Frame n) (P : Program) {ε : Rat} (h0 : 0 ≤ ε) : Φ.Realises (fun _ _ _ _ => .stop) P (refusing Φ.ids) ε := by
  have run (E : Setting n) (Z) (f : Bool → Msg × Msg → Bool) (hf : ∀ b, f b ([], []) = b) :
      Φ.idealRun P (refusing Φ.ids E) E.corrupt Z f = Φ.realProb (fun _ _ _ _ => .stop) E Z := by
    simp only [Frame.idealRun, Frame.realProb, prob_eq, bind_eq, expect_bind, expect_bits]
    refine avg_congr fun σ => ?_
    simp only [← same E Φ.ids (cut Φ.ids Φ.length σ) (cut Φ.ids Φ.length σ)]
    simp only [refusing, hf, avg_const]
  have pos (E : Setting n) (Z) : 0 ≤ Φ.collisionProb P (refusing Φ.ids E) E.corrupt Z := by
    rw [Frame.collisionProb, Frame.idealRun, prob_eq]; exact expect_nonneg _ fun _ => ind_nonneg _
  refine ⟨fun _ _ _ _ _ _ => rfl, fun E Z _ => ?_, fun E Z _ => ?_, fun E σ σ' coins h _ => by rw [same E Φ.ids σ σ']⟩
  · have := pos E Z
    rw [Frame.idealProb, run E Z _ fun _ => rfl]; constructor <;> grind
  · rw [run E Z _ fun b => by simp [Frame.collides]]; grind

end Faest.Shamir.E2E.Refuse
