import MoulinUnaided.Carries.Proof.Active.EngineOne
import MoulinUnaided.Carries.Proof.Active.EngineReply
import MoulinUnaided.Carries.Proof.Active.EngineTop
import MoulinUnaided.Carries.Proof.Active.EngineTwo
import MoulinUnaided.Proof.Active.EngineGuard
/-! # Behind the guard, the game with no cuts follows the game with cuts -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Common.Channels Moulin.Engine Classical Finset Function
open Suite (lookup)
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} {ρ : Rules G} {L : Limits} {s : Crs G} {K : After F α} {g : Handle G × In G → Γ.Tag × Dealt}
  {b : Base K Γ} {k : Named Γ} {T : Sides G} {U : Own Γ} {D : Desk G} {w : Guard G}

theorem move_replyC (I : Knows D.nonces b.1.1.runs T U w) (c r held sum tags) :
    Link (Post T) ((wire L s.W (.reply c r held sum tags) D).serve (codeLC ρ s K g) (b, k, T, U))
      ((guard (.inl (.inl (.reply c r held sum tags))) w).serve (moveRC ρ L s K g) ((D, b), k)) := by
  rw [guard, reply_eq (b := b) fun f => lookLC f _]
  by_cases h : ∃ j, w.alone c j
  swap
  · rw [if_pos h]
    refine passes_onC (m := .reply c r held sum tags) (next := fun y => if y.isSome then { w with moved := fun k => w.moved k ∨ k = c } else w) ?_
    rw [reply_eq (b := b) fun f => lookRC f _]
    rcases e : b.1.1.runs[c]? with _ | a
    · exact .pure ⟨rfl, rfl, .rfl, I⟩
    rcases n : D.nonces c with _ | ns
    · exact .pure ⟨rfl, rfl, .rfl, I⟩
    exact reply_plainC I e n h _ r held sum tags
  rw [if_neg (not_not.2 h)]
  obtain ⟨j, h⟩ := h
  obtain ⟨a, ns, e, n⟩ := I.found h
  rw [e, n, Option.elim_some, Option.elim_some]
  split_ifs with mv
  · obtain ⟨T', e', q⟩ := reply_stuckC (ρ := ρ) (s := s) (g := g) (k := k) I e n h mv (earlier ((looked b).take c)) (filled Γ a ns r) held sum tags
    rw [e']; exact .pure ⟨rfl, rfl, q.2.1, I.grow q⟩
  refine (reply_firstC I e n mv _ r held sum tags).same (.refl _) (.of_eq ?_)
  rw [serve_seq, passRC, bind_map_left, reply_eq (b := b) fun f => lookRC f _, e, n, Option.elim_some, Option.elim_some]
  refine congrArg _ (funext ?_)
  have run : w.runs[c]? = some (a.party, a.dg.1) := by rw [I.runs, List.getElem?_map, e]; rfl
  rintro ⟨⟨_ | m, _⟩, _⟩
  · rfl
  simp only [serve_seq, afresh_eq _ _ run, bind_map_left, serve_pure, Option.elim_some, remade, _root_.map_bind, map_pure]
theorem move_allC (hρ : ρ.Ok) (I : Knows D.nonces b.1.1.runs T U w) (m : Move F Γ) :
    Link (Post T) ((wire L s.W m D).serve (codeLC ρ s K g) (b, k, T, U)) ((guard (.inl (.inl m)) w).serve (moveRC ρ L s K g) ((D, b), k)) := by
  cases m with
  | base x => exact passes_onC (m := .base x) (next := fun _ => w) (move_baseC I x)
  | start j t => exact passes_onC (move_startC I hρ j t)
  | begin c ns => exact passes_onC (move_beginC I c ns)
  | reply c r held sum tags => exact move_replyC I c r held sum tags
  | pass c v tags => exact move_passC I c v tags
  | G x => exact passes_onC (m := .G x) (next := fun _ => w) (move_hashC I x)
  | key n i j y => exact passes_onC (m := .key n i j y) (next := fun _ => w) (move_keyC I n i j y)
variable (ρ L s K g)
def hostLC (x : Padded F Γ) (u : StTwo K Γ) := ((hostTwoC ρ L s K x u).via refuse).via (fixing g)
def hostRC (x : Padded F Γ) (v : StThree K Γ) := (hostThreeC ρ L s K x v).via (fixing g)
variable {ρ L s K g}
theorem step_allC (hρ : ρ.Ok) (x u v) (h : Follows K u v) : Link (fun r r' => r.2.2.2.2.1.late ∨ r.1 = r'.1 ∧ Follows K r.2 r'.2)
    (hostLC ρ L s K g x u) (hostRC ρ L s K g x v) := by
  obtain ⟨P, ⟨D, b⟩, k, T, U⟩ := u
  obtain ⟨P', w, z⟩ := v
  obtain ⟨rfl, rfl, l, I⟩ : P' = P ∧ z = ((D, b), k) ∧ ¬ T.late ∧ Knows D.nonces b.1.1.runs T U w := h
  rcases x with ((m | y) | p) | y
  · rw [hostLC, hostRC, hostTwoC, hostThreeC, via_map, via_map, via_map, via_serve, via_serve, via_serve]
    erw [core_serveC (primL K g) m]
    rw [Functor.map_map]
    refine .map ((move_allC hρ I m).mono ?_)
    rintro r ⟨_, _⟩ ⟨e, rfl, q, J⟩
    exact .inr ⟨e, rfl, rfl, mt q.1 l, J⟩
  · exact .right (sample _) fun _ => .pure (.inr ⟨rfl, rfl, rfl, l, I⟩)
  · exact .pure ((Classical.em _).imp_right fun q => ⟨rfl, rfl, rfl, q, I.more p q⟩)
  · rw [hostLC, hostRC, hostTwoC, hostThreeC, via_map, via_map, via_map, lookup_via, lookup_via]
    exact link_same _ fun _ => .inr ⟨rfl, rfl, rfl, l, I⟩
theorem stays_lateC (x) (u : StTwo K Γ) (h : u.2.2.2.1.late) : Leaves (·.2.2.2.2.1.late) (hostLC ρ L s K g x u) := by
  refine leaves_via (leaves_via ?_ _) _
  have all (x : Prim Γ) (u : Left Γ) (h : u.2.1.late) : Leaves (·.2.2.1.late) (readAll K x u) := by
    refine leaves_map (leaves_state (B := fun u : Sides G × Own Γ => u.1.late) (fun y t h => ?_) _ h)
    rw [readBy]
    cases x.reader.filter (t.1.cut · (handle y.2))
    exacts [fun _ => h, leaves_map (leaves_all _ fun _ => h)]
  rcases x with (x | p) | y
  · refine leaves_map (leaves_state (B := fun u : Left Γ => u.2.1.late) (fun y t h => ?_) _ h)
    rcases y with y | y
    · exact fun _ => h
    have := all y t h
    cases y with
    | test e j i d x t' => rw [primTwo]; split_ifs; exacts [fun _ => h, this]
    | _ => exact this
  · exact Or.inl h
  · exact leaves_map (leaves_all _ fun _ => h)
theorem guardedLeC : GuardedC := fun G α F Γ Φ ρ L K A hρ g => by
  rw [gameTwoC, gameThreeC, play_via, play_via, play_via]
  refine .right _ fun s => .right _ fun y => until_late (I := Follows K) (B := fun u => u.2.2.2.1.late) stays_lateC (step_allC hρ)
    (fun r l => leaves_map (leaves_all _ fun _ q => q.2 l)) ?_ _ ⟨rfl, rfl, id, rfl, rfl, rfl, nofun, nofun, nofun, fun _ _ n => (n rfl).elim⟩
  rintro a u ⟨_, w, _⟩ ⟨rfl, rfl, -⟩
  exact .map _ fun _ q => ⟨q.1, trivial⟩
theorem compilesC : CompilesC := compiles_ofC toOneC toTwoC guardedLeC
end MoulinUnaided.EngineWire.Apart
