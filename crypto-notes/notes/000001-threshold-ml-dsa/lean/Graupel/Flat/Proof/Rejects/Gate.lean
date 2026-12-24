import Graupel.Flat.Proof.Rejects.Aim
/-! # Flat Graupel: the early game is the game on attempts under this caller -/
noncomputable section
namespace Graupel.Flat.Signer.Rejecting
open Classical Function Common Common.Hop Graupel.Proof Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Cover drawing val_aside lazy_same fixed_nest val_eq_rel)
open Graupel.Rejection (Answer)
open Graupel.Proof.Hops.Core (avg_bind')
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood
variable {Q β : Type} {R : Q → Type} (C : Caps) (a : Answer) (G : Given)

theorem joined_step (g : (z : Inner) → z.Ans) (x s u F F') (h : Joined s u)
    (e : ∀ r s' u', Joined s' u' → F (r, s') = F' (r, u')) :
    avg (fixed g ((shooting C a G).serve C G.pk x s)) F =
      avg ((under C a g u.2 ((aiming C G).serve C G.pk x u.1)).map fun r => (r.1.1, r.1.2, r.2)) F' := by
  obtain ⟨t, set⟩ := s; obtain ⟨⟨t', set'⟩, bl, us⟩ := u; obtain ⟨ht, hs, hb, sub⟩ := h
  dsimp only at ht hs hb sub; subst t' set' bl
  have same : Joined (t, set) ((strip t, set), t.blocks, us) := ⟨rfl, rfl, rfl, sub⟩
  have put (τ y set) : Joined (t.put τ y, set) (((strip t).put τ y, set), t.blocks, us) := ⟨rfl, rfl, rfl, sub⟩
  have stays {ρ : Type} {F : Option ρ × _ → ℝ≥0∞} {F' : Option ρ × _ → ℝ≥0∞}
      (e : ∀ r s' u', Joined s' u' → F (r, s') = F' (r, u')) :
      avg (fixed g (pure (none, t, set))) F = avg (under C a g (t.blocks, us) (pure (none, strip t, set)))
        fun r => F' (r.1.1, r.1.2, r.2) := (avg_pure ..).trans (Eq.trans (e _ _ _ same)
      (avg_pure ((none, strip t, set), t.blocks, us) fun r => F' (r.1.1, r.1.2, r.2)).symm)
  rw [Hops.Core.avg_map]
  rcases x with z | nb | x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x
  · simp only [Code.serve, shooting, aiming, soon, Functor.map_map]
    exact under_same C a g _ (via_reading _ z set) fun r => e _ _ _ same
  · simp only [Code.serve, shooting, aiming, soon, fresh, strip, List.length_map]
    split_ifs with room
    · refine (avg_bind' ..).trans ((congrArg _ (funext fun ids => ?_)).trans (avg_bind' ..).symm)
      refine (avg_bind' ..).trans (Eq.trans ?_ (avg_bind' ..).symm)
      rw [answers_new, if_pos room, Hops.Core.avg_map]
      refine congrArg _ (funext fun b => (avg_pure ..).trans (Eq.trans ?_ (avg_pure ..).symm))
      refine e _ _ _ ⟨?_, rfl, rfl, sub⟩
      simp [strip, comp_def, ← List.replicate_succ]
    · exact stays e
  · have no : (strip t).blocks[x.no]? = t.blocks[x.no]?.map fun _ => () := List.getElem?_map ..
    have st : (strip t).stage x.τ = t.stage x.τ := rfl
    simp only [Code.serve, no, st]
    cases hb : t.blocks[x.no]? with
    | none => exact stays e
    | some b =>
      cases t.stage x.τ
      case new =>
        dsimp only [Option.map]
        by_cases ok : (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries
        · rw [if_pos ok, if_pos (c := _ ∉ (strip t).used ∧ (strip t).used.length < _) ok, fixed_map, under_map, Hops.Core.avg_map, Hops.Core.avg_map]
          exact under_fixes C a G g hb (fun c => ok.1 (sub.subset c)) (sub.length_le.trans_lt ok.2) _ _ _ fun r =>
            ⟨e _ _ _ ⟨rfl, rfl, rfl, sub.cons _⟩, e _ _ _ ⟨rfl, rfl, rfl, sub.cons_cons _⟩⟩
        · rw [if_neg ok, if_neg (c := _ ∉ (strip t).used ∧ (strip t).used.length < _) ok]; exact stays e
      all_goals exact stays e
  · have st : (strip t).stage τ = t.stage τ := rfl
    simp only [Code.serve, st]
    cases t.stage τ
    case fixed d =>
      refine under_same C a g _ ((Sign.Table.via_digest ..).trans (congrArg (digest · _ _) (funext (via_read _ set))))
        (f := fun μ => (some d.gk, t.put τ (.opened μ { d with μ := μ, W := W }), set.put (points G μ W d.gk) d.values))
        (f' := fun μ => (some d.gk, (strip t).put τ (.opened μ { d with μ := μ, W := W }),
          set.put (points G μ W d.gk) d.values)) fun μ => e _ _ _ (put ..)
    all_goals exact stays e
  · have st : (strip t).stage τ = t.stage τ := rfl
    simp only [Code.serve, st]
    cases t.stage τ
    case opened μ d =>
      dsimp only; split_ifs
      · refine under_same C a g _ ((via_telling ..).trans (congrArg (telling · d r) (funext fun d => ?_))) fun y => e _ _ _ (put ..)
        exact (via_blind ..).trans (congrArg (blind G · d) (funext (via_read _ set)))
      · exact stays e
    all_goals exact stays e
  · have st : (strip t).stage x.τ = t.stage x.τ := rfl
    simp only [Code.serve, st]
    cases t.stage x.τ
    case told μ d => exact under_same C a g _ (via_unlocked ..) fun y => e _ _ _ ⟨rfl, rfl, rfl, sub⟩
    all_goals exact stays e
/-- The run against the code c, with its verdict. -/
def run (c : Code R Inner.Ans β (Fin 8) (Fin 8 → Seed) Try Cover) (p : Prog (Call Inner (Fin 8)) InReply Output) :
    Prog Q R Bool := p.serve (c.serve C G.pk) (.start, fun _ => none) >>= fun r => c.forges G.pk r.1 r.2
def environment (p : Prog (Call Inner (Fin 8)) InReply Output) : Prog Rejection.Call Rejection.Call.Reply Bool :=
  aside Inner.dist (run C G (aiming C G) p)
def fired (p : Prog (Call Inner (Fin 8)) InReply Output) : ℝ≥0∞ :=
  lazy Inner.dist (run C G (shooting C a G) p) (fun _ => none) true
theorem fired_eq (p) : fired C a G p = val (answers C a) (fun b _ => indB b) (environment C G p) ([], []) := by
  rw [environment, val_aside]
  refine lazy_same _ fun g => ?_
  rw [run, run, fixed_run, fixed_nest]
  refine val_eq_rel Joined (fun o s u h => ?_) (joined_step C a G g) _ _ _ ⟨rfl, rfl, rfl, .slnil⟩
  have v : ((shooting C a G).forges G.pk o s).via (fun z => call (Sum.inr z)) = (aiming C G).forges G.pk o u.1 := by
    rw [Code.forges, Code.forges, h.tries, h.set]
    exact (via_forges ..).trans (congrArg (forges _ · _ _) (funext (via_read _ s.2)))
  rw [fixed_map, ← v]
  exact congrArg (· true) ((congrArg (PMF.map Prod.fst) (under_via C a g u.2 _)).trans
    ((PMF.map_comp ..).trans (PMF.map_id _))).symm
end Graupel.Flat.Signer.Rejecting
