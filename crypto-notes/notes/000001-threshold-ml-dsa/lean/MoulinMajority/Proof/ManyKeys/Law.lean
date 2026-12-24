import MoulinMajority.Model.Bytes.ManyKeys
import MoulinMajority.Proof.KemStep
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.ManyKeys
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb MoulinMajority.KemHyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} {ι : Type} (K : Kem) (m : ℕ) (own : Bool)

def gameLaw : (q : Ask ι) → (ι → Common.Dig) × List (ι × Bytes) → PMF (q.Reply × (ι → Common.Dig) × List (ι × Bytes))
  | .enc i, s => if s.2.length < m then (unif (Coins × Coins)).map fun c => let y := K.enc (K.gen (s.1 i)).1 c.1
      (some (y.1, if own then y.2 else c.2), s.1, s.2 ++ [(i, y.1)]) else .pure (none, s)
  | .dec i ct, s => .pure (if (i, ct) ∈ s.2 then none else some (K.dec (K.gen (s.1 i)).2 ct), s)

theorem chance_many [Fintype ι] (D : (ι → Bytes) → Prog (Ask ι) Ask.Reply Bool) :
    Game.chance (game K ι m own) D = (avg (unif (ι → Common.Dig)) fun d =>
      Hop.val (gameLaw K m own) (fun b _ => indB b) (D fun i => (K.gen (d i)).1) (d, [])).toReal := by
  rw [game, Tool.Hyb.chance_on fixes, play, val_bind, val_map, val_sample]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  rw [val_bind]
  simp only [val_pure]
  refine val_project (h' := gameLaw K m own) (fun s _ => s) (fun q s t F => ?_) (fun b _ => indB b) _ _ _
  rcases q with i | ⟨i, ct⟩
  · simp only [gameLaw]
    split_ifs
    all_goals first | rw [val_map, val_sample, Tool.Hyb.avg_map] | rw [val_pure, avg_pure]
  · simp only [gameLaw, val_pure, avg_pure]

variable (k : Kit G)
def mix {β : Type} (d : Hosts k → β) (w : Party G → β) : Party G → β := fun h => if e : k.host h = h then d ⟨h, e⟩ else w h

theorem avg_mix {β : Type} [Fintype (Hosts k → β)] [Nonempty (Hosts k → β)] [Fintype (Party G → β)] [Nonempty (Party G → β)]
    (φ : (Party G → β) → ℝ≥0∞) :
    avg (unif (Hosts k → β)) (fun d => avg (unif (Party G → β)) fun w => φ (mix k d w)) = avg (unif (Party G → β)) φ := by
  let e : (Hosts k → β) × (Party G → β) ≃ (Hosts k → β) × (Party G → β) :=
    Involutive.toPerm (fun z => (fun i => z.2 i.1, mix k z.1 z.2)) fun z => by
      refine Prod.ext (funext fun i => ?_) (funext fun h => ?_)
      · simp only [mix, dif_pos i.2]
      · by_cases c : k.host h = h <;> simp only [mix, c, dif_pos, dif_neg, not_false_eq_true]
  have two (ψ : (Hosts k → β) × (Party G → β) → ℝ≥0∞) :
      avg (unif (Hosts k → β)) (fun b => avg (unif (Party G → β)) fun x => ψ (b, x)) =
      ∑ z, (Fintype.card (Hosts k → β) : ℝ≥0∞)⁻¹ * ((Fintype.card (Party G → β) : ℝ≥0∞)⁻¹ * ψ z) := by
    simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [two fun z => φ (mix k z.1 z.2), ← Tool.Hyb.avg_const (unif (Hosts k → β)) (avg _ φ), two fun z => φ z.2,
    ← e.sum_comp (fun z => _ * (_ * φ z.2))]
  rfl

def Same (l : List (Hosts k × Bytes)) (s : List (Party G × Bytes × Bytes)) : Prop :=
  l.map (fun z => (z.1.1, z.2)) = s.map fun y => (y.1, y.2.1)

theorem serve_many (d : Hosts k → Common.Dig) (p : Prog (KemCall G) KemCall.Reply Bool) (s : KemState G) (l : List (Hosts k × Bytes))
    (T : Tab Nothing) (hl : Same k l s.2) :
    Hop.val (Tool.Hyb.both (gameLaw k.K k.m own) (toMany k).ν) (fun r _ => indB r.1) (p.serve (toMany k).host s) ((d, l), T) =
      Hop.val (KemHyb.law k true fun _ => own) (fun b _ => indB b) p (mix k d s.1, s.2) := by
  induction p generalizing s l T with
  | ret a => simp [Prog.serve]
  | draw q f ih => simp only [Prog.serve, Tool.Hyb.val_draw]; exact congrArg _ (funext fun b => ih b s l T hl)
  | ask x f ih =>
    have len : l.length = s.2.length := by simpa using congrArg List.length hl
    simp only [Prog.serve, val_bind', Tool.Hyb.val_ask]
    rcases x with h | ⟨h, ct⟩ <;> dsimp only [toMany]
    · by_cases e : k.host h = h
      · rw [dif_pos e]
        by_cases c : s.2.length < k.m
        · simp only [Tool.Hyb.val_ask, Tool.Hyb.both, gameLaw, KemHyb.law, len, c, e, and_self, if_true, Tool.Hyb.avg_map, Tool.Hyb.val_ret, mix, dif_pos]
          refine congrArg _ (funext fun y => (ih _ _ _ T ?_).trans rfl)
          simpa [Same] using hl
        · simp only [Tool.Hyb.val_ask, Tool.Hyb.both, gameLaw, KemHyb.law, len, c, false_and, if_false, Tool.Hyb.avg_map, avg_pure, Tool.Hyb.val_ret]
          exact (ih _ _ _ T (by simpa using hl)).trans (by simp)
      · rw [dif_neg e]
        simp only [val_pure, KemHyb.law, e, and_false, if_false, avg_pure]
        exact ih _ _ _ T hl
    · by_cases e : k.host h = h ∧ ∀ x ∈ s.2, ¬ (x.1 = h ∧ x.2.1 = ct)
      · rw [dif_pos e]
        have hf : s.2.find? (fun y => decide (y.1 = h ∧ y.2.1 = ct)) = none :=
          List.find?_eq_none.2 fun x hx => by simpa using e.2 x hx
        have hn : (⟨h, e.1⟩, ct) ∉ l := fun a => by
          have b : (h, ct) ∈ l.map fun z => (z.1.1, z.2) := List.mem_map.2 ⟨_, a, rfl⟩
          rw [hl] at b
          obtain ⟨x, hx, q⟩ := List.mem_map.1 b
          exact e.2 x hx ⟨congrArg Prod.fst q, congrArg Prod.snd q⟩
        simp only [Tool.Hyb.val_ask, Tool.Hyb.both, gameLaw, KemHyb.law, hf, hn, if_false, Tool.Hyb.avg_map, avg_pure, Tool.Hyb.val_ret, mix, dif_pos e.1, Option.getD_some,
          Option.filter_none, Option.map_none, Option.getD_none, Option.isSome_none]
        exact ih _ _ _ T hl
      · rw [dif_neg e]
        simp only [KemCall.answer, val_pure, KemHyb.law, avg_pure]
        refine (ih _ _ _ T hl).trans ?_
        by_cases c : k.host h = h
        · obtain ⟨x, hx, q⟩ : ∃ x ∈ s.2, x.1 = h ∧ x.2.1 = ct := by
            by_contra n
            exact e ⟨c, fun x hx q => n ⟨x, hx, q⟩⟩
          obtain ⟨v, hv⟩ : ∃ v, s.2.find? (fun y => decide (y.1 = h ∧ y.2.1 = ct)) = some v :=
            Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, by simp [q.1, q.2]⟩)
          simp only [hv, Option.filter_some, if_true, Option.map_some, Option.getD_some]
        · simp only [mix, dif_neg c]

theorem chance_toMany (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool) :
    Game.chance (game k.K (Hosts k) k.m own) ((toMany k).run B) = Game.chance (KemHyb.hybrid k fun _ => own) B := by
  refine (chance_many ..).trans (Eq.trans ?_ (chance_ring k true _ B).symm)
  refine congrArg ENNReal.toReal (Eq.trans (congrArg _ (funext fun d => ?_)) (@avg_mix _ k _ (_) (_) (_) (_) _))
  rw [Layer.run, val_aside, val_bind]
  dsimp only [toMany]
  rw [val_map, KemState.first, val_map, val_sample]
  refine congrArg _ (funext fun w => ?_)
  refine (val_bind ..).trans ?_
  simp only [val_pure]
  have e : (fun h => if e : k.host h = h then (k.K.gen (d ⟨h, e⟩)).1 else (k.K.gen (w h)).1) = keysOf k (mix k d w) :=
    funext fun h => by by_cases c : k.host h = h <;> simp only [keysOf, mix, c, dif_pos, dif_neg, not_false_eq_true]
  rw [e]
  exact serve_many own k d _ (w, []) [] _ rfl
end MoulinMajority.ManyKeys
