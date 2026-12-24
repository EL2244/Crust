import Graupel.Resets.Keys.Proof.OuterBase
import Graupel.Resets.Proof.OuterKeys
/-! # Graupel under copies, after influenced keys: random functions in place of the PRF under the keys of honest pairs -/
noncomputable section
namespace Graupel.Resets.After.Events
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Proof.Hops.Tool
open Common (Game avg avg_pure via_call via_self)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc pure_then serve_kept lazy_of_fixed fixed_sample)
open Graupel.Out (direct route prf_true fixed_side settle avg_serve keyed_via lazy_side cell tabled)
open Graupel.Resets.Upper (Tidy rekey some_moved within_moved signed_moved hosting_moved hosting_tidy)
open Graupel.Falls.Mirror (leaves_fixed pure_le)
open scoped ENNReal
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (signed : Rule E)
  {Z Z' : Type} {V : Z → Type} {V' : Z' → Type}
attribute [local irreducible] Tamper.Short

/-- The rule reads no key of a pair. -/
def Blind : Prop := ∀ κ k w m, signed κ (Upper.moved k w) m ↔ signed κ w m
theorem blind_rule (rel) : Blind (rule F C rel) := fun κ k w m => by
  cases rel
  · exact signed_moved F C .opened k w m
  · simp only [rule, if_true, passed, some_moved]
    rfl
/-- The run in which hidden answers the keys of honest pairs. -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Adversary S E) : Prog Z V Bool :=
  play ((fun y => (y.1, y.2, ())) <$> opening F T N C ora)
    (answering S F T N C ora fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) (fun f g => verdict C ora signed f g.1) A
theorem routed_via (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) : (routed S F T N C signed ora hidden A).via r =
    routed S F T N C signed (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, via_play, opening_via, answering_via, verdict_via, Hop.via_map]
  congr 1; funext y g; congr 1; funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Adversary S E) : (toPrf S F T N C signed).run A () =
    aside Oracle.dist (routed S F T N C signed (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  unfold Layer.run toPrf routed play
  dsimp only
  congr 5
/-- The states agree but for stored keys. Honest pairs hold the keys K, and after the change the other keys of honest parties
agree. -/
def Keyed (K : Party × Party → Key) (s t : Play E × Unit) : Prop := ∃ κ, s = ({ t.1 with world := Upper.moved κ t.1.world }, ()) ∧
  Tidy C t.1.world.dealt t.1.world ∧ (∀ i, (t.1.world.dealt i).secrets.id = i) ∧ ∀ i ∉ C, ∀ j,
    (j ∉ C → κ i j = K (min i j, max i j)) ∧ (t.1.changed → j ∈ C → κ i j = (t.1.world.dealt i).secrets.keys j)
theorem keyed_step (K : Party × Party → Key) (g) (x : Call S) (s t) (G G' : _ → ℝ≥0∞) (h : Keyed C K s t)
    (le : ∀ r s' t', Keyed C K s' t' → G (r, s') ≤ G' (r, t')) : avg (fixed g (answering S F T N C call (direct F) x s)) G ≤
      avg (fixed g (answering S F T N C call (fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x t)) G' := by
  obtain ⟨t, _⟩ := t
  obtain ⟨κ, rfl, tidy, ids, keys⟩ := id h
  dsimp only at tidy ids keys
  rcases x with (x | d) | c <;> simp only [answering]
  · split_ifs with late
    swap
    · rw [fixed_map, fixed_map, avg_map, avg_map]
      exact avg_le_avg fun _ _ => le _ _ _ h
    have fits (i) (hi : i ∉ C) : primitives F (κ (t.world.dealt i).secrets.id) =
        route F C call (fun c => pure (F.prf (K c.1) c.2)) (t.world.dealt i).secrets := funext fun y => by
      rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
      simp only [primitives, route, keyed, ids i]
      split_ifs with hj
      exacts [by rw [(keys i hi j).2 late hj], by rw [(keys i hi j).1 hj]]
    rw [hosting_moved F C κ _ tidy fits, map_twice, fixed_map, fixed_map, avg_map, avg_map]
    refine avg_le_avg fun r m => le _ _ _ ?_
    have now := leaves_fixed g (hosting_tidy C _ _ tidy x ()) r m
    exact ⟨κ, rfl, now.dealt ▸ now, now.dealt ▸ ids, now.dealt ▸ keys⟩
  · refine (avg_pure ..).trans_le ((le _ _ _ ?_).trans_eq (avg_pure ..).symm)
    split_ifs
    swap; · exact h
    refine ⟨fun i j => if i ∈ C ↔ j ∈ C then κ i j else d.keys (min i j, max i j), ?_, ⟨rfl, nofun⟩, ids, fun i hi j =>
      ⟨fun hj => (if_pos (iff_of_false hi hj)).trans ((keys i hi j).1 hj), fun _ hj => ?_⟩⟩
    · simp only [changed, Upper.moved, rekey, ids, List.map_nil]
    · have ne : ¬ (i ∈ C ↔ j ∈ C) := fun e => hi (e.2 hj)
      exact (if_neg ne).trans (if_neg ne).symm
  · split_ifs
    · exact (avg_pure ..).trans_le ((le _ _ _ h).trans_eq (avg_pure ..).symm)
    rw [fixed_map, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun _ _ => le _ _ _ ⟨κ, rfl, tidy, ids, keys⟩
theorem real_le (blind : Blind signed) (A : Adversary S E) :
    forge S F T N C signed A ≤ (prf F true).chance fun _ => (toPrf S F T N C signed).run A () := by
  rw [prf_true, toPrf_run, forge, game, chance_on]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, κ, own, id, deal⟩ := dealer_eq F T N
  simp only [routed, play, opening, deal, via_self, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  refine avg_le_avg fun K _ => (avg_const ..).ge.trans (avg_le_avg fun K₀ _ => ?_)
  rw [avg_serve, avg_serve]
  refine val_le_rel (Keyed C K) ?_ (keyed_step S F T N C K g) _ _ _
    ⟨fun i j => K (min i j, max i j), ?_, ⟨rfl, nofun⟩, id x, fun _ _ _ => ⟨fun _ => rfl, nofun⟩⟩
  · rintro f _ t ⟨κ, rfl, -⟩
    simp only [verdict, within_moved, blind _ _ _ _]
    rfl
  · simp only [Upper.moved, rekey, id, List.map_nil]
theorem prf_false (A : Adversary S E) : (prf F false).chance (fun _ => (toPrf S F T N C signed).run A ()) =
    (lazy Cell.dist (routed S F T N C signed cell tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl
/-- The lists change no answer. -/
theorem routed_le (A : Adversary S E) : (lazy Cell.dist (routed S F T N C signed cell tabled A) (fun _ => none) true).toReal ≤
    (event S F T N C signed fun r => r.2.1).chance A := by
  rw [routed, ← chance_on]
  refine on_le Cell.dist (fun _ s (t : Real E) => s = (t.play, ())) (fun g G G' le => ?_) (fun g x s t G G' e le => ?_)
    (fun g f s t e => ?_) A
  · rw [first, fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · rw [e, ← answering_onto S F T N C cell (noting F C) (fun _ => ()) ?_ x t.play t.notes, fixed_map, avg_map]
    · exact host_avg S F T N C g x t fun _ _ _ _ => le _ _ _ rfl
    · rintro p (_ | _ | _) u <;> exact map_twice ..
  · cases e
    simp only [closing, then_map, fixed_bind, bind_true]
    rw [← avg_true]
    refine avg_le_avg fun b _ => (avg_const ..).ge.trans (avg_le_avg fun _ _ => (avg_const ..).ge.trans (avg_le_avg fun _ _ => ?_))
    cases b
    · exact zero_le
    · exact (PMF.pure_apply_self true).ge.trans (pure_le (a := True) (i := inferInstance) fun _ => rfl)
theorem forge_le (rel) (A : Adversary S E) : forge S F T N C (rule F C rel) A ≤
    advPrf F T N C A rel + (event S F T N C (rule F C rel) fun r => r.2.1).chance A := by
  have swap : (prf F true).chance (fun _ => (toPrf S F T N C (rule F C rel)).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf S F T N C (rule F C rel)).run A ()) + advPrf F T N C A rel :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have := real_le S F T N C _ (blind_rule F C rel) A
  have := prf_false S F T N C (rule F C rel) A
  have := routed_le S F T N C (rule F C rel) A
  linarith
end Graupel.Resets.After.Events
