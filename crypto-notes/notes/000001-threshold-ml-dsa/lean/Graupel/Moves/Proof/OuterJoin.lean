import Graupel.Moves.Proof.OuterSim
/-! # Across resharing under adaptive corruption: the simulation of whole runs -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Finset Function Common Common.Threshold Common.Hop
open Common (Game avg avg_pure)
open Graupel.Falls.Mirror (pure_le leaves_fixed)
open Graupel.Proof.Text (map_twice then_map leaves_serve leaves_then lazy_of_fixed)
open Graupel.Tamper.Release (Test)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (S : Source) (test : Test E) (pass : Keys → Bool)
attribute [local irreducible] Tamper.Short rings

/-- The log of the players, what the last step reads on it, and the game whose verdict is the event P. -/
def logOf : Stage F → Log (scheme F) := Sum.elim (·.2.log) (·.2.log)
def judging (f : Bytes × Sig) (t : Flat F) : Prog (Query kem.CT) Query.Ans Read :=
  (reading (logOf F t.1).pub.1.pk (others F (logOf F t.1) f.1) f).via up
def result (P : Bytes × Sig → Flat F → Read → Prop) := flat F S test pass fun f t => (fun r => decide (P f t r)) <$> judging F f t
/-- A win of the players with a live trace. -/
def Good (new : List (Release.Entry L) → Log (scheme F) → Bytes → Prop) (f : Bytes × Sig) (t : Flat F) (r : Read) : Prop :=
  ∃ g, t.1 = .inr (pass g.κ, g) ∧ Short g.κ ∧ r.1 ∧ Fit g.log ∧ new g.record g.log f.1 ∧ g.trace.Alive F g.handle ∧ r.2.1 ∉ r.2.2
theorem lost_stays (y s) (h : Lost F s) : Leaves (Lost F ·.2) (hosting F S test y s) := by
  obtain ⟨c, a, _, κ, _, g, l, f⟩ := s
  obtain ⟨⟨⟩, d, m, n⟩ := h
  refine leaves_then (P := fun r => r.2.changed ∧ ∃ d ∈ r.2.handle, d ∈ r.2.formed) ?_ fun _ => id
  rcases y with (y | y) | y
  · exact leaves_map _ fun _ => ⟨rfl, d, m, List.mem_append_right _ n⟩
  · cases a <;> exact ⟨rfl, d, m, n⟩
  · cases a; exacts [fun _ => ⟨rfl, d, m, n⟩, ⟨rfl, d, m, n⟩]
theorem playing_grows (x) (g : Players F) : Leaves (fun r => g.trace.hashed <:+ r.2.trace.hashed ∧ g.trace.strings <:+ r.2.trace.strings)
    (playing F test x g) := by
  have same := And.intro (List.suffix_refl g.trace.hashed) (List.suffix_refl g.trace.strings)
  rcases x with z | ⟨i, r, x⟩ | i | _
  · exact leaves_map _ fun _ => same
  · erw [playing_step]
    split_ifs; swap; · exact same
    exact fun u => leaves_then (serving_grows ..) fun _ h => ⟨(List.suffix_append ..).trans h.1, h.2⟩
  · rw [playing]; split_ifs
    exacts [same, leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => same]
  · exact same
theorem won_stays (y t) (h : Won F t) : Leaves (Won F ·.2) (moving F S test pass y t) := by
  obtain ⟨_, v⟩ := t
  obtain ⟨b, g, rfl, bad⟩ := h
  rcases y with (y | y) | y
  · rw [moving_late]; exact leaves_then (leaves_serve (playing_grows F test y g) _ _) fun _ h => ⟨_, _, rfl, bad.mono h⟩
  all_goals exact ⟨_, _, rfl, bad⟩
variable {S} (A : Adversary F S)
theorem sim_le (new) : (event F S test fun f s r => Forged F new f s r ∧ r.2.1 ∉ r.2.2).chance A ≤
    (result F S test pass fun f t r => Good F pass new f t r ∨ Won F t).chance A := by
  rw [event, result, flat, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun G => ?_)
  rw [(fixes _ _ _ _ _ _ _ Query.law _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Query.law _ _ _ _).1 G]
  simp only [opening, starting, fixed_bind, fixed_map, avg_bind, avg_map]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right (avg_le_avg fun d _ => ?_) _
  have won (f t) (h : Won F t) : 1 ≤ ((fixed G (judging F f t)).map fun r => @decide (Good F pass new f t r ∨ Won F t) (propDecidable _)) true := by
    simp only [h, or_true, decide_true, map_true]; exact (avg_const ..).ge
  have zero (f) (s : Real F) (h : ∀ r, ¬ Forged F new f s r) :
      ((fixed G (closing F f s)).map fun r => @decide (Forged F new f s r ∧ r.2.1 ∉ r.2.2) (propDecidable _)) true = 0 := by
    simp only [h, false_and, decide_false, map_true]; exact avg_const ..
  refine val_dead (Rel F pass G) (Lost F) (Won F) (fun _ _ => PMF.coe_le_one ..) (fun f s ⟨_, d, m, n⟩ => zero f s fun _ h => h.2.2.1 d m n)
    won (fun y s h => leaves_fixed G (lost_stays F S test y s h)) (fun y t h => leaves_fixed G (won_stays F S test pass y t h)) ?_ ?_ _ _ _
    (.before false ⟨d.1, d.2, ⟨(d.1.table, k.1), []⟩, k.1, ∅⟩ (.first k.1 k.2) d.1.table rfl ⟨fun _ => ⟨nofun, nofun⟩, fun _ _ => rfl⟩)
  · rintro f _ _ (_ | ⟨g, v, x, st, formed, h⟩)
    · exact (zero _ _ fun _ h => Bool.false_ne_true h.1).trans_le zero_le
    by_cases bad : Bad F g.trace
    · exact (PMF.coe_le_one ..).trans (won _ _ ⟨_, _, rfl, bad⟩)
    rw [map_true, map_true]
    refine avg_le_avg fun r _ => (avg_pure _ indB).ge.trans (((avg_true _).trans_le ((pure_le fun c => ?_).trans_eq (avg_true _).symm)).trans (avg_pure _ indB).le)
    exact .inl ⟨g, rfl, c.1.2.1, c.1.2.2.2.2.1, c.1.2.2.2.1, c.1.2.2.2.2.2, alive_of h.clean bad, c.2⟩
  · rintro y _ _ (⟨a, w, v, T, same, tied⟩ | ⟨g, v, x, st, formed, h⟩)
    exacts [before_le F S test pass G y a w v T same tied, after_le F S test pass G y g v x st formed h]
theorem result_split {P P₁ P₂ : Bytes × Sig → Flat F → Read → Prop} (h : ∀ f s r, P f s r → P₁ f s r ∨ P₂ f s r) :
    (result F S test pass P).chance A ≤ (result F S test pass P₁).chance A + (result F S test pass P₂).chance A := by
  have e (P) : result F S test pass P = { result F S test pass fun _ _ _ => True with
      last := fun f (s : Flat F) => (fun r => decide (P r.1 r.2.1 r.2.2)) <$> lower ((f, s, ·) <$> judging F f s) } := by
    unfold result flat Game.on; congr 1; funext f s
    refine Eq.trans (congrArg lower ?_) (Hop.via_map ..)
    rw [map_twice]
  rw [e P, e P₁, e P₂]
  exact splits _ _ _ _ (result F S test pass fun _ _ _ => True) A _ (fun f (s : Flat F) => lower ((f, s, ·) <$> judging F f s)) _ _ _
    fun r u => by simpa using h _ _ _ (by simpa using u)
end Graupel.Reshare.Moves.Outside
