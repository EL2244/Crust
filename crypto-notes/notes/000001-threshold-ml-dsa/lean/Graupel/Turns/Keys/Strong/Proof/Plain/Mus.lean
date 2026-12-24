import Graupel.Turns.Keys.Strong.Proof.Plain.Outer
/-! # After key generation, the strong forms of Graupel: two messages with one μ -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain.Upper
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (leaves_then leaves_via)
open Graupel.Out (cell)
open Graupel.Out.Mu (watch host0 play_logged logged_chance spends_more calls_lower calls_ora host_calls)
open Graupel.Marked.Up (steps hosting_grows)
open Graupel.Release.Marks (Mark)
open Graupel.Release.Marks.Up (last1 last_split calls_last)
open Graupel.Tamper.Release (Opens)
open Graupel.Turns.Keys.FormZero
attribute [local irreducible] Tamper.Short
variable {Q σ M : Type} {R : Q → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party)

theorem begun_empty (ora : (z : Oracle) → Prog Q R z.Ans) (u : σ) :
    Leaves (fun y => steps F T N y.2.2.2.1.2.1.log = 0 ∧ y.2.2.2.1.2.1.log.events.length ≤ 128)
      ((graupel F T N C).begun (N := M) C ora u) :=
  Out.leaves_mono (leaves_begun F T N C ora u) fun _ h =>
    ⟨by simp [steps, h.1, Marked.Up.isStep], by simpa [h.1] using Finset.card_le_univ C⟩
/-- A move adds at most one event. -/
theorem hosted_grows (ora : (z : Oracle) → Prog Q R z.Ans) (act : Secrets → (x : Call E) → σ → Prog Q R (x.Ans × σ))
    (note : Noting _ M) (x s) : Leaves (fun y => steps F T N y.2.2.2.1.2.1.log ≤ steps F T N s.2.2.1.2.1.log + 1 ∧
      y.2.2.2.1.2.1.log.events.length ≤ s.2.2.1.2.1.log.events.length + 1)
      ((graupel F T N C).hosted o (hosting F T N ora act) note (fun _ u => u) x s) := by
  rcases x with (x | _) | _ <;> simp only [staged] <;> split_ifs
  any_goals first | exact ⟨Nat.le_succ _, Nat.le_succ _⟩ | exact fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩
  exact leaves_then (leaves_then (hosting_grows F T N ora act x s.2.2.1.2) fun _ => id) fun _ => id
/-- The parts of the game ideal. -/
abbrev hosted := (graupel F T N C).hosted o (hosting F T N cell (Graupel.listing F C cell freshly)) (noting F T N Opens) fun _ u => u
abbrev closed (strict : Bool) := Runs.closing false fun f (l : List Mark) g => last1 F T N strict f (g, l)
abbrev parts (strict : Bool) := Game.on Cell.dist ((graupel F T N C).begun C cell []) (hosted F T N o C) (closed F T N strict)
theorem chance_split (A : Forger F T N o) : (ideal F T N o C false).chance A ≤ (ideal F T N o C true).chance A +
    Game.chance ((parts F T N o C false).logged (isOracle o) watch fun _ _ l => ¬ Hop.Apart Out.Mu.marks l) A := by
  refine le_of_le_of_eq ?_ (congrArg (_ + ·) (logged_chance Cell.dist _ (hosted F T N o C) (closed F T N false) (isOracle o) watch
    (fun _ _ l => ¬ Hop.Apart Out.Mu.marks l) A).symm)
  rw [chance_ideal, chance_ideal, listed, listed, Runs.run, Runs.run, ← play_logged _ _ _ (isOracle o) watch,
    ← play_logged _ _ (closed F T N true) (isOracle o) watch, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Hyb.avg_add]
  refine avg_le_avg ?_
  rintro ⟨f, ⟨t, _ | _ | _, s⟩, l⟩ -
  · exact le_self_add
  · exact ((fixed_ended ..).trans (if_neg nofun)).trans_le zero_le
  have e (b) : closed F T N b f (t, some true, s) = last1 F T N b f (s.1.2, s.2) := id_map _
  simp only [e]
  exact last_split F T N G f _ l fun _ => Classical.propDecidable _
theorem hosted_calls (x s) (hx : ¬ isOracle o x) : Law.Calls watch (hosted F T N o C x s) 1792 := by
  rcases x with (x | d) | c <;> simp only [staged] <;> split_ifs
  exacts [Law.calls_map.2 (Law.calls_map.2 (host_calls F T N C x s.2.2.1.2 hx).1), trivial, trivial, trivial, fun _ _ => trivial, trivial]
theorem budget (M : ℕ) : (parts F T N o C false).Budget (isOracle o) (onSide watch) (fun s m =>
    3600 * m + 1792 * steps F T N s.2.2.1.2.1.log + 2 * s.2.2.1.2.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (calls_lower (Law.calls_map.2 (calls_ora (opening_eq F T N C ▸ Tamper.Top.calls_opening F T N C))))
    (leaves_via (begun_empty F T N C _ _) _) (Nat.zero_le _) fun y r h e => by obtain ⟨a, b⟩ := h; omega
  host x s m hx := spends_more (calls_lower (hosted_calls F T N o C x s hx)) (leaves_via (hosted_grows F T N o C _ _ _ x s) _)
    (by omega) fun y r h e => by obtain ⟨a, b⟩ := h; omega
  last a s m := by
    obtain ⟨t, _ | b, s⟩ := s
    exacts [trivial, calls_lower (Law.calls_map.2 (Law.calls_mono (calls_last F T N false a (s.1.2, s.2)) (by dsimp only; omega)))]
theorem profile : (parts F T N o C false).Profile (isOracle o) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), congrArg lower (staged_live (.inr rfl)), fun _ => weigh_side _ le_rfl⟩
end Upper
open Common Upper Graupel.Proof.Hops in
theorem mus : Mus := fun _ F T N o C A _ _ _ v M gains sends => by
  have own := (tools.owns _ _ _ _ _ _ _ _ (parts F T N o C false) (isOracle o) _ A M sends).2.1 _ _ (budget F T N o C M)
  refine le_trans (chance_split F T N o C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (parts F T N o C false) (isOracle o) Out.Mu.watch A).2 v 1 (2 ^ 14 * (M + 2)) (profile F T N o C)
    gains).1 (Fin 64 → Fin 256) Out.Mu.marks (1 / 2 ^ 512) (by positivity)
    fun z z' y' h h' n => Out.Mu.spread F T N .opened C z z' y' h h' n).1 own)
end Graupel.Turns.Keys.Strong.Plain
