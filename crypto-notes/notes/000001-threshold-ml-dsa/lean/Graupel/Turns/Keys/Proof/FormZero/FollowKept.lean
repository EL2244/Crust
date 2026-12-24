import Graupel.Turns.Crew.Proof.Pass.Twins
import Graupel.Turns.Keys.Proof.FormZero.Plan
/-! # After key generation, form 0 by turns: the two records under the opening key -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero.Wrap
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew hiding Primitives placed late
open Graupel.Turns.Crew.Follow hiding act_other
open Graupel.Turns.Crew.Pass hiding moved entries_low mute_serve act_kept right_kept twinned_new sim_kept
open Graupel.Tamper.Release (Opens)
open Graupel.Proof.Text (serve_then map_twice map_then then_map)
open scoped ENNReal
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (C : Finset Party) (k : Keys) {α : Type}

/-- The entries under the keys k. -/
abbrev met := meeting F Z fun _ _ => Opens k
/-- Graupel's game on random functions, with its record under the keys k, answers the wrapper's moves. -/
def lowAt : (y : Move (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) ⊕ Private) → Pass.Lower F Z →
    Here (Two Move.Reply Private.Ans y × Pass.Lower F Z)
  | .inl m, s => (fun y => (y.1, y.2, Tamper.Release.entries F.toPrimitives (Z.f + 1) Z.N Opens k s.1.1 m y.1 ++ s.2)) <$>
      lowHost F Z C (.inl m) s.1
  | .inr z, s => (·, s) <$> ownCell z
def leftAt (x : Move (Crew.scheme F Z)) (s : Left F Z × Pass.Noted) : Here (x.Reply × Left F Z × Pass.Noted) :=
  (fun y => (y.1, y.2, met F Z k s.1.1.state x y.1 ++ s.2)) <$> leftHost F Z C x s.1
def rightAt (x : Move (Crew.scheme F Z)) (s : Farther F Z) : Here (x.Reply × Farther F Z) := (fun y => (y.1.1, y.1.2, y.2)) <$>
  (Crew.hosting F Z (Crew.answer C) (fun r x s _ => act C r x s) x s.1).serve (lowAt F Z C k) s.2
variable {F Z C k}
theorem mute_serve {p : Crew.Below F Z α} (h : Only Mute p) (t l) :
    p.serve (lowAt F Z C k) (t, l) = (fun r => (r.1, r.2, l)) <$> p.serve (lowHost F Z C) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b (h b) t)
  | ask x f ih =>
    have e : lowAt F Z C k x (t, l) = (fun r => (r.1, r.2, l)) <$> lowHost F Z C x t := by
      rcases x with (_ | ⟨_, _, _ | _⟩ | _ | _) | _ <;> first | rfl | exact h.1.elim
    show lowAt F Z C k x (t, l) >>= _ = _ <$> (lowHost F Z C x t >>= _)
    rw [e, map_then, then_map]
    exact congrArg _ (funext fun r => ih r.1 (h.2 _) r.2)
theorem entries_low (d : Low F Z) (i r) {y y' : Graupel.Input} (same : y' = y ∨ ∃ o o', y = .openers o ∧ y' = .openers o') {o}
    (a : Option (Graupel.Output × List (Note Graupel.types))) (h : Closing o ↔ Closing ((a.map (·.1)).getD .refused)) :
    Tamper.Release.entries F.toPrimitives (Z.f + 1) Z.N Opens k d (.step i r (.inr y')) a =
      met F Z k d.state (.step i r (.inr y)) (some (.other o, [])) := by
  obtain rfl | ⟨_, _, rfl, rfl⟩ := same
  swap; · rfl
  cases y'
  case values v => rcases a with _ | ⟨a, n⟩ <;> (try cases a) <;> cases o <;>
    first | rfl | exact (h.1 trivial).elim | exact (h.2 trivial).elim
  all_goals rfl
theorem act_kept (r) {x : Graupel.Input} (a : ∀ t, x ≠ .start t) (s : State E) (u t l) :
    (act C r (.other x) s u).serve (lowAt F Z C k) (t, l) = (fun y => (y.1, y.2,
      met F Z k t.1.state (.step s.secrets.id r (.inr x)) (some (y.1.1.1, [])) ++ l)) <$> (act C r (.other x) s u).serve (lowHost F Z C) t := by
  have same : guardOf C s u r x = x ∨ ∃ o o', x = .openers o ∧ guardOf C s u r x = .openers o' := by
    unfold guardOf; dsimp only
    split
    · split_ifs; exacts [.inl rfl, .inr ⟨_, _, rfl, rfl⟩]
    · exact .inl rfl
  rw [Follow.act_other]
  dsimp only
  generalize guardOf C s u r x = x' at same
  have move : moveOf x' = .inr x' := by
    obtain rfl | ⟨_, _, -, rfl⟩ := same
    · cases x' <;> first | rfl | exact (a _ rfl).elim
    · rfl
  rw [move, Crew.pass, map_then, serve_then, serve_then, serve_call, serve_call, then_map]
  refine (map_then ..).trans (congrArg _ (funext fun b => ?_))
  dsimp only
  rw [mute_serve (mute_follow ..)]
  exact map_leaves (Proof.Text.leaves_serve (closing_follow ..) _ _) fun y ⟨o, v, w⟩ =>
    congrArg (fun n => (y.1, y.2, n ++ l)) (v ▸ entries_low t.1 _ r same b.1 w)
/-- Graupel's record grows by the entries that its states give for the move by turns. -/
theorem right_kept (x : Move (Crew.scheme F Z)) (w : Config (Crew.scheme F Z)) (u t l)
    (id : ∀ i, ¬ w.log.Corrupt i → (w.state i : State E).secrets.id = i) : rightAt F Z C k x ((w, u), t, l) =
      (fun y => (y.1, y.2.1, y.2.2, met F Z k t.1.state x y.1 ++ l)) <$> rightHost F Z C x ((w, u), t) := by
  rw [rightAt, rightHost, map_twice]
  have quiet {p : Crew.Below F Z (x.Reply × Config (Crew.scheme F Z) × Side E)} (m : Only Mute p)
      (e : Leaves (fun y => met F Z k t.1.state x y.1 = []) p) :
      (fun y => (y.1.1, y.1.2, y.2)) <$> p.serve (lowAt F Z C k) (t, l) =
        (fun y => (y.1.1, y.1.2, y.2, met F Z k t.1.state x y.1.1 ++ l)) <$> p.serve (lowHost F Z C) t := by
    rw [mute_serve m, map_twice]
    exact map_leaves (Proof.Text.leaves_serve e _ _) fun y v => by rw [v]; rfl
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact quiet (mute_answer ..).map (leaves_map _ fun _ => rfl)
  · have none : met F Z k t.1.state (.step i r x) none = [] := by
      rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
    have refused : met F Z k t.1.state (.step i r x) (some (.other .refused, [])) = [] := by
      rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
    dsimp only
    rw [Crew.hosting_step]
    split_ifs with ok
    swap; · exact quiet trivial none
    rcases e : Crew.input Z (w.state i : State E).secrets x with _ | y
    · exact quiet trivial refused
    rcases x with c | x
    · refine quiet (Only.map ?_) (leaves_map _ fun _ => rfl)
      rcases y with _ | _ | y
      · exact mute_opening ..
      · exact mute_approval r ..
      obtain ⟨t', -, rfl⟩ | ⟨e', -⟩ := input_other e
      exacts [mute_start .., nomatch e']
    obtain rfl : y = .other x := by cases x <;> first | exact (Option.some.inj e).symm | cases e
    obtain ⟨_, e', -⟩ | ⟨-, a, -⟩ := input_other e
    · cases e'
    have v := act_kept (F := F) (Z := Z) (C := C) (k := k) r a (w.state i) u t l
    rw [id i ok.1] at v
    refine (congrArg _ ((serve_map ..).trans (congrArg _ v))).trans ((map_twice ..).trans ((map_twice ..).trans (Eq.symm ?_)))
    exact (congrArg _ (serve_map ..)).trans (map_twice ..)
  · rfl
  · exact x.elim

/-! ## Twins -/
theorem mem_met {state : Party → State E} {i r v x n z} :
    z ∈ met F Z k state (.step i r (.inr (.values v))) (some (.other (.responseShares x), n)) ↔
      ∃ t rid view live a b y, (state i).run r = .told t rid view live ∧ live a = some b ∧ v a = some y ∧
        Opens k (state i).secrets a b y ∧
        z = (i, r, Release.padInputs F.toPrimitives (state i).secrets (F.hash (.values view v)) a b y) := by
  simp only [met, meeting]
  split
  · next h =>
    simp only [h, List.mem_filterMap, List.mem_finRange, true_and, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq]
    exact ⟨fun ⟨a, k, hk, b, hb, o, e⟩ => ⟨_, _, _, _, a, k, b, rfl, hk, hb, o, e.symm⟩,
      fun ⟨_, _, _, _, a, k, b, e', hk, hb, o, e⟩ => by cases e'; exact ⟨a, k, hk, b, hb, o, e.symm⟩⟩
  · next h => exact ⟨nofun, fun ⟨_, _, _, _, _, _, _, e, _⟩ => (h _ _ _ _ e).elim⟩
variable {g : (c : Cells) → c.Ans} {table : Table} {handle : Digest} {c w : Config (Crew.scheme F Z)} {u : Late} {γ : Ghost E}
  {d : Low F Z} {side : Side E} {l : Pass.Noted}
theorem twinned_new (h : Rel F Z C g table handle c u γ d w side) {i r v x n} {c' : Config (Crew.scheme F Z)} {u' γ'}
    (a : Grows u γ u' γ') (hi : i ∉ C) (listed : .values (γ.under i r) v ∈ γ'.hashed)
    (event : .step i r (.inr (.values v)) (Crew.Output.other (.responseShares x)) [] ∈ c'.log.events) :
    Twinned c' γ' (met F Z k c.state (.step i r (.inr (.values v))) (some (.other (.responseShares x), n)) ++ l)
      (met F Z k d.state (.step i r (.inr (.values v))) (some (.other (.responseShares x), n))) := fun i' r' z m => by
  obtain ⟨t, rid, view, live, b, j, y, run, hk, hy, opens, e⟩ := mem_met.1 m
  cases e
  have same : (d.state i : State E).secrets = (c.state i : State E).secrets := by rw [h.lowered i hi]; rfl
  have fit := h.sound.runs i hi r
  rw [h.lowered i hi] at run
  obtain ⟨view', run', rfl⟩ : ∃ view', (c.state i : State E).run r = .told t rid view' live ∧ view = γ.under i r := by
    revert run
    show lowRun _ ((c.state i : State E).run r) = _ → _
    cases (c.state i : State E).run r <;> rintro ⟨⟩
    exact ⟨_, rfl, rfl⟩
  rw [run'] at fit
  obtain ⟨e, runs, -, o, rfl, low, -, mem⟩ := fit
  refine ⟨e, a.opened runs.1, runs.2.1, runs.2.2.1, o, v, x, a.hashed mem, low ▸ listed, by rw [low]; rfl, ?_, event,
    List.mem_append_left _ (mem_met.2 ⟨t, rid, _, live, b, j, y, run', hk, hy, same ▸ opens, by rw [same]; rfl⟩)⟩
  show (v b).isSome
  rw [hy]; rfl
theorem sim_kept {x} (sim : Sim F Z C g table handle x) (s t) (X X' : _ → ℝ≥0∞) (h : Both C g table handle s t)
    (le : ∀ r s' t', Both C g table handle s' t' → X (r, s') ≤ X' (r, t')) (top : ∀ y, X y ≤ 1)
    (broken : ∀ r (t' : Farther F Z), ¬ Apart F.toPrimitives t'.1.2.hashed → 1 ≤ X' (r, t')) :
    avg (fixed g (leftAt F Z C k x s)) X ≤ avg (fixed g (rightAt F Z C k x t)) X' := by
  obtain ⟨⟨c, u, γ⟩, l⟩ := s
  obtain ⟨⟨w, side⟩, ⟨d, n⟩, l'⟩ := t
  have rel : Rel F Z C g table handle c u γ d w side := h.tied
  have new : Leaves (fun y => Grows u γ y.2.2.1 y.2.2.2 → Twinned y.2.1 y.2.2.2 (met F Z k c.state x y.1 ++ l) (met F Z k d.state x y.1))
      (leftHost F Z C x (c, u, γ)) := by
    rcases x with _ | ⟨i, r, _ | (_ | _ | _ | _ | _ | _ | v)⟩ | _ | _ <;>
      try exact leaves_imp (leaves_true _) fun _ _ _ _ _ _ m => absurd m List.not_mem_nil
    refine leaves_imp (left_closes rel i r v) fun ⟨y, c', u', γ'⟩ p a => ?_
    rcases y with _ | ⟨_ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _), n⟩ <;> first
      | exact fun _ _ _ m => absurd m List.not_mem_nil | exact let ⟨b, e, f⟩ := p _ _ rfl; twinned_new rel a b e f
  rw [leftAt, right_kept x w side (d, n) l' fun i n => by
    have hi : i ∉ C := fun m => n (rel.log ▸ (rel.logs.corrupt.1 i).2 m)
    rw [rel.copies i hi, rel.lowered i hi]; exact (rel.sound.secrets i hi).1, fixed_map, fixed_map, avg_map, avg_map]
  refine avg_within (fun y m => And.intro (mem_fixed (left_grows keeps rel x) g y m)
    (And.intro (mem_fixed new g y m) (mem_fixed (hosting_keeps _ _ x (c, u, γ)) g y m))) (mem_fixed (right_shares x _) g)
    (sim (c, u, γ) ((w, side), d, n) _ _ rel (fun r s' t' tied => ?_) (fun y => ?_) fun r t' no => ?_) <;> dsimp only
  · split_ifs with a b
    exacts [le _ _ _ ⟨tied, fun j m => (congrArg State.secrets (a.2.2 j ((rel.logs.corrupt.1 j).2 m))).trans ((h.shares j m).trans (b j).symm),
      fun i r z m => (List.mem_append.1 m).elim (a.2.1 a.1.1 i r z) (h.twins.mono a.1.1 a.1.2 i r z)⟩, le_top, zero_le, zero_le]
  · split_ifs; exacts [top _, zero_le]
  · split_ifs; exacts [broken _ _ no, le_top]
end Graupel.Turns.Keys.FormZero.Wrap
