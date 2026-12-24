import Graupel.Resets.Proof.OuterBase
/-! # Graupel under copies: random functions in place of the PRF under the keys of honest pairs -/
noncomputable section
namespace Graupel.Resets.Upper
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Proof.Hops.Tool
open Common (Game avg avg_pure via_call via_self)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc pure_then serve_kept leaves_then leaves_serve lazy_of_fixed fixed_sample)
open Graupel.Out (seat step_keys serve_onto direct route deal_eq prf_true fixed_side settle avg_mix avg_serve keyed_via lazy_side
  cell tabled play_le)
open Graupel.Falls.Mirror (leaves_fixed pure_le)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count) {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Other keys -/
section
variable (κ : Party → Party → Key)
/-- The state with the keys κ i for party i. -/
def rekey (s : State E) : State E := { s with secrets := { s.secrets with keys := κ s.secrets.id } }
def rekeyed (q : Process E) : Process E := { q with state := rekey κ q.state }
def moved (w : World E) : World E := ⟨w.table, fun i => rekey κ (w.dealt i), w.procs.map (rekeyed κ)⟩
theorem step_rekey (s : State E) (r x) : step (rekey κ s) r x = (fun y => (y.1, rekey κ y.2)) <$> step s r x := by
  rw [show step s r x = seat s.secrets <$> step s r x from step_keys s.secrets.keys s.secrets s.run s.batch r x, map_twice]
  exact step_keys _ s.secrets s.run s.batch r x
theorem begin_rekey (s : State E) (x) : begin (rekey κ s) x = (fun y => (y.1, rekey κ y.2)) <$> begin s x := by
  unfold begin; dsimp only [rekey]; split_ifs <;> rfl
theorem code_moved (x : Move) (w : World E) : code C x (moved κ w) = (fun y => (y.1, moved κ y.2)) <$> code C x w := by
  rcases x with z | x | p | ⟨p, r, x⟩
  · rfl
  · simp only [code]
    split_ifs
    · rfl
    erw [begin_rekey, map_twice, map_twice]
    refine congrArg (· <$> _) (funext fun y => ?_)
    dsimp only
    split_ifs
    · rfl
    · simp only [moved, List.map_append]; rfl
  · simp only [code, moved, List.getElem?_map]
    cases w.procs[p]? with
    | none => rfl
    | some q => simp only [Option.map_some, Option.elim_some, Text.map_done, List.map_append]; rfl
  · simp only [code, moved, List.getElem?_map]
    cases w.procs[p]? with
    | none => rfl
    | some q =>
      dsimp only [Option.map_some, rekeyed]
      split_ifs
      swap; · rfl
      erw [step_rekey, map_twice, map_twice]
      refine congrArg (· <$> _) (funext fun y => ?_)
      simp only [List.map_set, Process.after]
      split_ifs <;> rfl
theorem who_moved (x : Move) (w : World E) : who x (moved κ w) = { who x w with keys := κ (who x w).id } := by
  rcases x with z | x | p | ⟨p, r, x⟩ <;> try rfl
  simp only [who, moved, List.getElem?_map]
  cases w.procs[p]? <;> rfl
theorem some_moved {w : World E} {P : Process E → Prop} : (∃ q ∈ (moved κ w).procs, P q) ↔ ∃ q ∈ w.procs, P (rekeyed κ q) := by
  simp only [moved, List.mem_map, exists_exists_and_eq_and]
theorem all_moved {w : World E} {P : Process E → Prop} : (∀ q ∈ (moved κ w).procs, P q) ↔ ∀ q ∈ w.procs, P (rekeyed κ q) := by
  simp only [moved, List.forall_mem_map]
theorem within_moved (w : World E) : (moved κ w).Within C ↔ w.Within C := by
  have keeps : (moved κ w).Keeps = w.Keeps := funext₂ fun _ _ => propext (some_moved κ)
  have chain : (moved κ w).Chain = w.Chain := funext fun _ => propext ((all_moved κ).trans (forall₂_congr fun _ _ => all_moved κ))
  have starts : (moved κ w).procs.map (·.start) = w.procs.map (·.start) := List.map_map
  simp only [World.Within, World.Budget, World.Joined, World.Good, World.blocks, World.attempts, keeps, chain, starts, some_moved]
  rfl
theorem signed_moved (w : World E) (m) : (moved κ w).Signed F C k m ↔ w.Signed F C k m := by
  simp only [World.Signed, some_moved]
  cases k <;> rfl
/-- The verdict reads no key. -/
theorem verdict_moved (ora : (z : Oracle) → Prog Z V z.Ans) (f) (w : World E) :
    verdict F C ora k f (moved κ w) = verdict F C ora k f w := by
  simp only [verdict, within_moved, signed_moved]
  rfl
end

/-! ## The hop -/
/-- The run in which hidden answers the keys of honest pairs. -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Adversary E) : Prog Z V Bool :=
  play ((fun y => (y.1, y.2, ())) <$> opening F T N C ora)
    (hosting C ora fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) (fun f g => verdict F C ora k f g.1) A
theorem routed_via (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed F T N C k ora hidden A).via r = routed F T N C k (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, via_play, opening_via, hosting_via, verdict_via, Hop.via_map]
  congr 1; funext y g; congr 1; funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Adversary E) : (toPrf F T N C k).run A () =
    aside Oracle.dist (routed F T N C k (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  unfold Layer.run toPrf routed play
  dsimp only
  congr 5
theorem hosting_tidy (ora : (z : Oracle) → Prog Z V z.Ans) (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ))
    {d w} (h : Tidy C d w) (x u) : Leaves (fun y => Tidy C d y.2.1) (hosting C ora answer x (w, u)) := by
  by_cases hx : x.isOracle
  · cases x <;> first | exact leaves_map _ fun _ => h | cases hx
  · rw [hosting_code C _ _ x hx]; exact leaves_then (leaves_serve (code_tidy h x) _ _) fun _ h => h
theorem hosting_moved (κ) (hidden : (c : PrfCall) → Prog Oracle Oracle.Ans c.Ans) {d w} (h : Tidy C d w)
    (fits : ∀ i ∉ C, primitives F (κ (d i).secrets.id) = route F C call hidden (d i).secrets) (x) :
    hosting C call (direct F) x (moved κ w, ()) = (fun r => (r.1, moved κ r.2.1, ())) <$>
      hosting C call (fun p x (u : Unit) => (·, u) <$> route F C call hidden p x) x (w, ()) := by
  by_cases hx : x.isOracle
  · cases x <;> first | rfl | cases hx
  rw [hosting_code C _ _ x hx, hosting_code C _ _ x hx, code_moved, who_moved, Text.serve_map, map_twice, map_twice]
  rcases code_who h x hx with ⟨y, e⟩ | ⟨i, c, e⟩ <;> rw [e]
  · rfl
  · exact congrArg (fun a => _ <$> (code C x w).serve (fun x (u : Unit) => (·, u) <$> a x) ()) (fits i c)
theorem real_le (A : Adversary E) : forge F T N C k A ≤ (prf F true).chance fun _ => (toPrf F T N C k).run A () := by
  rw [prf_true, toPrf_run, forge, game, chance_on]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, table, own, id, deal⟩ := deal_eq F T N
  simp only [routed, play, opening, deal, via_self, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  let κ (i j : Party) : Key := if min i j ∈ C ∨ max i j ∈ C then K₀ (min i j, max i j) else K (min i j, max i j)
  let d (i : Party) : State E := ⟨{ own x i with keys := fun j => K₀ (min i j, max i j) }, fun _ => .idle, fun _ => none⟩
  have fits (i) (h : i ∉ C) : primitives F (κ (d i).secrets.id) =
      route F C call (fun c => pure (F.prf (K c.1) c.2)) (d i).secrets := funext fun y => by
    rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or, κ, d]
    split_ifs <;> rfl
  have key {p p'} (e : p = p') (s t : World E × Unit) (h : s = (moved κ t.1, ()) ∧ Tidy C d t.1) :=
    (val_le_rel (h := fun x s => fixed g (hosting C call (direct F) x s)) (h' := fun x s => fixed g (hosting C call
      (fun p x (u : Unit) => (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x s))
      (fin := fun a s => fixed g (verdict F C call k a s.1) true) (fin' := fun a s => fixed g (verdict F C call k a s.1) true)
      (fun s t => s = (moved κ t.1, ()) ∧ Tidy C d t.1) (fun a s t h => by rw [h.1, verdict_moved])
      (fun y s t G G' h le => by
        rw [h.1, hosting_moved F C κ _ h.2 fits, fixed_map, avg_map]
        exact avg_le_avg fun r m => le _ _ _ ⟨rfl, leaves_fixed g (hosting_tidy C _ _ h.2 y ()) r m⟩) p s t h).trans_eq
      (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _ ⟨?_, rfl, nofun⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · simp only [moved, rekey, id, κ, List.map_nil]; congr!
theorem prf_false (A : Adversary E) : (prf F false).chance (fun _ => (toPrf F T N C k).run A ()) =
    (lazy Cell.dist (routed F T N C k cell tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl
/-- The lists change no answer. -/
theorem routed_le (A : Adversary E) : (lazy Cell.dist (routed F T N C k cell tabled A) (fun _ => none) true).toReal ≤
    (event F T N C k fun r => r.2.1).chance A := by
  rw [routed, ← chance_on]
  refine on_le Cell.dist (fun _ s (t : Real E) => s = (t.world, ())) (fun g G G' le => ?_) (fun g x s t G G' e le => ?_)
    (fun g f s t e => ?_) A
  · rw [first, fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · rw [e, host_avg, ← hosting_onto C cell (noting F C) (fun _ => ()) ?_ x t.world t.notes, fixed_map, avg_map]
    · exact avg_le_avg fun r _ => le _ _ _ rfl
    · rintro p (_ | _ | _) u <;> exact map_twice ..
  · cases e
    simp only [closing, then_map, fixed_bind, bind_true]
    rw [← avg_true]
    refine avg_le_avg fun b _ => (avg_const ..).ge.trans (avg_le_avg fun _ _ => (avg_const ..).ge.trans (avg_le_avg fun _ _ => ?_))
    cases b
    · exact zero_le
    · exact (PMF.pure_apply_self true).ge.trans (pure_le (a := True) (i := inferInstance) fun _ => rfl)
theorem forge_le (A : Adversary E) : forge F T N C k A ≤ advPrf F T N C A k + (event F T N C k fun r => r.2.1).chance A := by
  have swap : (prf F true).chance (fun _ => (toPrf F T N C k).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf F T N C k).run A ()) + advPrf F T N C A k := sub_le_iff_le_add'.1 (le_abs_self _)
  have := real_le F T N C k A
  have := prf_false F T N C k A
  have := routed_le F T N C k A
  linarith
end Graupel.Resets.Upper
