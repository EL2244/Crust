import Adaptive.Stmt
import Moulin.TTest
/-! Controls of the game with adaptive corruption: signed, with no good party, and not calm stay so after a corruption, and the static game is a case of it. -/
namespace Threshold.Moulin.Control
open Skel hiding upd
open Skel.Dist Classical
open E2E (Y upd)
variable {Q σ C τ : Type} {W : Num → Com} {p : Id} {w : World σ}

theorem honest_corruption {x : Id} : Honest (corruption W p) x ↔ Honest W x ∧ x ≠ p := by
  unfold Honest corruption; dsimp only
  by_cases c : x.1 = p.1
  · rw [if_pos c, List.mem_cons]
    exact ⟨fun h => ⟨⟨h.1, fun z => h.2 (.inr z)⟩, fun z => h.2 (.inl (by rw [z]))⟩,
      fun h => ⟨h.1.1, fun z => z.elim (fun e => h.2 (Prod.ext c e)) h.1.2⟩⟩
  · rw [if_neg c]; exact ⟨fun h => ⟨h, fun z => c (by rw [z])⟩, fun h => h.1⟩
theorem fit_corruption (h : ∀ d, (W d).Fit) (c : Corruptible W p) (d) : (corruption W p d).Fit := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h d
  refine ⟨a1, a2, a3, a4, ?_, a6, a7⟩
  show (if d = p.1 then p.2 :: (W d).bad else (W d).bad).length ≤ (W d).f
  split
  · next e => subst e; exact c.2
  · exact a5
theorem signed_corruption {pk M} (h : w.Signed W pk M) : w.Signed (corruption W p) pk M :=
  let ⟨d, A, L, a, b⟩ := h; ⟨d, A, L, a, fun i hi z => b i hi (honest_corruption.1 z).1⟩
theorem noGood_corruption (h : w.NoGood W) : w.NoGood (corruption W p) :=
  let ⟨r, ns, L, a, b, c⟩ := h; ⟨r, ns, L, a, fun x hx z => b x hx (honest_corruption.1 z).1, fun x hx z => c x hx (honest_corruption.1 z).1⟩
theorem calm_corruption {K : Clock} {t : Time} (h : Calm (corruption W p) K t) : Calm W K t := fun d u => by
  refine Nat.lt_of_le_of_lt ?_ (h d u)
  refine List.Nodup.length_le_of_subset (List.nodup_range.filter _) fun i m => ?_
  obtain ⟨a, b⟩ := List.mem_filter.1 m
  refine List.mem_filter.2 ⟨a, decide_eq_true ((of_decide_eq_true b).imp (fun z => ?_) id)⟩
  show i ∈ (if d = p.1 then p.2 :: (W d).bad else (W d).bad)
  split
  · exact List.mem_cons_of_mem _ z
  · exact z
/-- One party acts in a second process; another one is corrupted later, and the window is calm no more. -/
theorem calm_voided : Calm (W3 []) ⟨1, 5⟩ { acts := [((0, 2), 3)] } ∧ Corruptible (W3 []) (0, 0) ∧
    ¬ Calm (corruption (W3 []) (0, 0)) ⟨1, 5⟩ { now := 1000, acts := [((0, 2), 3)] } := by
  refine ⟨fun d u => ?_, ⟨⟨by decide, nofun⟩, by decide⟩, fun c => ?_⟩
  · have e : List.range (W3 [] d).N = [0, 1, 2] := rfl
    rw [e]
    simp only [List.filter]
    split <;> split <;> split <;> simp_all [W3]
  · have n : [0, 2].Nodup := by decide
    refine Nat.not_le.2 (c 0 0) (n.length_le_of_subset fun i m => ?_)
    have m : i = 0 ∨ i = 2 := by simpa using m
    rcases m with rfl | rfl
    · exact List.mem_filter.2 ⟨by decide, decide_eq_true (.inl (by decide))⟩
    · exact List.mem_filter.2 ⟨by decide, decide_eq_true (.inr ⟨3, by decide, by decide, by simp⟩)⟩

section
variable (cmd : C → Option (Cmd Q)) (st : (Num → Com) → World σ × τ → C → Prog Q Y (Ans × World σ × τ)) (t : τ)
/-- A corruption reveals secret, stored shares and stores; the party then takes no call; a corruption beyond the bound changes nothing. -/
theorem corruption_shows (h : Corruptible W p) : adaptive cmd st (W, w, t) (.corrupt p) =
    .ret (.inr ⟨w.secret p, w.files.filter (·.1 = p), (w.procs.filter (·.who = p)).map (·.store)⟩, corruption W p, w.shed p, t) := by
  simp only [adaptive, if_pos h, World.loot]
theorem afterCorruption_idle {c : C} (h : (cmd c).bind w.actor = some p) :
    adaptive cmd st (corruption W p, w, t) (.base c) = .ret (.inl (.seen []), corruption W p, w, t) :=
  if_neg fun z => (honest_corruption.1 (z p h)).2 rfl
theorem beyond_idle (h : (W p.1).f ≤ (W p.1).bad.length) : adaptive cmd st (W, w, t) (.corrupt p) = .ret (.inl (.seen []), W, w, t) := by
  simp only [adaptive, if_neg fun z : Corruptible W p => Nat.not_le.2 z.2 h]
end
/-- A corruption before any process names the committee strikes the key, and a claim then succeeds; after a start on the description the key stays, and a claim is idle. -/
theorem shed_claims (m : Machine Q σ) (h : ∀ P ∈ w.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1) {ek : Octets} (l : ek.length = 1184) :
    (w.shed p).ek p = none ∧ LazyTools.Rets (fun r => r.2.ek p = some ek.nat) (step m (corruption W p) (w.shed p) (.claim p ek)) := by
  have e : (w.shed p).ek p = none := by rw [World.shed, if_pos h]; exact if_pos rfl
  refine ⟨e, ?_⟩
  simp only [step, LazyTools.Rets]
  rw [if_pos ⟨fun z => (honest_corruption.1 z).2 rfl, e, l⟩]; exact if_pos rfl
theorem shed_keeps (h : ∃ P ∈ w.procs, P.who.1 = p.1 ∨ P.task.other = p.1) : w.shed p = w :=
  if_neg fun z => let ⟨P, a, b⟩ := h; b.elim (z P a).1 (z P a).2
theorem kept_claims_not (m : Machine Q σ) (h : ∃ P ∈ w.procs, P.who.1 = p.1 ∨ P.task.other = p.1) (e : w.ek p ≠ none) (ek : Octets) :
    step m (corruption W p) (w.shed p) (.claim p ek) = .ret (.seen [], w) := by
  rw [shed_keeps h, step, if_neg fun z => e z.2.1]
theorem shed_procs : (w.shed p).procs = w.procs ∧ (w.shed p).begun = w.begun := by unfold World.shed; split <;> exact ⟨rfl, rfl⟩
theorem afterCorruption_makes_not (m : Machine Q σ) : step m (corruption W p) w (.make p) = .ret (.seen [], w) :=
  if_neg fun z => (honest_corruption.1 z.1).2 rfl
/-- Each command keeps the premise of hits and the bound on the sets. -/
theorem said_kept_late (m : Machine Q σ) (s : State σ Unit) (hp : ∀ P ∈ s.2.1.procs, P.said <+: P.calls) (hW : ∀ d, (s.1 d).Fit) (c) :
    LazyTools.Rets (fun r => (∀ P ∈ r.2.2.1.procs, P.said <+: P.calls) ∧ ∀ d, (r.2.1 d).Fit) (stepA m s c) := by
  cases c with
  | base c =>
    simp only [stepA, adaptive]
    split
    · exact ((said_kept m s.1 s.2.1 hp c).map (p' := fun r : Ans × World σ × Unit => ∀ P ∈ r.2.1.procs, P.said <+: P.calls) fun _ h => h).map
        fun _ h => ⟨h, hW⟩
    · exact ⟨hp, hW⟩
  | corrupt p =>
    simp only [stepA, adaptive, LazyTools.Rets]
    split
    · next h => exact ⟨fun P a => hp P ((shed_procs (w := s.2.1) (p := p)).1 ▸ a), fit_corruption hW h⟩
    · exact ⟨hp, hW⟩

/-- An adversary of the static game, in the game with adaptive corruption. -/
def lifted {F : Type} : Prog (Cmd Q) Ans F → Prog (Adaptive (Cmd Q)) (Ans ⊕ Loot σ) F
  | .ret o => .ret o
  | .ask c k => .ask (.base c) fun a => match a with | .inl a => lifted (k a) | _ => Prog.fail
  | .coin d k => .coin d fun b => lifted (k b)
def Owned (W : Num → Com) (w : World σ) : Prop := (∀ x ∈ w.files, Honest W x.1) ∧ ∀ P ∈ w.procs, Honest W P.who
theorem owned_run (m : Machine Q σ) (h : Owned W w) (P c priv put) (a : Honest W P.who) (b : ∀ s y, ∀ x ∈ put s y, Honest W x.who) :
    LazyTools.Rets (fun r => Owned W r.2) (w.run m P c priv put) := LazyTools.rets_map _ fun _ =>
  ⟨fun x z => (List.mem_append.1 z).elim (fun z => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 z; exact a) (h.1 x), b _ _⟩
theorem owned_step (m : Machine Q σ) (h : Owned W w) (c : Cmd Q) : LazyTools.Rets (fun r => Owned W r.2) (step m W w c) := by
  cases c with
  | xof p => exact fun _ => h
  | make p => simp only [step]; split; exact fun ys _ => LazyTools.rets_map _ fun _ => h; exact h
  | claim p ek => simp only [step, LazyTools.Rets]; split <;> exact h
  | hear p inp => simp only [step]; split; exact LazyTools.rets_map _ fun _ => h; exact h
  | copy j kg =>
    exact ⟨h.1, fun P m => (List.mem_append.1 m).elim (h.2 P) fun m => h.2 P (List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1))⟩
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split
      · next o => exact owned_run m h _ _ _ _ o fun _ _ x z => (List.mem_append.1 z).elim (h.2 x) fun z => List.mem_singleton.1 z ▸ o
      · exact h
    · exact h
  | call j e inp msg =>
    simp only [step]
    split
    · next P a =>
      have o := h.2 P (List.mem_of_getElem? a)
      split
      · exact owned_run m h _ _ _ _ o fun _ _ x z => (List.mem_or_eq_of_mem_set z).elim (h.2 x) fun z => by subst z; split <;> exact o
      · exact h
    · exact h
/-- On such worlds the test of the actor refuses only what step refuses. -/
theorem late_base (m : Machine Q σ) (h : Owned W w) (c : Cmd Q) :
    stepA m (W, w, ()) (.base c) = (step m W w c).map fun r => (.inl r.1, W, r.2, ()) := by
  simp only [stepA, adaptive, step0, Option.bind_some]
  split
  · exact Orc.map_map' ..
  · next n =>
    have pr : ∀ j : Nat, ∀ p ∈ w.procs[j]?.map (·.who), Honest W p := fun j p z => by
      obtain ⟨P, a, rfl⟩ := Option.map_eq_some_iff.1 z; exact h.2 P (List.mem_of_getElem? a)
    cases c with
    | call j => exact absurd (pr j) n
    | copy j => exact absurd (pr j) n
    | start p e other a b inp coins =>
      have o : ¬ Honest W p := fun z => n fun _ e => by cases e; exact z
      simp only [step]
      split
      · rw [if_neg o]; rfl
      · rfl
    | hear p inp =>
      have o : ¬ Honest W p := fun z => n fun _ e => by cases e; exact z
      simp only [step]
      split
      · next x e =>
        obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 e
        have a := h.1 z (List.mem_filter.1 (List.mem_of_find?_eq_some hz)).1
        have b := List.find?_some hz
        rw [show z.1 = p from of_decide_eq_true b] at a
        exact absurd a o
      · rfl
    | _ => exact absurd (fun _ e => nomatch e) n
theorem bind_rets {A α β : Type} {I : α → Prop} {T : Prog Q A α} {ρ : Type} (st : Step ρ Q A) (h : LazyTools.Rets I T) {f g : α × ρ → Rat}
    (e : ∀ r, I r.1 → f r = g r) : ∀ s, (T.run st s).E f = (T.run st s).E g := by
  induction T with
  | ret x => intro s; simp only [Prog.run, E_pure]; exact e _ h
  | ask q k ih => intro s; simp only [Prog.run, E_bind]; exact E_congr _ fun r => ih r.1 (h _) r.2
  | coin d k ih => intro s; simp only [Prog.run, E_bind]; exact E_congr_supp fun b hb => ih b (h b hb) s
theorem lifted_via {F ρ : Type} (m : Machine Q σ) (st : Step ρ Q Y) (g : F → World σ → ρ → Rat) (A : Prog (Cmd Q) Ans F) : ∀ w s, Owned W w →
    (((lifted A).via (stepA m) (W, w, ())).run st s).E (fun r => if r.1.2.1 = W then g r.1.1 r.1.2.2.1 r.2 else 0) =
      ((A.via (step m W) w).run st s).E fun r => g r.1.1 r.1.2 r.2 := by
  induction A with
  | ret o => intro w s _; simp [lifted, Prog.via, Prog.run]
  | coin d k ih => intro w s h; simp only [lifted, Prog.via, Prog.run, E_bind]; exact E_congr _ fun b => ih b w s h
  | ask c k ih =>
    intro w s h
    simp only [lifted, Prog.via, late_base m h, Prog.E_run_bind, Prog.E_run_map]
    exact bind_rets (β := Unit) st (owned_step m h c) (fun r o => ih r.1.1 r.1.2 r.2 o) s
theorem lifted_keeps {F : Type} (m : Machine Q σ) (A : Prog (Cmd Q) Ans F) : ∀ s : State σ Unit,
    LazyTools.Rets (fun r => r.2.1 = s.1) ((lifted A).via (stepA m) s) := by
  induction A with
  | ret o => exact fun _ => rfl
  | coin d k ih => exact fun s b _ => ih b s
  | ask c k ih =>
    intro s
    simp only [lifted, Prog.via, stepA, adaptive]
    split
    · rw [Orc.map_bind']; exact LazyTools.rets_bind _ fun r => ih r.1 (s.1, r.2)
    · exact ih _ s
/-- **The static game is the game without adaptive corruption.** -/
theorem static_case (m : Machine XQ σ) (v) (A : Adv XQ) :
    chance (stepA m) (W, start σ, ()) (fun o s => won m s.1 s.2.1 v o) (lifted A) = succ m W v A := by
  have e : (inferInstance : DecidableEq XQ) = fun a b => propDecidable (a = b) := funext fun _ => funext fun _ => Subsingleton.elim ..
  unfold succ chance Pr
  rw [← e, Prog.E_run_bind, Prog.E_run_bind,
    ← lifted_via (W := W) m _ (fun o w s => ((won m W w v o).run (lazy (MM.univ Y)) s).E fun x => ind x.1) A (start σ) _ ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩]
  exact bind_rets (β := Unit) _ (lifted_keeps m A (W, start σ, ())) (fun r (z : r.1.2.1 = W) => by rw [if_pos z, ← z]) _
end Threshold.Moulin.Control
