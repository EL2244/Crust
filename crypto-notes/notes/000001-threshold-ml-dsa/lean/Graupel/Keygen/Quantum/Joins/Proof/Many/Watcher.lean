import Graupel.Keygen.Quantum.Joins.Proof.Many.Quiet
import Graupel.Keygen.Joins.Proof.Many.Second
/-! # The second reduction, with the further oracles of the later game private -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Second
open Classical Function Common Whole _root_.Graupel.Keygen.Joins
open Links (Tools)
open Graupel.Proof.Whole (costs_map costs_then costs_ite costs_via sided)
open Links.Joins (Among among' outside many)
open Links.Joins.Many (Desk watching second rate rate_outside low_answer resent sit_visit handOn)
open Links.Joins.Split (owner)
open Whole.Joins (lacking)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {O α β : Type} {RO : O → Type} {F : Later O RO Λ.Hist α}
  {ρ : Routing O RO} {Q g : ℕ}

variable (N C F ρ) in
abbrev Below := Line Λ (lacking N C (F.over ρ)) ⊕ Λ.Secret Λ.Name Λ.Hist
variable (N C F ρ) in
abbrev Below.Ans : Below N C F ρ → Type := Two (Line.Ans Λ (lacking N C (F.over ρ))) (Tools.Secret.Ans Λ)
variable (N C F ρ) in
abbrev Code := Prog (Below N C F ρ ⊕ ρ.Z) (Two (Below.Ans N C F ρ) ρ.V)
def up : (y : (Links.Joins.Call Λ (lacking N C (F.over ρ)) ⊕ Names) ⊕ Λ.Secret Λ.Name Λ.Hist) →
    Code N C F ρ (Two (Tamper.Named (Links.Joins.Call.Ans Λ (lacking N C (F.over ρ))) Names) (Tools.Secret.Ans Λ) y)
  | .inl x => .ask (.inl (.inl (.inl x))) .ret | .inr z => .ask (.inl (.inr z)) .ret
def down : (y : Below N C F ρ) → Links.Joins.Single Λ (lacking N C (F.over ρ)) (Below.Ans N C F ρ y)
  | .inl (.inl x) => .ask (.inl x) .ret | .inl (.inr z) => .ask (.inl (.inl (.inr (.inl (.inl z))))) .ret | .inr z => .ask (.inr z) .ret
/-- The calls of the later game go to the first line for a marked move, and else to the second. -/
def routed : Bool → (y : Oracle ⊕ ρ.Z) → Code N C F ρ (Two Oracle.Ans ρ.V y)
  | true, .inl z => .ask (.inl (.inl (.inl (.inl (.inr (.inl (.inl z))))))) .ret
  | false, .inl z => .ask (.inl (.inl (.inr z))) .ret
  | _, .inr z => .ask (.inr z) .ret
variable (T N C loads F ρ Q g) in
@[reducible] def watcher : Layer Unit (Tamper.Named (Among.Ans Λ (F.over ρ)) Names) α Unit (Below.Ans N C F ρ) α where
  σ := Desk Λ (F.over ρ)
  Z := ρ.Z
  V := ρ.V
  ν := ρ.ν
  first _ := pure ((), (default, none, (F.over ρ).init), [])
  host
    | .inl (.later x), u => (fun r => (r.1, (u.1.1, u.1.2.1, r.2, u.1.2.2.2), u.2)) <$>
        ((F.answer x u.1.2.2.1).via ρ.route).via (routed (F.isOracle x))
    | x, u => (watching T N C loads (F.over ρ) Q g x u).via up
  last a _ := pure a

/-! ## The run is the second reduction -/
abbrev Tab (ρ : Routing O RO) := (z : ρ.Z) → Option (ρ.V z)
def put (u : Desk Λ (F.over ρ) × Tab ρ) : Desk Λ (F.over ρ) := ((u.1.1.1, u.1.1.2.1, u.1.1.2.2.1, u.2), u.1.2)
theorem up_down (p : Links.Joins.Single Λ (lacking N C (F.over ρ)) β) (t : Tab ρ) :
    ((p.via up).serve (keeps ρ.ν) t).via down = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z <;> exact congrArg (Prog.ask _) (funext ih)
theorem routed_down (b : Bool) (p : Prog (Oracle ⊕ ρ.Z) (Two Oracle.Ans ρ.V) β) (t : Tab ρ) :
    ((p.via (routed (N := N) (C := C) (F := F) b)).serve (keeps ρ.ν) t).via down =
      ((p.serve (keeps ρ.ν) t).via fun z => (.ask (.inl (.inl (.inl z))) .ret : Links.Base Λ _)).via (outside Λ _) := by
  rw [serve_via, via_serve, via_via, via_serve]
  refine congrArg (fun h => p.serve h t) (funext fun y => funext fun t => ?_)
  rcases y with z | z
  · cases b <;> rfl
  · have e : (routed (N := N) (C := C) (F := F) b (.inr z)).serve (keeps ρ.ν) t = keeps ρ.ν (.inr z) t := by cases b <;> exact serve_call ..
    rw [e]; unfold keeps; dsimp only; split <;> rfl
theorem watching_put (x) (hx : ∀ y, x ≠ .inl (.later y)) (u : Desk Λ (F.over ρ)) (t : Tab ρ) :
    (fun r => (r.1, put (r.2, t))) <$> watching T N C loads (F.over ρ) Q g x u = watching T N C loads (F.over ρ) Q g x (put (u, t)) := by
  rcases x with (z | n | ⟨n, x⟩ | x) | σ
  · exact Functor.map_map ..
  · rfl
  · simp only [watching, put]
    split_ifs with f
    swap; · rfl
    split
    · rename_i y _
      have e := sit_visit (T := T) (N := N) (C := C) (loads := loads) f y (u.1.2.2.1, t)
      rw [sit_visit f, via_map, Functor.map_map, Functor.map_map]
      refine .trans ?_ (congrArg (fun p => _ <$> Prog.via (outside Λ (lacking N C (F.over ρ))) p) e).symm
      rw [via_map, Functor.map_map]
      refine congrArg (· <$> _) (funext fun r => ?_)
      obtain ⟨a, y, _ | p⟩ := r <;> simp only [owner, handOn] <;> split_ifs <;> rfl
    · rfl
    · rfl
  · exact (hx x rfl).elim
  · by_cases a : ¬ (u.2.length < Q ∧ u.2.lookup u.1.1 = none)
    · exact (congrArg (_ <$> ·) (if_pos a)).trans (Eq.symm (if_pos a))
    refine (congrArg (_ <$> ·) (if_neg a)).trans (.trans ?_ (Eq.symm (if_neg a)))
    by_cases b : u.2.length = g
    · exact (congrArg (_ <$> ·) (if_pos b)).trans (Eq.symm (if_pos b))
    · exact (congrArg (_ <$> ·) (if_neg b)).trans ((Functor.map_map ..).trans (Eq.symm (if_neg b)))
theorem run_watcher (A : (many Λ T N C loads (F.over ρ) Q).Adversary) : ((watcher T N C loads F ρ Q g).run A ()).via down =
    Prod.fst <$> (A ()).serve (watching T N C loads (F.over ρ) Q g) ((default, none, (F.over ρ).init), []) := by
  have e := serve_abs (put (F := F) (ρ := ρ)) (h := fun x u => ((fun r => (r.1.1, r.1.2, r.2)) <$>
    ((watcher T N C loads F ρ Q g).host x u.1).serve (keeps ρ.ν) u.2).via down) (h' := watching T N C loads (F.over ρ) Q g) (fun x u => ?_) (A ())
    (((default, none, (F.over ρ).init), []), fun _ => none)
  · refine .trans ?_ (congrArg (Prod.fst <$> ·) e)
    rw [Functor.map_map, ← via_serve, ← via_map]
    refine congrArg (Prog.via down) ?_
    show Prod.fst <$> Prog.serve _ (Prod.fst <$> (A ()).serve (watcher T N C loads F ρ Q g).host _) _ = _
    rw [serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  have other (x) (hx : ∀ y, x ≠ .inl (.later y)) : (fun r => (r.1, put r.2)) <$> (((fun r => (r.1.1, r.1.2, r.2)) <$>
      ((watching T N C loads (F.over ρ) Q g x u.1).via up).serve (keeps ρ.ν) u.2).via down) = watching T N C loads (F.over ρ) Q g x (put u) := by
    rw [via_map, up_down, Functor.map_map, Functor.map_map]; exact watching_put x hx u.1 u.2
  rcases x with (z | n | ⟨n, x⟩ | x) | σ
  any_goals exact other _ nofun
  show _ <$> Prog.via _ (_ <$> Prog.serve _ (_ <$> _) _) = _ <$> Prog.via _ (Prog.via _ (_ <$> _))
  rw [serve_map, Functor.map_map, via_map, routed_down]
  erw [via_map, via_map, Functor.map_map, Functor.map_map]
  rfl
theorem aside_down (p : Prog (Below N C F ρ) (Below.Ans N C F ρ) β) :
    (aside (Tools.Secret.dist Λ) p).via joined = aside (Tools.Secret.dist Λ) (p.via down) := by
  rw [aside, aside, via_map, via_serve, serve_via]
  refine congrArg (fun h => Prod.fst <$> p.serve h _) (funext fun y => funext fun t => ?_)
  rcases y with (x | z) | z
  iterate 2 rfl
  refine .trans ?_ (bind_pure _).symm
  unfold keeps; dsimp only; split <;> rfl
theorem joined_watcher (A : (many Λ T N C loads (F.over ρ) Q).Adversary) :
    (aside (Tools.Secret.dist Λ) ((watcher T N C loads F ρ Q g).run A ())).via joined = second g A () := by
  rw [aside_down, run_watcher]; rfl

/-! ## Counts -/
theorem rate_watching {F : After Λ.Hist α} (x : Among Λ F ⊕ Names) (hx : ∀ y, x ≠ .inl (.later y)) (u) : Proof.Whole.Costs (sided (rate 1 1 0) 0)
    (watching T N C loads F Q g x u) (1 * (among' Links.Joins.isOracle x).toNat + 1 * (among' Links.Joins.isHash x).toNat +
      131 * (among' Links.Joins.isMessage x).toNat) := by
  rcases x with (z | n | ⟨n, x⟩ | x) | σ
  · refine costs_then (rate_outside _) ?_
    rcases z with z | z <;> simp [among', Links.Many.low, Links.Joins.isOracle, Links.Joins.isHash, Links.Joins.isMessage]
  · trivial
  · simp only [watching]
    split_ifs with f
    swap; · trivial
    split
    · exact costs_map (costs_via rate_outside (costs_map (low_answer (a := 1) (b := 1) (k := 131) le_rfl x f _)))
    · refine ⟨?_, fun _ => trivial⟩
      rcases x with x | z | x | y
      · exact f.elim
      all_goals simp [sided, rate, resent, among', Links.Joins.isOracle, Links.Joins.isHash, Links.Joins.isMessage]
    · trivial
  · exact (hx x rfl).elim
  · exact costs_ite (fun _ => trivial) (costs_ite (fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩) fun _ _ => trivial)
theorem acts_watcher (answers : Answers F ρ) {A : (many Λ T N C loads (F.over ρ) Q).Adversary} {q d h M : ℕ} (u : Acts shared q d h A)
    (s : Law.Calls moves (A ()) M) : Acts (onBelow (onBelow direct)) q d (h + 131 * M) ((watcher T N C loads F ρ Q g).run A) := by
  have : Nonempty α := some_out some_among (A ())
  refine Acts.run (R := Tamper.Named (Among.Ans Λ (F.over ρ)) Names) u (watcher T N C loads F ρ Q g) (k := 1) (w := 131) (w₁ := 0) (w₃ := 0)
    (B := fun _ => True) ?_ (fun _ => s) (fun _ => trivial) (fun x t hx _ => Law.calls_iff.1 ?_) fun _ _ _ => trivial
  · rintro (((z | z) | _ | _ | x) | _) t hx <;> try cases hx
    iterate 2 exact ⟨_, by exact ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
    have hx : F.isOracle x = true := hx
    obtain ⟨f, plain, e⟩ := answers x t.1.2.2.1 hx
    refine ⟨f.via (routed true), ?_, ?_⟩
    · have stop {p : Prog (Oracle ⊕ ρ.Z) (Two Oracle.Ans ρ.V) (F.R x)} (v : Law.Plain (fun _ => true) p 0) : ∃ b, p = .ret b := by
        rcases p with b | _ | _
        exacts [⟨b, rfl⟩, v.elim, absurd v.2.1 (lt_irrefl 0)]
      rcases f with b | _ | ⟨z | z, k⟩
      · trivial
      · exact plain.elim
      · exact ⟨rfl, fun r => let ⟨b, e⟩ := stop (plain.2.2 r); ⟨b, congrArg (Prog.via (routed true)) e⟩⟩
      · refine ⟨one_pos, fun r => ?_⟩
        obtain ⟨b, e⟩ := stop (plain.2.2 r)
        show Leans _ ((k r).via (routed true)) _
        rw [e]; trivial
    · show _ <$> Prog.via (routed (F.isOracle x)) _ = _
      rw [hx, e, via_map, Functor.map_map]; rfl
  have other (x) (hx : ¬ shared x) (hx' : ∀ y, x ≠ .inl (.later y)) : Law.Calls (onBelow (onBelow (onBelow direct)))
      ((watching T N C loads (F.over ρ) Q g x t).via up) (131 * (moves x).toNat) := by
    refine Law.calls_mono ((costs_via (w' := fun y => (onBelow (onBelow (onBelow direct)) y).toNat) (fun y => ?_)
      (rate_watching x hx' t)).calls fun _ => le_rfl) (moves_le x hx (by omega))
    rcases y with ((y | y | y | y) | y) | y
    any_goals exact ⟨Nat.zero_le _, fun _ => trivial⟩
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  rcases x with (z | n | ⟨n, x⟩ | x) | σ
  any_goals exact other _ hx nofun
  have hx : F.isOracle x = false := Bool.eq_false_iff.2 hx
  refine Law.calls_map.2 (Law.calls_mono ((costs_via (w := fun _ => 0) (w' := fun y => (onBelow (onBelow (onBelow direct)) y).toNat)
    (fun y => ?_) (Links.Joins.weighs_free _)).calls fun _ => le_rfl) (Nat.zero_le _))
  rw [hx]
  rcases y with z | z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem acts_second (answers : Answers F ρ) {A : (many Λ T N C loads (F.over ρ) Q).Adversary} {q d h M : ℕ} (u : Acts shared q d h A)
    (s : Law.Calls moves (A ()) M) (few : Law.Calls orders (second g A ()) M) :
    Acts onG q d (h + 131 * M + 256 * M) fun _ : Unit => quiet (logged (second g A)) := by
  have : Nonempty α := some_out some_among (A ())
  have ne : ∀ x, Nonempty (Line.Ans Λ (lacking N C (F.over ρ)) x) := fun | .inl x => some_wire x | .inr z => some_call (.inl z)
  have ne' : ∀ z, Nonempty (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist) z) := fun z => ⟨(Tools.Secret.dist Λ z).support_nonempty.some⟩
  have a := acts_recorder (T := T) (N := N) (C := C) (loads := loads) ((acts_watcher (g := g) answers u s).aside (Tools.Secret.dist Λ))
    ((joined_watcher A).symm ▸ few)
  have e : (fun _ : Unit => (aside (Tools.Secret.dist Λ) ((watcher T N C loads F ρ Q g).run A ())).via joined) = second g A :=
    funext fun _ => joined_watcher A
  exact e ▸ a
end Graupel.Keygen.Quantum.Joins.Second
