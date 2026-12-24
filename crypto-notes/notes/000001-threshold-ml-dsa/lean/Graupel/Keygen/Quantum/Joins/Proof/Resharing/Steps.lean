import Graupel.Keygen.Quantum.Joins.Statement.Resharing
import Graupel.Keygen.Joins.Proof.Resharing.Top
/-! # The draw of the keys may wait past calls of the oracle for weights -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common Common.Threshold _root_.Graupel.Keygen.Joins

section
variable {O D α β : Type} {RO : O → Type} (T N : ℕ) (C : Finset Party) {F : Later O RO D α} (μ : PMF F.S)
def unready (s : F.S) := recast (F := readied F μ) (G := F.from s) fun x => .ask (.later x) .ret
variable {μ} (quiet : ∀ x, F.isOracle x → ∃ q : Prog O RO (F.R x), ∀ g, F.answer x g = (·, g) <$> q)
  (up : (z : Oracle) → Prog O RO z.Ans)
include quiet
theorem serve_readied (K : Party × Party → Key) (φ : α × Keygen.Joins.Ideal.Stage D × F.S → Prog O RO β) (s₀ : F.S)
    (p : Prog (Keygen.Joins.Ideal.Call (readied F μ)) (Keygen.Joins.Ideal.Call.Ans _) α) (σ u) :
    (p.serve (Keygen.Joins.Ideal.answer T N C (readied F μ) up K) (σ, u) >>= fun r => sample (Keygen.Joins.ready (μ := μ) r.2.2) >>= fun g => φ (r.1, r.2.1, g)).Same
      (sample (Keygen.Joins.ready (μ := μ) u) >>= fun g => (p.via (unready μ s₀)).serve (Keygen.Joins.Ideal.answer T N C (F.from s₀) up K) (σ, g) >>= φ) := by
  induction p using Prog.induction_do generalizing σ u with
  | hp a => exact .refl _
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, via_bind, via_sample]
    exact (Prog.Same.right _ fun b => ih b σ u).trans (.sample_swap _ _ _)
  | hc x k ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc, via_bind, via_call]
    have still {γ : Type} (q : Prog O RO γ) (f : γ → x.Ans × Keygen.Joins.Ideal.Stage D)
        (a : Keygen.Joins.Ideal.answer T N C (readied F μ) up K x (σ, u) = (fun v => ((f v).1, (f v).2, u)) <$> q)
        (b : ∀ g, (unready μ s₀ x).serve (Keygen.Joins.Ideal.answer T N C (F.from s₀) up K) (σ, g) = (fun v => ((f v).1, (f v).2, g)) <$> q) :
        (Keygen.Joins.Ideal.answer T N C (readied F μ) up K x (σ, u) >>= fun r =>
          (k r.1).serve (Keygen.Joins.Ideal.answer T N C (readied F μ) up K) r.2 >>= fun r =>
            sample (Keygen.Joins.ready (μ := μ) r.2.2) >>= fun g => φ (r.1, r.2.1, g)).Same
        (sample (Keygen.Joins.ready (μ := μ) u) >>= fun g => (unready μ s₀ x).serve (Keygen.Joins.Ideal.answer T N C (F.from s₀) up K) (σ, g) >>= fun r =>
          ((k r.1).via (unready μ s₀)).serve (Keygen.Joins.Ideal.answer T N C (F.from s₀) up K) r.2 >>= φ) := by
      simp only [a, b, bind_map_left]
      exact (Prog.Same.right _ fun v => ih _ _ u).trans (Prog.Same.sample_comm _ _ _).symm
    cases x with
    | later x =>
      by_cases hx : F.isOracle x
      · obtain ⟨q, e⟩ := quiet x hx
        refine still q (·, σ) ?_ fun g => (serve_call ..).trans ?_
        · simp only [Keygen.Joins.Ideal.answer, readied, if_pos hx, e, Functor.map_map]
        · simp only [Keygen.Joins.Ideal.answer, e, Functor.map_map]; rfl
      · have e (g) : (unready μ s₀ (.later x)).serve (Keygen.Joins.Ideal.answer T N C (F.from s₀) up K) (σ, g) =
            (fun r => (r.1, σ, r.2)) <$> F.answer x g := serve_call ..
        have e' : Keygen.Joins.Ideal.answer T N C (readied F μ) up K (.later x) (σ, u) = sample (Keygen.Joins.ready (μ := μ) u) >>= fun g =>
            (fun r => (r.1, σ, .inr r.2)) <$> F.answer x g := by
          simp only [Keygen.Joins.Ideal.answer, readied, if_neg hx, Later.drawn, _root_.map_bind, map_pure]; rfl
        rw [e']
        refine .trans (.of_eq (LawfulMonad.bind_assoc ..)) (.right _ fun g => ?_)
        rw [e]
        refine .trans (.of_eq (bind_map_left ..)) (.symm (.trans (.of_eq (bind_map_left ..)) (.symm ?_)))
        exact .right _ fun r => (ih _ _ _).trans (.sample_pure _ _)
    | oracle z => exact still (up z) (·, σ) rfl fun g => serve_call ..
    | choose c =>
      cases σ with
      | choosing κ => exact still (sample (c.draw κ)) (fun κ => (_, .naming κ)) rfl fun g => serve_call ..
      | _ => exact still (pure ()) (fun _ => (none, _)) rfl fun g => rfl
    | name d => cases σ <;> exact still (pure ()) (fun _ => ((), _)) rfl fun g => rfl
    | store i =>
      cases σ with
      | storing κ d S =>
        by_cases h : i ∈ Whole.honest N C ∧ i ∉ S
        · have e (g) : (unready μ s₀ (.store i)).serve (Keygen.Joins.Ideal.answer T N C (F.from s₀) up K) (.storing κ d S, g) =
              Keygen.Joins.Ideal.answer T N C (F.from s₀) up K (.store i) (.storing κ d S, g) := serve_call ..
          simp only [e, Keygen.Joins.Ideal.answer, if_pos h, pure_bind]
          refine (ih _ _ _).trans ?_
          rcases u with l | g
          · exact (Prog.Same.sample_map _ _ _).trans (Prog.Same.symm (Prog.Same.sample_map μ (l.foldr F.store) _))
          · exact (Prog.Same.sample_pure _ _).trans (Prog.Same.symm (Prog.Same.sample_pure g _))
        · exact still (pure ()) (fun _ => ((), _)) (congrArg (fun y => pure ((), y)) (if_neg h))
            fun g => (serve_call ..).trans (congrArg (fun y => pure ((), y)) (if_neg h))
      | _ => exact still (pure ()) (fun _ => ((), _)) rfl fun g => rfl
theorem play_readied (law : Key → PMF Key) (B : Keygen.Joins.Ideal.Adversary (readied F μ)) (φ : α × Keygen.Joins.Ideal.Stage D × F.S → Prog O RO β) :
    (Keygen.Joins.Ideal.play T N C (readied F μ) up law B >>= fun r => sample (Keygen.Joins.ready (μ := μ) r.2.2) >>= fun g => φ (r.1, r.2.1, g)).Same
      (sample μ >>= fun s => Keygen.Joins.Ideal.play T N C (F.from s) up law (fun t => (B t).via (unready μ s)) >>= φ) := by
  have same (s s' : F.S) (κ K) (p : Prog (Keygen.Joins.Ideal.Call (readied F μ)) (Keygen.Joins.Ideal.Call.Ans _) α) (u) :
      (p.via (unready μ s)).serve (Keygen.Joins.Ideal.answer T N C (F.from s) up K) (.choosing κ, u) =
        (p.via (unready μ s')).serve (Keygen.Joins.Ideal.answer T N C (F.from s') up K) (.choosing κ, u) := by
    rw [serve_via, serve_via]
    congr 1; funext x ⟨σ, g⟩
    cases x <;> cases σ <;> rfl
  simp only [Keygen.Joins.Ideal.play, LawfulMonad.bind_assoc]
  refine .trans (.right _ fun κ => ?_) (Prog.Same.sample_comm _ _ _).symm
  refine .trans (.right _ fun K => ?_) (Prog.Same.sample_swap _ _ _)
  refine (serve_readied T N C quiet up K φ F.init _ _ _).trans ((Prog.Same.sample_map _ _ _).trans (.right _ fun s => .of_eq ?_))
  exact congrArg (· >>= φ) (same _ s ..)
end

namespace Moving
open Reshare Reshare.Joins
open Reshare.Strong (Win pointGoal Generated.course)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {Λ : Links.Tools} {c : Count} {α : Type}
  {win : Win E L kem α} {out : α → α} (B : Keygen.Joins.Ideal.Adversary ((game F C Λ c win out).over weights))
theorem quiet (x) (hx : (moving F C Λ c win out).isOracle x) :
    ∃ q : Prog Reshare.Oracles Reshare.Oracles.Ans _, ∀ g, (moving F C Λ c win out).answer x g = (·, g) <$> q := by
  rcases x with _ | z | _ <;> first | cases hx; done | skip
  exact ⟨call (Sum.inr z), fun _ => rfl⟩
theorem answers : Answers (game F C Λ c win out) weights := by
  rintro (_ | z | _) s hx <;> first | cases hx; done | skip
  exact ⟨call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
/-- The adversary before the later game of Reshare.Joins. -/
abbrev before : Keygen.Joins.Ideal.Adversary (Reshare.Joins.later F C Λ c win out) := fun t => (B t).via (back F C Λ c win out)
def playing := Keygen.Joins.Ideal.play (L.t 0) (L.n 0) (bad C 0) (game F C Λ c win out) (fun z => call (Sum.inl z)) seeds
  fun t => (B t).via (forth F C Λ c win out)
def late {β : Type} (φ : α × Left F Λ → Prog Reshare.Oracles Reshare.Oracles.Ans β) : Prog Reshare.Oracles Reshare.Oracles.Ans β :=
  playing B >>= fun r => sample (settled C c win out r.2.2) >>= fun g => φ (r.1, r.2.1, g)
theorem late_same {β : Type} (φ : α × Left F Λ → Prog Reshare.Oracles Reshare.Oracles.Ans β) :
    (late B φ).Same (Reshare.Joins.readied (before B) φ) := by
  have a := play_readied (F := moving F C Λ c win out) (μ := drawing F C) (L.t 0) (L.n 0) (bad C 0) quiet routing.up seeds
    (fun t => (B t).via (forth F C Λ c win out)) φ
  have b := play_drawn (F := moving F C Λ c win out) (μ := drawing F C) (L.t 0) (L.n 0) (bad C 0) routing.up seeds
    (Keygen.Joins.Ideal.Adversary.unover (before B)) φ
  have e (s) : (fun t => ((B t).via (forth F C Λ c win out)).via (unready (F := moving F C Λ c win out) (drawing F C) s)) =
      Keygen.Joins.Ideal.Adversary.undrawn (Keygen.Joins.Ideal.Adversary.unover (before B)) s := funext fun t => by
    refine (via_via ..).trans (.trans ?_ ((via_via ..).trans (via_via ..)).symm)
    refine congrArg (Prog.via · _) (funext fun x => ?_)
    cases x <;> rfl
  refine a.trans (.trans (.of_eq ?_) b.symm)
  exact bind_congr fun s => congrArg (fun X => Keygen.Joins.Ideal.play (L.t 0) (L.n 0) (bad C 0) ((moving F C Λ c win out).from s) routing.up seeds X >>= φ) (e s)
theorem split_le : Keygen.Joins.Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B ≤
    (Env.random Reshare.Oracles.dist).Pr (late B fun r => pure (Clash r.2.1 r.2.2)) +
      (Env.random Reshare.Oracles.dist).Pr (late B (clean F C Λ c win out)) := by
  let p := late B fun r => (r, ·) <$> (moving F C Λ c win out).last r.1 r.2.2
  have map {A : (α × Left F Λ) × Prop → Prop} : A <$> p = late B fun r => (fun w => A (r, w)) <$> (moving F C Λ c win out).last r.1 r.2.2 := by
    simp only [p, late, _root_.map_bind, Functor.map_map]
  have := (Env.random Reshare.Oracles.dist).pr_le_add_of_imp p (A := fun r => r.1.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ r.2)
    (B := fun r => Clash r.1.2.1 r.1.2.2) (C := fun r => (r.1.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ r.2) ∧ ¬ Clash r.1.2.1 r.1.2.2)
    fun r _ h => (Classical.em _).imp_right fun n => ⟨h, n⟩
  rw [map, map, map] at this
  have same : Keygen.Joins.Ideal.Adversary.unover B = fun t => (B t).via (forth F C Λ c win out) :=
    funext fun t => congrArg (Prog.via · _) (funext fun x => by cases x <;> rfl)
  have played : Keygen.Joins.Ideal.game (L.t 0) (L.n 0) (bad C 0) _ routing.up seeds (Keygen.Joins.Ideal.Adversary.unover B) = late B fun r =>
      (r.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ ·) <$> (moving F C Λ c win out).last r.1 r.2.2 := by
    rw [same]; exact bind_congr fun _ => _root_.map_bind ..
  refine (sound.chance _ _ _ B).le.trans (played ▸ this.trans (add_le_add_left ?_ _))
  refine Prog.Below.pr (.right _ fun r => .right _ fun g σ h s => ?_) _
  rw [mean_lawWith_map, mean_lawWith_pure]
  exact le_of_eq_of_le (by rfl) (mean_const ..).le
theorem clash_le : (Env.random Reshare.Oracles.dist).Pr (late B fun r => pure (Clash r.2.1 r.2.2)) ≤ clash B := by
  have empty (l : List (Stored Λ.Hist)) (k) : (l.foldr (moving F C Λ c win out).store (.first F C k)).made = [] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [clash, Common.collision, bind_map_left]
  refine Prog.Below.pr (Prog.Below.right (playing B) ?_) _
  rintro ⟨a, σ, l | b⟩
  · refine below_of (.refl _) (Prog.Same.sample_const (settled C c win out (.inl l)) _).symm (below_draw _ fun g m => ?_)
    obtain ⟨_, n, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 n
    cases σ
    exacts [.pure False.elim, .pure False.elim, .pure fun ⟨_, h, _⟩ => by rw [empty] at h; cases h]
  refine below_of (Prog.Same.sample_pure b _) (.refl _) ?_
  cases σ with
  | storing κ d U =>
    refine .pure fun ⟨x, m, e⟩ => ⟨nofun, ?_⟩
    obtain ⟨y, h⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, m, decide_eq_true e⟩ :
      (b.made.find? fun x => F.hash (.inr (.handle x.1 x.2)) = Λ.digest d.origin).isSome)
    show Λ.hash _ = F.hash (.inr (.handle (Option.getD _ _ : Digest × ByParty Values).1 (Option.getD _ _ : Digest × ByParty Values).2))
    erw [h]
    exact (Channels.chain_eq ..).symm.trans (of_decide_eq_true (List.find?_some h :)).symm
  | _ => exact .pure False.elim
theorem step (blind : IdealKeygen.Blind E) (fit : c.Fits (L.t 0) (L.n 0) (bad C 0)) (blank : Blank win) : Step F C c win out := fun _ =>
  ⟨answers, fun B => (split_le B).trans (add_le_add (clash_le B) (((late_same B _).pr _).trans_le (clean_le (before B) blind fit blank)))⟩
theorem steps : Steps := fun _ _ _ _ _ _ blind fit => ⟨step blind fit blank_plain, fun _ => step blind fit blank_points⟩
end Moving
end Graupel.Keygen.Quantum.Joins
