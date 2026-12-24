import Glaze.Game.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Quantum.Proof.Argument.BoardLink
import Glaze.Game.Proof.Argument.Masks
import Glaze.Game.Proof.Argument.RareWork
import Common.Tools.Same
/-! # The board rarely differs: labels may be calls -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
open Databases (Linked)
namespace Shift
variable {Γ : Setting} {Z Q G T X Y α β : Type} {V : Z → Type} {R : Q → Type} {RG : G → Type}

/-! ## Programs -/
/-- Random oracles may give their values with the fact that these lie in the support. -/
theorem lazy_tight (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (U : (z : Z) → Option {w // w ∈ (ν z).support}) :
    lazy ν p (fun z => (U z).map Subtype.val) = lazy (fun z => tight (ν z)) (p.via fun z => Subtype.val <$> call z) U := by
  induction p generalizing U with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b U)
  | ask z k ih =>
    show _ = lazy _ (.ask z fun r => (k r.1).via _) U
    rw [lazy, lazy]
    rcases e : U z with _ | w
    · dsimp only [Option.map_none]
      conv_lhs => rw [← tight_map (ν z), PMF.bind_map]
      refine congrArg _ (_root_.funext fun v => Eq.trans (congrArg (lazy ν (k v.1)) (_root_.funext fun y => ?_)) (ih v.1 _))
      by_cases c : y = z
      · subst c; simp only [update_self, Option.map_some]
      · simp only [update_of_ne c]
    · exact ih w.1 U
/-- Labels by draws. -/
def drawn : (x : Want Γ) → Prog (Apart Γ) Told x.Ans
  | .apart z => call z | .seed | .node => sample (Common.unif Dig) | .note _ => pure ()
theorem fst_feed (p : Prog (Want Γ) Want.Ans α) {s : Feed} (hs : s.tape = []) : Prod.fst <$> p.serve (feed call) s = p.via drawn := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b hs)
  | ask x k ih =>
    obtain ⟨_, seen, early⟩ := s
    subst hs
    cases x with
    | apart z => exact congrArg (Prog.ask z) (funext fun r => ih r rfl)
    | seed => exact congrArg (Prog.draw _) (funext fun r => ih r rfl)
    | node => exact congrArg (Prog.draw _) (funext fun r => ih r rfl)
    | note r => exact ih () rfl
theorem fst_measuring {S : Regs} {B : Type} [Fintype B] [Nonempty B] (op : B → Matrix S.Basis S.Basis ℂ) {k : B → Tree S Q R (α × β)}
    {k' : B → Tree S Q R α} (h : ∀ b φ, Prod.fst <$> (k b).shadow φ = (k' b).shadow φ) (φ) :
    Prod.fst <$> (Extract.measuring op k).shadow φ = (Extract.measuring op k').shadow φ := congrArg (Prog.draw _) (funext fun _ => h _ _)
theorem fst_kept {S : Regs} (t : Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) α) (E L) (φ : (Extract.regs S (Cell Γ) Dig).Basis → ℂ) :
    Prod.fst <$> (Extract.compress mark (kept t E) L).shadow φ = (Extract.compress mark t L).shadow φ := by
  induction t generalizing E L φ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b E L φ)
  | ask x k ih =>
    cases x with
    | other x => exact congrArg (Prog.ask x) (funext fun r => ih r _ L φ)
    | hash c => rw [kept, Extract.compress, Extract.compress]; exact fst_measuring _ (fun _ _ => ih _ _ _ _) _
    | extract τ => rw [kept, Extract.compress, Extract.compress]; exact fst_measuring _ (fun _ _ => ih _ _ _ _) _
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun i => ih i E L _)
  | layer l f k ih =>
    refine congrArg (Prog.draw _) (funext fun i => ?_)
    exact (Law.bind_assoc _ _ _).trans (congrArg (Prog.bind _) (funext fun v => ih E L _))
/-- Code with its other calls answered by `g`. -/
def below (g : (x : Q) → Prog G RG (R x)) (p : Extract.Code X T Y R α) : Extract.Code X T Y RG α := p.via fun
  | .hash c => call (R := Call.Reply Y RG) (.hash c) | .extract τ => call (R := Call.Reply Y RG) (.extract τ) | .other x => lift (g x)
theorem serve_below (g : (x : Q) → Prog G RG (R x)) (p : Extract.Code X T Y R α) :
    p.serve (Extract.beside fun x (u : Unit) => (·, u) <$> g x) () = (·, ()) <$> below g p := by
  rw [below, ← serve_still]
  refine congrArg (fun h => p.serve h ()) (funext fun x => funext fun u => ?_)
  cases x with
  | hash c => rfl
  | extract τ => rfl
  | other x => exact via_map ..

/-! ## The two fronts -/
attribute [local irreducible] each pull front HashTree.grow
def loose (z : Apart Γ) : Prog (Apart Γ) Told (Apart.Ans z) := Subtype.val <$> call z
theorem below_up (p : Deep Γ α) : below drawn (up p) = below loose p := by
  rw [below, up, via_via]
  exact congrArg p.via (funext fun x => by cases x <;> rfl)
theorem below_bind (g : (x : Q) → Prog G RG (R x)) (p : Extract.Code X T Y R α) (f : α → Extract.Code X T Y R β) :
    below g (p >>= f) = below g p >>= fun a => below g (f a) := via_bind ..
theorem below_map (g : (x : Q) → Prog G RG (R x)) (p : Extract.Code X T Y R α) (f : α → β) : below g (f <$> p) = f <$> below g p := via_map ..
theorem below_each (g : (x : Q) → Prog G RG (R x)) {n} (f : Fin n → Extract.Code X T Y R α) :
    below g (each n f) = each n fun i => below g (f i) := via_each ..
theorem below_pure (g : (x : Q) → Prog G RG (R x)) (a : α) : below g (pure a : Extract.Code X T Y R α) = pure a := rfl
theorem below_sample (g : (x : Q) → Prog G RG (R x)) (l : PMF α) : below g (sample l : Extract.Code X T Y R α) = sample l := rfl
theorem below_node : below (α := no_index Dig) drawn (want (Γ := Γ) .node) = sample (Common.unif Dig) := rfl
theorem reads_bind (g : Bench Γ) (p : Code₃ Γ α) (f : α → Code₃ Γ β) : g.reads (p >>= f) = g.reads p >>= fun a => g.reads (f a) := via_bind ..
theorem reads_pure (g : Bench Γ) (a : α) : g.reads (pure a) = pure a := rfl
theorem reads_sample (g : Bench Γ) (l : PMF α) : g.reads (sample l) = sample l := rfl
theorem map_narrow : (Common.unif Dig).map narrow = Common.unif Seed :=
  ext_mean fun φ => (Common.mean_map ..).trans (Game.Argument.mean_narrow φ)
theorem same_labels (n : ℕ) : (below drawn (labels (Γ := Γ) n)).Same (sample (Common.unif (Fin n → Seed))) := by
  rw [labels, below_each]
  refine (Game.Argument.same_each (f' := fun _ => sample (Common.unif Seed) >>= pure) fun _ => ?_).trans
    ((Game.Argument.same_each_draw _ fun _ => pure).trans (.of_eq ?_))
  · rw [← map_narrow]; exact (Prog.Same.sample_map _ narrow pure).symm
  · simp only [each_pure, Ladder.each_unif, bind_pure]
theorem below_plants (g : Bench Γ) (d x p top) : below drawn (plants g d x p top) = below loose (g.reads (plant d x p top)) := by
  induction d generalizing x p top with
  | zero => rfl
  | succ d ih =>
    by_cases c : p < 2 ^ d <;>
      simp only [plants, plant, c, if_true, if_false, reads_bind, reads_pure, reads_sample, below_bind, below_pure, below_sample, below_node, below_up, ih]
theorem same_makes (g : Bench Γ) (r : Root Γ) (B : ℕ) : (below drawn (makes g r B)).Same (below loose (g.made r B)) := by
  simp only [makes, Bench.made, below_bind, below_each]
  refine .bind (Game.Argument.same_each fun b => .bind (same_labels _) fun x => .right _ fun t => .of_eq ?_) fun blocks =>
    .bind (same_labels _) fun leaves => .of_eq ?_
  · rw [below_map, below_map, below_up]
  · rw [below_plants]; rfl
variable (C : Finset (Party Γ.ρ)) (cap : ℕ)
theorem same_use (n : Noted Γ) (x : Use Γ) (s : Bench Γ × Ghost Γ) : (below drawn (runAhead C n x s)).Same (below loose (runFive C n x s)) := by
  cases x with
  | commit id i B e =>
    simp only [runAhead, runFive, below_bind, below_node, below_sample, below_pure]
    refine .trans ?_ (Prog.Same.sample_map (Common.unif Dig) _ _).symm
    exact .right _ fun root => (same_makes s.1 (id, i, root) B).left _
  | accept r B => exact .of_eq (below_up _)
  | prove => exact .of_eq (below_up _)
  | verify => exact .of_eq (below_up _)
theorem same_host (x) (s : Noted Γ × Bench Γ × Ghost Γ) :
    (below drawn ((ahead C cap).host x s)).Same (below loose ((five C cap).host x s)) := by
  rcases x with z | x
  · refine .of_eq ?_
    simp only [ahead, five, world₄, serving, below_map, below_up]
  · simp only [ahead, five, world₄, serving]
    split_ifs
    · rw [below_map, below_map]; exact (same_use C _ _ _).map _
    · exact .refl _
theorem plain_up {g : Prog (Apart Γ) Apart.Ans α} {j} (h : Law.Plain (fun _ => true) g j) :
    Law.Plain Want.isApart (g.via fun z => Subtype.val <$> call (R := Want.Ans) (.apart z)) j := by
  induction g generalizing j with
  | ret a => trivial
  | draw p k => exact h.elim
  | ask z k ih => exact ⟨rfl, h.2.1, fun r => ih r.1 (h.2.2 r.1)⟩
theorem answers : (ahead C cap).Answers Sum.isLeft Want.isApart 1 := by
  rintro (z | x) s hx
  · refine ⟨up (s.2.1.read z), ?_, Functor.map_map ..⟩
    rcases Board.slot_read s.2.1 z with ⟨c, e, h⟩ | ⟨g, hg, h⟩ <;> rw [h]
    · exact .inl ⟨c, e, rfl⟩
    · refine .inr ⟨g.via fun z => Subtype.val <$> call (R := Want.Ans) (.apart z), plain_up hg, ?_⟩
      rw [up, lift, lift, via_via, via_via]; rfl
  · cases hx

/-! ## The games -/
/-- A host with no state below a front. -/
def sunk {I : Type} {RI : I → Type} (F : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig RI α) (g : (x : I) → Prog (Apart Γ) Told (RI x))
    (E : α → Prop) : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Told (Γ := Γ)) Prop :=
  F.above (fun x (u : Unit) => (·, u) <$> g x) () fun a _ => pure (E a)
theorem pr_below {I : Type} {RI : I → Type} (F : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig RI α) {o : I → Bool}
    (g : (x : I) → Prog (Apart Γ) Told (RI x)) (E : α → Prop) (𝒟 : User Γ) {q d h m : ℕ} (caps : 𝒟.Caps Sum.isLeft 1 q d h)
    (sends : Law.Calls (!·.isLeft) (𝒟.tree ()).skel m) (hF : F.Answers Sum.isLeft o 1) (hg : ∀ x, o x → Law.Plain (fun _ => true) (g x) 1) :
    let F' := sunk F g E
    F'.Answers Sum.isLeft (fun _ => true) 1 ∧ (Env.random toldLaw).Pr (E <$> (Extract.simulated mark (F.player 𝒟 ()) 𝒟.start).via g) =
      (Common.mean (Databases.Proof.played mark (Env.random toldLaw).answer (F'.player 𝒟 ()) (Extract.empty 𝒟.start, ∅, fun _ => none))
        fun r => ind r.1).toReal := by
  intro F'
  obtain ⟨a, e⟩ := (Extract.fronts _ _ _ _ _ _ _ _ _ _ (fun _ => mark) F 𝒟 _ o 1 q d h m caps (fun _ => sends) hF).2.2.2.2 _ _ _ _
    (fun x (u : Unit) => (·, u) <$> g x) () (fun a _ => pure (E a)) (fun _ => true) 1 fun x u hx => ⟨g x, hg x hx, rfl⟩
  refine ⟨a, ?_⟩
  have e := (Prog.Same.of_alike (e ())).pr (Env.random toldLaw)
  rw [serve_still, bind_map_left] at e
  refine Eq.trans e ?_
  rw [Env.pr_eq_mean]
  exact congrArg _ (Common.mean_pure ..)
theorem linked_of {P γ : Type} {RP : P → Type} {Out Rel : γ → γ → Prop} {p p' : Prog P RP γ} (e : p.Same p') (h : ∀ a, Out a a ∨ Rel a a) :
    Linked Out Rel 0 p p' := fun τ g u => (Coupled.of_eq (e τ g u)).mono (fun r _ c => c ▸ (h r.1).imp id fun k => ⟨k, rfl⟩) le_rfl le_rfl
end Shift
open Shift

theorem shifted : Shifted := by
  intro Γ C cap q d h m 𝒟 _ caps sends
  obtain ⟨a₁, e₁⟩ := pr_below (five C cap) loose (·.2) 𝒟 caps sends (Board.answers C cap _ _ _) fun z _ => ⟨rfl, one_pos, fun _ => trivial⟩
  obtain ⟨a₂, e₂⟩ := pr_below (ahead C cap) drawn id 𝒟 caps sends (Shift.answers C cap) fun
    | .apart z, _ => ⟨rfl, one_pos, fun _ => trivial⟩
  have l : deeply (five C cap) 𝒟 (·.2) = (Env.random toldLaw).Pr ((·.2) <$> (Extract.simulated mark ((five C cap).player 𝒟 ()) 𝒟.start).via loose) := by
    rw [deeply, Env.Pr, Env.Pr, Env.law_random, Env.law_random, ← via_map]
    exact congrArg (fun l : PMF Prop => (l True).toReal) (lazy_tight Apart.law _ fun _ => none)
  have r : fed C cap 𝒟 [] (fun flag _ _ => flag) =
      (Env.random toldLaw).Pr (id <$> (Extract.simulated mark ((ahead C cap).player 𝒟 ()) 𝒟.start).via drawn) := by
    conv_rhs => rw [Extract.simulated, ← fst_kept _ [], via_map, ← fst_feed _ (s := { tape := [] }) rfl]
    simp only [Functor.map_map, id]; rfl
  rw [l, r, e₁, e₂]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (le_of_le_of_eq (Databases.Proof.follows_run mark (Env.random toldLaw).answer (δ := 0)
    (F := sunk (five C cap) loose (·.2)) (F' := sunk (ahead C cap) drawn id) (E := id) (E' := id)
    (Rel := fun s s' => (s : (Noted Γ × Bench Γ × Ghost Γ) × Unit) = s') (Lost := fun _ => False) (Won := fun _ => False) a₁ a₂ ?_ ?_ ?_ (fun _ => False.elim) (fun _ => False.elim) _
    (caps.2 ()) sends rfl _) (by rw [mul_zero, add_zero]; rfl))
  · rintro (z | x) ⟨s, ⟨⟩⟩ _ hx rfl
    · simp only [sunk, Extract.Front.above, serve_below, ahead, five, world₄, serving, below_map, below_up]
    · cases hx
  · rintro x ⟨s, ⟨⟩⟩ _ - rfl
    refine linked_of ?_ fun _ => .inr ⟨rfl, rfl⟩
    simp only [sunk, Extract.Front.above, serve_below]
    exact ((same_host C cap x s).symm.map _).map _
  · rintro a s _ rfl
    exact Board.linked_pure (.inl id)

end Glaze.Game.Quantum.Argument.Agree
