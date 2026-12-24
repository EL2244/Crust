import Graupel.Turns.Crew.Proof.Pass.Dealers
import Graupel.Turns.Keys.Proof.Counts
import Graupel.Turns.Keys.Proof.Wider
import Graupel.Turns.Whole.Proof.Pass.Clear
open Common.Hop
/-! # After key generation: the three counts -/
noncomputable section
namespace Graupel.Turns.Keys
open Classical Function Common Common.Threshold
open Graupel.Tamper (Change Short mm mb)
open Graupel.Tamper.Release (Test Opens Clear entries)
open Graupel.Release (Made)
attribute [local irreducible] Short
variable {E : Evaluator} {ε : ℝ}

/-- Some draw and some change pass the test on errors and leave the evaluator wrong. -/
def Origin.Bad (o : Origin) (E : Evaluator) (κ : Keys) : Prop :=
  ∃ c, ∃ κ' ∈ (o.draw c κ).support, ∃ d : Change, Short (d.moved κ') ∧ ¬ E.Right (d.moved κ')
theorem Origin.few_bad {o : Origin} (h : o.Correct E ε) : keyGenDist.toOuterMeasure {κ | o.Bad E κ} ≤ .ofReal ε := by
  cases o <;> refine le_trans (PMF.toOuterMeasure_mono _ ?_) h <;> rintro κ ⟨⟨c, κ', m, d, u⟩, -⟩
  · cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨d, u⟩
  · obtain ⟨b, Γ, w, near, rfl⟩ := IdealKeygen.of_draw m
    exact ⟨(b.1 + d.sk, b.2 + d.ok), Γ + d.gamma.1, w + d.seed, IdealKeygen.moved_near near d.gamma, u⟩
theorem clear_of_opens {κ : Keys} (right : E.Right κ) {p : Secrets} (table : p.table = κ.table) {a} {k : Kept E × Pick} {v}
    (made : Made p k.1 ∧ GoodChallenge k.2.2) (h : Opens κ p a k v) : Clear κ p a k v := fun α block => by
  obtain ⟨⟨_, -, passes⟩, good⟩ := made
  have test := right.test α a.position k.2.2 p.id (block ▸ passes) good
  unfold Opens at h
  rw [table, block] at h
  exact (Release.reads_phase E κ test.1 (test.2 _)).1 h
theorem listed_sub {β γ δ : Type} {live : Attempt → Option β} {v : Attempt → Option γ} {t t' : Attempt → β → γ → Prop}
    {f : Attempt → β → γ → δ} (h : ∀ a, ∀ k ∈ live a, ∀ l, t a k l → t' a k l) :
    ((List.finRange 56).filterMap fun a => (live a).bind fun k => (v a).bind fun l => if t a k l then some (f a k l) else none) ⊆
      (List.finRange 56).filterMap fun a => (live a).bind fun k => (v a).bind fun l => if t' a k l then some (f a k l) else none := by
  intro e
  simp only [List.mem_filterMap, Option.bind_eq_some_iff, Option.ite_none_right_eq_some]
  exact fun ⟨a, m, k, hk, l, hl, u, w⟩ => ⟨a, m, k, hk, l, hl, h a k hk l u, w⟩
/-- Draws after the keys do not change their law. -/
theorem lazy_first {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (p : Prog Z V α) {f : α → Prog Z V α}
    (h : ∀ a T, lazy ν (f a) T = .pure a) (T) : lazy ν (p >>= f) T = lazy ν p T := by
  induction p generalizing T with
  | ret a => exact h a T
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask z k ih =>
    show lazy ν (.ask z fun v => k v >>= f) T = _
    simp only [lazy, ih]
theorem lazy_skip {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {q : PMF β} {k : β → Prog Z V α} {a T}
    (h : ∀ b, lazy ν (k b) T = .pure a) : lazy ν (.draw q k) T = .pure a := (congrArg q.bind (funext h)).trans (PMF.bind_const ..)

/-- The three counts, for a scheme whose states Start at the deal and Reach from the change on have the secrets p. Told says
which attempts wait for the step that the record reads. -/
theorem Dealt.counts {Aux Mark O D N : Type} {RO : O → Type} [∀ z, Countable (RO z)] {S : Scheme (terms Aux Mark) O RO} {K : Dealt S D}
    {M : Model S} {note : Test E → Noting S N} {P : List N → Log S → Forgery (terms Aux Mark) → Prop}
    (Start Reach : Secrets → S.State → Prop) (Told : S.State → Secrets → Attempt → Kept E × Pick → Prop)
    (law : lazy K.dist (Prod.fst <$> K.deal) (fun _ => none) = keyGenDist)
    (start : Leaves (fun y => ∀ i, ∃ p, p.table = y.1.table ∧ Start p (y.2.1 i)) K.deal)
    (seat : ∀ f p s, Start p s → Start (f p) (K.secrets f s))
    (turn : ∀ d κ i p s, Start p s → ∃ p', p'.table = (K.base d).table p.table ∧ Reach p' (K.change d κ i s))
    (stay : ∀ (p : Party → Secrets) x g, (∀ i, Reach (p i) (g.state i)) → Leaves (fun r => ∀ i, Reach (p i) (r.2.state i)) (M.answer x g))
    (sound : ∀ p s q a k, Reach p s → Told s q a k → q = p ∧ Made p k.1 ∧ GoodChallenge k.2.2)
    (quiet : ∀ t κ g z r, note t κ g (.oracle z) r = [])
    (sub : ∀ (t t' : Test E) κ g x r, (∀ i p a k v, Told (g.state i) p a k → t κ p a k v → t' κ p a k v) →
      note t κ g x r ⊆ note t' κ g x r)
    (fewer : ∀ l l' w f, l ⊆ l' → P l' w f → P l w f) (o : Origin) (C) (c : Count) (ε : ℝ) (A) (pos : 0 ≤ ε) (right : o.Correct E ε) :
    K.chance o C M (note c.test) (fun l => M.forged 4 (P l)) A ≤
      K.chance o C M (note Opens) (fun l => M.forged 4 (P l)) A + (c.error ε - ε) := by
  cases c
  · exact (wider (quiet Opens) (fun _ _ _ _ => sub _ _ _ _ _ _ fun _ _ _ _ _ _ _ => trivial) fewer A).trans_eq (by simp [Count.error])
  · simp [Count.error, Count.test]
  refine (chance_le (o.Bad E) (fun κ g => ¬ o.Bad E κ ∧ ∀ i, ∃ p, p.table = κ.table ∧ Start p (g.state i))
    (fun κ g => (∀ d : Change, Short (d.moved κ) → E.Right (d.moved κ)) ∧ ∀ i, ∃ p, p.table = κ.table ∧ Start p (g.state i))
    (fun κ g => E.Right κ ∧ ∃ p : Party → Secrets, (∀ i, (p i).table = κ.table) ∧ ∀ i, Reach (p i) (g.state i))
    (Leaves.map _ (start.mono fun _ u b => ⟨b, u⟩)) (fun c κ g κ' m u => ⟨fun d ok => by_contra fun w => u.1 ⟨c, κ', m, d, ok, w⟩, fun i => ?_⟩)
    (fun d κ g u ok => ⟨u.1 _ ok, ?_⟩) (fun κ x g ⟨a, p, b, u⟩ => (stay p x g u).mono fun _ w => ⟨a, p, b, w⟩) (quiet Opens)
    (fun κ g x r ⟨a, p, b, u⟩ => sub _ _ _ _ _ _ fun i q _ _ _ t => ?_) fewer pos (law ▸ Origin.few_bad right) A).trans_eq ?_
  · obtain ⟨p, e, w⟩ := u.2 i
    obtain ⟨b, Γ, v, rfl⟩ := Origin.of_draw m
    exact ⟨_, congrArg (IdealKeygen.fill b) e, seat _ _ _ w⟩
  · choose q e w using u.2
    choose p e' w' using fun i => turn d κ i (q i) _ (w i)
    exact ⟨p, fun i => (e' i).trans (congrArg _ (e i)), w'⟩
  · obtain ⟨rfl, w⟩ := sound _ _ _ _ _ (u i) t
    exact clear_of_opens a (b i) w
  · simp only [Count.error]; ring

theorem counts : Counts := fun E F T N o C c ε A => by
  refine Dealt.counts (K := graupel F T N C) (M := model F T N) (note := entries F T N)
    (P := fun l w f => ∀ y z, (model F T N).New w (Release.Released F T N l w y z) true 4 f)
    (fun p s => s = (⟨p, fun _ => .idle, fun _ => none⟩ : State E)) Release.Reached
    (fun (s : State E) p a k => p = s.secrets ∧ ∃ run t rid view live, s.run run = .told t rid view live ∧ k ∈ live a)
    ?_ ?_ ?_ ?_ (fun _ => Release.stays F T N) ?_ (fun _ _ _ _ _ => rfl) (fun t t' κ g x r h => ?_) ?_ o C c ε A
  · refine (congrArg (lazy _ · _) ((mm ..).trans (mb ..))).trans (lazy_first _ (fun κ _ => ?_) _)
    exact lazy_skip fun _ => lazy_skip fun _ => rfl
  · exact Leaves.map _ (leaves_bind (leaves_true _) fun _ _ _ _ _ => ⟨_, rfl, rfl⟩)
  · rintro f p _ rfl; rfl
  · rintro d κ i p _ rfl; exact ⟨_, rfl, .start⟩
  · rintro p s _ a k u ⟨rfl, run, _, _, _, _, told, m⟩
    have now := u.sound.run run
    rw [told] at now
    exact ⟨u.sound.secrets, now.2 a k m⟩
  · unfold entries
    split
    swap; · exact List.Subset.refl _
    dsimp only
    split
    swap; · exact List.Subset.refl _
    next told => exact listed_sub fun a k m l => h _ _ a k l ⟨rfl, _, _, _, _, _, told, m⟩
  · exact fun l l' w f m h y z k u v => h y z k u (v.mono _ _ fun c r => .imp_right (.imp fun _ => .imp_right fun e => m e))
theorem FormZero.counts : FormZero.Counts := fun E F Z o C c ε A => by
  refine Dealt.counts (K := FormZero.dealt F Z C) (M := Crew.model F Z) (note := FormZero.noting F Z) (P := Crew.Pass.Unsigned F Z)
    (fun p s => s = (⟨p, fun _ => .idle, fun _ => none⟩ : State E)) (Crew.Pass.Reached Z)
    (fun (s : State E) p a k => p = s.secrets ∧ ∃ run t rid view live, s.run run = .told t rid view live ∧ k ∈ live a)
    ?_ ?_ ?_ ?_ (fun _ => Crew.Pass.stays) ?_ (fun _ _ _ _ _ => rfl) (fun t t' κ g x r h => ?_) ?_ o C c ε A
  · refine (congrArg (lazy _ · _) ((mm ..).trans ((congrArg _ (Hop.via_bind ..)).trans (mb ..)))).trans
      ((lazy_first _ (fun κ _ => ?_) _).trans Crew.Pass.keys_law)
    exact lazy_skip fun _ => lazy_skip fun _ => rfl
  · exact Leaves.map _ (Release.via_leaves _ (leaves_bind (leaves_true _) fun _ _ _ _ _ => ⟨_, rfl, rfl⟩))
  · rintro f p _ rfl; rfl
  · rintro d κ i p _ rfl; exact ⟨_, rfl, .start⟩
  · rintro p s _ a k u ⟨rfl, run, _, _, _, _, told, m⟩
    have now := u.sound.run run
    rw [told] at now
    exact ⟨u.sound.secrets, now.2 a k m⟩
  · unfold FormZero.noting Crew.Pass.meeting
    split
    swap; · exact List.Subset.refl _
    split
    swap; · exact List.Subset.refl _
    next told => exact listed_sub fun a k m l => h _ _ a k l ⟨rfl, _, _, _, _, _, told, m⟩
  · intro l l' w f m h rid y z k u v
    have up {S msg c} : Crew.Pass.Locked F Z l w rid y z S msg c → Crew.Pass.Locked F Z l' w rid y z S msg c :=
      fun ⟨_, _, _, _, _, _, _, a, b, c, d, e⟩ => ⟨_, _, _, _, _, _, _, a, b, c, d, m e⟩
    exact h rid y z k u (v.mono _ _ fun c r => .imp_right fun e => ⟨e.1, e.2.1.imp fun _ => up, fun c a b => up (e.2.2 c a b)⟩)
theorem WithTokens.counts : WithTokens.Counts := fun E F Z o C c ε A => by
  refine Dealt.counts (K := WithTokens.dealt F Z C) (M := Whole.model F Z) (note := WithTokens.noting F Z)
    (P := fun l w f => ∀ rid y z, (Whole.model F Z).New w
      (fun c r => Whole.Approved F Z w rid c r ∧ Whole.Pass.Passed F Z l w rid y z r.signers r.msg) false 4 f)
    (fun p s => ∃ s1, s = (⟨p, s1, fun _ => .idle, fun _ => none⟩ : Whole.State E)) (Whole.Pass.Reached Z)
    (fun (s : Whole.State E) p a k => p = s.secrets ∧ ∃ run t rid view live, s.run run = .told t rid view live ∧ k ∈ live a)
    ?_ ?_ ?_ ?_ (fun _ => Whole.Pass.stays F Z) ?_ (fun _ _ _ _ _ => rfl) (fun t t' κ g x r h => ?_) ?_ o C c ε A
  · refine (congrArg (lazy _ · _) (mb ..)).trans ((lazy_first _ (fun κ _ => ?_) _).trans Whole.Pass.keys_law)
    exact lazy_skip fun _ => lazy_skip fun _ => lazy_skip fun _ => rfl
  · exact leaves_bind (leaves_true _) fun _ _ _ _ _ _ => ⟨_, rfl, _, rfl⟩
  · rintro f p _ ⟨_, rfl⟩; exact ⟨_, rfl⟩
  · rintro d κ i p _ ⟨_, rfl⟩; exact ⟨_, rfl, .start _⟩
  · rintro p s _ a k u ⟨rfl, run, _, _, _, _, told, m⟩
    have now := u.sound.run run
    rw [told] at now
    exact ⟨u.sound.secrets, now.2 a k m⟩
  · unfold WithTokens.noting Whole.Pass.meeting
    split
    swap; · exact List.Subset.refl _
    dsimp only
    split
    swap; · exact List.Subset.refl _
    next told => exact listed_sub fun a k m l => h _ _ a k l ⟨rfl, _, _, _, _, _, told, m⟩
  · intro l l' w f m h rid y z k u v
    have up {S msg c} : Whole.Pass.Locked F Z l w rid y z S msg c → Whole.Pass.Locked F Z l' w rid y z S msg c :=
      fun ⟨_, _, _, _, _, _, _, a, b, c, d, e⟩ => ⟨_, _, _, _, _, _, _, a, b, c, d, m e⟩
    exact h rid y z k u (v.mono _ _ fun c r => .imp_right fun e => ⟨e.1, e.2.1.imp fun _ => up, fun c a b => up (e.2.2 c a b)⟩)
end Graupel.Turns.Keys
