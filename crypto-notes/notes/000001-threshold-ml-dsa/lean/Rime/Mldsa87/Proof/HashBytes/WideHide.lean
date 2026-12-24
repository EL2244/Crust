import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.HashBytes.WideHideHost
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Wide.Hid
open Classical Function Shared.Games Common
variable {I Q α Z β : Type} {R : Q → Type} {V : Z → Type}
abbrev Told (V : Z → Type) : Hide.Call Z (Spot ⊕ Z) → Type := Hide.Call.Reply V (With V)
def route : Bool → (z : Spot ⊕ Z) → Prog (Hide.Call Z (Spot ⊕ Z) ⊕ Empty) (Two (Told V) Nothing) (With V z)
  | true, z => .ask (.inl (.ask z)) .ret
  | false, .inl p => .ask (.inl (.look (.inl p))) .ret
  | false, .inr z => .ask (.inl (.send z)) .ret
def toHide {S : Type} (o : Q → Bool) (f : Prog (Spot ⊕ Z) (With V) (I × S))
    (h : (x : Q) → S → Prog (Spot ⊕ Z) (With V) (R x × S)) (l : α → S → Prog (Spot ⊕ Z) (With V) Bool) :
    Layer I R α Unit (Told V) Bool :=
  ⟨S, Empty, Nothing, fun _ => pure (), fun _ => f.via (route false), fun x s => (h x s).via (route (o x)),
    fun a s => (l a s).via (route false)⟩
def strip {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (r : (x : Q') → Prog Q'' R'' (R' x)) :
    (x : Q' ⊕ Empty) → Prog Q'' R'' (Two R' Nothing x) | .inl x => r x | .inr e => e.elim
theorem aside_via {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (ν) (r : (x : Q') → Prog Q'' R'' (R' x))
    (p : Prog (Q' ⊕ Empty) (Two R' Nothing) β) :
    (aside ν p).via r = p.via (strip r) := by
  unfold aside
  generalize (fun _ => none : Tab Nothing) = T
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with x | e
    · exact congrArg (r x >>= ·) (funext ih)
    · exact e.elim
theorem run_via {S : Type} (o f h l) (A : I → Prog Q R α) (b : Bool) :
    ((toHide (V := V) (S := S) o f h l).run A ()).via (answers b) = (play f h l A).via (reading b) := by
  have e (c : Bool) {γ : Type} (p : Prog (Spot ⊕ Z) (With V) γ) : (p.via (route c)).via (strip (answers b)) =
      p.via (reading b) := by
    rw [via_via]; congr 1; funext z
    cases c <;> cases z <;> cases b <;> rfl
  refine (aside_via _ _ _).trans ?_
  rw [via_play]
  show (play (f.via (route false)) (fun x s => (h x s).via (route (o x))) (fun a s => (l a s).via (route false)) A).via _ = _
  rw [via_play]; simp only [e]
theorem calls_expands {p : Prog (Key ⊕ Z) (Apart V) β} {w : ℕ} (h : Law.Calls Sum.isLeft p w) :
    Law.Calls Sum.isLeft (p.via expands) (56 * w) :=
  calls_via h fun
    | .inl _ => calls_each (n := 7) fun _ => calls_each (n := 1) fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial
    | .inr _ => ⟨le_rfl, fun _ => trivial⟩
theorem hides (T : Tools) (rare : (unif Stream).toOuterMeasure {x | (taken x).length < 256} ≤ .ofReal (1 / 2 ^ 1400)) :
    Hides' := fun I Q α R Γ o ok τ ask read σ w A S v N b n => by
  let f := (raise (Γ.first ())).via τ
  let h : (x : Ask ok) → Γ.σ → Prog _ (With Γ.V) (Ask.Reply R x × Γ.σ) :=
    fun | .x p, s => (·, s) <$> shake p | .send c _, s => (raise (Γ.host c s)).via τ
  let l a s := (raise (Γ.last a s)).via τ
  let L := toHide (Ask.isOra o) f h l
  have thru {γ : Type} (p : Prog Γ.Z Γ.V γ) : p.via τ = (p.via σ).via expands := by
    rw [via_via]; exact congrArg (Prog.via · p) (funext S.through)
  have prof (c : Hide.Call Γ.Z (Spot ⊕ Γ.Z) → Bool) (hc : ∀ z, c (.ask z)) : L.Profile (Ask.isOra o) c id := fun x s hx => by
    rcases x with p | ⟨x, k⟩
    · exact ⟨route true (.inl p), rfl, fun _ => ⟨hc _, le_rfl, fun _ => trivial⟩⟩
    · obtain ⟨z, m, e⟩ := S.plain x s k hx
      refine ⟨m <$> route true (.inr z), ?_, fun _ => ⟨hc _, le_rfl, fun _ => trivial⟩⟩
      show ((raise (Γ.host x s)).via τ).via (route (o x)) = _
      rw [thru, e, show o x = true from hx]; rfl
  have steps (c : Hide.Call Γ.Z (Spot ⊕ Γ.Z) → Bool) (k : ℕ) (hl : ∀ z, (c (.look z)).toNat ≤ k) (hs : ∀ z, c (.send z) = false) :
      L.Steps (Ask.isOra o) (onBelow c) (fun _ => True) (k * (56 * w)) := by
    have one {γ : Type} {p : Prog Γ.Z Γ.V γ} (hp : Law.Calls Sum.isLeft (p.via σ) w) :
        Law.Calls (onBelow c) ((p.via τ).via (route false)) (k * (56 * w)) := by
      rw [thru]
      exact calls_via (calls_expands hp) fun
        | .inl _ => ⟨(hl _).trans (le_of_eq (mul_one k).symm), fun _ => trivial⟩
        | .inr z => ⟨by show (c (.send z)).toNat ≤ _; simp [hs], fun _ => trivial⟩
    refine ⟨fun _ => spends_of (one S.first) (leaves_true _), fun x s hx _ => ?_, fun a s _ => one (S.last a s)⟩
    rcases x with p | ⟨x, j⟩
    · exact (hx rfl).elim
    · refine spends_of ?_ (leaves_true _)
      show Law.Calls _ (((raise (Γ.host x s)).via τ).via (route (o x))) _
      rw [show o x = false from Bool.eq_false_iff.2 hx]; exact one (S.host x s hx)
  have own c k hl hs := (T.owns _ _ _ _ _ _ _ _ L _ _ A N n).1 _ _ (steps c k hl hs)
  have gains c ha (hl : ∀ z, c (.look z) = false) hs := (T.passes _ _ _ _ _ _ _ _ L _ _ _ (prof c ha)).1 S.some A v 0
    (by simpa only [zero_mul] using own c 0 (fun z => by simp [hl]) hs) b
  have looks (c : Hide.Call Γ.Z (Spot ⊕ Γ.Z) → Bool) (ha : ∀ z, c (.ask z) = false) (hs : ∀ z, c (.send z) = false) :
      Law.Calls c (L.run A ()) (56 * (w * (N + 2))) := by
    have := (T.passes _ _ _ _ _ _ _ _ L _ _ _ (prof (!c ·) fun z => by simp [ha])).2.1 A _
      (own _ 1 (fun _ => Bool.toNat_le _) fun z => by simp [hs]) ()
    simpa only [Bool.not_not, one_mul, mul_assoc] using this
  have near := T.hides _ _ _ _ (L.run A) _ _ (1 / 2 ^ 1400) (by positivity) (gains _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    (looks _ (fun _ => rfl) fun _ => rfl) _ _ (host Γ.ν) (fun a _ => pure a) (host_ok _) (host_hidden _ (by positivity) rare)
  have rv b : (L.run A ()).via (answers b) = _ := run_via (Ask.isOra o) f h l A b
  rw [chance_eq, chance_eq, bind_pure, bind_pure, rv, rv, law_true _ T, law_false _ T, via_play] at near
  intro m
  rw [widenFull, chance_on, show (widen Γ ok τ).chance A = _ from chance_on ..]
  simp only [widen, Game.on, (T.plays.1 _ _ (With Γ.V)).1]
  convert near using 5
  all_goals first | rfl | (funext x s; cases x <;> rfl) | (congr 1; funext x; cases x <;> rfl) |
    (funext x s; congr 1; funext z; cases z <;> rfl)
end Rime.Mldsa87.Wide.Hid
