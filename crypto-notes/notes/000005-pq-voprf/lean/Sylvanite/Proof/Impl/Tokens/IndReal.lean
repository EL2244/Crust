import Sylvanite.Proof.Impl.Tokens.IndRealOne
import Sylvanite.Proof.Impl.Tokens.IndRealCost
import Sylvanite.Proof.Impl.Tokens.IndParts
/-! The game against the Rust clients is `hosted` for `topped A`. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Client Impl Impl.Tok Impl.Tok.Cl Tok.Engine Impl.Tok.Engine Gate Pub Comp Sylvanite.Ind

variable {T K St Sk E Q : Type} {R : Q → Type} {M : Model Q R} {I : sylvanite_core.scheme.Scheme T K St Sk E}
  {l : Limits} {slack : ℕ} {ok : accept.Config → Prop} {code : U8} {k : Kind} [sylvanite_core.Hasher] [Secrets]
  {Leak : Type} {secret : accept.Config → ℕ → Array U8 32#usize}
  {h : Shared} {y : Tally} {H : Host} {W : Site K St} {u : User K St} {s : Side}
  (hz : ∀ c j, secret c j = Ind.secret c (j / 3))

include hz in
theorem one (g : Global h y H W) (r : URel l slack code k h H W u s) (i : In) :
    Joint (M := M) (I := I) (ok := ok) (Leak := Leak) (secret := secret) (l := l) (slack := slack) (code := code)
      (k := k) (h := h) (y := y) (H := H) (W := W) (u := u) (s := s) i := by
  cases i
  · exact one_setup g r _ _
  · exact one_begin hz g r _ _ _ _ _ _
  · exact one_step g r _ _ _ _ _
  · exact .pure (gone r _ _ g (fun _ _ _ => ⟨rfl, rfl⟩) le_rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ _)

variable (l slack code k) in
structure All (x : ((ℕ → User K St) × Shared) × Unit) (z : Sides × Host × Site K St) : Prop where
  glob : Global x.1.2 z.1.2 z.2.1 z.2.2
  each : ∀ n, URel l slack code k x.1.2 z.2.1 z.2.2 (x.1.1 n) (z.1.1 n)
  apart : ∀ n n', n ≠ n' → (x.1.1 n).cfg.isSome → (x.1.1 n').cfg.isSome → (z.1.1 n).no ≠ (z.1.1 n').no

omit [sylvanite_core.Hasher] [Secrets] in
theorem All.put {us : ℕ → User K St} {ss} (a : All l slack code k ((us, h), ()) ((ss, y), H, W)) (n) {h' y' H' W' u' s'}
    (g : Global h' y' H' W') (r : URel l slack code k h' H' W' u' s') (m : Moved h H W (us n) (ss n) h' H' W' u' s') :
    All l slack code k ((Function.update us n u', h'), ()) ((Function.update ss n s', y'), H', W') := by
  have other := fun j (ne : j ≠ n) => (a.each j).other (a.each n) m (a.apart j n ne)
  refine ⟨g, fun j => ?_, fun i j ne => ?_⟩ <;> dsimp only
  · by_cases e : j = n
    · subst e; simp [r]
    · simp only [Function.update_of_ne e]; exact (other j e).1
  · by_cases e : i = n <;> by_cases e' : j = n
    · exact absurd (e.trans e'.symm) ne
    · subst e; simp only [Function.update_self, Function.update_of_ne e']
      exact fun p q => ((other j e').2 q p).symm
    · subst e'; simp only [Function.update_self, Function.update_of_ne e]
      exact (other i e).2
    · simp only [Function.update_of_ne e, Function.update_of_ne e']; exact a.apart i j ne

include hz in
theorem query (q : Obs leakage) (x z) (a : All l slack code k x z) :
    PRel (M := M) (fun o o' => o.1 = o'.1 ∧ All l slack code k o.2 o'.2)
      (through ((clients l slack ok I code k M).real leak) (nothing M) q x)
      (through (top l slack ok code k) (below M I l slack code k Leak secret) q z) := by
  obtain ⟨⟨us, h⟩, ⟨⟩⟩ := x
  obtain ⟨⟨ss, y⟩, H, W⟩ := z
  rcases q with ⟨n, m, i⟩ | ⟨_, u⟩ | t | ⟨n, m⟩
  rotate_left
  · exact u.elim
  · have g := a.glob
    obtain rfl := g.shared
    exact .pure ⟨rfl, { g with shared := rfl }, fun n => { a.each n with set := fun c e =>
      { (a.each n).set c e with clock := ((a.each n).set c e).clock.trans (by gcongr; exact le_max_left ..) } }, a.apart⟩
  · exact .pure ⟨(a.each n).whole.symm, a⟩
  simp only [through, Machine.real, top]
  dsimp only [clients]
  erw [if_pos trivial]
  simp only [drive_map, Functor.map_map]
  exact (one hz a.glob (a.each n) i).bind fun o o' ⟨e, g, r', m⟩ => .pure ⟨congrArg some e, a.put n g r' m⟩

omit [sylvanite_core.Hasher] [Secrets] in
theorem all_init : All (K := K) (St := St) l slack code k ((fun _ => {}, {}), ())
    ((fun _ => {}, {}), {}, {}) :=
  ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨fun _ => rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, fun _ => stocked_nil, fun _ => ⟨fun _ => rfl, rfl⟩, fun _ e => (by cases e),
    fun _ _ => .none, fun _ _ _ _ _ e => (by cases e), rfl⟩, fun _ _ _ e => (by cases e)⟩

omit [sylvanite_core.Hasher] [Secrets] in
theorem isHosted : IsHosted := by
  intro Q R M Leak T K St Sk E _ I l slack ok k code A
  rw [hosted, played, keying]
  congr 1; funext keys
  letI := secrets l keys
  have hz := keyOf_secret l keys
  have := run_lift_of (Ψ := fun o o' => o.1 = o'.1) fun t => (drive_lift (All l slack code k)
    (fun q x z t a => (query (I := I) (ok := ok) (Leak := Leak) hz q x z a t).mono
      (fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩) le_rfl) A all_init t).mono (fun _ _ x => x.1) le_rfl
  simp only [Machine.play, topped, serve_eq_drive, drive_map, drive_wrap, run_map', PMF.map_comp]
  have e : (fun q s => hon ((nofun : ∀ q : Empty, Unit → Comp Q R (Empty.elim q × Unit)) q s)) = nothing M := by funext q; exact q.elim
  erw [e]
  exact Lift.eq_of this fun _ _ x => x

end Sylvanite.Tok.Ind
