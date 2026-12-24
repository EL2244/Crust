import Common.Hops.Proof.LawVia
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainBase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellText
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {t : Right T} {α β : Type}
theorem made_of (hI : Inv g S) (hC : Corr g C' ld r S t) {m q} (a : S.1.2.past[m]? = some q) :
    Made g t.2 m (sigmaOf S.1 m) (rsOf S.1 m) := by
  obtain ⟨x, pid, b, c, d⟩ := hC.made m q a
  obtain ⟨-, p, hp, -, -, e, -⟩ := hI.past m q a
  have : pid = at' g (.description p) := by
    have k := hC.pid; rw [c, if_neg (by intro n; simp [n] at a), Option.mem_def.1 hp] at k; exact Option.some.inj k
  exact ⟨q.i, x, pid, b, c, by simp [sigmaOf, a, d], by
    rw [show rsOf S.1 m = q.rs by simp [rsOf, a], show sigmaOf S.1 m = q.sigma by simp [sigmaOf, a], this]; exact e⟩
theorem star_of (hI : Inv g S) (hC : Corr g C' ld r S t) {R a} (hR : R ∈ t.1.run) (ha : Honest a) :
    Hop.eval g (starOf t.2 a).run = some (R.ms a) := by
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  obtain ⟨q, k, -⟩ := Option.map_eq_some_iff.1 (y.seat a ha)
  obtain ⟨i, x, -, m, -⟩ := made_of hI hC k
  simp only [starOf, eval_optionBind, eval_must, if_pos ha, eval_got, y.star, Option.bind_some, discard, Functor.mapConst, comp, m,
    eval_optionPure]
  rfl
theorem lead_some (f : Fit T C' ld w) (C : PieceSet G) : ∃ j, dealer C = some j := by
  cases e : dealer C with
  | some j => exact ⟨j, rfl⟩
  | none =>
    exfalso
    have h := List.find?_eq_none.1 e
    have s : (Finset.univ : Finset (Party G)) ⊆ C.1 := fun x _ => by simpa using h x (List.mem_finRange x)
    have := Finset.card_le_card s
    rw [C.2, Finset.card_univ, Fintype.card_fin] at this; have := f.pos; have := f.le; omega
theorem key_of (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) {R a j c rho sid A} (hR : R ∈ t.1.run)
    (hs : t.2.seen = some (c, rho, sid, A)) :
    Hop.eval g (keyOf C' 0 t.2 a j).run = some (at' g (.partyKey sid {a, j} ((common a j).map (seedOf g C' S R t.2 a)))) := by
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  let m (C : PieceSet G) : ℕ := ((dealer C).map R.ms).getD 0
  have mk (C) (hc : C ∈ cover C') : Made g t.2 (m C) (sigmaOf S.1 (m C)) (rsOf S.1 (m C)) := by
    obtain ⟨j', e⟩ := lead_some f C
    obtain ⟨q, k, -⟩ := Option.map_eq_some_iff.1 (y.seat j' (lead_honest f hc e))
    simp only [m, e, Option.map_some, Option.getD_some]; exact made_of hI hC k
  have z := seedsOf_zero (g := g) (C' := C') (b := t.2) (l := common a j) (m := m) (rest := seedAt t.2) (fun C => sigmaOf S.1 (m C))
    (fun C => rsOf S.1 (m C)) fun C _ hc => mk C hc
  have l : ((common a j).map fun C => if C ∈ cover C' then at' g (.dealDraw (rsOf S.1 (m C)) (.seed C)) else seedAt t.2 C) =
      (common a j).map (seedOf g C' S R t.2 a) := by
    refine List.map_congr_left fun C hc => ?_
    have ha : a ∉ C.1 := by
      have := (List.mem_filter.1 (List.mem_filter.1 hc).1).2; simpa using this
    obtain ⟨j', e⟩ := lead_some f C
    simp only [seedOf, if_neg ha, m]; rw [e]; rfl
  simp only [m] at z l
  simp only [keyOf, eval_optionBind, eval_got, y.star, hs, Option.bind_some, hidAt_zero, places_key, z, eval_up, l]; rfl
theorem via_via {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (p : Prog Q R α) (h : (x : Q) → Prog Q' R' (R x))
    (h' : (x : Q') → Prog Q'' R'' (R' x)) : (p.via h).via h' = p.via fun x => (h x).via h' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind h' (h x) _).trans (congrArg (Prog.bind _) (funext ih))
theorem fixed_via {Q Z : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Q R α) {h h' : (x : Q) → Prog Z V (R x)}
    (e : ∀ x, fixed g (h x) = fixed g (h' x)) : fixed g (p.via h) = fixed g (p.via h') := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact (fixed_bind g (h x) _).trans ((congrArg₂ _ (e x) (funext ih)).trans (fixed_bind g (h' x) _).symm)
theorem fixed_then {p : Act T α} {f : α → Act T β} {a} (n : NoDraw p.run) (e : Hop.eval g p.run = some a) :
    fixed g (p >>= f).run = fixed g (f a).run := by
  refine (fixed_bind g p.run _).trans ?_; rw [fixed_eval g n, e, PMF.pure_bind]; rfl
end Rime.Estimates.Repair.Still.Keygen.Shell.Pl
