import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.KeyGeneration.ShellInvEval
import Rime.Mldsa87.Proof.KeyGeneration.ShellText
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {t : Right T} {α β : Type}
def places (l : List (Past G)) : List ℕ := (List.range l.length).filter fun m => (l[m]?.map (·.i)) = some G.W.h
theorem places_snoc (l : List (Past G)) (q : Past G) : places (l ++ [q]) = places l ++ if q.i = G.W.h then [l.length] else [] := by
  unfold places
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · exact List.filter_congr fun m a => by rw [List.getElem?_append_left (List.mem_range.1 a)]
  · split_ifs with h <;> simp [h]
theorem places_length (l : List (Past G)) : (places l).length = (l.map (·.i)).count G.W.h := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l q ih => rw [places_snoc, List.map_append, List.count_append, List.length_append, ih]; split_ifs with h <;> simp [h]
theorem places_count (hI : Inv g S) : (places S.1.2.past).length = S.1.1.runs.countP (·.1 = G.W.h) := by
  rw [places_length, hI.seats, List.count, List.countP_map]; exact List.countP_congr fun x _ => by simp
theorem run_lt (hI : Inv g S) (hC : Corr g C' ld r S t) {R} (a : R ∈ t.1.run) : r ≠ G.W.qG := by
  obtain ⟨_, _, _, y⟩ := hC.run R a
  have := (List.getElem?_eq_some_iff.1 (hC.mine.1.symm.trans y.mine : (places S.1.2.past)[r]? = _)).1
  have := places_count hI; have := hI.caps.2; unfold places at *; omega
theorem live (h : ¬ Dead g r S) : ∃ F, Ext S F ∧ Inv g F ∧ Fine r F := by simpa [Dead] using h
theorem fine_cert (h : Fine r F) (k : r ≠ G.W.qG) : ¬ Twice F.1 ∧ ∃ ms gid, Cert r F.1 ms gid := by simpa [k] using h.2.2
theorem sealed_mono {m gid V P b} (h : Sealed S.1 m gid V P b) (e : Ext S F) : Sealed F.1 m gid V P b := by
  obtain ⟨q, a, x, y, z, k⟩ := h
  obtain ⟨q', a', -, -, -, -, p, -⟩ := e.past m q a
  exact ⟨q', a', x, y, z, p.subset k⟩
theorem sealed_of {R u b pid V₁ a gid V P x} (h : Star g C' ld r S R u b pid V₁) (s : R.sealed a = some (gid, V, P, x)) :
    Honest a ∧ Sealed S.1 (R.ms a) gid V P x := by
  obtain ⟨y, e, z, n⟩ := h.sealed a gid V P x s
  refine ⟨by_contra fun k => by simp [h.first.2.2.2 a k] at s, ?_⟩
  have := List.mem_of_getElem? n
  unfold steps at this
  cases k : S.1.2.past[R.ms a]? with
  | none => simp [k] at this
  | some q => exact ⟨q, k, y, _, z, by simpa [k] using this⟩
theorem cert_of {R u b pid V₁ ms gid gid'} (h : Star g C' ld r S R u b pid V₁) (e : Ext S F) (hF : Inv g F) (f : Fine r F)
    (k : r ≠ G.W.qG) (c : Cert r F.1 ms gid') (s : ∀ j, Honest j → ∃ V P x, R.sealed j = some (gid, V, P, x)) : Cert r F.1 ms gid :=
  ⟨c.1, fun j a => ⟨(c.2 j a).1, by
    obtain ⟨V, P, x, s⟩ := s j a
    exact ⟨V, P, x, h.later F ms gid' e hF f k c j a ▸ sealed_mono (sealed_of h s).2 e⟩⟩⟩
theorem made_of (hI : Inv g S) (hC : Corr g C' ld r S t) {m q} (a : S.1.2.past[m]? = some q) :
    Made g t.2 m (sigmaOf S.1 m) (rsOf S.1 m) := by
  obtain ⟨x, pid, b, c, d⟩ := hC.made m q a
  obtain ⟨-, p, hp, -, -, e, -⟩ := hI.past m q a
  have : pid = at' g (.description p) := by
    have k := hC.pid; rw [c, if_neg (by intro n; simp [n] at a), Option.mem_def.1 hp] at k; exact Option.some.inj k
  exact ⟨q.i, x, pid, b, c, by simp [sigmaOf, a, d], by
    rw [show rsOf S.1 m = q.rs by simp [rsOf, a], show sigmaOf S.1 m = q.sigma by simp [sigmaOf, a], this]; exact e⟩
theorem key_of (hI : Inv g S) (hC : Corr g C' ld r S t) {R a} (hR : R ∈ t.1.run) (ha : Honest a) :
    Hop.eval g (keyOf 0 t.2 a).run = some (at' g (.rootKey (at' g (.dealDraw (rsOf S.1 (R.ms a)) .root)))) := by
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  obtain ⟨q, k, -⟩ := Option.map_eq_some_iff.1 (y.seat a ha)
  have m := made_of hI hC k
  have d := m.deal .root
  obtain ⟨i, x, -, m, -⟩ := m
  have s : Hop.eval g (starOf t.2 a).run = some (R.ms a) := by
    simp only [starOf, eval_optionBind, eval_must, if_pos ha, eval_got, y.star, Option.bind_some, discard, Functor.mapConst, comp, m,
      eval_optionPure]
    rfl
  simp [keyOf, rootOf, s, d, at']; rfl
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
end Rime.Mldsa87.Keygen.Shell.Pl
