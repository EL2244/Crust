import Common.Tools.Prog
import Graupel.Proof.SolverBeside
import Graupel.Proof.SolverServe
import Quantum.Proof.BuiltOwn
import Quantum.Proof.LoggedCut
import Quantum.Proof.UnrollSkel
noncomputable section
namespace Graupel.Proof.Solver
open Classical Function Common Quantum Matrix
open Common (Layer Game Sends onBelow)
open Common.Hop (Weigh)
variable {I Q α I' Q' α' Z β γ σ T : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}
  {L : Layer I R α I' R' α'} {c : ℕ → ℕ} {A : Attacker I Q R α} {j q d h n m k N : ℕ}

theorem capped_alike {ν : (z : Z) → PMF (V z)} {B : Attacker I (Q ⊕ Z) (Two R V) α} {P : I → Prog Q R α} {mark} (a : α)
    (caps : ∀ i, (B.tree i).Caps mark (Law.Plain (oracles o) · k) q d h) (live : ∀ i, (B.tree i).Live (oracles o) B.start N)
    (same : ∀ i, Alike (P i) (alone ν B i)) (sends : Sends o P m) (i : I) : Alike (alone ν (capped B o a N m) i) (P i) := by
  have one := Alike.aside ν (Log.cut_alike (a := a) (live i))
  have count := (one.trans (same i).symm).calls_iff (o := (!o ·)) m |>.2 (sends i)
  rw [aside, serve_keeps, Law.calls_map] at count
  refine Alike.trans ?_ (one.trans (same i).symm)
  unfold alone aside
  rw [serve_keeps, serve_keeps]
  exact Alike.fmap (cut_down ν a (Log.cut_caps (caps i)) count) _
theorem unrolled_holds {G : Type} [Fintype G] [AddCommGroup G] {ν : (z : Z) → PMF (V z)} {B : Attacker I (Q ⊕ Z) (Two R V) α}
    {P : I → Prog Q R α} {enc : (x : Q ⊕ Z) → Two R V x → G} (inj : ∀ x, oracles o x → Injective (enc x))
    (caps : B.Caps (oracles o) k q d N) (asks : Asks B (messages o) m) (stands : Stands o ν B P) :
    let U := unrolled B (oracles o) enc k
    U.Usual (oracles o) enc (2 * k * q) (2 * k * d) N ∧ Asks U (messages o) m ∧ Stands o ν U P := by
  have : ∀ z, Countable (V z) := fun z => (inj (.inr z) rfl).countable
  refine ⟨⟨(Unrolled.mass_beside Unrolled.split 0 B.start).trans caps.1, fun i => Unrolled.caps_unroll (caps.2 i)⟩,
    fun i => ((Unrolled.skel_unroll _ enc (B.tree i)).calls_iff m).2 (asks i), stands_of_law fun i σ host s still => ?_⟩
  exact (law_aside host ν still s fun g u => Unrolled.law_unroll inj u (caps.2 i) B.start s).trans (stands.law i σ host s still)
theorem lifts (hp : L.Profile o o' c) (hA : A.Caps o j q d h) (own : L.Own o (oracles o') A.shadow n)
    (sends : Sends o' (L.run A.shadow) m) (a : α') (l : n + c 1 * h ≤ N) : Lifts L o' A a (j * c 1) q d N m := by
  have caps := served_caps hp hA
  have first : (capped (served L A) o' a N m).Caps (oracles o') (j * c 1) q d N ∧ Asks (capped (served L A) o' a N m) (messages o') m ∧
      Stands o' L.ν (capped (served L A) o' a N m) (L.run A.shadow) :=
    ⟨⟨hA.1, fun i => Log.cut_caps (Log.cut_counts (caps i))⟩, fun i => (Log.cut_counts (Log.cut_caps (caps i))).skel,
      stands_of_law fun i _ host s _ => (capped_alike a caps (fun i => (served_live hp hA own i).mono l)
        (served_alike hp hA) sends i).lawWith_eq host s⟩
  exact ⟨first, fun G _ _ enc inj => unrolled_holds inj first.1 first.2.1 first.2.2⟩
theorem weigh_below {f : Prog (Q' ⊕ Z) (Two R' V) β} {b : ℕ} (w : Weigh o' k f m) (l : m < (b + 1) * k) :
    Law.Calls (onBelow fun _ => true) f b := by
  induction f generalizing m b with
  | ret a => trivial
  | draw p g ih => exact w.elim
  | ask y g ih =>
    rcases y with x | z
    · have := w.2.1
      rcases b with _ | b
      · omega
      · exact ⟨Nat.le_add_left 1 b, fun r => ih r (w.2.2 r) (show m - k < (b + 1) * k by rw [Nat.succ_mul] at l; omega)⟩
    · exact ⟨Nat.zero_le _, fun r => ih r (w.2 r) ((Nat.sub_le ..).trans_lt l)⟩
theorem parted : Parted := fun _ _ _ _ _ _ _ _ L o _ _ _ j _ _ _ k b _ _ _ hp hA l => by
  have one {β : Type} {f : Prog _ _ β} {j : ℕ} (u : Law.Plain o f j) (s : L.σ) :
      Law.Calls (onBelow fun _ => true) (f.serve L.host s) (j * b) := by
    induction f generalizing j with
    | ret a => trivial
    | draw p g ih => exact u.elim
    | ask x g ih =>
      obtain ⟨f, e, w⟩ := hp x s u.1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' u.2.1
      rw [Prog.serve, e, Law.map_bind, Nat.succ_mul, Nat.add_comm]
      exact calls_bind_add (weigh_below (w k) l) fun r => ih r (u.2.2 r)
  exact ⟨hA.1, fun i => Log.cut_caps (Log.cut_caps (caps_after_none fun y =>
    caps_serve _ (hA.2 y.1) (fun _ s u => Law.calls_map.2 (one u s)) _))⟩

end Graupel.Proof.Solver
