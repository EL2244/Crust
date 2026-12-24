import Nilas.ReadsOn.Statement
import Nilas.Proof.LowCalls
import Nilas.Proof.AtRows
import ShortLived.ReadsOn.Proof
noncomputable section
namespace Nilas.ReadsOn
open Common ShortLived Classical _root_.ReadsOn Plan
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {qI : ℕ}

theorem marks : Plan.Marks (hash I.PK P.b).isH 1 0 0 := by constructor <;> intros <;> rfl
theorem calls_wins (hI : Bounded I qI) (a) (out : Output I) (g : State P I) :
    (wins P I a out g).Calls (hash I.PK P.b).isH (out.sigs.length * 4 + P.T * qI) := by
  refine Prog.Calls.bind (Prog.Calls.bind (b := 0) (calls_mapM fun s _ => Prog.Calls.accepts marks.hash 55 _ _ s) fun _ => trivial) fun _ =>
    Prog.Calls.bind_le (calls_G (marks.list _)) (fun h => Prog.Calls.bind (b := 0) (calls_mapM (c := qI) fun x _ => .map ?_) fun _ => trivial) ?_
  · split
    · exact .ite ((calls_onH marks (hI.2.2 _ _ _)).mono (by omega)) trivial
    · trivial
  · exact (Nat.zero_add _).trans_le (Nat.mul_le_mul_right qI (List.length_take_le ..))
theorem calls_verified (hI : Bounded I qI) (a) (out : Output I) (g : State P I) :
    (Verified.wins P I a out g).Calls (hash I.PK P.b).isH (out.sigs.length * 4 + P.T * qI) := by
  refine Prog.Calls.bind (b := 0) ?_ fun _ => Prog.Calls.bind (b := 0) (calls_G (marks.list _)) fun _ => trivial
  unfold verifier
  split_ifs with t
  · refine Prog.Calls.bind_le (calls_G (marks.list _)) (fun h => Prog.Calls.bind (calls_mapM (c := qI) fun x _ => ?_) fun _ =>
      Prog.Calls.bind (b := 0) (calls_mapM fun s _ => Prog.Calls.accepts marks.hash 55 _ _ s) fun _ => trivial) ?_
    · split
      exacts [(calls_onH marks (hI.2.2 _ _ _)).mono (by omega), trivial]
    · have := zip_le out.c.S (not_not.2 t.2) qI
      show _ ≤ out.sigs.length * 4 + P.T * qI
      omega
  · trivial
theorem calls_run {n q qS U m} {𝒜 : Adversary P I} (hI : Bounded I qI) (hc : Counted P I 𝒜 q qS U m) {last : Rho × Mat → Output I → State P I → Code I.PK P.b Prop}
    (hl : ∀ a out g, (last a out g).Calls (hash I.PK P.b).isH (out.sigs.length * 4 + P.T * qI)) : Law.Calls (hash I.PK P.b).isH (do
      let a ← sample (unif (Rho × Mat)); let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
      let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
      last a r.1 r.2) (calls P n q qS m qI) := by
  refine Prog.Calls.law <| Prog.Calls.sample_bind fun a => Prog.Calls.bind_le (.each fun _ => calls_onH marks hI.1) (b := 1 * q + (2 + qI) * qS + (m * 4 + P.T * qI))
    (fun ks => ?_) (by unfold calls; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (m * qI)])
  dsimp only
  rw [Hop.via_serve]
  refine calls_bind_leaves (Prog.Calls.serve_two (fun x g => ?_) (hc _).1 (hc _).2.1 _) (leaves_out (hc _).2.2.2 _ _) fun r hr =>
    (hl a _ _).mono (by have : r.1.sigs.length ≤ m := hr; omega)
  split
  · cases x with
    | point x => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    | _ => contradiction
  · exact (calls_host marks hI a _ ‹_› g).mono (by simp [cost])
theorem step : Step := fun _ _ _ _ _ _ _ _ _ hI hc => within_lazy _ (calls_run hI hc (calls_wins hI)) le_rfl
theorem verified_of (c : Covers) (h : AtRows) : Verified := fun w hw T L n q qS U m 𝒜 hc hn hU =>
  within_lazy _ (calls_run (Rows.stock_bounded L) hc (calls_verified (Rows.stock_bounded L))) ((c ..).trans (h w hw T L n q qS U m 𝒜 hc hn hU))
theorem lead_of (h : AtRows) : Lead := fun w hw T L n q qS U m 𝒜 hc hn hU =>
  (step _ _ n q qS U m _ 𝒜 (Rows.stock_bounded L) hc).mono (add_le_add (h w hw T L n q qS U m 𝒜 hc hn hU) le_rfl)
theorem counts (n) {qS U m} {𝒜 : Adversary P I} (hI : Bounded I qI) (mv : Moves P I 𝒜 qS U m) : (parts P I n).chance 𝒜 = chance P I n 𝒜 ∧
    (parts P I n).Profile Move.isOracle (fun _ => false) (fun _ => 1) ∧ (parts P I n).Own Move.isOracle (onSide (hash I.PK P.b).isH) 𝒜 (own P n qS m qI) := by
  have e : (parts P I n).chance 𝒜 = chance P I n 𝒜 := by
    rw [parts, Hop.chance_on, chance, ← KeyOnly.ReadsOn.lazy_decide]
    congr 3
    simp only [Hop.play, game, _root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bind_map_left, Hop.via_serve,
      KeyOnly.ReadsOn.serve_const fun (c : (Rho × Mat) × List (I.PK × I.SK)) x g => (host P I c.1 x g).via (signing P I c.2)]
  refine ⟨e, ShortLived.ReadsOn.counts_moves (hash I.PK P.b) (w := 2 + qI) (t := m * 4 + P.T * qI) (fun x hx => ?_) (calls_first marks hI n).law
    (fun x s hx => ((calls_host marks hI _ _ hx _).mono (by simp [cost])).map.law)
    (fun o s ho => ((calls_wins hI _ _ _).mono (by have : o.sigs.length ≤ m := ho; omega)).map.law) (fun i => (mv i).1.law) (fun i => (mv i).2.2)
    (by unfold own; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (m * qI)])⟩
  cases x with
  | point y => exact ⟨y, id, fun _ => rfl⟩
  | _ => cases hx
theorem quantum_of (h : AtRowsQuantum) : Quantum := by
  refine (fun u => ⟨u, fun w hw T L n q d k qS U m N 𝒜 caps mv a b c e =>
    (u _ _ n qS U m _ 𝒜.shadow _ (Rows.stock_bounded L) mv ((Hop.meets _ _ _ _ _).2 𝒜 q d k caps)).2.mono
      (add_le_add (h w hw T L n q d k qS U m N 𝒜 caps mv a b c e) le_rfl)⟩) fun P I n qS U m qI 𝒜 v hI mv hv => ?_
  have c := counts n hI mv
  exact ⟨c.1, within_gains _ c.2.1 hv c.2.2 c.1.le⟩
end Nilas.ReadsOn
