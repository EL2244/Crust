import Common.Hops.Proof.ToolsHold
import MoulinHelped.Adaptive.OnBytes.Proof.LinkWatch
import MoulinHelped.Adaptive.OnBytes.Proof.RingFair
/-! # The calls of the solver against ML-KEM -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Solver
open Classical Function Shared.Games Moulin.Proof Common Over
open MoulinHelped.Linking.Fairly (Mon Obeys obeys_run)
variable {G : Setup} {Q β : Type} {R : Q → Type}

def tally (c : Q → Bool) : Mon ℕ R := ⟨fun n x => (c x).toNat ≤ n, fun _ _ => True, fun n x _ => n - (c x).toNat⟩
theorem tally_of {c : Q → Bool} {n : ℕ} {p : Prog Q R β} (h : Law.Calls c p n) : Obeys (tally c) n p fun _ _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r _ => ih r (h.2 r)⟩
theorem of_tally {c : Q → Bool} {n : ℕ} {p : Prog Q R β} (h : Obeys (tally c) n p fun _ _ => True) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r trivial)⟩
def keyed : RingCall G → Bool | .enc .. | .theirs .. => true | _ => false
theorem safe_step (k : Kit G) (x : SecretCall G) (s : Safe G) (m c : ℕ) (j : m ≤ c) (o : (!Sec.isOra x).toNat ≤ m) :
    Obeys ((tally keyed).side _) c (s.answer k false x) fun _ c' => True ∧ m - (!Sec.isOra x).toNat ≤ c' := by
  have same : m - (!Sec.isOra x).toNat ≤ c := by omega
  have quiet {P} (a : Aside (s.answer k false x) P) : Obeys ((tally keyed).side _) c (s.answer k false x)
      fun _ c' => True ∧ m - (!Sec.isOra x).toNat ≤ c' := a.obeys.mono fun r _ e => ⟨trivial, e.1 ▸ same⟩
  by_cases d : Deep x
  swap
  · exact quiet (aside_answer k s x d)
  cases x with
  | ask f =>
    rcases ask_cases s f with ⟨key, w, y, rfl, e⟩ | a
    · show Obeys _ _ (_ <$> s.ask _) _
      rw [e]
      exact ⟨Nat.zero_le _, fun _ _ => ⟨trivial, same⟩⟩
    · exact quiet (a.map (S := fun _ => True) fun _ _ => trivial)
  | enc h =>
    change 1 ≤ m at o
    rcases h with h | key
    · show Obeys _ _ (s.owner.elim _ _) _
      cases s.owner with
      | none => exact ⟨trivial, same⟩
      | some g =>
        refine ⟨show 1 ≤ c by omega, fun r _ => ?_⟩
        have l : m - 1 ≤ c - 1 := by omega
        rcases r with _ | x
        · exact ((aside_next s 32).map (S := fun _ => True) fun _ _ => trivial).obeys.mono fun r _ e => ⟨trivial, e.1 ▸ l⟩
        · exact ((aside_room s 32).map (S := fun _ => True) fun _ _ => trivial).obeys.mono fun r _ e => ⟨trivial, e.1 ▸ l⟩
    · exact quiet ((aside_next s 32).map (S := fun _ => True) fun _ _ => trivial)
  | pair h ct n x y =>
    change 1 ≤ m at o
    show Obeys _ _ ((s.kems.getD n (.inr [])).elim _ _ >>= _) _
    rcases s.kems.getD n (.inr []) with a | b
    all_goals exact ⟨Nat.zero_le _, fun _ _ => ⟨show 1 ≤ c - 0 by omega, fun _ _ => ⟨trivial, show m - 1 ≤ c - 0 - 1 by omega⟩⟩⟩
  | outside h ct y =>
    change 1 ≤ m at o
    exact ⟨show 1 ≤ c by omega, fun _ _ => ⟨trivial, show m - 1 ≤ c - 1 by omega⟩⟩
  | fall h set pads =>
    refine ⟨Nat.zero_le _, fun r _ => ?_⟩
    refine (Aside.obeys (P := fun _ => True) ?_).mono fun r _ e => ⟨trivial, e.1 ▸ same⟩
    exact (aside_reveal r.2 _ s).bind fun _ _ => by exact trivial
  | _ => exact d.elim
theorem obeys_ite {M Z : Type} {V : Z → Type} {w : Mon M (Two R V)} {m : M} {c : Prop} {d : Decidable c} {a b : Prog (Q ⊕ Z) (Two R V) β} {P}
    (ha : Obeys w m a P) (hb : Obeys w m b P) : Obeys w m (@ite _ c d a b) P := by split_ifs; exacts [ha, hb]
theorem solver_step (k : Kit G) (p : Party G × Party G) (x : RingCall G) (s : (toKem k p).σ) (m c : ℕ) (j : m ≤ c) (o : (keyed x).toNat ≤ m) :
    Obeys ((tally (R := ManyKeys.Ask.Reply) fun _ => true).side _) c ((toKem k p).host x s) fun _ c' => True ∧ m - (keyed x).toNat ≤ c' := by
  obtain ⟨s, y, l, stop⟩ := s
  have same : m - (keyed x).toNat ≤ c := by omega
  refine obeys_ite (V := fun _ : PairPoint => Stream) ⟨trivial, same⟩ ?_
  refine Obeys.bind (f := fun _ => pure _) (Obeys.serve (w := (tally (R := ManyKeys.Ask.Reply) fun _ => true).side fun _ : PairPoint => Stream) (m := c) (fun a b _ => a = b) ?_
    (P := fun _ c' => m - (keyed x).toNat ≤ c') ?_ rfl) fun r c' ⟨_, u, e⟩ => ⟨trivial, e ▸ u⟩
  · rintro (z | z) t a _ rfl u
    exacts [⟨u, fun _ _ => ⟨trivial, rfl⟩⟩, ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩]
  cases x with
  | ask | mine => exact ⟨trivial, fun _ _ => same⟩
  | fall => exact same
  | enc g h coins =>
    change 1 ≤ m at o
    simp only [Ring.step]
    split_ifs
    · exact ⟨show 1 ≤ c by omega, fun _ _ => show m - 1 ≤ c - 1 by omega⟩
    all_goals first | exact same | (cases coins; exacts [fun _ _ => same, same])
  | theirs h ct z =>
    change 1 ≤ m at o
    simp only [Ring.step]
    split
    · exact ⟨trivial, fun _ _ => same⟩
    · split_ifs
      · exact ⟨show 1 ≤ c by omega, fun _ _ => ⟨trivial, fun _ _ => show m - 1 ≤ c - 1 by omega⟩⟩
      · exact ⟨trivial, fun _ _ => same⟩
theorem through_safe (k : Kit G) (C : Caller G) {N : ℕ} (h : Common.Sends Sec.isOra C N) (pk) : Law.Calls keyed ((safe k false).run C pk) N :=
  of_tally (obeys_run (w := tally (!Sec.isOra ·)) (m := N) (safe k false) (fun m c _ => m ≤ c) (le_refl _)
    (fun x s m c j o => safe_step k x s m c j o) (fun _ _ _ => trivial) (fun i => tally_of (h i)) (i := pk))
theorem through_solver (k : Kit G) (p) (B : RingCaller G) {N : ℕ} (h : ∀ pk, Law.Calls keyed (B pk) N) (y) :
    Law.Calls (fun _ => true) ((toKem k p).run B y) N :=
  of_tally (obeys_run (w := tally keyed) (m := N) (toKem k p) (fun m c _ => m ≤ c) (fun _ _ => le_refl _)
    (fun x s m c j o => solver_step k p x s m c j o) (fun _ _ _ => trivial) (fun i => tally_of (h i)) (i := y))
theorem calls_of_counts (counts : Counts) : KemSolverCalls := fun G k α last A n M p y ok c =>
  through_solver k p _ (through_safe k _ (counts G k α last ok A _ M ((Hop.tools.meets _ _ _ _ ByteMove.isOra).1 A n c.1) c.2).2.2.2) y
end MoulinHelped.Adaptive.OnBytes.Linking.Solver
