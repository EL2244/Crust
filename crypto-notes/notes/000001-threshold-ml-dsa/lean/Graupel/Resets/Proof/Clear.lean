import Graupel.Proof.Strong.Release.Clear
import Graupel.Resets.Proof.Corollaries
import Graupel.Resets.Statement.Clear
/-! # Graupel under copies: from the test on ciphertexts to the test in the clear -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common
open Graupel.Release (Clear Opens Sound leaves_any serve_leaves bind_leaves phase_sum reads_phase)
variable {E : Evaluator} {d : Party → State E} {C : Finset Party} {Z σ : Type} {V : Z → Type}

/-- A process holds blocks that pass and good challenges alone, now and before each of its steps. -/
def Process.Passing (d : Party → State E) (p : Process E) : Prop :=
  Release.Sound (d p.start.party).secrets p.state ∧ ∀ e ∈ p.past, Release.Run.Sound (d p.start.party).secrets e.before
/-- The dealt states are d, and all processes are of this kind. -/
def World.Passing (d : Party → State E) (w : World E) : Prop := w.dealt = d ∧ ∀ p ∈ w.procs, p.Passing d
theorem begin_passing {s : State E} {p} (h : Sound p s) (x) : Leaves (fun y => Sound p y.2) (begin s x) := by
  unfold begin; dsimp only; split_ifs with u
  exacts [leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => h.put (h.secrets ▸ u.2.1), h]
theorem Process.Passing.after {p : Process E} (h : p.Passing d) (r x) {y : Output × State E}
    (u : Release.Sound (d p.start.party).secrets y.2) : (p.after r x y).Passing d := by
  unfold Process.after; split_ifs
  exacts [h, ⟨u, fun e m => (List.mem_cons.1 m).elim (fun z => by subst z; exact h.1.run r) (h.2 e)⟩]
theorem hosting_passing (fresh : ∀ i, Sound (d i).secrets (d i)) (ora : (z : Oracle) → Prog Z V z.Ans)
    (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ)) (x : Move) (g : World E × σ) (h : g.1.Passing d) :
    Leaves (fun r => r.2.1.Passing d) (hosting C ora answer x g) := by
  obtain ⟨w, u⟩ := g
  have more {q : Process E} (hq : q.Passing d) : World.Passing d { w with procs := w.procs ++ [q] } :=
    ⟨h.1, fun p m => (List.mem_append.1 m).elim (h.2 p) fun m => List.mem_singleton.1 m ▸ hq⟩
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact Leaves.map _ (Leaves.of_forall (fun _ => h) _)
  · simp only [hosting]
    split_ifs
    · exact h
    have own : Sound (d x.party).secrets (w.dealt x.party) := by rw [show w.dealt = d from h.1]; exact fresh _
    refine Leaves.map _ ((serve_leaves _ (begin_passing own x) u).mono fun y e => ?_)
    dsimp only
    split_ifs
    exacts [h, more ⟨e, nofun⟩]
  · simp only [hosting]
    cases e : w.procs[p]? with
    | none => exact h
    | some q => exact more (h.2 q (List.mem_of_getElem? e))
  · simp only [hosting]
    cases e : w.procs[p]? with
    | none => exact h
    | some q =>
      dsimp only
      split_ifs
      swap; · exact h
      have hq := h.2 q (List.mem_of_getElem? e)
      refine Leaves.map _ ((serve_leaves _ (hq.1.step r x) u).mono fun y e => ⟨h.1, fun p' m => ?_⟩)
      rcases List.mem_or_eq_of_mem_set m with m | rfl
      exacts [h.2 p' m, hq.after r x e]
variable (F : Primitives E) (T N : ℕ) (C)
/-- The states that the dealer gives. -/
def dealtFrom (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) (i : Party) : State E :=
  dealt F T N κ.table (ringElement κ.ok + ∑ j, ((i.val + 1 : ℕ) : ZQ) ^ (j.val + 1) • a j) (fun j => K (min i j, max i j)) i
variable {F T N}
theorem World.Passing.reads {κ a K} {w : World E} (h : w.Passing (dealtFrom F T N κ a K)) : ∀ p ∈ w.procs, ∀ e ∈ p.past,
    ∀ t rid view live, e.before = .told t rid view live → ∀ b, ∀ k ∈ live b,
      E.passes k.1.block ∧ GoodChallenge k.2.2 ∧ (∃ α, k.1.block = E.eval κ.table α) ∧
      (E.Right κ → 0 < T → ∀ l, Clear κ b k l ↔ Opens w.dealt t.signers p.state.secrets b k l) := by
  intro p mp e me t rid view live told b k m
  have now := (h.2 p mp).2 e me
  rw [told] at now
  obtain ⟨⟨α₀, made, passes⟩, good⟩ := now.2 b k m
  refine ⟨passes, good, ⟨α₀, made⟩, fun right pos l => ?_⟩
  have sum := phase_sum (state := dealtFrom F T N κ a K) (c := a) (ok := κ.ok) pos now.1 fun j _ => ⟨rfl, rfl⟩
  have iff (α) (block : k.1.block = E.eval κ.table α) : Opens w.dealt t.signers p.state.secrets b k l ↔
      l = (rejectionTest (generate (seedOf κ.sk) α) b.position k.2.2 κ.s κ.Γ).1 ∧
      (rejectionTest (generate (seedOf κ.sk) α) b.position k.2.2 κ.s κ.Γ).2 (rangeOf l) := by
    have test := right.test α b.position k.2.2 p.start.party (block ▸ passes) good
    unfold Opens Release.plaintext
    rw [h.1, sum, sum, (h.2 p mp).1.secrets, block]
    exact reads_phase E κ test.1 (test.2 _)
  exact ⟨fun c => (iff α₀ made).2 (c α₀ made), fun o α block => (iff α block).1 o⟩
variable (F T N)
/-- The run after the keys, with the dealer's draws. -/
theorem keyed_run (A : Adversary E) (κ : Keys) {β : Type} (k : Count)
    (f : (Bytes × Sig) × World E × Unit → Prog Oracle Oracle.Ans β) :
    ((fromKeys F T N C k).start κ >>= fun y => (A y.1).serve (fromKeys F T N C k).answer y.2 >>= f) =
      sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
        (A (κ.table, fun i => if i ∈ C then some (dealtFrom F T N κ a K i) else none)).serve (fromKeys F T N C k).answer
          (⟨κ.table, dealtFrom F T N κ a K, []⟩, ()) >>= f := rfl
theorem run_passing (A : Adversary E) (κ a K k x) : Leaves (fun r => r.2.1.Passing (dealtFrom F T N κ a K))
    ((A x).serve (fromKeys F T N C k).answer (⟨κ.table, dealtFrom F T N κ a K, []⟩, ())) :=
  have start : World.Passing (dealtFrom F T N κ a K) ⟨κ.table, dealtFrom F T N κ a K, []⟩ := ⟨rfl, fun _ m => nomatch m⟩
  Leaves.serve (B := fun g : World E × Unit => g.1.Passing (dealtFrom F T N κ a K)) (fromKeys F T N C k).answer
    (hosting_passing (d := dealtFrom F T N κ a K) (C := C) (fun _ => ⟨rfl, fun _ => trivial, fun _ _ m => nomatch m⟩) call
      fun p x u => (·, u) <$> primitives F p.keys x) (A x) (_, ()) start
theorem clear_run (A : Adversary E) (κ : Keys) {β : Type} (f : (Bytes × Sig) × Keys × World E × Unit → Prog Oracle Oracle.Ans β) :
    ((inClear F T N C).start κ >>= fun y => (A y.1).serve (inClear F T N C).answer y.2 >>= f) =
      (fromKeys F T N C .released).start κ >>= fun y => (A y.1).serve (fromKeys F T N C .released).answer y.2 >>= fun r =>
        f (r.1, κ, r.2) :=
  (bind_map_left ..).trans (bind_congr fun _ => (congrArg (· >>= f)
    (Proof.Text.serve_const (fun _ : Keys => (fromKeys F T N C .released).answer) κ ..)).trans (bind_map_left ..))
theorem decrypts : Decrypts := fun E F T N C A κ => by
  have e := (clear_run C F T N A κ pure).trans (keyed_run C F T N A κ _ _)
  refine (congrArg (Leaves _) ((bind_congr fun _ => (bind_pure _).symm).trans e)).mpr ?_
  exact fun a K => (run_passing C F T N A κ a K _ _).bind fun r u => u.reads
theorem World.Passing.cleared {F : Primitives E} {T N κ a K} {w : World E} (h : w.Passing (dealtFrom F T N κ a K)) (right : E.Right κ)
    (pos : 0 < T) (msg) : w.Cleared F C κ msg ↔ w.Signed F C .released msg := by
  refine exists₂_congr fun q y => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j _ =>
    exists_congr fun p => and_congr_right fun mp => and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ =>
    exists_congr fun e => and_congr_right fun me => and_congr_right fun _ => and_congr_right fun _ => ?_
  iterate 7 refine exists_congr fun _ => ?_
  exact and_congr_right fun told => and_congr_right fun m => and_congr_right fun _ => and_congr_left fun _ =>
    (h.reads p mp e me _ _ _ _ told _ _ m).2.2.2 right pos _
/-- On right keys the two games run alike. -/
theorem clear_rest (A : Adversary E) {κ : Keys} (right : E.Right κ) (pos : 0 < T) :
    ((inClear F T N C).start κ >>= fun y => (A y.1).serve (inClear F T N C).answer y.2 >>= fun r => (inClear F T N C).win r.1 r.2) =
      (fromKeys F T N C .released).start κ >>= fun y => (A y.1).serve (fromKeys F T N C .released).answer y.2 >>= fun r =>
        (fromKeys F T N C .released).win r.1 r.2 := by
  refine (clear_run C F T N A κ _).trans ((keyed_run C F T N A κ _ _).trans (Eq.trans ?_ (keyed_run C F T N A κ _ _).symm))
  refine bind_congr fun a => bind_congr fun K => bind_leaves (run_passing C F T N A κ a K _ _) fun r u => ?_
  refine Eq.trans ?_ (Functor.map_map ..).symm
  exact congrArg (· <$> _) (funext fun ok => by rw [u.cleared C right pos]; simp)
theorem clearNear : InClear := fun E F T N C A ε pos h0 h => by
  have a := Release.Marks.near_keys (fun _ u => clear_rest C F T N A u pos) h0 h
  have b := Release.Marks.near_keys (fun _ u => (clear_rest C F T N A u pos).symm) h0 h
  have form (G : KeySeed.Keyed Oracle.Ans Move.Reply (Given E) (Bytes × Sig)) (e : G.ν = Oracle.dist) (e' : G.up = call) :
      G.chance A = (Env.random Oracle.dist).Pr (keyGen >>= fun κ => G.start κ >>= fun y => (A y.1).serve G.answer y.2 >>= fun r =>
        G.win r.1 r.2) := by
    rw [KeySeed.Keyed.chance, e, e', via_self, LawfulMonad.bind_assoc]
  rw [← keyed_eq, form _ rfl rfl, form _ rfl rfl, abs_le]
  constructor <;> linarith
theorem clearBound (h : Unforgeable) : ClearBound := fun E F T N C ε A qH M tn most few pos right caps => by
  have a := (abs_le.1 (clearNear E F T N C A ε (by omega) pos right)).2
  have b := h E F T N C ε A qH M .released tn most few pos right caps
  unfold limit bound at *
  linarith
theorem clearSeeded (h : Unforgeable) : ClearSeeded := fun E F T N C ε A qH qS M D tn most few pos right caps hq =>
  ((KeySeed.transfer _ _ _ _ _ _ _ A).1 qS D hq).trans
    (add_le_add (clearBound h E F T N C ε _ qH M tn most few pos right caps) le_rfl)
end Graupel.Resets
