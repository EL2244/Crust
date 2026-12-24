import MoulinUnaided.Witness.WireForges
import MoulinUnaided.Witness.QuantumWireWide
/-! # A forger inside all premises wins on real messages -/
namespace MoulinUnaided.Controls.Wire
open Classical Function Common Common.Channels Common.Threshold Suite Finset WireKeys Moulin Moulin.IdealSigner

/-- **The left side of the bounds is no empty event.** The forger of `WireForges` meets all premises, with no quantum call, and
its chance less the PRF and digest terms is positive. The chance is shown along one path, far below `2^-71`, and no two
honest parties share a key on it. -/
def WinsInside : Prop := ∀ f, ∃ 𝒜 : QuantumWire.Forger f caps, QuantumWire.Inside f caps 𝒜 2 30 0 0 30 30 ∧ Quantum.Sized caps 0 0 30 30 ∧
  0 < wireForgery f caps {1, 3} 𝒜.shadow - QuantumWire.solved f caps {1, 3} 𝒜.shadow
/-- The forger of the witness makes at most 30 moves of any kind. -/
theorem few (f : Functions) (msg : Bytes) (o : Move (Real (protocol caps) (suite f)) → Bool) (w) : (forger f msg w).Calls o 30 := by
  let T {α : Type} (p : Net f α) (n : ℕ) : Prop := p.run.Calls o n
  have one (x) : (call x : Prog (Move (Real (protocol caps) (suite f))) Move.Reply _).Calls o 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
  have bind {α β : Type} {p : Net f α} {k : α → Net f β} {a b : ℕ} (h : T p a) (h' : ∀ x, T (k x) b) : T (p >>= k) (a + b) :=
    Prog.Calls.bind_le (b := b) h (fun x => by cases x; exacts [trivial, h' _]) le_rfl
  have g (n x e) : T (go 0 n x e) 1 := bind (b := 0) (one _) fun _ => trivial
  have r {n x e p h} : T (round 0 n x e p h) 1 := bind (b := 0) (g _ _ _) fun _ => by dsimp only; split <;> trivial
  have v {n x p h} : T (vow 0 n x p h) 3 := by
    rw [vow]
    refine bind (b := 2) (g _ _ _) fun y => ?_
    split
    swap; · trivial
    refine bind (b := 1) (one _) fun _ => bind (b := 0) (g _ _ _) fun y => ?_
    split <;> trivial
  refine Prog.Calls.bind_le (a := 20) (b := 10) ?_ (fun _ => ?_) le_rfl
  · refine Prog.Calls.mono (bind (a := 1) (b := 10) (bind (b := 0) (Prog.Calls.bind (one (.ideal ..)) fun _ => .pure _ 0) fun _ => trivial) fun _ => ?_) (by omega)
    refine bind (b := 0) ?_ fun _ => trivial
    exact bind (b := 9) r fun _ => bind (b := 8) r fun _ => bind (b := 5) v fun _ => bind (b := 4) r fun _ => bind (a := 0) (b := 4) trivial fun _ =>
      bind (b := 1) v fun _ => bind (b := 0) (g _ _ _) fun _ => trivial
  · refine (Prog.Calls.via (k := 1) (o := fun _ => true) (m := 10) (fun z => one (.oracle z)) ?_).mono (by omega)
    exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
/-- On the forger of the witness the PRF term is zero, so it does not swallow the chance of a forgery. -/
theorem prf_zero (f : Functions) (msg : Bytes) : prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f caps {1, 3} (forger f msg))) = 0 := by
  let win := onLog ((model caps).unanswered 4) ((fun _ => .init, (.empty, 0), .init _) : _ × (scheme caps).Shared)
  have c := open_lone (win := win) (tame (f := f) (msg := msg))
  unfold prfMany leftOpen aside
  rw [toPrf, serve_via, serve_via, lone_serve (τ := τ) c (g := call) fun _ _ => bind_pure (m := Prog _ _) _,
    lone_serve (τ := τ) c (g := call) fun _ _ => bind_pure (m := Prog _ _) _, Functor.map_map, Functor.map_map, sub_self]
theorem nev {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) :
    ∀ s x, x ∈ (lawWith h (p >>= fun _ => (pure False : Prog Q R Prop)) s).support → x.1 = False := by
  induction p with
  | ret a => intro s x m; cases (PMF.mem_support_pure_iff _ _).1 m; rfl
  | draw d k ih => intro s x m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b s x m
  | ask y k ih => intro s x m; obtain ⟨r, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih r.1 r.2 x m
theorem never {Q α : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R α) : E.Pr (p >>= fun _ => pure False) = 0 := by
  unfold Env.Pr Env.law
  rw [ENNReal.toReal_eq_zero_iff]; left
  rw [PMF.apply_eq_zero_iff]
  intro m
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨x, m, e⟩ := (PMF.mem_support_map_iff ..).1 m
  exact (iff_of_eq ((nev _ p s x m).symm.trans e)).2 trivial
theorem hash_zero (f : Functions) (msg : Bytes) : collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f caps {1, 3} (forger f msg)) = 0 := by
  let win := onLog ((model caps).unanswered 4) ((fun _ => .init, (.empty, 0), .init _) : _ × (scheme caps).Shared)
  have c := open_lone (win := win) (tame (f := f) (msg := msg))
  unfold collision toHash toCollision leftOpen
  rw [lone_serve (τ := τ) c (g := call) fun _ _ => rfl]
  rw [bind_map_left, bind_map_left, LawfulMonad.bind_assoc]
  refine Eq.trans (congrArg _ (congrArg _ (funext fun _ => ?_))) (never _ _)
  dsimp only
  rw [dif_neg (by simp)]
  exact congrArg (pure (f := Prog _ _)) (eq_false fun h => h.1 rfl)
/-- So the left side of Reaches is positive on that forger. -/
theorem left_pos (f : Functions) (msg : Bytes) : 0 < wireForgery f caps {1, 3} (forger f msg) - QuantumWire.solved f caps {1, 3} (forger f msg) := by
  unfold QuantumWire.solved
  rw [prf_zero, hash_zero, add_zero, sub_zero]
  exact wire_pos
theorem winsInside : WinsInside := fun f => by
  obtain ⟨𝒜, e, u⟩ := QuantumWire.covers f caps (forger f []) 30 30 30 (fun w => (few f [] _ w).law) (fun w => (few f [] _ w).law) (few f [] _)
  exact ⟨𝒜, ⟨rfl, ⟨by decide, by decide, by norm_num, by norm_num⟩, u, by norm_num⟩,
    ⟨rfl, by decide, by decide, by decide, le_rfl, by norm_num, by norm_num⟩, e ▸ left_pos f []⟩
end MoulinUnaided.Controls.Wire
