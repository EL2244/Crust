import Refine.MoulinMajorityFull.KeyOnly.Statement
import Refine.MoulinMajorityFull.Solvers.Proof.Circuits
import MoulinMajority.Proof.LinkMachBase
import Quantum.Lift.Proof.Ladder
/-! # The steps to key-only forgery and to EUF-CMA, below a solver -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.KeyOnly
open Classical Shared.Games Moulin.Proof Common Common.Hop MoulinMajority.UniformRelay MoulinMajority.UniformRelay.Approved
open MoulinMajority.OnBytes.KemSolverCalls
variable {G : Setup} {I J α β γ σ Q Q' T : Type} {R : Q → Type} {R' : Q' → Type}

theorem around_run (g : Bytes → Prog Q' R' Common.Out) (pre : J → Prog Q' R' (I × σ)) (post : α → σ → Prog Q' R' β) (B : I → Common.P α) (j : J) :
    (aroundH g pre post).run B j = pre j >>= fun y => (B y.1).via g >>= fun a => post a y.2 := by
  refine Eq.trans (congrArg (aside _) ?_) (Linking.Mch.aside_via _ _)
  rw [Common.via_bind]
  refine congrArg _ (funext fun y => ?_)
  generalize B y.1 = p
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask x f ih =>
    exact (prog_bind_assoc ..).trans ((prog_bind_assoc ..).trans (Eq.trans (congrArg _ (funext ih))
      ((congrArg _ (prog_bind_assoc (g x) _ _)).trans (Common.via_bind _ (g x) _)).symm))
theorem signing_run (pre : Bytes) (B) : (signing pre).run B = Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => B (k.1.2, k.2) :=
  funext fun _ => (around_run ..).trans (congrArg (· >>= _) (ExpandA.Swap.via_call _))
theorem probing_run (pre : Bytes) (S) (B) : (probing pre S).run B = LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom B) :=
  funext fun _ => (around_run ..).trans ((bind_map_left ..).trans (congrArg _ (funext fun _ => bind_pure _)))
theorem spends_none {c c' : Q → Bool} (e : ∀ x, c' x = false) {p : Prog Q R β} {n} {P : β → Prop} (h : Law.Spends c p n fun y _ => P y) :
    Law.Spends c' p 0 fun y _ => P y := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨by rw [e]; exact le_rfl, fun r => by rw [Nat.zero_sub]; exact ih r (h.2 r)⟩
theorem calls_inl {o' : Q' → Bool} {p : Prog Q' R' β} {n} (h : Law.Calls o' p n) :
    Law.Calls (Sum.elim o' fun _ => true) (p.via (R' := Two R' Nothing) fun y => .ask (.inl y) .ret) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem paced_around {o : Q → Bool} {L : Layer (Party G → Bytes) R α I (fun _ : Bytes => Common.Out) β} {data : L.σ → T} {fits w}
    (b : Cap.Paced L o (fun _ => true) data fits w) {g : Bytes → Prog Q' R' Common.Out} {pre : J → Prog Q' R' (I × σ)}
    {post : β → σ → Prog Q' R' γ} {o' : Q' → Bool} {v : ℕ} (hg : ∀ x m, Weigh o' m ((g x).via (R' := Two R' Nothing) fun y => .ask (.inl y) .ret) m)
    (h₁ : ∀ j, Law.Calls o' (pre j) v) (h₂ : ∀ a s, Law.Calls o' (post a s) v) :
    Cap.Paced (L.comp (aroundH g pre post)) o o' (data ·.1) fits (w + v) := by
  obtain ⟨a, c, Inv, c1, r, m, f⟩ := b
  have r' : (aroundH g pre post).Reads (fun _ => true) o' (fun _ => ()) (fun _ x => (g x).via fun y => .ask (.inl y) .ret) id :=
    ⟨fun _ _ _ => rfl, fun _ x n _ => hg x n⟩
  have none (y : Bytes ⊕ L.Z) : onBelow (fun _ => !true) y = false := by cases y <;> rfl
  have s : Grows L o (onBelow fun _ => !true) Inv 0 0 fun _ => 0 := ⟨fun i => spends_none none (m.first i),
    fun x s j hx hs => spends_none none (m.host x s j hx hs),
    fun a s j hs => Law.calls_iff.2 (spends_none none (Law.calls_iff.1 (m.last a s j hs))), m.up⟩
  have low : Grows (aroundH g pre post) (fun _ => true) (Sum.elim o' fun _ => true) (fun _ _ => True) v 0 fun _ => v :=
    ⟨fun j => Law.calls_iff.1 (calls_inl (h₁ j)), fun _ _ _ hx => (hx rfl).elim, fun a s _ _ => calls_inl (h₂ a s), fun _ _ _ => trivial⟩
  have rr := Made.reads_comp r r'
  exact ⟨fun t x => _, c, _, c1, ⟨rr.host, fun t => rr.weigh (t, ())⟩, Cap.grows_mono
    (Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1 m s low) (by simp [add_comm]) (by simp) fun _ => by simp, fun j s u => f j _ u.1⟩
theorem calls_sign (L a s m) : Law.Calls (fun _ => true) (Stock.sign (call : Bytes → Common.P _) 55 L a s m) (2 + 2 * L) := by
  refine Hop.calls_add (Hop.calls_add (n := 1) (m := 1) (calls_one _) fun _ => Hop.calls_add (m := 0) (calls_one _) fun _ => trivial) fun mu => ?_
  have t : Law.Calls (fun _ => true) (Stock.attempt (call : Bytes → Common.P _) 55 a.2 s mu) 2 := fun _ _ =>
    ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  induction L with
  | zero => trivial
  | succ L ih => exact calls_le t (fun r => by cases r; exacts [ih, trivial]) (by omega)
section
variable {o : Q → Bool} {w : ℕ}
theorem paced_signing {L : Layer (Party G → Bytes) R α (Mat × Vec 6 Fq) (fun _ : Bytes => Common.Out) Pair} {data : L.σ → T} {fits}
    (b : Cap.Paced L o (fun _ => true) data fits w) (pre) : Cap.Paced (L.comp (signing pre)) o (fun _ => true) (data ·.1) fits (w + 2 ^ 19) :=
  paced_around b (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ => trivial) fun s a m _ =>
    calls_le (m := 0) (p := Stock.sign call 55 _ a s m) (calls_sign ..) (fun _ => trivial) (by norm_num)
theorem paced_probing {L : Layer (Party G → Bytes) R α Shows (fun _ : Bytes => Common.Out) (Bytes × Sig)} {data : L.σ → T} {fits}
    (b : Cap.Paced L o (fun _ => true) data fits w) (pre S) : Cap.Paced (L.comp (probing pre S)) o Sum.isLeft (data ·.1) fits (w + 2 ^ 38) :=
  paced_around b (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ => Law.calls_map.2 (Law.calls_mono (calls_each (n := 1) fun _ _ _ =>
    ⟨Nat.zero_le _, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩) (Nat.mul_one _).le)) fun _ _ => trivial
end
theorem probing_sends (pre S B) : Sends Sum.isLeft ((probing pre S).run B) (2 ^ 38) := fun k => by
  rw [probing, around_run]
  refine calls_le (n := 2 ^ 38 * 1) (m := 0) (Law.calls_map.2 (calls_each fun _ _ _ =>
    ⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩)) (fun y => calls_le (n := 0) (m := 0) ?_ (fun _ => trivial) le_rfl) le_rfl
  induction B y.1 with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨le_rfl, ih⟩
theorem same_run (L : Layer I R α J R' β) {B B' : I → Prog Q R α} (e : ∀ i, Quantum.Same (B i) (B' i)) (j) :
    Quantum.Same (L.run B j) (L.run B' j) := .aside _ (.bind (.refl _) fun y => .bind ((e y.1).serve _ _) fun _ => .refl _)
end Refine.MoulinMajorityFull.KeyOnly
