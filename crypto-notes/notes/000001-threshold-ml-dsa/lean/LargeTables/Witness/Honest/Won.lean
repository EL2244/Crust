import LargeTables.Witness.Honest
import LargeTables.Witness.Signer.Wins

/-! # The games can be won under a generated key

A coordinator with no bound on its work runs key generation, finds a short key for t and signs the empty message. -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open MoulinTables (Shares)
open MoulinCores (Valid commitment)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Run.Honest (answered mem_aside mem_unif)
variable {p : Profile} {F : Frame p} {C' : Finset p.Party} {N : ℕ} {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F Q A Z β B} {ν : Shares → PMF Pair}

/-- The forger. -/
def robber (K : Clerk F Z β B) : F.Player Z β B (Bytes × Sig) := do
  K.init.via fun z => turned β B (.engine z)
  let x ← keyOn K
  steal (fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) β B)) (.inl z)) x.2
/-- Its signature, under the function H. -/
def stolen (H : Bytes → Out) (k : Public) : Sig := let ct := commitment H k.pk [] 0; ⟨ct, modq (scale (sampleInBall (H ct)) (found k).1), fun _ => false⟩
theorem stolen_valid (H : Bytes → Out) {key : KeyOnly.Key} (f : Fine key) : Valid H key.pub.pk [] (stolen H key.pub) := by
  have e := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2) ⟨key.2, f.1, f.2.1, rfl⟩
  have v := zero_valid H (key.1, found key.pub) e.1 e.2.1 []
  rwa [show KeyOnly.Key.pub (key.1, found key.pub) = key.pub from Prod.ext rfl e.2.2] at v
/-- The last part of the forger, beside any host that answers H by a function. -/
theorem steal_point {X σ : Type} {R : X → Type} {h : (x : Bytes ⊕ X) → σ → PMF (Two (fun _ => Out) R x × σ)} {H : Bytes → Out} {s : σ}
    (e : ∀ z, h (.inl z) s = .pure (H z, s)) (k : Public) :
    (([], stolen H k), s) ∈ (lawWith h (steal (fun z => call (R := Two (fun _ => Out) R) (.inl z)) k) s).support := by
  have one (z) : (H z, s) ∈ (lawWith h (call (R := Two (fun _ => Out) R) (.inl z)) s).support := by rw [lawWith_call, e]; exact (PMF.mem_support_pure_iff ..).2 rfl
  simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, bind_map_left, map_eq_pure_bind]
  exact mem_lawWith_seq.2 ⟨_, one _, mem_lawWith_seq.2 ⟨_, one _, mem_lawWith_seq.2 ⟨_, one _, mem_lawWith_seq.2 ⟨_, one _, mem_lawWith_pure.2 rfl⟩⟩⟩⟩
theorem step_hash {h : (z : Q) → τ → PMF (A z × τ)} {H g k dealer key} (z : Bytes) (s : F.Home × τ) :
    stepOn H g k C' N E h dealer key ν (.inl z) s = .pure (H z, s) := by
  simp only [stepOn, under, plain_map, plainOn, Frame.hashed, via_call, via_map, map_pure, lawWith_pure, PMF.pure_map]
/-- A path of key generation from the start, behind any world. -/
theorem key_path {X : F.Rules} {K : Clerk F Z β B} {allowed} (W : World X C' E K allowed) (S : Setup F X ∅ C') (a₀ : allowed 0) (a₁ : allowed 1)
    (ne : W.last 1 ≠ W.last 0) (H g k) {key} (f : Fine key) : ∃ aid, ∃ i ∈ (lawWith W.h (K.init.via E.pass) (W.first aid)).support,
      ∃ r ∈ (lawWith (stepOn H g k C' N E W.h false key ν) (keyOn K) ({}, i.2)).support, r.1.2 = key.pub ∧ ∃ x t mem, Keyed C' key (some x) 2 r.2.1 t mem := by
  obtain ⟨x₀, x₁, mem, run⟩ := partKey p F X C' Q Z β A B E K allowed W N H g k ν key S a₀ a₁ ne f
  obtain ⟨i, hi, st⟩ := W.init ![x₀, x₁, W.some, W.some]
  obtain ⟨r, hr, e, c, -⟩ := run _ i.2 rfl rfl st
  exact ⟨_, i, hi, r, hr, by rw [e], _, _, _, c⟩
theorem robs {X : F.Rules} {K : Clerk F Z β B} {allowed} (W : World X C' E K allowed) (S : Setup F X ∅ C') (a₀ : allowed 0) (a₁ : allowed 1)
    (ne : W.last 1 ≠ W.last 0) : ∃ aid u, (True, u) ∈ (lawWith W.h (closed (play ∅ C' N E false ν (robber K))) (W.first aid)).support := by
  obtain ⟨key, hk, f⟩ := exists_fine
  let g (z : Wire.Table F.rings) : z.Val := z.law.support_nonempty.some
  let k (z : F.Table) : z.Val := z.law.support_nonempty.some
  obtain ⟨aid, i, hi, r, hr, e, x, t, mem, c⟩ := key_path (N := N) (ν := ν) W S a₀ a₁ ne 0 g k f
  refine ⟨aid, r.2.2, mem_aside (g := 0) (fun _ => mem_unif _) _ ?_⟩
  rw [play, via_bind, mem_lawWith_seq]
  refine ⟨_, mem_runs (g := g) (k := k) hk (r := (([], stolen 0 key.pub), r.2)) (mem_lawWith_seq.2 ⟨(i.1, {}, i.2), engine_lifts _ _ _ i hi,
    mem_lawWith_seq.2 ⟨r, hr, by rw [e]; exact steal_point (fun z => step_hash z _) _⟩⟩), ?_⟩
  have v := stolen_valid 0 f
  simp only [Valid, accepts, verify_fixed, pure_bind] at v
  simp only [c.desk, via_bind, via_accepts', via_call, answered, accepts, verify_fixed, pure_bind, via_pure]
  exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true (.inr ⟨of_eq_true (Prog.ret.inj v), List.not_mem_nil⟩)).symm)

/-- **Under a generated key both games can be won,** on the messages of the engine and beside its functionality. -/
theorem generated_won (X : F.Rules) (Q : ℕ) (ν : Shares → PMF Pair) (fix) (S : Setup F X ∅ C') (z : F.Sized) (m : Mended X fix) :
    0 < onMessages ∅ C' Q X false ν (robber (mailClerk X C' fix)) ∧ 0 < onRuns ∅ C' Q X false ν (robber (runClerk F)) := by
  obtain ⟨W, ne, -, pos⟩ := partReal p F X C' fix S z m
  obtain ⟨W', ne', pos'⟩ := partRuns p F X C' S z
  obtain ⟨aid, u, h⟩ := robs (N := Q) (ν := ν) W S trivial trivial (ne 1 (by decide))
  obtain ⟨aid', u', h'⟩ := robs (N := Q) (ν := ν) W' S (by decide) (by decide) ne'
  exact ⟨pos aid _ u h, pos' aid' _ u' h'⟩

end LargeTables.Witness.Honest
