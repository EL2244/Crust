import Block.Controls.Proof.WireTop
import Block.Witness.Main
/-! # The goal can be reached on real messages -/
noncomputable section
namespace Block.Controls.Wire
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Suite
open MoulinUnaided hiding Functions suite wireForgery
open Block.Wire (Functions suite wireForgery)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)
open scoped ENNReal

variable {f : Functions} {msg : Bytes}
theorem wire_pos : 0 < wireForgery f caps {1, 3} (forger f msg) := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine Witness.mem_lazy (g := Witness.table) (fun z => by cases z <;> exact Witness.mem_unif _) ?_ _ nofun
  obtain ⟨κ, e, h⟩ := mix_keygen (g := Witness.table) (at_start (f := f) 0) rfl
  obtain ⟨⟨o, c⟩, m⟩ := (κ Witness.keying0).support_nonempty
  obtain ⟨rfl, l, T, z, -, -, -, A⟩ := h _ Witness.zero_keying _ m
  have ok : Stores true true Witness.table 0 Witness.keying0 := stores (msg := []) (x' := default) (b := default) Witness.zero_key Witness.zero_keying
    ⟨by show Kept (testBits 0) (maskedImage 0 0 0); rw [Witness.bits_zero, Witness.image_zero]; exact ⟨rfl, fun _ => by simp [q]⟩,
      by simp [Short, tr, Witness.keying0]⟩
  rw [if_pos ok] at A
  generalize key Witness.table 0 Witness.keying0 = k at A m
  have mem : (some (k, dqOf 0 (conv Witness.keying0).1), c) ∈ (law Witness.table keygen (start f 0)).support :=
    e ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, Witness.zero_keying, m⟩
  have few {P : ℕ → Prop} {d} (h : ∀ j, P j → bad j) : ¬ 2 ≤ #(@filter _ P d (com 0).parties) := not_le.2 (bears (e := id) good0 h).1
  have dishonest {x j} (p : ¬ (wired (model caps)).Honest c.log x j) : bad j := by_contra fun b => p ⟨party.2 trivial, fun q => b (A.corrupt ▸ (party.1 q).1)⟩
  have stay {new} : ¬ (wired (model caps)).Agreed c.log true ⟨k, com 0⟩ new := fun ⟨_, a⟩ => few (fun j p => p.elim (fun p => by
    obtain ⟨n, p⟩ := party.1 p; simpa using (A.started ..).1 p) dishonest) a
  have prot : (wired (model caps)).Protects c.log true ⟨k, com 0⟩ := by
    refine ⟨.inr ⟨0, by simp [com], party.2 ⟨0, _, (A.started ..).2 List.mem_cons_self, (A.noted ..).2 List.mem_cons_self⟩⟩, fun x r => ?_⟩
    obtain rfl : x = ⟨k, com 0⟩ := by induction r with
      | first => rfl
      | next _ a ih => exact absurd a (ih ▸ stay)
    exact bears (e := id) good0 fun _ => dishonest
  have new : (wired (model caps)).New c.log c.log.Answered true 4 ⟨⟨k, com 0⟩, msg, Witness.sig0 0⟩ := fun x l => by
    obtain rfl : x = ⟨k, com 0⟩ := by induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd a (ih ▸ stay)
    rintro ⟨r, -, en, -⟩
    exact few (fun j p => p.elim (fun ⟨y, p⟩ => by obtain ⟨n, -, p⟩ := party.1 p; simpa using (A.noted ..).1 p) dishonest) en
  have ver : fixed Witness.table ((Real (protocol caps) (suite f)).verify () k msg (Witness.sig0 0)) = .pure True :=
    (Hop.fixed_eval Witness.table (p := (Real (protocol caps) (suite f)).verify () k msg (Witness.sig0 0)) fun _ _ _ _ _ => trivial).trans
      (congrArg _ (eq_true ((Hop.eval_bind Witness.table (call (Oracle.expandA _)) _).mpr (Witness.accepts_table msg Witness.table (call <| Oracle.hash ·) (fun _ => rfl) _ 0))))
  refine Witness.mem_bind 0 Witness.zero_key (Witness.mem_then (⟨⟨k, com 0⟩, msg, Witness.sig0 0⟩, c) ?_
    (Witness.mem_then True (Witness.mem_then True (ver ▸ Witness.mem_pure _) (Witness.mem_true ⟨trivial, prot⟩)) (Witness.mem_true ⟨trivial, new⟩)))
  show _ ∈ (fixed _ (Prog.serve _ (_ >>= _) (start f 0))).support
  rw [serve_seq]
  exact Witness.mem_then _ mem (Witness.mem_pure _)
theorem forges : Forges := fun _ _ => wire_pos
end Block.Controls.Wire
