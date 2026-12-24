import Proof.Bridge.X86.Call
import Proof.Common.Call
import Proof.Model.X86Statements
import Spec.X86Statements

/-! # The statements of the x86-64 routines, from those in the working model -/

namespace FrodoAsm.Bridge.X86

open Isa.Core FrodoAsm.X86

variable {mc : List (BitVec 8)} {pc sp ra : BitVec 64} {args : List (BitVec 64)}
  {ro rr ws : List (BitVec 64 × Nat)} {evs : List trace_event}

theorem ofNat_pc (pc : BitVec 64) : BitVec.ofNat 64 pc.toNat = pc := by simp

theorem separate_of (h : FrodoAsm.separate convention mc pc sp ro ws) :
    X86.separate pc.toNat mc.length sp ro ws :=
  ⟨fun r hr => ⟨(ofNat_pc pc).symm ▸ h.2 r hr _ (.head _), h.2 r hr _ (.tail _ (.head _))⟩, h.1,
    fun r hr q hq => h.2 r hr q (.tail _ (.tail _ hq))⟩

theorem both_of {pre post} (hf : fits mc) (hs : FrodoAsm.separate convention mc pc sp ro ws)
    (h : X86.call_correct mc pc.toNat sp ra args ws pre post)
    (safe : X86.call_safe mc pc.toNat sp ra args rr ws [] evs) (h6 : args.length ≤ 6) :
    call convention mc pc sp ra args ws pre fun s es =>
      post (zmm s.reg) s.mem ∧ es = trace mc pc evs ∧ inbounds es ((sp, 8) :: rr) ws := by
  unfold X86.call_correct at h
  unfold X86.call_safe at safe
  rw [ofNat_pc] at h safe
  refine call_of hf h6 h (fun s hs => returns_with_mono ?_ (safe s hs))
    fun r hr => hs.2 r hr _ (.head _)
  rintro t ⟨⟨a, b, _, c, rfl, d⟩, e⟩
  exact ⟨⟨a, b, c.trans (List.append_nil _), d⟩, e⟩

theorem correct_of {pre post post'} (hf : fits mc)
    (hs : FrodoAsm.separate convention mc pc sp ro ws)
    (h : X86.call_correct mc pc.toNat sp ra args ws pre post)
    (safe : X86.call_safe mc pc.toNat sp ra args rr ws [] evs)
    (hp : ∀ z m, post (zmm z) m → post' z m) (h6 : args.length ≤ 6 := by simp) :
    FrodoAsm.call_correct convention mc pc sp ra args ws pre post' :=
  call_mono (both_of hf hs h safe h6) (fun _ h => h) (fun _ h => h) fun _ _ h => hp _ _ h.1

theorem safe_of (hf : fits mc) (hs : FrodoAsm.separate convention mc pc sp ro ws)
    (safe : ∀ e, X86.call_safe mc pc.toNat sp ra args rr ws e evs)
    (h6 : args.length ≤ 6 := by subst_vars; simp) :
    FrodoAsm.call_safe convention mc pc sp ra args rr ws (trace mc pc evs) :=
  call_mono (both_of (pre := fun _ => True) (post := fun _ _ => True) hf hs
    (fun s ⟨a, b, c, d, e, _⟩ => returns_with_mono (fun _ h => ⟨⟨h.1.1, h.1.2.1, trivial⟩, h.2⟩)
      (safe _ s ⟨a, b, c, d, e, rfl⟩)) (safe []) h6) (fun _ h => h) (fun _ h => h) fun _ _ h => h.2

/-- What the working model says of the vector registers gives what the statement says. -/
def Gives (Left : (BitVec 5 → BitVec 512) → Prop) (Left' : (Loc → BitVec 64) → Prop) : Prop :=
  ∀ z, Left (zmm z) → Left' z

theorem gives_true : Gives (fun _ => True) fun _ => True := fun _ h => h

theorem gives_zero : Gives X86.high_zero Spec.X86.high_zero := fun z h n l h1 h2 hl => by
  have e : (BitVec.ofNat 5 n).toNat = n := Nat.mod_eq_of_lt h2
  rw [← e, ← zmm_lane z _ hl, h _ (by omega)]
  simp

variable (hf : fits mc) {Left : (BitVec 5 → BitVec 512) → Prop} {Left' : (Loc → BitVec 64) → Prop}
include hf

theorem sample_correct (h : X86.sample_correct mc)
    (safe : X86.sample_safe mc) : Spec.X86.sample_correct mc :=
  fun _ _ _ _ _ _ _ _ hc hs => correct_of hf hs (h _ _ _ _ _ _ _ _ hc (separate_of hs))
    (safe.choose_spec _ _ _ _ _ _ _ _ hc (separate_of hs) rfl) fun _ _ h => h

theorem sample_safe (safe : X86.sample_safe mc) : Spec.X86.sample_safe mc :=
  ⟨fun args pc sp ra => trace mc pc (safe.choose args pc.toNat sp ra), fun _ _ _ _ _ _ _ hc hs ha =>
    safe_of hf hs fun e => safe.choose_spec e _ _ _ _ _ _ _ hc (separate_of hs) ha⟩

theorem rows_as_correct (hL : Gives Left Left') (h : X86.rows_as_correct mc Left)
    (safe : X86.rows_as_safe mc) : Spec.X86.rows_as_correct mc Left' :=
  fun _ _ _ _ _ _ _ _ _ _ _ hc hs => correct_of hf hs (h _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs))
    (safe.choose_spec _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) rfl) fun _ _ h => ⟨hL _ h.1, h.2⟩

theorem rows_as_safe (safe : X86.rows_as_safe mc) : Spec.X86.rows_as_safe mc :=
  ⟨fun args pc sp ra => trace mc pc (safe.choose args pc.toNat sp ra), fun _ _ _ _ _ _ _ _ _ _ hc hs ha =>
    safe_of hf hs fun e => safe.choose_spec e _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) ha⟩

theorem rows_sa_correct {count : Nat} (hL : Gives Left Left') (h : X86.rows_sa_correct mc count Left)
    (safe : X86.rows_sa_safe mc count) : Spec.X86.rows_sa_correct mc count Left' :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hc hs => correct_of hf hs (h _ _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs))
    (safe.choose_spec _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) rfl) fun _ _ h => ⟨hL _ h.1, h.2⟩

theorem rows_sa_safe {count : Nat} (safe : X86.rows_sa_safe mc count) : Spec.X86.rows_sa_safe mc count :=
  ⟨fun args pc sp ra => trace mc pc (safe.choose args pc.toNat sp ra), fun _ _ _ _ _ _ _ _ _ _ hc hs ha =>
    safe_of hf hs fun e => safe.choose_spec e _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) ha⟩

theorem shake_rows_correct {L k : Nat} (hL : Gives Left Left') (h : X86.shake_rows_correct mc L k Left)
    (safe : X86.shake_rows_safe mc L k) : Spec.X86.shake_rows_correct mc L k Left' :=
  fun _ _ _ _ _ _ _ _ _ _ hc hs => correct_of hf hs (h _ _ _ _ _ _ _ _ _ _ hc (separate_of hs))
    (safe.choose_spec _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) rfl) fun _ _ h => ⟨hL _ h.1, h.2⟩

theorem shake_rows_safe {L k : Nat} (safe : X86.shake_rows_safe mc L k) : Spec.X86.shake_rows_safe mc L k :=
  ⟨fun args pc sp ra => trace mc pc (safe.choose args pc.toNat sp ra), fun _ _ _ _ _ _ _ _ _ _ hc hs ha =>
    safe_of hf hs fun e => safe.choose_spec e _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) ha⟩

theorem sponge2_correct (h : X86.sponge2_correct mc)
    (safe : X86.sponge2_safe mc) : Spec.X86.sponge2_correct mc :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hc hs => correct_of hf hs (h _ _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs))
    (safe.choose_spec _ _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) rfl) fun _ _ h => ⟨gives_zero _ h.1, h.2⟩

theorem sponge2_safe (safe : X86.sponge2_safe mc) : Spec.X86.sponge2_safe mc :=
  ⟨fun args pc sp ra => trace mc pc (safe.choose args pc.toNat sp ra), fun _ _ _ _ _ _ _ _ _ _ _ hc hs ha =>
    safe_of hf hs fun e => safe.choose_spec e _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) ha⟩

theorem aes_correct {product} (hL : Gives Left Left') (h : X86.aes_correct mc product Left)
    (safe : X86.aes_safe mc) : Spec.X86.aes_correct mc product Left' :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hs => correct_of hf hs (h _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs))
    (safe.choose_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) rfl) fun _ _ h => ⟨hL _ h.1, h.2⟩

theorem aes_safe (safe : X86.aes_safe mc) : Spec.X86.aes_safe mc :=
  ⟨fun args pc sp ra => trace mc pc (safe.choose args pc.toNat sp ra), fun _ _ _ _ _ _ _ _ _ _ _ _ hc hs ha =>
    safe_of hf hs fun e => safe.choose_spec e _ _ _ _ _ _ _ _ _ _ _ _ hc (separate_of hs) ha⟩

theorem keccak_correct (h : X86.keccak_correct mc)
    (safe : X86.keccak_safe mc) : Spec.X86.keccak_correct mc :=
  fun _ _ _ _ _ _ hs => correct_of hf hs (h _ _ _ _ _ _ (separate_of hs))
    (safe.choose_spec _ _ _ _ _ _ _ (separate_of hs) rfl) fun _ _ h => h

theorem keccak_safe (safe : X86.keccak_safe mc) : Spec.X86.keccak_safe mc :=
  ⟨fun args pc sp ra => trace mc pc (safe.choose args pc.toNat sp ra), fun _ _ _ _ _ _ hs ha =>
    safe_of hf hs fun e => safe.choose_spec e _ _ _ _ _ _ (separate_of hs) ha⟩

theorem keccak_pair_correct (h : X86.keccak_pair_correct mc)
    (safe : X86.keccak_pair_safe mc) : Spec.X86.keccak_pair_correct mc :=
  fun _ _ _ _ _ _ _ hs => correct_of hf hs (h _ _ _ _ _ _ _ (separate_of hs))
    (safe.choose_spec _ _ _ _ _ _ _ _ (separate_of hs) rfl) fun _ _ h => h

theorem keccak_pair_safe (safe : X86.keccak_pair_safe mc) : Spec.X86.keccak_pair_safe mc :=
  ⟨fun args pc sp ra => trace mc pc (safe.choose args pc.toNat sp ra), fun _ _ _ _ _ _ _ hs ha =>
    safe_of hf hs fun e => safe.choose_spec e _ _ _ _ _ _ _ (separate_of hs) ha⟩

end FrodoAsm.Bridge.X86
