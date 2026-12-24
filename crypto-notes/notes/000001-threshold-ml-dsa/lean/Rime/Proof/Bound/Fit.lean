import Rime.Model.FewerAttempts
import Rime.Proof.Bound.Statement.Terms
import Rime.Proof.OpenSessions.Work
import Rime.Proof.Sessions.CountWorks
open Common.Hop
noncomputable section
namespace Rime.Bound
open Classical Finset Shared.Games Common Rime.Keygen
variable {Q α β : Type} {R : Q → Type} {c : Q → Bool}
theorem none_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p 0) (h' : ∀ a, Law.Calls c (f a) 0) :
    Law.Calls c (p >>= f) 0 := calls_add (n := 0) (m := 0) h h'
theorem none_each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Law.Calls c (f i) 0) : Law.Calls c (each k f) 0 := calls_each (n := 0) h
theorem none_map {p : Prog Q R α} {f : α → β} (h : Law.Calls c p 0) : Law.Calls c (f <$> p) 0 := Law.calls_map.2 h
theorem none_call {x : Q} (h : c x = false) : Law.Calls c (call x : Prog Q R (R x)) 0 := calls_call x (by simp [h])
theorem none_elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Law.Calls c p 0) (h' : ∀ b, Law.Calls c (f b) 0) :
    Law.Calls c (o.elim p f) 0 := by cases o; exacts [h, h' _]
theorem none_steer {hash : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (hash y) 0) (A t hidden mu W) :
    Law.Calls c (steer hash A t hidden mu W) 0 :=
  none_bind (none_each fun _ => none_map (h _)) fun _ => none_bind (none_each fun _ => none_map (h _)) fun _ => trivial
theorem none_digest {hash : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (hash y) 0) (k msg) : Law.Calls c (digest hash k msg) 0 :=
  none_bind (h _) fun _ => none_bind (h _) fun _ => trivial

section Open
open Rime.Open
variable {ℓ : Line} {W : World ℓ.n} (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem open_offer : Law.Calls (Barred a.i) (offer g a) 0 :=
  none_bind (calls_sample _) fun _ => none_bind (none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial) fun _ =>
    none_bind (none_each fun _ => none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial) fun _ =>
      none_bind (none_call rfl) fun _ => trivial
theorem open_values (k) : Law.Calls (Barred a.i) (values g a k) 0 :=
  none_bind (none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial) fun _ =>
    none_bind (none_each fun _ => none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial) fun _ =>
      none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_call rfl) fun _ => none_bind (none_call rfl) fun _ =>
        none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial
theorem open_step (room x l) : Law.Calls (Barred a.i) (Open.step g a room x l) 0 := by
  cases x with
  | offer => rw [Open.step]; exact calls_ite (none_bind (open_offer g a) fun _ => trivial) trivial
  | commit u salt S =>
    rw [Open.step]; split
    · exact calls_ite (none_bind (open_values g a _) fun _ => calls_ite (none_bind (open_offer g a) fun _ => trivial) trivial) trivial
    · trivial
  | reveal u pick cms sealed ctx M =>
    rw [Open.step]; split
    · exact calls_ite (none_bind (open_values g a _) fun _ => calls_ite (none_bind (none_digest (fun _ => none_call rfl) _ _) fun _ =>
        none_bind (none_call rfl) fun _ => calls_ite (none_bind (none_call rfl) fun _ => trivial) trivial) trivial) trivial
    · trivial
  | sign u sd sig =>
    rw [Open.step]; split
    · exact calls_ite (none_bind (none_each fun _ => calls_ite (none_call rfl) trivial) fun _ => calls_ite
        (none_bind (none_each fun _ => none_steer (fun _ => none_call rfl) _ _ _ _ _) fun _ => none_bind (open_values g a _) fun _ =>
          none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_elim trivial fun _ =>
            none_bind (none_call rfl) fun _ => trivial) fun _ => trivial) trivial) trivial
    · trivial
end Open

section Masked
open Rime.Masked
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem masked_offer : Law.Calls (Barred a.i) (offer (ρ := ρ) (W := W)) 0 := none_bind (calls_sample _) fun _ => none_call rfl
theorem masked_values (u s) : Law.Calls (Barred a.i) (values g a u s) 0 :=
  none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_bind (none_call rfl) fun _ => none_map (none_call rfl)) fun _ =>
    none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial
theorem masked_masks (S lab) : Law.Calls (Barred a.i) (masks a S lab) 0 := by
  refine none_bind (none_each fun j => ?_) fun _ => trivial
  split_ifs with h
  · exact none_map (none_call (by simp [Barred, (mem_erase.1 h).1]))
  · trivial
theorem masked_share (S v X k ch) : Law.Calls (Barred a.i) (share a S v X k ch) 0 := by
  unfold share
  refine none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · trivial
  · exact none_bind (none_call rfl) fun _ => none_bind (masked_masks a _ _) fun _ => trivial
theorem masked_step (room x l) : Law.Calls (Barred a.i) (Masked.step g a room x l) 0 := by
  cases x with
  | offer => rw [Masked.step]; exact calls_ite (none_bind (masked_offer a) fun _ => trivial) trivial
  | commit u salt =>
    rw [Masked.step]
    exact calls_ite (none_bind (masked_values g a _ _) fun _ => calls_ite (none_bind (masked_offer a) fun _ => trivial) trivial) trivial
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]; split
    · exact calls_ite (none_bind (masked_values g a _ _) fun _ => calls_ite (none_bind (none_digest (fun _ => none_call rfl) _ _) fun _ =>
        none_bind (none_call rfl) fun _ => trivial) trivial) trivial
    · trivial
  | sign u sd =>
    rw [Masked.step]; split
    · exact calls_ite (none_bind (none_each fun _ => calls_ite (none_call rfl) trivial) fun _ => calls_ite
        (none_bind (none_each fun _ => none_steer (fun _ => none_call rfl) _ _ _ _ _) fun _ => calls_ite
          (none_bind (none_call rfl) fun _ => none_bind (masked_values g a _ _) fun _ => none_bind
            (none_each fun _ => none_elim trivial fun _ => masked_share a _ _ _ _ _) fun _ => trivial) trivial) trivial) trivial
    · trivial
end Masked

theorem line_sizes : ∀ ℓ ∈ lines, 1 ≤ ℓ.t ∧ ℓ.t ≤ ℓ.n ∧ ℓ.K + 4 ≤ 160 ∧ 1 ≤ ℓ.K := by simp [lines]
theorem row_sizes : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ 1 ≤ ρ.K := by decide +kernel
theorem fitOpen {ℓ : Line} (h : ℓ ∈ lines) {W : World ℓ.n} {C' : PieceSet (Open.setting ℓ W)} {ld} (f : Fit C' ld) :
    Keygen.Fit (Open.signer ℓ W) C' ld (Sess.work ℓ) :=
  ⟨(line_sizes ℓ h).1, (line_sizes ℓ h).2.1, f.honest, f.sub, f.lead, f.small, fun x => by cases x <;> infer_instance, f.sound,
    fun g a r x l => ⟨Sess.works ℓ W g a r x l, open_step g a r x l⟩⟩
theorem fitMasked {ρ : Row} (h : ρ ∈ allowed) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Fit C' ld) :
    Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ) :=
  ⟨(row_sizes ρ h).1, (row_sizes ρ h).2.1, f.honest, f.sub, f.lead, f.small, fun x => by cases x <;> infer_instance, f.sound,
    fun g a r x l => ⟨Share.works ρ W g a r x l, masked_step g a r x l⟩⟩

theorem pos_under {v : Gains} (h : Pos v) (c n) : Pos (v.under c n) := fun _ _ => h _ _
theorem pos_counted (q : ℕ) : Pos (Gains.counted q) := fun k n => by
  have e : (0 : ℝ) ≤ (k * q + n) * (k * q + n - 1) := by
    have : ((k * q + n : ℕ) : ℝ) * ((k * q + n : ℕ) - 1) ≥ 0 := by
      rcases Nat.eq_zero_or_pos (k * q + n) with z | z
      · simp [z]
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast z))
    push_cast at this; exact this
  exact ⟨fun μ hμ => ⟨le_rfl, by simp only [Gains.counted]; positivity, by simp only [Gains.counted]; positivity⟩,
    fun M => by simp only [Gains.counted]; positivity⟩
theorem pos_quantum (q d h : ℕ) : Pos (Gains.quantum q d h) := fun k n =>
  ⟨fun μ hμ => ⟨by simp only [Gains.quantum]; positivity, by simp only [Gains.quantum]; positivity, by simp only [Gains.quantum]; positivity⟩,
    fun M => by simp only [Gains.quantum]; positivity⟩
end Rime.Bound
