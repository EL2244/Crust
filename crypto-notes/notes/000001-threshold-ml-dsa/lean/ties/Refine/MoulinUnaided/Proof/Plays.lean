import Refine.MoulinUnaided.Statement.Signing
import Common.Threshold.Proof.Fixed
/-! # The shares of a request are those that the scheme posts -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical

theorem value_eq {α : Type} [Nonempty α] {H} {p : Prog Bytes (fun _ => Out) α} {a : α} (h : Gives H p a) :
    value H p = a := by
  have h' : Gives H p (value H p) := epsilon_spec ⟨a, h⟩
  have e : (PMF.pure (value H p) : PMF α) = .pure a := h'.symm.trans h
  have : value H p ∈ (PMF.pure a : PMF α).support := by rw [← e]; simp
  simpa using this

abbrev M := _root_.MoulinUnaided.Party
variable (g : (z : IdealSigner.Oracle) → z.Answer)
/-- The scheme's form p and the plain form p' of one program on H give the value a. -/
def Both {α : Type} (p : M α) (p' : Prog Bytes (fun _ => Out) α) (a : α) : Prop :=
  (∀ ok β (k : α → M β), play g ok (p.bind k) = play g ok (k a)) ∧ Gives (fun y => g (.hash y)) p' a
variable {g} {α β : Type}
theorem Both.pure (a : α) : Both g (pure a) (pure a) a := ⟨fun _ _ _ => rfl, rfl⟩
theorem Both.hash (y : Bytes) : Both g (ora (.hash y)) (call y) (g (.hash y)) := ⟨fun _ _ _ => rfl, rfl⟩
theorem bind_assoc' {Q R} {γ : Type} (p : Prog Q R α) (f : α → Prog Q R β) (k : β → Prog Q R γ) :
    (p.bind f).bind k = p.bind fun a => (f a).bind k := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.bind, ih]
  | ask x k ih => simp only [Prog.bind, ih]
theorem Both.bind {p p' a} {f : α → M β} {f' b} (h : Both g p p' a) (h' : Both g (f a) (f' a) b) :
    Both g (p >>= f) (p' >>= f') b := by
  refine ⟨fun ok γ k => ?_, ?_⟩
  · show play g ok ((p.bind f).bind k) = _
    rw [bind_assoc', h.1, h'.1]
  · unfold Gives; rw [_root_.Common.Threshold.Witness.fixed_bind, h.2, PMF.pure_bind]; exact h'.2
theorem Both.map {p p' a} (f : α → β) (h : Both g p p' a) : Both g (f <$> p) (f <$> p') (f a) :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f a)) (.pure _)
theorem Both.each : ∀ (n : ℕ) {f : Fin n → M α} {f' a}, (∀ i, Both g (f i) (f' i) (a i)) → Both g (each n f) (each n f') a
  | 0, _, _, a, _ => by rw [show a = Fin.elim0 from funext (·.elim0)]; exact .pure _
  | n + 1, _, _, a, h => by
    refine (h 0).bind ((Both.each n fun i => h i.succ).bind ?_)
    rw [show (Fin.cons (a 0) fun i => a i.succ : Fin (n + 1) → α) = a from Fin.cons_self_tail a]; exact .pure _
theorem both_digest (pk msg) : ∃ a, Both g (digest (fun y => ora (.hash y)) pk msg) (digest call pk msg) a :=
  ⟨_, (Both.hash _).bind ((Both.hash _).bind (.pure _))⟩
theorem both_openV (a : Attempt) (first ρ d A mu W') :
    ∃ x, Both g (a.openV first (fun y => ora (.hash y)) ρ d A mu W') (a.openV first call ρ d A mu W') x :=
  ⟨_, Both.bind ((Both.each 16 fun _ => (Both.hash _).map _).bind ((Both.each 16 fun _ => (Both.hash _).map _).bind
    (.pure _))) (.pure _)⟩

theorem play_ora {ok z} (k : _ → M α) : play g ok (ora z >>= k) = play g ok (k (g z)) := rfl
theorem Both.play {p p' a ok} (h : Both g p p' a) (k : α → M β) : play g ok (p >>= k) = play g ok (k a) := h.1 _ _ _
theorem plays : Plays := by
  intro g ok i n m sid b a ypub msg hb H A first f t run send next
  refine ⟨fun c => ?_, fun c W' => ?_, fun p W' v' => ?_, fun p W' v' σ' => ?_⟩
  · simp only [run, Machine.online, hb]; rfl
  · obtain ⟨mu, hm⟩ := both_digest (g := g) f.pk msg
    obtain ⟨x, hx⟩ := both_openV (g := g) t.a first b.task.size.row b.D.1 A mu W'
    have e : f.shareV H msg t W' = x := by
      unfold Fixed.shareV Fixed.mu; rw [value_eq hm.2]; exact value_eq hx.2
    rw [e]
    simp only [run, Machine.online, hb, Option.elim]
    rw [play_ora, hm.play, hx.play]
    rcases x with _ | ⟨p, v⟩ <;> rfl
  · simp only [run, Machine.online, hb]; rfl
  · simp only [run, Machine.online, hb]; rfl
end Refine.MoulinUnaided.Wire
