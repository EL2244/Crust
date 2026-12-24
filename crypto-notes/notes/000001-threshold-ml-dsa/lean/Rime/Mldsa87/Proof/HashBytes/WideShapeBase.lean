import Common.Hops.Proof.SolverShape
import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Mldsa87.Proof.HashBytes.WideSpec
import Rime.Mldsa87.Proof.KeyGeneration.EndShapeTac
import Rime.Model.FewerAttempts
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Wide
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {α β : Type}
def Off {Q : Type} {R : Q → Type} (bad : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Off bad (k b) | .ask x k => ¬ bad x ∧ ∀ r, Off bad (k r)
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {bad : Q → Prop} {bad' : Q' → Prop}
theorem off_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Off bad p) (h' : ∀ a, Off bad (f a)) : Off bad (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem off_each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Off bad (f i)) : Off bad (each k f) := by
  induction k with
  | zero => trivial
  | succ k ih => exact off_bind (h 0) fun _ => off_bind (ih fun i => h i.succ) fun _ => trivial
theorem off_via {p : Prog Q R α} {τ : (x : Q) → Prog Q' R' (R x)} (h : Off bad p) (u : ∀ x, ¬ bad x → Off bad' (τ x)) :
    Off bad' (p.via τ) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact off_bind (p := τ x) (u x h.1) fun r => ih r (h.2 r)
theorem spends_via {c : Q → Bool} {c' : Q' → Bool} {τ : (x : Q) → Prog Q' R' (R x)} {k : ℕ}
    (hτ : ∀ x, Law.Calls c' (τ x) (k * (c x).toNat)) {p : Prog Q R α} {n : ℕ} {P : α → Prop}
    (h : Law.Spends c p n fun a _ => P a) : Law.Spends c' (p.via τ) (k * n) fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have e : k * n = k * (c x).toNat + k * (n - (c x).toNat) := by rw [← Nat.mul_add, Nat.add_sub_cancel' h.1]
    have g (m : ℕ) (q : Prog Q' R' (R x)) (u : Law.Calls c' q m) :
        Law.Spends c' (q.bind fun r => (f r).via τ) (m + k * (n - (c x).toNat)) fun a _ => P a := by
      induction q generalizing m with
      | ret r => exact spends_mono (ih r (h.2 r)) (by omega)
      | draw d j jh => exact fun b hb => jh b m (u b hb)
      | ask y j jh => exact ⟨u.1.trans (by omega), fun r => spends_mono (jh r _ (u.2 r)) (by have := u.1; omega)⟩
    rw [e]; exact g _ _ (hτ x)
end
abbrev Under' (T : Signer G) := Dealt.Call T ⊕ Empty ⊕ Ora T ⊕ Cell G
def Slot (z : Ora T ⊕ Cell G) : Prop := ∃ rho, z = .inl (.a rho)
def Slot' (z : Under' T) : Prop := ∃ rho, z = .inr (.inr (.inl (.a rho)))
theorem via_off {rho₀ : Key} {p : Prog (Under' T) (Two Dealt.Call.Reply (Two Nothing (Below T))) α} (h : Off Slot' p) :
    p.via (streamed rho₀) = right (V₀ := fun _ : Spot => Full) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask y k ih =>
    have e := funext fun r => ih r (h.2 r)
    rcases y with y | e' | z | z
    · exact congrArg (Prog.ask _) e
    · exact e'.elim
    · cases z
      case a rho => exact (h.1 ⟨rho, rfl⟩).elim
      all_goals exact congrArg (Prog.ask _) e
    · exact congrArg (Prog.ask _) e
theorem off_base {x : Point G} : Off Slot (base (T := T) (.h x)) := ⟨nofun, fun _ => trivial⟩
theorem off_cell {x : Cell G} : Off Slot (cell (T := T) x) := ⟨nofun, fun _ => trivial⟩
theorem off_image (lv V j x) : Off Slot (readImage (T := T) lv V j x) := by
  unfold readImage; split_ifs
  · exact off_bind off_base fun _ => off_bind off_cell fun _ => trivial
  · exact off_base
theorem off_read (lv) (s : Box' T) (x : Point G) : Off Slot (Keygen.read C' ld lv s x) := by
  cases x <;> simp only [Keygen.read] <;> first | exact off_base | skip
  case rho V c =>
    split
    · split_ifs
      · refine off_bind (off_each fun j => ?_) fun _ => ?_ <;> split_ifs <;> first | trivial | exact off_base | exact off_cell
      · exact off_cell
      · exact off_base
    · exact off_base
  all_goals (repeat' split) <;> first | exact off_base | exact off_cell | exact off_image .. | trivial
theorem off_right {p : End T α} (h : Off (fun y => ∃ z, y = .inr z ∧ Slot z) p) : Off Slot' (right (V₀ := Nothing) p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with y | z
    · exact ⟨nofun, fun r => ih r (h.2 r)⟩
    · exact ⟨fun ⟨rho, e⟩ => h.1 ⟨z, rfl, rho, by injection e with e; injection e⟩, fun r => ih r (h.2 r)⟩
theorem off_reads (d : Data G) (z : Ora T) (h : Plain (.ora z)) : Off Slot' (readsOf C' ld d (.ora z)) := by
  refine off_right ?_
  cases z
  case a rho => exact (h rho rfl).elim
  case h x => exact off_via (off_read ..) fun y u => ⟨fun ⟨z, e, v⟩ => u (by cases e; exact v), fun _ => trivial⟩
  all_goals exact ⟨nofun, fun _ => trivial⟩
theorem expand_calls {Z : Type} {V : Z → Type} {c : Z → Bool} {rd : Spot → Prog Z V Stream} {n : ℕ} (h : ∀ p, Law.Calls c (rd p) n)
    (rho : Key) : Law.Calls c (expandA rd rho) (8 * (7 * n)) :=
  calls_each fun _ => calls_each fun _ => Shape.calls_map (h _)
theorem streamed_all (o : Dealt.Call T → Bool) (rho₀ : Key) (y : Under' T) :
    Law.Calls (Sum.elim o fun _ => true) (streamed rho₀ y) (56 * (Sum.elim o (fun _ => true) y).toNat) := by
  rcases y with y | e | z | z
  · exact ⟨by simp only [Sum.elim_inl]; omega, fun _ => trivial⟩
  · exact e.elim
  · cases z
    case a rho =>
      simp only [streamed]; split_ifs
      · exact ⟨by simp, fun _ => trivial⟩
      · exact expand_calls (n := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) rho
    all_goals exact ⟨by simp, fun _ => trivial⟩
  · exact ⟨by simp, fun _ => trivial⟩
theorem streamed_below (o : Dealt.Call T → Bool) (rho₀ : Key) (y : Under' T) :
    Law.Calls (onBelow o) (streamed rho₀ y) (1 * (onBelow o y).toNat) := by
  rcases y with y | e | z | z
  · exact ⟨by simp, fun _ => trivial⟩
  · exact e.elim
  · cases z
    case a rho =>
      simp only [streamed]; split_ifs
      · exact ⟨by simp, fun _ => trivial⟩
      · exact expand_calls (n := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) rho
    all_goals exact ⟨by simp, fun _ => trivial⟩
  · exact ⟨by simp, fun _ => trivial⟩
section
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ}
theorem spends_after {t : Prog Q R α} {f : α → Prog Q R β} {m : ℕ} {P : β → Prop} (u : Law.Calls c t m)
    (h : ∀ a, Law.Spends c (f a) n fun b _ => P b) : Law.Spends c (t >>= f) (m + n) fun b _ => P b := by
  induction t generalizing m with
  | ret a => exact spends_mono (h a) (by omega)
  | draw d j jh => exact fun b hb => jh b (u b hb)
  | ask y j jh => exact ⟨u.1.trans (by omega), fun r => spends_mono (jh r (u.2 r)) (by have := u.1; omega)⟩
theorem spends_fmap {p : Prog Q R α} {f : α → β} {P : β → Prop} (h : Law.Spends c p n fun a _ => P (f a)) :
    Law.Spends c (f <$> p) n fun b _ => P b := by
  induction p generalizing n with
  | ret a => exact h
  | draw d j jh => exact fun b hb => jh b (h b hb)
  | ask y j jh => exact ⟨h.1, fun r => jh r (h.2 r)⟩
end
theorem patch_calls (c : Dealt.Call T ⊕ Spot ⊕ Empty ⊕ Ora T ⊕ Cell G → Bool) {k : ℕ} (u : ∀ z, (c (.inr z)).toNat ≤ k) (rho A) :
    Law.Calls c ((patch (T := T) rho A).via (R' := Two Dealt.Call.Reply (Side T)) fun z => .ask (.inr z) .ret) (k * 56) :=
  calls_via (c := fun _ => true) (n := 8 * (7 * 1)) (calls_each fun _ => calls_each fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
    fun z => by exact ⟨by simpa using u z, fun _ => trivial⟩
theorem planted_steps {r : ℕ} {Inv} {c c' k n} (e : ℕ) (v : ∀ z, (c' (.inr z)).toNat ≤ e)
    (u : ∀ rho₀ y, Law.Calls c' (streamed (T := T) rho₀ y) (k * (c y).toNat))
    (h : (toDealt T C' ld r).Steps Call.isOra c Inv n) : (planted T C' ld r).Steps mark c' (Inv ·.1) (e * 56 + k * n) :=
  ⟨fun i => spends_after (patch_calls c' v ..) fun _ => spends_fmap (spends_via (u _) (h.first i)), fun
    | .x _, _, e, _ => (e rfl).elim
    | .send y _, s, e, v => spends_mono (spends_fmap (spends_via (u _) (h.host y s.1 e v))) (by omega),
    fun a s v => Law.calls_mono (calls_via (h.last a s.1 v) (u _)) (by omega)⟩
end Rime.Mldsa87.Wide
