import Rime.Estimates.Repair.Proof.MoveWrapBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type}
def isMend : Ora T → Bool | .h (.mend ..) => true | _ => false
def Shaped : Spot G → Option Dig
  | .mend _ gid (.kem p) => if ∃ q : Party G, Honest q ∧ number q = p then some gid else none
  | .mend _ gid (.coin i p _) => if (∃ a : Party G, Honest a ∧ number a = i) ∧ ∃ q : Party G, Honest q ∧ number q = p then some gid
      else none
  | _ => none
def onShaped : Still.Call T ⊕ Spot G → Bool | .inl _ => false | .inr z => (Shaped z).isSome
theorem calls_H (x : Point G) (hx : isMend (.h x : Ora T) = false) : Law.Calls isMend (H (T := T) x).run 0 :=
  calls_add (n := 0) (m := 0) (calls_call _ (by simp [hx])) fun _ => trivial
theorem calls_expand (rho : Key) : Law.Calls isMend (expandA (T := T) rho).run 0 :=
  calls_add (n := 0) (m := 0) (calls_call _ (Nat.le_refl 0)) fun _ => trivial
theorem calls_test (p : Prop) : Law.Calls isMend (test (T := T) p).run 0 := by
  unfold test; split <;> trivial
theorem calls_obind {p : Y T α} {f : α → Y T β} (h : Law.Calls isMend p.run 0) (h' : ∀ a, Law.Calls isMend (f a).run 0) :
    Law.Calls isMend (p >>= f).run 0 := calls_optionBind (n := 0) (m := 0) h h'
theorem calls_check (p : Description G) (r : RecoveryData G) : Law.Calls isMend (check (T := T) p r).run 0 := by
  unfold check
  repeat' first
    | exact calls_H _ rfl
    | exact calls_expand _
    | exact calls_test _
    | refine calls_optionForM (n := 0) fun _ _ => ?_
    | refine calls_obind ?_ fun _ => ?_
theorem calls_never {Q : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨Nat.le_refl 0, fun r => ih r⟩
theorem calls_text (h : Home G) {p : Y T α} (hp : Law.Calls isMend p.run 0) : Law.Calls onShaped (text h p) 0 := by
  refine calls_via (k := 1) hp fun z => ?_
  unfold route; split
  · exact calls_one _
  · exact calls_call _ (Nat.zero_le _)
  · exact calls_call _ (Nat.zero_le _)
  · exact calls_call _ (Nat.zero_le _)
theorem calls_below {n : ℕ} (x : Still.Call T) : Law.Calls onShaped (below x) n := calls_call _ (Nat.zero_le _)
theorem calls_stream (gid : Dig) (q : Party G) (key : Key) (j : Party G) (ct : G.W.kem.CT) :
    Law.Calls isMend (stream (T := T) gid q key j ct).run 0 :=
  calls_obind (calls_H _ rfl) fun _ => calls_H _ rfl
theorem calls_gid (w : Abroad G) : Law.Calls isMend (w.gid (T := T)).run 0 := by
  cases w with
  | foreign z V pub =>
    refine calls_obind ?_ fun _ => calls_H _ rfl
    cases z <;> exact calls_H _ rfl
  | corrupt gid => trivial
theorem calls_bare (x : Bare) : Law.Calls isMend (x.answer (T := T) 0).run 0 := by
  cases x <;> exact calls_H _ rfl
theorem calls_checked (lv : ℕ) (s : Over G) (r : RecoveryData G) (no : β) {f : Dig → Over G → Mid T (β × Over G)}
    (hf : ∀ gid s', Law.Calls onShaped (f gid s') 0) : Law.Calls onShaped (checked lv s r no f) 0 := by
  unfold checked
  refine calls_add (n := 0) (m := 0) ?_ fun o => ?_
  · cases s.params with
    | none => trivial
    | some p => exact calls_text _ (calls_check p r)
  · rcases o with _ | g
    · trivial
    · dsimp only; split
      · trivial
      · exact hf _ _
theorem calls_fresh (k : ℕ) (x : Still.Keygen.SeedUse) : Law.Calls onShaped (side (.fresh k x) : Mid T _) 0 :=
  calls_call _ (Nat.le_refl 0)
theorem calls_unshut (lv : ℕ) (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) :
    Law.Calls onShaped (unshut (T := T) lv s k gid j b tail) 0 := by
  unfold unshut; split
  · trivial
  · refine calls_add (n := 0) (m := 0) (calls_fresh _ _) fun _ => ?_
    split
    · trivial
    · exact calls_add (n := 0) (m := 0) (calls_fresh _ _) fun _ => trivial
theorem calls_serve_down (P : Spot G → Bool) {p : Mid T α}
    (h : Law.Calls (fun y : Still.Call T ⊕ Spot G => match y with | .inl _ => false | .inr sp => P sp) p 0) (t : Still.State T) :
    Law.Calls (fun z : Z3 T => match z with | .inl sp => P sp | .inr _ => false) (p.serve down t) 0 := by
  induction p generalizing t with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) t
  | ask y k ih =>
    rcases y with y | sp
    · refine calls_add (n := 0) (m := 0) ?_ fun r => ih r.1 (by simpa using h.2 r.1) r.2
      exact calls_via (k := 0) (calls_never _) fun _ => calls_call _ (Nat.zero_le _)
    · have e : P sp = false := by simpa using h.1
      refine calls_add (n := 0) (m := 0) ⟨by simp [e], fun _ => trivial⟩ fun r => ih r.1 ?_ r.2
      have := h.2 r.1; simp only [e, Bool.toNat_false] at this; exact this
variable [M : Caps]
theorem calls_act {x : Call T} (s : Over G) (h1 : ∀ k r q, x ≠ .publish k r q) (h2 : ∀ n q ek, x ≠ .give n q ek)
    (h3 : ∀ k r q l, x ≠ .take k r q l) (h4 : ∀ h w y, x ≠ .other h w y) : Law.Calls onShaped (act 1 x s) 0 := by
  have mb {γ δ : Type} (f : γ → δ) (p : Mid T γ) (hp : Law.Calls onShaped p 0) : Law.Calls onShaped (f <$> p) 0 :=
    calls_add (n := 0) (m := 0) hp fun _ => trivial
  cases x with
  | ora z => exact mb _ _ (calls_below _)
  | name p => show Law.Calls onShaped (if _ then _ else _) 0; split; exacts [mb _ _ (calls_below _), trivial]
  | start i => exact mb _ _ (calls_below _)
  | step m r => exact mb _ _ (calls_below _)
  | recover i r =>
    show Law.Calls onShaped (if _ then _ else _) 0; split
    · exact calls_checked _ _ _ _ fun _ _ => mb _ _ (calls_below _)
    · trivial
  | request n l y =>
    refine mb _ _ ?_
    cases s.signers[n]? with
    | none => trivial
    | some a => exact calls_below _
  | away i y => exact mb _ _ (calls_below _)
  | reload k r q b =>
    show Law.Calls onShaped (if _ then _ else _) 0; split
    · refine calls_checked _ _ _ _ fun gid s' => ?_
      split
      · trivial
      · split
        · cases (s'.lids.find? fun o => o.k = k ∧ o.gid = gid ∧ o.q = q ∧ o.b = b) with
          | none => trivial
          | some o => exact mb _ _ (calls_below _)
        · refine calls_add (n := 0) (m := 0) (calls_unshut ..) fun o => ?_
          cases o with
          | none => trivial
          | some y => exact mb _ _ (calls_below _)
    · trivial
  | bare k y =>
    refine mb _ _ ?_
    split
    · exact calls_text _ (calls_bare y)
    · trivial
  | publish k r q => exact (h1 k r q rfl).elim
  | give n q ek => exact (h2 n q ek rfl).elim
  | take k r q l => exact (h3 k r q l rfl).elim
  | other h w y => exact (h4 h w y rfl).elim
end Rime.Estimates.Repair.Moves.Kem
