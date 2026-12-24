import Rime.Estimates.Repair.Proof.MoveKemCalls
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type}
def midMark (P : Spot G → Bool) : Still.Call T ⊕ Spot G → Bool | .inl _ => false | .inr sp => P sp
section
variable (P : Spot G → Bool) (hP : ∀ k u, P (.fresh k u) = false)
include hP
theorem calls_textP (h : Home G) {p : Y T α} (hp : Law.Calls isMend p.run 0) : Law.Calls (midMark (T := T) P) (text h p) 0 := by
  refine calls_via (k := 1) hp fun z => ?_
  unfold route; split
  · exact calls_one _
  · exact calls_call _ (by simp [midMark, hP])
  · exact calls_call _ (by simp [midMark, hP])
  · exact calls_call _ (Nat.zero_le _)
theorem calls_checkedP (lv : ℕ) (s : Over G) (r : RecoveryData G) (no : β) {f : Dig → Over G → Mid T (β × Over G)}
    (hf : ∀ gid s', Law.Calls (midMark P) (f gid s') 0) : Law.Calls (midMark P) (checked lv s r no f) 0 := by
  unfold checked
  refine calls_add (n := 0) (m := 0) ?_ fun o => ?_
  · cases s.params with
    | none => trivial
    | some p => exact calls_textP P hP _ (calls_check p r)
  · rcases o with _ | g
    · trivial
    · dsimp only; split
      · trivial
      · exact hf _ _
theorem calls_unshutP (lv : ℕ) (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) :
    Law.Calls (midMark P) (unshut (T := T) lv s k gid j b tail) 0 := by
  unfold unshut; split
  · trivial
  · refine calls_add (n := 0) (m := 0) (calls_call _ (by simp [midMark, hP])) fun _ => ?_
    split
    · trivial
    · exact calls_add (n := 0) (m := 0) (calls_call _ (by simp [midMark, hP])) fun _ => trivial
omit hP in
theorem calls_below' {n : ℕ} (x : Still.Call T) : Law.Calls (midMark (T := T) P) (below x) n := calls_call _ (Nat.zero_le _)
variable [M : Caps]
theorem calls_actP {x : Call T} (s : Over G) (h1 : ∀ k r q, x ≠ .publish k r q) (h2 : ∀ n q ek, x ≠ .give n q ek)
    (h3 : ∀ k r q l, x ≠ .take k r q l) (h4 : ∀ h w y, x ≠ .other h w y) : Law.Calls (midMark P) (act 1 x s) 0 := by
  have mb {γ δ : Type} (f : γ → δ) (p : Mid T γ) (hp : Law.Calls (midMark P) p 0) : Law.Calls (midMark P) (f <$> p) 0 :=
    calls_add (n := 0) (m := 0) hp fun _ => trivial
  cases x with
  | ora z => exact mb _ _ (calls_below' P _)
  | name p => show Law.Calls (midMark P) (if _ then _ else _) 0; split; exacts [mb _ _ (calls_below' P _), trivial]
  | start i => exact mb _ _ (calls_below' P _)
  | step m r => exact mb _ _ (calls_below' P _)
  | recover i r =>
    show Law.Calls (midMark P) (if _ then _ else _) 0; split
    · exact calls_checkedP P hP _ _ _ _ fun _ _ => mb _ _ (calls_below' P _)
    · trivial
  | request n l y =>
    refine mb _ _ ?_
    cases s.signers[n]? with
    | none => trivial
    | some a => exact calls_below' P _
  | away i y => exact mb _ _ (calls_below' P _)
  | reload k r q b =>
    show Law.Calls (midMark P) (if _ then _ else _) 0; split
    · refine calls_checkedP P hP _ _ _ _ fun gid s' => ?_
      split
      · trivial
      · split
        · cases (s'.lids.find? fun o => o.k = k ∧ o.gid = gid ∧ o.q = q ∧ o.b = b) with
          | none => trivial
          | some o => exact mb _ _ (calls_below' P _)
        · refine calls_add (n := 0) (m := 0) (calls_unshutP P hP ..) fun o => ?_
          cases o with
          | none => trivial
          | some y => exact mb _ _ (calls_below' P _)
    · trivial
  | bare k y =>
    refine mb _ _ ?_
    split
    · exact calls_textP P hP _ (calls_bare y)
    · trivial
  | publish k r q => exact (h1 k r q rfl).elim
  | give n q ek => exact (h2 n q ek rfl).elim
  | take k r q l => exact (h3 k r q l rfl).elim
  | other h w y => exact (h4 h w y rfl).elim
end

theorem checked_two (s : Over G) (r : RecoveryData G) (no : β) (f : Dig → Over G → Mid T (β × Over G)) :
    checked 2 s r no f = checked 1 s r no f := by
  unfold checked; simp only [Nat.one_le_ofNat, le_refl, true_and]
theorem shut_two (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) :
    shut (T := T) 2 s k gid j secret = shut 1 s k gid j secret := by
  unfold shut; simp
theorem unshut_two (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) :
    unshut (T := T) 2 s k gid j b tail = unshut 1 s k gid j b tail := by
  unfold unshut; simp only [Nat.not_ofNat_le_one, Nat.reduceLeDiff, false_and, if_false]
theorem labour_two (s : Over G) (h : Home G) (gid : Dig) (x : Work G) : labour (T := T) 2 s h gid x = labour 1 s h gid x := by
  cases x <;> simp only [labour, shut_two, unshut_two]
variable [M : Caps]
theorem act_two {x : Call T} (s : Over G) (h2 : ∀ n q ek, x ≠ .give n q ek) (h3 : ∀ k r q l, x ≠ .take k r q l) :
    act 2 x s = act 1 x s := by
  cases x with
  | give n q ek => exact (h2 n q ek rfl).elim
  | take k r q l => exact (h3 k r q l rfl).elim
  | _ => first | rfl | (unfold act; dsimp only; simp only [checked_two, labour_two, unshut_two, Nat.one_le_ofNat, le_refl,
      true_and, Nat.not_ofNat_le_one, Nat.reduceLeDiff, if_false])
end Rime.Estimates.Repair.Moves.Kem
