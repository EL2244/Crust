import Model.AL.Sane
import Model.PG.C
/-! The calls that one command makes. -/
namespace E2E.AL
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PG

/-- As Cheap, with L for a string of bounded length. -/
structure LighterL (c : VQ → Nat) (L a b n : Nat) (i : Id) : Prop where
  hash : ∀ x, c (.hash x) ≤ a
  encResp : ∀ I x, shutLen x ≤ 272 → c (.encResp n i I x) ≤ L * a + b
  form : ∀ w, c (.form n i w) ≤ b
  store : ∀ p k d, c (.store n i p k d) ≤ b
  reply : ∀ x, c (.reply n i x) ≤ b
  fin : c (.fin n i) ≤ b

namespace Wk
variable {c : VQ → Nat} {L a b : Nat}
theorem liftV_le (ha : ∀ y, c (.hash y) ≤ a) {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) :
    Budget c (liftV T) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih =>
    have h1 : 1 ≤ n := h.1
    have h2 := ha x
    have h3 := Nat.le_mul_of_pos_right a h1
    simp only [liftV]
    refine ⟨by omega, fun r => ?_⟩
    cases r with
    | y y => exact (ih y (h.2 y)).mono (by show a * (n - 1) ≤ _; rw [Nat.mul_sub, Nat.mul_one]; omega)
    | _ => exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (h x hx)
/-- The cost is at most n and the runs stay. -/
abbrev Kp (c : VQ → Nat) (s : World) (T : CP) (n : Nat) : Prop := BI c (fun r => r.2.runs = s.runs) T n
variable {s : World}
theorem vec_le {q : VQ} (hq : c q ≤ b) {k : Vec → CP} (h : ∀ v, Kp c s (k v) 0) : Kp c s (askVec q k) b :=
  ⟨hq, fun r => by
    cases r with
    | vec v => exact (h v).mono (Nat.zero_le _)
    | _ => exact bi_fail _⟩
theorem out_le {q : VQ} (hq : c q ≤ b) {k : RunOut → CP} {n : Nat} (h : ∀ o, Kp c s (k o) n) : Kp c s (askOut q k) (b + n) :=
  ⟨by omega, fun r => by
    cases r with
    | out o => exact (h o).mono (by omega)
    | _ => exact bi_fail _⟩
variable {h : Nat} {P : Proc}
theorem onOk_le {v : Verdict} {k : (Id → Vec) → CP} {n : Nat} (hk : ∀ e, Kp c s (k e) n) : Kp c s (onOk s h P v k) n := by
  cases v with
  | ok e => exact hk e
  | _ => exact rfl
variable {U : Setup} {cap : Caps} {E : Env} {n : Nat} {ns : Id → Nat} {cs : List Common}
theorem last_le (x : Reply) (m : Nat) : Kp c s (lastEcho U s h P n cs x) m :=
  onOk_le fun _ => by
    split
    · exact rfl
    · exact bi_fail _
theorem batch_le (x : Reply) (m : Nat) : Kp c s (batchPost U s h P n cs x) m :=
  bi_ite (fun _ => onOk_le fun _ => rfl) fun _ => bi_ite (fun _ => onOk_le fun _ => rfl) fun _ => rfl
variable (H : LighterL c L a b n P.i)
include H
theorem write_le (k : Key) (d : Vec) : Kp c s (write U s h P n ns cs k d) b :=
  bi_ite (fun _ => rfl) fun _ => ⟨H.store .., fun _ => rfl⟩
theorem coordinator_le (o : RunOut) : Kp c s (coordinator U cap s h P n ns o) b := by
  cases o with
  | pass o cs first =>
    show Kp c s (passed U cap s h P n ns cs first) b
    unfold passed
    split
    · exact bi_ite (fun _ => bi_fail _) fun _ => rfl
    · exact bi_ite (fun _ => bi_fail _) fun _ => vec_le (H.form _) fun _ => rfl
    · split
      · exact write_le H ..
      · exact bi_fail _
  | _ => exact rfl
theorem keygen_le (x : Reply) : Kp c s (keygenPost U E s h P n ns cs x) b :=
  bi_ite (fun _ => bi_ite (fun _ => rfl) fun _ => vec_le (H.form _) fun _ => rfl) fun _ =>
  bi_ite (fun _ => onOk_le fun _ => vec_le (H.form _) fun _ => rfl) fun _ =>
  bi_ite (fun _ => onOk_le fun _ => vec_le (H.form _) fun _ => rfl) fun _ =>
  bi_ite (fun _ => onOk_le fun _ => bi_ite (fun _ => rfl) fun _ => write_le H ..) fun _ => last_le ..
theorem online_le (hL : 101 ≤ L) (k : Key) (x : Say) : Kp c s (online U E s P n cs k x) (L * a + b) := by
  have go : ∀ (p : Prop) (w : What), Kp c s (if ¬ p then quiet s else
      askVec (.form n P.i w) fun v => say { s with said := (n, P.i, w, v) :: s.said } { ent := v }) b :=
    fun p w => bi_ite (fun _ => rfl) fun _ => vec_le (H.form _) fun _ => rfl
  unfold online
  cases x <;> dsimp only
  · exact (go _ _).mono (by omega)
  · have := Nat.mul_le_mul_right a hL
    refine bi_ite (fun _ => rfl) fun p => BI.mono (BI.bind (m := b) (BI.of_budget (liftV_le H.hash ((muProg_bud ..).bind fun _ =>
      (picksOf_bi _ _ _ _ _ _ _ (Classical.not_not.1 p).1.2.2.1).budget))) fun o _ => ?_) (by omega)
    cases o with
    | none => exact rfl
    | some l => exact go _ _
  · exact (go _ _).mono (by omega)
  · rename_i I y
    refine bi_ite (fun _ => rfl) fun p => ⟨H.encResp _ _ ?_, fun r => ?_⟩
    · cases y with
      | encResp => exact (by decide : 61 ≤ 272)
      | part G l j => have := (Classical.not_not.1 p).1; unfold shutLen; dsimp only; omega
    · cases r <;> first | exact bi_fail _ | exact rfl
  · exact (go _ _).mono (by omega)
  · exact (go _ _).mono (by omega)
end Wk
open Wk

theorem walkL (U : Setup) (cap : Caps) (E : Env) (named : Bool) (s : World) (x : Cmd) (c : VQ → Nat) (L a b : Nat) (hL : 101 ≤ L)
    (ho : ¬ Opens' x) (ha : ∀ y, c (.hash y) ≤ a) (H : ∀ P n ns, Acts U s P x → P.run = some (n, ns) → LighterL c L a b n P.i) :
    Kp c s (ctrl1 U cap E named s x) (a * x.isHash + (L * a + 2 * b) * x.isMsg) := by
  refine bi_ite (fun _ => rfl) fun nb => ?_
  cases x with
  | hash x => exact BI.mono (BI.bind (m := 0) (BI.of_budget (liftV_le ha (askH_bud x))) fun _ _ => rfl) (by simp [Cmd.isHash])
  | okRun p x => exact rfl
  | approve p x => exact bi_ite (fun _ => rfl) fun _ => rfl
  | withdraw p x => exact rfl
  | holds r x => exact rfl
  | peek => exact absurd True.intro ho
  | first => exact absurd True.intro ho
  | task p hd name =>
    refine bi_ite (fun _ => rfl) fun _ => bi_ite (fun _ => rfl) fun _ => ?_
    split <;> exact rfl
  | drop h => simp only [ctrl]; split <;> exact rfl
  | fin h =>
    simp only [ctrl]; split
    · split
      · rename_i P hP _ _ _ n ns hd hr _
        have K := H P n ns ⟨hP, hd⟩ hr
        exact (out_le K.fin (coordinator_le K)).mono (by simp [Cmd.isMsg]; omega)
      · exact rfl
    · exact rfl
  | reply h x =>
    have le : b + b ≤ a * (Cmd.reply h x).isHash + (L * a + 2 * b) * (Cmd.reply h x).isMsg := by simp [Cmd.isMsg]; omega
    simp only [ctrl]; split
    · split
      · rename_i P hP _ _ _ n ns hd hr _
        have K := H P n ns ⟨hP, hd⟩ hr
        exact (out_le (K.reply _) (coordinator_le K)).mono le
      · rename_i P hP _ _ _ n ns cs hd hr _
        split
        · exact (keygen_le (H P n ns ⟨hP, hd⟩ hr) x).mono (by omega)
        · exact batch_le ..
        · exact last_le ..
      · exact rfl
    · exact rfl
  | say h x =>
    simp only [ctrl]; split
    · split
      · rename_i P hP _ _ _ n ns cs k hr _ _
        have K := H P n ns ⟨hP, Bool.eq_false_iff.2 fun e => nb ⟨P, hP, e⟩⟩ hr
        exact bi_ite (fun _ => (online_le K hL ..).mono (by simp [Cmd.isMsg]; omega)) fun _ => rfl
      · exact rfl
    · exact rfl

theorem walk : StmtWalk := fun U cap E named s x c a b ho ha H =>
  walkL U cap E named s x c 384 a b (by decide) ho ha fun P n ns p r =>
    let K := H P n ns p r
    ⟨K.hash, fun I y h => Nat.le_trans (K.encResp I y) (by
      have := Nat.mul_le_mul_left a (show max 268 (shutLen y) ≤ 384 by omega); omega), K.form, K.store, K.reply, K.fin⟩

end E2E.AL
