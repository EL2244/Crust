import Gyre.Records.Proof.Seats
import Gyre.Records.Proof.Inv
/-! # Code that signs nothing -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type}

theorem arrive_reshare (enc : Text p π → Bytes) (σ : Drawn p π) (j old R r M V links gifts) :
    arrive enc σ j (.reshare old R r, M) V links gifts = (σ.slot (· = (j, (some old, R.label, R.com), R.keys j))).elim (pure none) fun b =>
      checkRecord enc (some old, R.label, R.com) R links >>= fun ok =>
        if j ∈ R.com.members ∧ old.record.com.Ok ∧ old.record.com.Fit ∧ ok then some <$> gather enc b j (.reshare old R r, M) V gifts
        else pure none := by
  simp only [arrive]
  cases σ.slot _ <;> rfl
theorem arrive_other (enc : Text p π → Bytes) (σ : Drawn p π) (j) {sid : Batch p π} (h : ∀ old R r, sid.1 ≠ .reshare old R r) (V links gifts) :
    arrive enc σ j sid V links gifts = pure none := by
  obtain ⟨_ | _ | _, M⟩ := sid
  exacts [rfl, rfl, (h _ _ _ rfl).elim]
/-- What the newcomer `j` reads from the giver `i`. -/
def gatherAt (enc : Text p π → Bytes) (b : Slot π) (j : Party p) (sid : Batch p π) (V : Script p π) (i : Party p)
    (gift : Option (Parcels p π × π.sig.Sig)) : Code p π (Option (List Fq)) :=
  gift.elim (pure none) fun g => signedBy enc i (.gift sid V g.1) (some g.2) >>= fun ok =>
    if i ∈ sid.1.com.members ∧ ok then (g.1 j).elim (pure none) fun w => use (.decaps b w.1) >>= fun (K : Key) =>
      (fun (y : Long) => some (List.ofFn fun k => w.2 k - nth y k)) <$> ask (.give K w.1 sid V i j)
    else pure none
theorem gather_eq (enc : Text p π → Bytes) (b j sid V gifts) :
    gather enc b j sid V gifts = each p.N fun i => gatherAt enc b j sid V i (gifts i) := by
  unfold gather gatherAt
  congr 1; funext i
  rcases gifts i with _ | ⟨a, s⟩
  · rfl
  · refine congrArg (signedBy enc i (.gift sid V a) (some s) >>= ·) (funext fun ok => ?_)
    by_cases h : i ∈ sid.1.com.members ∧ ok
    · rw [if_pos h, decide_eq_true h]; dsimp only; cases a j <;> rfl
    · rw [if_neg h, decide_eq_false h]

def Quiet (c : Code p π α) : Prop := c.Calls Reader.signs 0
namespace Quiet
theorem pure (a : α) : Quiet (pure a : Code p π α) := trivial
theorem bind {c : Code p π α} {f : α → Code p π β} (h : Quiet c) (hf : ∀ a, Quiet (f a)) : Quiet (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => by have := h.2 r; rw [Nat.zero_sub] at this ⊢; exact ih r this⟩
theorem map {c : Code p π α} (f : α → β) (h : Quiet c) : Quiet (f <$> c) := h.bind fun _ => pure _
theorem ask (x : In p π) : Quiet (ask x) := ⟨le_rfl, fun _ => trivial⟩
theorem sample (l : PMF α) : Quiet (sample l : Code p π α) := fun _ => trivial
theorem closed (c : Prog Empty Nil α) : Quiet (closed c : Code p π α) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact x.elim
theorem ite {c : Prop} [Decidable c] {a b : Code p π α} (ha : Quiet a) (hb : Quiet b) : Quiet (if c then a else b) := by
  split <;> assumption
theorem elim {o : Option β} {a : Code p π α} {f : β → Code p π α} (ha : Quiet a) (hf : ∀ b, Quiet (f b)) : Quiet (o.elim a f) := by
  cases o; exacts [ha, hf _]
theorem each {n : ℕ} {f : Fin n → Code p π α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _
theorem foldlM {f : α → β → Code p π α} (h : ∀ a b, Quiet (f a b)) (l : List β) (a : α) : Quiet (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact pure _
  | cons b l ih => rw [List.foldlM_cons]; exact (h a b).bind ih
theorem mapM {f : β → Code p π α} (h : ∀ b, Quiet (f b)) (l : List β) : Quiet (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ => ih.bind fun _ => pure _
variable (enc : Text p π → Bytes)
theorem signedBy (i m s) : Quiet (signedBy enc i m s) := elim (pure _) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem link (i l) : Quiet (use (.link i l) : Code p π _) := ⟨le_rfl, fun _ => trivial⟩
theorem decaps (i l) : Quiet (use (.decaps i l) : Code p π _) := ⟨le_rfl, fun _ => trivial⟩
theorem enrol (i a) : Quiet (use (.enrol i a) : Code p π _) := ⟨le_rfl, fun _ => trivial⟩
theorem key (b) : Quiet (use (.key b) : Code p π _) := ⟨le_rfl, fun _ => trivial⟩
theorem wrap (a e) : Quiet (use (.wrap a e) : Code p π _) := ⟨le_rfl, fun _ => trivial⟩
theorem linkTo (σ : Drawn p π) (a i u ek) : Quiet (linkTo σ a i u ek) :=
  linkTo_ind (P := Quiet) (pure _) link wrap ..
theorem checkRecord (u) (R : Record p π) (links) : Quiet (checkRecord enc u R links) := map _ (each fun _ => signedBy ..)
theorem reach (σ) (x : Proc p π) (R) : Quiet (reach σ x R) := map _ (each fun _ => ite (linkTo ..) (pure _))
theorem gatherAt (b j) (sid : Batch p π) (V i g) : Quiet (gatherAt enc b j sid V i g) :=
  elim (pure _) fun _ => (signedBy ..).bind fun _ => ite (elim (pure _) fun _ => (decaps ..).bind fun _ => (ask _).map _) (pure _)
theorem gather (b j) (sid : Batch p π) (V g) : Quiet (gather enc b j sid V g) := by
  rw [gather_eq]; exact each fun _ => gatherAt ..
theorem arrive (σ j) (sid : Batch p π) (V links g) : Quiet (arrive enc σ j sid V links g) := by
  obtain ⟨_ | _ | _, M⟩ := sid
  · exact pure _
  · exact pure _
  · rw [arrive_reshare]
    exact elim (pure _) fun _ => (checkRecord ..).bind fun _ => ite ((gather ..).map _) (pure _)
theorem tagsOn (x : Proc p π) (sid y) : Quiet (tagsOn x sid y) := each fun _ => elim (pure _) fun _ => (ask _).bind fun _ => (ask _).map _
theorem valid (x : Proc p π) (sid y τ) : Quiet (valid enc x sid y τ) :=
  map _ (each fun i => by split; exacts [(ask _).bind fun _ => (ask _).map _, signedBy .., pure _])
theorem part (x : Proc p π) (sid V G v a) : Quiet (part x sid V G v a) :=
  foldlM (fun _ _ => (ask _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure _) _ _
theorem masked (b c) (sid : Batch p π) (i l κ k) : Quiet (masked b c sid i l κ k) := (ask _).map _
theorem unmask (x : Proc p π) (sid i w a) : Quiet (unmask x sid i w a) := by
  rw [unmask_eq, unmaskAt]
  exact ite ((pure _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure _)
    ((decaps ..).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure _)
theorem checkList (σ n) (x : Proc p π) (M e a b c) : Quiet (checkList enc σ n x M e a b c) := by
  refine (each fun _ => elim (pure _) fun _ => signedBy ..).bind fun _ => (each fun _ => signedBy ..).bind fun _ =>
    bind (each fun l => ?_) fun _ => pure _
  exact ite (pure _) (ite (linkTo ..) (pure _))
variable {τ : Type} {z : Seeds p.N π} {ρ : Reader z τ}
theorem old {c : Code p π α} (q : Quiet c) {t a t'} (h : ρ.Runs c t a t') {i m} (s : ρ.Signed t' i m) : ρ.Signed t i m := by
  simpa only [Reader.Signed, h.quiet q] using s
end Quiet
end Gyre.Records
