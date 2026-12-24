import Graupel.Keygen.Joins.Proof.Sides.Passing
import Graupel.Keygen.Joins.Proof.Sides.Vault
import Graupel.Proof.IdealKeygen.Resharing.Callers
import Graupel.Reshare.Strong.Proof.Generated.Callers
open Common.Hop Graupel.Proof
/-! # Resharing beside a second PRF: the calls of the solvers of ML-KEM -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Layer onBelow)
open Reshare.Keys
open Graupel.Out.Mu (calls_serveBy)
section
variable {I I' Q Q' X β β' : Type} {R : Q → Type} {R' : Q' → Type}
/-- A uniform key in place of each call X. -/
def drawing : (y : Q ⊕ X) → Prog Q R (Two R (fun _ => Key) y) | .inl x => call x | .inr _ => closed (sample (unif Key))
theorem calls_drawn {c : Q → Bool} {p : Prog (Q ⊕ X) (Two R fun _ => Key) β} :
    ∀ {n}, Law.Calls c (p.via drawing) n → Law.Calls (Sum.elim c fun _ => false) p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask x k ih =>
    rcases x with x | x
    · exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact fun h => ⟨Nat.zero_le _, fun r => ih r (h r (by simp [unif]))⟩
theorem calls_union {a b : Q → Bool} {p : Prog Q R β} : ∀ {n m}, Law.Calls a p n → Law.Calls b p m →
    Law.Calls (fun x => a x || b x) p (n + m) := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun h h' v m => ih v (h v m) (h' v m)
  | ask x k ih =>
    intro n m h h'
    have u := h.1; have v := h'.1
    have w : (a x || b x).toNat ≤ (a x).toNat + (b x).toNat := by cases a x <;> cases b x <;> decide
    exact ⟨w.trans (add_le_add u v), fun r => Law.calls_mono (ih r (h.2 r) (h'.2 r)) (by dsimp only; omega)⟩
theorem passing_left (S : Layer I R β I' R' β') (A : I → Prog (Q ⊕ X) (Two R fun _ => Key) β) {c : Q' → Bool} {n}
    (h : ∀ B i, Law.Calls c (S.run B i) n) (i) : Law.Calls (Sum.elim c fun _ => false) ((passing S).run A i) n :=
  calls_drawn ((passing_via S (fun _ => sample (unif Key)) A i).symm ▸ h _ i)
theorem passing_right (S : Layer I R β I' R' β') {A : I → Prog (Q ⊕ X) (Two R fun _ => Key) β} {d} (h : ∀ i, Law.Calls Sum.isRight (A i) d) (i) :
    Law.Calls Sum.isRight ((passing S).run A i) d := by
  have up {γ : Type} (p : Prog (Q' ⊕ S.Z) (Two R' S.V) γ) (u : (y : Q' ⊕ S.Z) → Prog ((Q' ⊕ X) ⊕ S.Z) (Two (Two R' fun _ => Key) S.V) (Two R' S.V y))
      (e : ∀ y, Law.Calls (onBelow Sum.isRight) (u y) 0) : Law.Calls (onBelow Sum.isRight) (p.via u) 0 :=
    calls_via (k := 0) (Out.calls_none p) fun y => e y
  refine calls_aside _ (calls_le (n := 0) (up _ _ ?_) (fun y => calls_le (m := 0) (calls_serveBy (fun x s => ?_) (h y.1) y.2)
    (fun r => up _ _ ?_) le_rfl) (Nat.zero_add d).le)
  · rintro (_ | _) <;> exact calls_call _ le_rfl
  · rcases x with x | x
    · exact up _ _ (by rintro (_ | _) <;> exact calls_call _ le_rfl)
    · exact Law.calls_map.2 (calls_call _ le_rfl)
  · rintro (_ | _) <;> exact calls_call _ le_rfl
end
variable {E : Evaluator} {L : Line} {kem : Kem} {Z : Type} {γ : Key → kem.CT → Z → Key} (F : Prims E L (kem.showing γ).CT) (C : Finset (Seat L))
  (B : Caller L γ)
attribute [local irreducible] Law.Calls rings vault
theorem kems_sends (back) (d : Option (Seat L)) {n} (h : ∀ x, Law.Calls (Sum.elim (sendTo C d) fun _ => false) (B x) n) (ek) :
    Law.Calls (KemCall.encTo d) ((toKems F C back).run B ek) n := by
  unfold Layer.run toKems
  refine calls_aside _ (calls_le (n := 0) (Law.calls_map.2 (calls_closed _ _)) (fun y => calls_le (m := 0)
    (calls_serveBy (fun x s => ?_) (h y.1) y.2) (fun _ => calls_pure _) le_rfl) (Nat.zero_add n).le)
  rcases x with x | ⟨e, c, z⟩
  · exact Law.calls_map.2 (vault_sends (kem := kem.showing γ) F C d s.1.1 x s.2)
  · exact Law.calls_map.2 (calls_ite (calls_pure _) (calls_call _ le_rfl))
theorem kems_decs (back) {n} (h : ∀ x, Law.Calls (Sum.elim (sendFrom C) fun _ => true) (B x) n) (ek) :
    Law.Calls KemCall.isDec ((toKems F C back).run B ek) n := by
  unfold Layer.run toKems
  refine calls_aside _ (Law.calls_bind.2 (Law.spends_map.2 (Law.spends_of_calls (k := 0) (calls_closed _ _) (Nat.zero_le _) fun k m hm => ?_)))
  have none : filled C (Vault.start (kem := kem.showing γ) C (if back then 4 else 3) k.2) = ∅ :=
    Set.eq_empty_of_forall_notMem fun z m => by simp [filled, Vault.start] at m
  refine Law.calls_bind.2 ((calls_budget' (fun s : _ × Vault L kem.CT => (filled C s.2).ncard) (fun s => (filled C s.2).Finite)
    (Sum.elim (sendFrom C) fun _ => true) (fun x s i => ?_) _ _ n m ?_ (h _) ?_).imp fun _ _ _ => calls_pure _)
  · rcases x with x | ⟨e, c, z⟩
    · exact Law.spends_map.2 (vault_decs (kem := kem.showing γ) F C s.1.1 x s.2 i)
    · exact Law.spends_map.2 (Law.spends_of_calls (k := 1) (calls_ite (calls_pure _) (calls_one _)) (Nat.le_add_left ..)
        fun _ _ hm => ⟨i, by simpa using hm⟩)
  · exact none ▸ Set.finite_empty
  · dsimp only; rw [none, Set.ncard_empty, zero_add]; simpa using hm
theorem few_of {d} (side : ∀ x, Law.Calls Sum.isRight (B x) d) (sends : ∀ (e : Option (Seat L)) (w : StoreCall L kem.CT → Bool),
    (∀ i a, (w (i, a)).toNat ≤ (isSendTo (E := E) e (.key a)).toNat) → ∀ x, Law.Calls (Sum.elim w fun _ => false) (B x) (perRequest e * 2 ^ 32)) :
    Few F C B d := fun back x => by
  refine ⟨(calls_congr (c' := KemCall.encTo none) fun y => by cases y <;> rfl).2 (Law.calls_mono
      (kems_sends F C B back none (sends none _ (sendTo_le (kem := kem) C _)) x) (by norm_num [perRequest])),
    (calls_congr (c' := KemCall.isDec) fun y => by cases y <;> rfl).2 (Law.calls_mono (kems_decs F C B back (n := 255 * 2 ^ 32 + d)
      (fun y => ?_) x) (by omega)), fun s => ?_⟩
  · refine (calls_congr fun z => ?_).1 (calls_union (sends none (sendFrom C) (fun i a => ?_) y) (side y))
    · cases z <;> simp
    · cases a <;> simp [sendFrom, isSendTo]; exact Bool.toNat_le _
  refine (calls_congr (c' := KemCall.encTo (some s)) fun y => ?_).2 (kems_sends F C B back (some s) (fun y => ?_) x)
  · cases y
    · simp only [KemCall.encTo, KemCall.toward, Option.all_some]; exact decide_eq_decide.2 eq_comm
    · rfl
  by_cases c : s ∈ C
  · refine (calls_congr (c' := fun _ => false) ?_).2 (Law.calls_mono (Out.calls_none _) (Nat.zero_le _))
    rintro (⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ | _) <;> simp [sendTo]
    rintro rfl _; exact c
  · refine Law.calls_mono (sends (some s) _ (sendTo_le (kem := kem) C _) y) ?_
    by_cases m : s.2.val < L.n s.1 <;> simp [perRequest, Member, most, m, c]
attribute [local irreducible] Layer.run in
theorem counts : Counts := fun _ _ _ _ _ F C _ => by
  refine ⟨fun A h => few_of F C _ (passing_right _ fun _ => h _) fun e w hw => passing_left _ _ fun B i => ?_,
    fun n A h => few_of F C _ (passing_right _ fun _ => h _) fun e w hw => passing_left _ _ fun B i => ?_⟩
  · exact AfterKeygen.caller_sends F C B e w hw i
  · have s : (Strong.Generated.onReal F C n).stores.run B = Strong.Generated.caller F C ((Strong.Generated.front F n).run B) := composes ..
    rw [s]
    exact Strong.Generated.caller_sends F C _ e w hw i
end Graupel.Reshare.Joins.Sides
