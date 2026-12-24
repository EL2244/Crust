import Sylvanite.Spec.Math.Quantum.KeyGenEmb
import Sylvanite.Proof.Math.Quantum.LocalInst
import Sylvanite.Proof.Math.Protocol.Bytes.KidOmu
import Sylvanite.Proof.Math.Quantum.Seeds
/-!
After KeyGen, the two-level key id is the typed key id: an adversary keeps the extra hashes in a
table of its own, in which the id of the key is entered.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Seeding
open Sylvanite.Comp hiding pure
open Privacy Suite Quantum Final
variable {S : Suite} (Z : Seeding S) (Bq A : Type) {α : Type}

variable {Z Bq A}

theorem keyEmb_dec {q : S.Q} (h : wKid q = 0) :
    (Z.keyEmb Bq A).dec (.inr (.inl q)) = some ⟨q, .refl _⟩ := by
  rcases q with q | q
  · cases q <;> first | rfl | cases h
  · rfl

theorem base_quiet {q : S.Q} (h : wKid q = 0) : Z.base q = ask (Q := Z.Q) (R := Z.R) (.inl q) :=
  base_of (by rintro pk π rfl; cases h)

theorem eval_quiet {c : S.M α} (h : c.Cost wKid 0) (H₁ H) :
    (liftR (Z.lift c)).eval ((Z.keyEmb Bq A).join H₁ H) = c.eval H₁ := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg _ (funext fun b => ih b (h.of_sample b))
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    have e : (Z.keyEmb Bq A).join H₁ H (.inr (.inl q)) = H₁ q := by
      simp only [Emb.join, keyEmb_dec (Nat.le_zero.1 h1)]; rfl
    simp only [lift, subst_query, base_quiet (Nat.le_zero.1 h1)]
    change eval _ (liftR (Z.lift (k ((Z.keyEmb Bq A).join H₁ H (.inr (.inl q)))))) = _
    rw [e]; exact ih _ ((h2 _).mono (by omega))

variable [DecidableEq (Bq ⊕ Z.Q)] [∀ q, Fintype (Z.BR Bq A q)] [∀ q, Nonempty (Z.BR Bq A q)]

/-- The tables before the key id is hashed. -/
def Before (L : Log (Bq ⊕ Z.Q) (Z.BR Bq A)) (L₁ : Log S.Q S.R) : Prop :=
  (Z.keyEmb Bq A).Joined L₁ [] L ∧ ∀ pk π, L₁.get (.inl (.kid pk π)) = none

theorem lift_quiet {c : S.M α} (h : c.Cost wKid 0) {L L₁} (hL : Before (Z := Z) (A := A) L L₁) :
    Lift (fun o o' => o.1 = o'.1 ∧ Before o.2 o'.2) 0
      ((liftR (Z.lift c)).run (ro (unif (Z.BR Bq A))) L) (c.run (ro (unif S.R)) L₁) := by
  induction c generalizing L L₁ with
  | pure a => exact .pure ⟨rfl, hL⟩
  | sample p k ih => exact Lift.bind_same _ fun b _ => ih b (h.of_sample b) hL
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    have h0 := Nat.le_zero.1 h1
    simp only [lift, subst_query, base_quiet h0]
    change Lift _ 0 ((ro (unif (Z.BR Bq A)) (.inr (.inl q)) L).bind fun o =>
      (liftR (Z.lift (k o.1))).run _ o.2) ((ro (unif S.R) q L₁).bind _)
    have g := lift_ro (unif (Z.BR Bq A)) (unif S.R) (q := .inr (.inl q)) (q' := q) id
      ((PMF.map_id _).trans (by unfold unif; congr 1; exact Subsingleton.elim _ _)) (L := L) (L' := L₁)
      (by have := hL.1 (.inr (.inl q)); rw [keyEmb_dec h0] at this; simpa using this)
    refine (g.bind (δ := 0) ?_).mono (fun _ _ x => x) (by simp)
    rintro ⟨r, M⟩ - ⟨r', M'⟩ - ⟨e, ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩⟩ <;> dsimp only [id] at e e1 e2 <;>
      subst e e1 e2
    · exact ih r ((h2 _).mono (by omega)) hL
    refine ih r ((h2 _).mono (by omega)) ⟨fun x => ?_, fun pk π => ?_⟩
    · by_cases ex : x = .inr (.inl q)
      · subst ex; rw [keyEmb_dec h0]; simp
      · rw [Log.get_cons_ne ex, hL.1 x]
        cases e : (Z.keyEmb Bq A).dec x with
        | none => rfl
        | some b =>
          have : b.1 ≠ q := fun hb => ex ((Z.keyEmb Bq A).inj _ _ _ _ e (keyEmb_dec h0) hb)
          simp [Log.get_cons_ne this]
    · rw [Log.get_cons_ne (by rintro rfl; cases h0)]; exact hL.2 pk π

/-- How the tables are related when KeyGen returns. -/
def Keyed' (o : Option S.ServerKey × Log (Bq ⊕ Z.Q) (Z.BR Bq A))
    (o' : (Option S.ServerKey × Log S.Q S.R) × Z.Sd × Z.Sd) : Prop :=
  o.1 = o'.1.1 ∧ match o.1 with
    | none => Before o.2 o'.1.2
    | some sk => (Z.keyEmb Bq A).Joined o'.1.2 (kidTab sk.pk sk.π sk.kid o'.2) o.2

theorem lift_kid (pk π) (f : S.H.Kid → S.ServerKey) (hf : ∀ k, (f k).pk = pk ∧ (f k).π = π ∧ (f k).kid = k)
    {L L₁} (hL : Before (Z := Z) (A := A) L L₁) :
    Lift Keyed' 0 ((liftR (Z.lift (hash (.kid pk π) >>= fun k => pure (some (f k))))).run
        (ro (unif (Z.BR Bq A))) L)
      (((hash (.kid pk π) >>= fun k => pure (some (f k))).run (ro (unif S.R)) L₁).bind fun o =>
        Z.twoSd.map (o, ·)) := by
  have n : ∀ x, L.get (.inr (.inr x)) = none := fun x => hL.1 _
  have u : ∀ x, unif (Z.BR Bq A) (.inr (.inr x)) = unif Z.XR x := fun x => by
    unfold unif; congr 1; exact Subsingleton.elim _ _
  have e1 : (liftR (Z.lift (hash (.kid pk π) >>= fun k => pure (some (f k))))).run
      (ro (unif (Z.BR Bq A))) L = Z.twoSd.bind fun d => (PMF.uniformOfFintype S.H.Kid).map fun k =>
        (some (f k), kidTab pk π k d ++ L) := by
    change (ro _ (.inr (.inr (.kid1 pk))) L).bind (fun o => (ro _ (.inr (.inr (.kid2 π))) o.2).bind
      fun o' => (ro (unif (Z.BR Bq A)) (.inr (.inr (.kid0 o.1 o'.1))) o'.2).bind fun k =>
        PMF.pure (some (f k.1), k.2)) = _
    rw [ro_of_none _ (n _), u, PMF.bind_map, PMF.bind_bind]
    congr 1; funext d
    dsimp only [Function.comp]
    rw [ro_of_none _ ((Log.get_cons_ne (by simp) _ _).trans (n _)), u, PMF.bind_map, PMF.bind_map]
    congr 1; funext d'
    dsimp only [Function.comp]
    rw [ro_of_none _ ((Log.get_cons_ne (by simp) _ _).trans
      ((Log.get_cons_ne (by simp) _ _).trans (n _))), u, PMF.bind_map]
    rfl
  have e2 : (((hash (.kid pk π) >>= fun k => pure (some (f k))).run (ro (unif S.R)) L₁).bind fun o =>
      Z.twoSd.map (o, ·)) = Z.twoSd.bind fun d => (PMF.uniformOfFintype S.H.Kid).map fun k =>
        ((some (f k), ⟨.inl (.kid pk π), k⟩ :: L₁), d) := by
    change ((ro (unif S.R) (.inl (.kid pk π)) L₁).bind fun k => PMF.pure (some (f k.1), k.2)).bind _ = _
    rw [ro_of_none _ (hL.2 pk π), PMF.bind_map, PMF.bind_bind]
    simp only [Function.comp_def, PMF.pure_bind]
    exact PMF.bind_comm _ _ _
  rw [e1, e2]
  refine Lift.bind_same _ fun d _ => .of_map _ _ _ fun k _ => ⟨rfl, fun x => ?_⟩
  obtain ⟨a, b, c⟩ := hf k
  simp only [a, b, c]
  have := hL.1 x
  rw [show Log.get (kidTab pk π k d ++ L) x = (Log.get (kidTab pk π k d) x).or (L.get x) from
    List.dlookup_append _ _ _, this]
  cases e : (Z.keyEmb Bq A).dec x with
  | none => simp
  | some y =>
    have hx : Log.get (kidTab (A := A) pk π k d) x = none := by
      rcases x with x | x | x
      · cases e
      · simp [kidTab, Log.get]
      · cases e
    have hy : y.1 ≠ .inl (.kid pk π) := by
      rintro hy
      rcases x with x | (x | x) | x <;> (try cases x) <;> cases e <;> cases hy
    simp [hx, Log.get_cons_ne hy]

variable (Z Bq A) in
/-- The program may stand for KeyGen in the coupling. -/
def KG (c : S.M (Option S.ServerKey)) : Prop :=
  ∀ (L : Log (Bq ⊕ Z.Q) (Z.BR Bq A)) L₁, Before L L₁ → Lift Keyed' 0
    ((liftR (Z.lift c)).run (ro (unif (Z.BR Bq A))) L)
    ((c.run (ro (unif S.R)) L₁).bind fun o => Z.twoSd.map (o, ·))

theorem KG.fail : Z.KG Bq A (pure none) := fun L L₁ hL => by
  change Lift _ 0 (PMF.pure (none, L)) ((PMF.pure (none, L₁)).bind _)
  rw [PMF.pure_bind]
  exact Lift.of_forall fun a ha b hb => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    exact ⟨rfl, hL⟩

theorem KG.bind {c : S.M α} (h : c.Cost wKid 0) {k : α → S.M (Option S.ServerKey)}
    (hk : ∀ a, Z.KG Bq A (k a)) : Z.KG Bq A (c >>= k) := fun L L₁ hL => by
  simp only [lift, liftR, subst_bind, run_bind, PMF.bind_bind]
  refine ((lift_quiet h hL).bind (δ := 0) ?_).mono (fun _ _ x => x) (by simp)
  rintro ⟨a, M⟩ - ⟨_, M'⟩ - ⟨rfl, e⟩
  exact hk a M M' e

theorem KG.attempt : Z.KG Bq A S.keyAttempt := by
  unfold Suite.keyAttempt
  refine .bind (.coin _ 0) fun s => .bind (quiet_hash _ rfl) fun r => ?_
  dsimp only
  split
  · refine .bind (.coin _ 0) fun c => ?_
    split_ifs
    · refine .bind (.coin _ 0) fun m => .bind ((quiet_pk _).mono_weight wKid_le) fun π => ?_
      split
      · rename_i π
        exact fun _ _ hL => lift_kid _ π (fun k => ⟨_, π, k, _, c⟩) (fun _ => ⟨rfl, rfl, rfl⟩) hL
      · exact .fail
    · exact .fail
  · exact .fail

theorem KG.retry (n : ℕ) : Z.KG Bq A (Suite.retry S.keyAttempt n) := by
  induction n with
  | zero => exact .fail
  | succ n ih =>
    intro L L₁ hL f g hf hfg
    simp only [Suite.retry, lift, liftR, subst_bind, run_bind, PMF.bind_bind, ex_bind]
    refine (KG.attempt L L₁ hL _
      (fun o => match o.1.1 with
        | some _ => g o
        | Option.none => Ex (((Suite.retry S.keyAttempt n).run (ro (unif S.R)) o.1.2).bind fun o =>
            Z.twoSd.map (o, ·)) g) (fun _ => ex_le_of_le _ fun a _ => hf a) ?_).trans (le_of_eq ?_)
    · rintro ⟨o, M⟩ ⟨⟨_, M'⟩, d⟩ ⟨rfl, e⟩
      cases o with
      | none => exact (ih _ _ e f g hf hfg).trans (add_zero _).le
      | some a => exact (ex_pure _ _).le.trans (hfg _ _ ⟨rfl, e⟩)
    · rw [ex_bind]
      congr 2; funext ⟨o, M⟩
      cases o with
      | none => simp only [ex_map, ex_const, ex_bind]
      | some a => simp only [pure_def, run_pure, ex_pure, ex_map]

theorem keyed_keyGen :
    Lift Keyed' 0 ((liftR (Z.lift S.keyGen)).run (ro (unif (Z.BR Bq A))) [])
      ((S.keyGen.run (ro (unif S.R)) []).bind fun o => Z.twoSd.map (o, ·)) :=
  KG.retry _ _ _ ⟨(Z.keyEmb Bq A).joined_nil, fun _ _ => rfl⟩

end Sylvanite.Seeding
