import Sylvanite.Spec.BytesKey
import Sylvanite.Proof.Math.Protocol.Bytes.Strings
import Sylvanite.Proof.Math.Protocol.Bytes.KidClient
import Sylvanite.Proof.Math.Protocol.Client.KeySound
/-!
Key validation over strings: `proved` checks a key up to its key id, `proved_le` bounds the chance that an accepted
key has no good witness (`NoWit`), and the lift of `checkKey` is expressed through `proved`.
-/
open PMF ENNReal
namespace Sylvanite.Seeding
open Suite Bridge _root_.Sylvanite.Comp Privacy
variable {S : Suite} {Z : Seeding S} {Good : S.P.PkWit → Prop} {cpk cvk : ℕ}

/-- Validation up to the key id: the expanded matrix if the proof is accepted. -/
noncomputable def proved (pk : PubKey S.H) (π : S.pk.Proof) : S.M (Option S.P.MatA) := do
  let some M := S.H.toA (← hash (.expA pk.seed)) | .pure none
  (fun b => if b then some M else none) <$> liftPk (S.pk.verify pk M π)

def NoWit (Good : S.P.PkWit → Prop) (pk : PubKey S.H) (o : Option S.P.MatA) : Prop :=
  ∃ M, o = some M ∧ ¬ ∃ w : S.P.PkWit, w.Encrypts ⟨pk.mat, M⟩ ∧ Good w

theorem fixA_liftPk {α} (g) (c : Comp S.pk.Q S.pk.R α) : (liftPk c).subst (fixA g) = liftPk c := by
  rw [liftPk, subst_subst]; rfl

theorem proved_le (hc : S.pk.Costs cpk cvk) {ext εpk} (hx : S.pk.Extracts (S.RelPk Good) ext εpk)
    {τ} (key : τ → PubKey S.H × S.pk.Proof) {B : S.M τ} {T : ℕ} (hB : B.QBound T) :
    Pr ((B >>= fun k => (k, ·) <$> proved (key k).1 (key k).2).run S.rom S.noLogs)
      (fun o => NoWit Good (key o.1.1).1 o.1.2) ≤ εpk (T + cvk) := by
  refine (Pr_map _ Prod.fst fun o : τ × Option S.P.MatA =>
    NoWit Good (key o.1).1 o.2).symm.trans_le ?_
  rw [eager_expA]
  refine Pr_bind_le _ _ _ fun g _ => ?_
  have e : ∀ pk π, (proved pk π).subst (fixA g) = (S.H.toA (g pk.seed)).elim (.pure none)
      fun M => (fun b => if b then some M else none) <$> liftPk (S.pk.verify pk M π) := by
    intro pk π
    simp only [proved, subst_bind]
    show Comp.subst _ _ = _
    cases S.H.toA (g pk.seed)
    · rfl
    · simp only [subst_map, fixA_liftPk, Option.elim]
  simp only [subst_bind, subst_map, e]
  have hB' : (B.subst (fixA g)).Cost (Client.wPk S) T :=
    Cost.subst (w := fun _ => 1) (fun q => by
      unfold fixA; split
      exacts [.pure _ _, (Cost.ask _).mono (Client.w_le_one.2.2 _)]) hB
  have h := hx (fun pk => (S.H.toA (g pk.seed)).getD 0) _ _ _ (Client.toPk_bound
    (hB'.bind (f := fun k => (k, ·) <$> (S.H.toA (g (key k).1.seed)).elim (.pure none) fun M =>
      (fun b => if b then some M else none) <$> liftPk (S.pk.verify (key k).1 M (key k).2))
      (m := cvk) fun k => Cost.map (by
        cases S.H.toA (g (key k).1.seed)
        · exact .pure _ _
        · exact ((Client.liftPk_cost (a := 1) (fun _ => le_rfl) (hc.verify ..)).mono
            (by omega)).map _) _) [] [])
  rw [Client.run_toPk _ S.noLogs, Pr_map] at h
  rw [Pr_map]
  refine le_trans (Pr_mono _ ?_) h
  rintro o ho ⟨M, e, hn⟩
  simp only [run_bind, run_map, mem_support_bind_iff, mem_support_map_iff] at ho
  obtain ⟨k, -, a, ha, rfl⟩ := ho
  cases hM : S.H.toA (g (key k.1).1.seed) with
  | none => simp [hM] at ha; simp [ha] at e
  | some M' =>
    simp only [hM, Option.elim, run_map, Client.run_liftPk, mem_support_map_iff] at ha
    obtain ⟨_, ⟨⟨b, p⟩, hb, rfl⟩, rfl⟩ := ha
    have hv := evalLog_of_run _ (hc.det ..) _ _ hb
    cases b
    · simp at e
    · obtain rfl : M' = M := by simpa using e
      exact ⟨_, List.suffix_refl _, (key k.1).1, (key k.1).2, by simpa [hM] using hv,
        fun r => hn ⟨_, by simpa [hM] using r.1, r.2⟩⟩

theorem lift_liftPk {α} (c : Comp S.pk.Q S.pk.R α) : Z.lift (liftPk c) = liftL (liftPk c) := by
  rw [lift, liftL, liftPk, subst_subst, subst_subst]; rfl

theorem lift_proved (pk π) : Z.lift (proved pk π) = liftL (proved pk π) := by
  simp only [proved, lift, liftL, subst_bind]
  congr 1; funext r
  cases S.H.toA r
  · rfl
  · simp only [subst_map]; exact congrArg _ (lift_liftPk _)

theorem lift_checkKey (pk π) : Z.lift (S.checkKey pk π) = liftL (proved pk π) >>= fun o =>
    o.elim (.pure none) fun M => (fun κ => some ⟨κ, ⟨pk.mat, M⟩⟩) <$> Z.base (.inl (.kid pk π)) := by
  rw [← lift_proved]
  simp only [proved, checkKey, checkKeyWith, lift, subst_bind, bind_assoc]
  congr 1; funext r
  cases S.H.toA r
  · rfl
  · simp only [subst_map, subst_bind, bind_map_left]
    congr 1; funext b
    cases b <;> rfl

end Sylvanite.Seeding
