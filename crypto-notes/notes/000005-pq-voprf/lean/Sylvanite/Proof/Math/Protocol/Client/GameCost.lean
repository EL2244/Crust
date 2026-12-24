import Sylvanite.Proof.Math.Protocol.Client.GameMid
import Sylvanite.Proof.Math.Protocol.Client.GameBad
/-! Query counts of the client games, and the probability of bad tables. -/
open PMF ENNReal
namespace Sylvanite.Client
open Sylvanite.Comp hiding pure bind
open Privacy Suite
variable {S : Suite} {α : Type}

section
variable {w : S.Q → ℕ} {a : ℕ} (ha : ∀ q, w (.inl q) ≤ a)
include ha

theorem hash_le (q : S.HQ) : (hash q).Cost w a := (hash_cost w q).mono (ha q)

theorem checkKeyG_cost {n} (G : S.H.Seed → Option S.P.MatA) (pk π)
    (hv : ∀ A, (liftPk (S.pk.verify pk A π)).Cost w n) : (S.checkKeyG G pk π).Cost w (n + a) := by
  unfold checkKeyG
  cases G pk.seed with
  | none => exact Cost.pure _ _
  | some A =>
    refine (hv A).bind fun b => ?_
    cases b
    · exact Cost.pure _ _
    · exact (hash_le ha _).bind (m := 0) fun _ => Cost.pure _ _

theorem points_cost (kid tag inputs) : (points (S := S) kid tag inputs).Cost w (S.P.nMain * a) :=
  forFin_cost fun _ => (hash_le ha _).map _

theorem finalize_cost (st resp) : (S.finalize st resp).Cost w (a + S.P.nMain * a) := by
  refine Cost.bind (c := S.accept st resp) ?_ fun b => ?_
  · unfold accept
    split_ifs
    · exact Cost.pure _ _
    · exact Cost.pure _ _
    · exact (hash_le ha _).bind (m := 0) fun _ => Cost.pure _ _
  · cases b
    · exact Cost.pure _ _
    · rw [if_pos rfl]
      refine Cost.map (forFin_cost fun _ => ?_) _
      exact hash_le ha _

theorem finishWith_cost (Good st sel resp) :
    (finishWith (S := S) Good st sel resp).Cost w (a + S.P.nMain * (a + a)) := by
  refine Cost.bind (c := acceptWith st sel resp) ?_ fun b => ?_
  · unfold acceptWith
    split_ifs
    · exact Cost.pure _ _
    · exact Cost.pure _ _
    · exact (hash_le ha _).bind (m := 0) fun _ => Cost.pure _ _
  · cases b
    · exact Cost.pure _ _
    · rw [if_pos rfl]
      refine Cost.map (forFin_cost fun _ => ?_) _
      exact (hash_le ha _).bind fun _ => hash_le ha _

theorem mid_cost {n} (hw : ∀ q, w q ≤ 1)
    (hv : ∀ pk A π, (liftPk (S.pk.verify pk A π)).Cost w n) (X Good G pre) (q : S.CQ) (s) :
    (midOracle X Good G pre q s).Cost w
      (q.wH + (n + (2 + S.P.nMain) * a) * q.wS + (1 + 2 * S.P.nMain) * a * q.wF) := by
  cases q with
  | hash q => exact (inCl_cost ((Cost.ask q).mono (by simpa [CQ.wH, CQ.wS, CQ.wF] using hw q)) _).map _
  | start pk π tag inputs =>
    refine (inCl_cost (checkKeyG_cost ha G pk π (hv pk · π)) _).bind'
      (m := a + S.P.nMain * a) ?_ (by simp only [CQ.wH, CQ.wS, CQ.wF]; ring_nf; omega)
    rintro ⟨_ | ck, b⟩
    · exact Cost.pure _ _
    · refine ((hash_le ha _).map _).bind ?_
      rintro (_ | h)
      · exact Cost.pure _ _
      · refine Cost.bind (m := 0) ?_ fun _ => ?_
        · cases pre
          · exact Cost.pure _ _
          · exact points_cost ha _ _ _
        · exact (Cost.coin _ 0).bind fun _ => (Cost.coin _ 0).bind (m := 0) fun _ => Cost.pure _ _
  | finish i resp =>
    simp only [midOracle]
    split
    · exact ((inCl_cost (finishWith_cost ha _ _ _ _) _).map _).mono
        (by simp only [CQ.wH, CQ.wS, CQ.wF]; ring_nf; omega)
    · exact Cost.pure _ _
end

theorem liftPk_zero {w : S.Q → ℕ} (hw : ∀ q, w (.inr (.inr q)) = 0)
    (c : Comp S.pk.Q S.pk.R α) : (liftPk c).Cost w 0 :=
  Cost.subst (fun q => (Cost.ask _).mono (hw q).le) (Cost.zero c)

theorem wCl_inl (q : S.HQ) : wCl S (.inl q) ≤ 0 := le_rfl

theorem hash_cl (q : S.HQ) : (hash q).Cost (wCl S) 0 := hash_le wCl_inl q
theorem checkKeyG_cl (G : S.H.Seed → Option S.P.MatA) (pk π) :
    (S.checkKeyG G pk π).Cost (wCl S) 0 :=
  checkKeyG_cost wCl_inl G pk π fun _ => liftPk_zero (fun _ => rfl) _
theorem points_cl (kid tag inputs) : (points (S := S) kid tag inputs).Cost (wCl S) 0 :=
  points_cost wCl_inl _ _ _
theorem finalize_cl (st resp) : (S.finalize st resp).Cost (wCl S) 0 := finalize_cost wCl_inl _ _
theorem retryN_cost {Q R} {w : Q → ℕ} {a : ℕ} {c : Comp Q R (Option α)} (hc : c.Cost w a) (n : ℕ) :
    (retryN c n).Cost w (n * a) := by
  induction n with
  | zero => exact Cost.pure _ _
  | succ n ih =>
    refine hc.bind' (m := n * a) (fun o => ?_) (by ring_nf; omega)
    cases o
    · exact ih.map _
    · exact Cost.pure _ _

theorem blindAttempt_bound {cp cv} (hc : S.cl.Costs cp cv) (ck tag inputs h x) :
    (S.blindAttempt ck tag inputs h x).QBound cp := by
  refine (Cost.coin _ 0).bind' (m := cp) (fun sel => ?_) (by omega)
  refine (Cost.coin _ 0).bind' (m := cp) ?_ (by omega)
  rintro (_ | c)
  · exact Cost.pure _ _
  · refine (hc.prove _ _ _ _).bind (m := 0) ?_
    rintro (_ | π)
    · exact Cost.pure _ _
    · dsimp only; split_ifs <;> exact Cost.pure _ _

theorem blindN_cl {cp cv} (hc : S.cl.Costs cp cv) (ck tag inputs) :
    (S.blindN ck tag inputs).Cost (wCl S) (S.P.blindTries * cp) := by
  refine (hash_cl _).bind' (m := S.P.blindTries * cp) (fun r => ?_) (by omega)
  cases S.H.toH r with
  | none => exact Cost.pure _ _
  | some h =>
    refine (points_cl _ _ _).bind' (m := S.P.blindTries * cp) (fun x => ?_) (by omega)
    split_ifs
    · exact Cost.pure _ _
    · simpa using liftCl_cost (w := wCl S) (a := 1) (fun _ => le_rfl)
        (retryN_cost (blindAttempt_bound hc ck tag inputs h x) _)

theorem w_le_one : (∀ q, wP S q ≤ 1) ∧ (∀ q, wCl S q ≤ 1) ∧ ∀ q, wPk S q ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro (q | q | q) <;> simp [wP, wCl, wPk]

theorem real_cost {cp cv} (hc : S.cl.Costs cp cv) (G) (q : S.CQ) (s) :
    (S.clientOracle G q s).Cost (wCl S) (q.wH + S.P.blindTries * cp * q.wS) := by
  cases q with
  | hash q =>
    exact ((Cost.ask q).mono (by simpa [CQ.wH, CQ.wS] using w_le_one.2.1 q)).map _
  | start pk π tag inputs =>
    refine (checkKeyG_cl G pk π).bind' (m := S.P.blindTries * cp) ?_ (by simp [CQ.wH, CQ.wS])
    rintro (_ | ck)
    · exact Cost.pure _ _
    · exact (blindN_cl hc _ _ _).bind (m := 0) fun _ => Cost.pure _ _
  | finish i resp =>
    simp only [clientOracle]
    split
    · exact ((finalize_cl _ _).map _).mono (Nat.zero_le _)
    · exact Cost.pure _ _

theorem mem_run_hash {q : S.HQ} {L : S.Logs} {o} (ho : o ∈ ((hash q).run S.rom L).support) :
    o.2.1.get q = some o.1 ∧ o.2.2 = L.2 := by
  rw [run_hash, mem_support_map_iff] at ho
  obtain ⟨a, ha, rfl⟩ := ho
  exact ⟨ro_get _ ha, rfl⟩

theorem checkKeyG_support {cp cv} (hc : S.pk.Costs cp cv) {G : S.H.Seed → Option S.P.MatA}
    {pk π L o ck} (ho : o ∈ ((S.checkKeyG G pk π).run S.rom L).support) (e : o.1 = some ck) :
    ∃ A, G pk.seed = some A ∧ ck.K = ⟨pk.mat, A⟩ ∧
      (⟨.kid pk π, ck.kid⟩ : Σ q, S.HR q) ∈ o.2.1 ∧
      Log.evalLog o.2.2.2 (S.pk.verify pk A π) = some true := by
  unfold checkKeyG at ho
  cases hG : G pk.seed with
  | none => simp [hG] at ho; simp [ho] at e
  | some A =>
    simp only [hG, Option.elim, checkKeyWith, run_bind, run_liftPk, mem_support_bind_iff,
      mem_support_map_iff] at ho
    obtain ⟨_, ⟨⟨b, p⟩, hb, rfl⟩, ho⟩ := ho
    have hv := evalLog_of_run _ (hc.det pk A π) _ _ hb
    cases b
    · simp at ho; simp [ho] at e
    · simp only [if_true, run_bind, mem_support_bind_iff] at ho
      obtain ⟨k, hk, ho⟩ := ho
      obtain ⟨h1, h2⟩ := mem_run_hash hk
      simp at ho; subst ho
      cases e
      exact ⟨A, rfl, rfl, Log.mem_of_get h1, by rw [h2]; exact hv⟩

theorem forFin_support {n} {c : Fin n → S.M α} {P : Fin n → α → S.Logs → Prop}
    (mono : ∀ i a L L', Grows L L' → P i a L → P i a L')
    (hc : ∀ i L, ∀ o ∈ ((c i).run S.rom L).support, P i o.1 o.2) (L : S.Logs) :
    ∀ o ∈ ((forFin c).run S.rom L).support, ∀ i, P i (o.1 i) o.2 := by
  induction n generalizing L with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro o ho i
    simp only [forFin, run_bind, mem_support_bind_iff] at ho
    obtain ⟨a, ha, r, hr, ho⟩ := ho
    simp at ho; subst ho
    refine Fin.cases ?_ (fun j => ?_) i
    · exact mono _ _ _ _ (run_grows _ _ r hr) (hc 0 L a ha)
    · exact ih (fun i => mono i.succ) (fun i => hc i.succ) _ r hr j

theorem points_support {kid tag} {inputs : S.Inputs} {L o}
    (ho : o ∈ ((points kid tag inputs).run S.rom L).support) (i) :
    ∃ r, o.2.1.get (.h1 kid tag (inputs i)) = some r ∧ o.1 i = S.H.toX r :=
  forFin_support
    (P := fun i x L => ∃ r, L.1.get (.h1 kid tag (inputs i)) = some r ∧ x = S.H.toX r)
    (fun _ _ _ _ g ⟨r, h, e⟩ => ⟨r, g.2.1 _ _ h, e⟩)
    (fun i L o ho => by
      rw [run_map, mem_support_map_iff] at ho
      obtain ⟨a, ha, rfl⟩ := ho
      exact ⟨a.1, (mem_run_hash ha).1, rfl⟩) L o ho i

section
variable {env : Comp S.CQ S.CR α} {qH qS qF : ℕ} (hH : env.Cost CQ.wH qH)
  (hS : env.Cost CQ.wS qS) (hF : env.Cost CQ.wF qF)
  (X : S.cl.Sim) (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA) (pre : Bool)
include hH hS hF

theorem midGame_wP : (midGame X Good G pre env).Cost (wP S)
    (qH + qS * (2 + S.P.nMain) + qF * (1 + 2 * S.P.nMain)) :=
  (Cost.sim (mid_cost (a := 1) (fun _ => le_rfl) w_le_one.1
    (fun _ _ _ => liftPk_zero (fun _ => rfl) _) X Good G pre)
    ((hH.add (hS.smul _)).add (hF.smul _)) _).mono (by ring_nf; omega)

theorem midGame_wPk {cpk cvk} (hc : S.pk.Costs cpk cvk) :
    (midGame X Good G pre env).Cost (wPk S) (qH + qS * cvk) :=
  (Cost.sim (mid_cost (a := 0) (fun _ => le_rfl) w_le_one.2.2
    (fun pk A π => liftPk_cost (a := 1) (fun _ => le_rfl) (hc.verify pk A π)) X Good G pre)
    ((hH.add (hS.smul _)).add (hF.smul _)) _).mono (by ring_nf; omega)

theorem badPk_le {cpk cvk} (hc : S.pk.Costs cpk cvk) {ext εpk}
    (hx : S.pk.Extracts (S.RelPk Good) ext εpk) :
    Pr ((midGame X Good G pre env).run S.rom S.noLogs) (fun o => BadPk Good G o.2.2.2)
      ≤ εpk (qH + qS * cvk) := by
  refine le_trans ?_ (hx (fun pk => (G pk.seed).getD 0) _ _ _
    (toPk_bound (midGame_wPk hH hS hF X Good G pre hc) [] []))
  rw [run_toPk _ S.noLogs, Pr_map]
  exact Pr_mono _ fun o _ ⟨L, hL, pk, π, hv, hn⟩ => ⟨L, hL, pk, π, hv, fun h => hn ⟨_, h⟩⟩

theorem badH_mid_le {ε₁ εT} (hs : S.H.Spread ε₁ εT) {T : ℕ}
    (hT : qH + qS * (2 + S.P.nMain) + qF * (1 + 2 * S.P.nMain) ≤ T) :
    Pr ((midGame X Good G pre env).run S.rom S.noLogs) (fun o => S.BadH (keyG Good G) o.2.1)
      ≤ T * (T / Fintype.card S.H.Kid + 3 * ε₁ + T * εT) := by
  refine le_trans ?_ (badH_le (kf := keyG Good G) hs _
    (toH_bound ((midGame_wP hH hS hF X Good G pre).mono hT) ([], [])))
  rw [run_toH _ S.noLogs, Pr_map]
end

end Sylvanite.Client
