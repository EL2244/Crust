import Sylvanite.Spec.Suite
import Sylvanite.Witness.PaidTools
import Sylvanite.Witness.BlindState
import Sylvanite.Witness.ServerLive
import Sylvanite.Proof.Math.Final.SecureSuites
/-! `Paid` and `Misses` for the attackers on the Sylvanite suites. -/
namespace Sylvanite.Witness
open Final Final.Model Final.Scheme Final.Weigh Suite Seeding Bridge Consts Hash Params
open Function (partialInv)
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (setup : (C.suite N).OmuAdv → (C.suite N).Setup)

/-- How the reductions of the claims read a last query. -/
noncomputable abbrev parse₀ := (T.data setup).last.parse

theorem parse_enc (q : (C.seeding N).Q) (h : isH2 (.inr q) = false) (i) :
    parse₀ T setup (T.β.enc ⟨q, i⟩) = none := by
  show (partialInv (h2In C) _).map _ = none
  cases e : partialInv (h2In C) (T.β.enc ⟨q, i⟩) with
  | none => rfl
  | some k => exact absurd (partialInv_some e ▸ T.kindOf_h2In k) (T.kindOf_enc q h i)

theorem parse_h2 (kid : Digest) (t : Consts.Tag P) (x : Short) (F : P.F) :
    parse₀ T setup (h2In C (kid, t.1.1, x.1, encF F)) = some (kref C kid, t.1.1, x.1) := by
  refine (congrArg (Option.map _) (parse_h2In _ ?_)).trans rfl
  have := t.1.2; have := x.2; have := length_encD kid
  simp [h2In, frame, Fips202.length_bytesOfLane]; omega

theorem read_h2 {w : Bytes → ℕ} (kid t x F) : (T.β.read (.inl (.inl (.h2 kid t x F)))).Cost w
    (w (h2In C (kid, t.1.1, x.1, encF F))) := by
  have : ∀ l : List (T.β.I (.inl (.inl (.h2 kid t x F)))), (T.β.readList _ l).Cost w
      (l.length * w (h2In C (kid, t.1.1, x.1, encF F))) := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons i l ih => exact Cost.query' (fun _ => ih.map _) (by
        rw [List.length_cons, Nat.succ_mul, add_comm]; exact le_rfl)
  refine ((this Finset.univ.toList).map _).mono ?_
  have : Fintype.card (T.β.I (.inl (.inl (.h2 kid t x F)))) = 1 :=
    (Fintype.card_congr (Equiv.refl Unit)).trans Fintype.card_unit
  rw [Finset.length_toList, Finset.card_univ, this, one_mul]

/-- Typed calls of H2 under a tag other than `t`. -/
def otherT (t : Bytes) : (C.seeding N).Q → ℕ
  | .inl (.inl (.h2 _ t' ..)) => if t'.1.1 = t then 0 else 1
  | _ => 0

theorem read_last (q) : (T.β.read q).Cost (lastW (parse₀ T setup)) (wz _ 0 1 q) := by
  rcases q with ((_ | _ | _ | _ | _ | _) | _) | _
  case inl.inl.h2 => exact (read_h2 T ..).mono (by unfold lastW; split_ifs <;> simp [wz])
  all_goals exact cost_read _ fun i => by rw [lastW, parse_enc T setup _ rfl]; rfl

theorem read_other (t q) : (T.β.read q).Cost (otherW (parse₀ T setup) t) (otherT t q) := by
  rcases q with ((_ | _ | _ | _ | _ | _) | _) | _
  case inl.inl.h2 =>
    exact (read_h2 T ..).mono (by
      erw [otherW, parse_h2]; rw [otherT]; split_ifs <;> simp_all)
  all_goals exact cost_read _ fun i => by rw [otherW, parse_enc T setup _ rfl]; rfl

variable {T setup} in
theorem lower_cost {α} {c : (C.seeding N).M α} {w : Bytes → ℕ} {v n}
    (hw : ∀ q, (T.β.read q).Cost w (v q)) (h : c.Cost v n) :
    ((liftR c : Comp (TQ C N) (TR C N) α).subst T.β.lower).Cost w n := by
  rw [liftR, subst_subst]
  exact Cost.subst (fun q => by erw [subst_ask]; exact hw q) h

theorem validate_quiet (pk r) :
    ((T.data setup).spec.validate pk r).Cost (lastW (parse₀ T setup)) 0 := by
  show (subst _ (_ <$> _)).Cost _ _
  erw [subst_map]
  exact ((lower_cost (read_last T setup) ((validate_cost T.W T.costPk _).map _)).map _).mono (by simp)

theorem blind_quiet (ck t xs) :
    ((T.data setup).spec.blind ck t xs).Cost (lastW (parse₀ T setup)) 0 := by
  refine .sample _ _ _ fun rnd => ?_
  show (subst _ (_ <$> _)).Cost _ _
  erw [subst_map]
  exact ((lower_cost (read_last T setup) (blind_cost T.W T.faithful T.costCl ..)).map _).mono (by simp)

/-- The state belongs to the tag `t`. -/
def UnderTag (t : Bytes) (st : Option (C.suite N).ClientState) : Prop := ∀ s ∈ st, s.tag.1.1 = t

theorem blind_state (ck t xs) :
    Always (fun o => ∀ a ∈ o.2, UnderTag t a.2) ((T.data setup).spec.blind ck t xs) := by
  refine Always.subst (c := T.sch.blind ck t xs) (fun rnd _ => Always.map
    (P := fun o : ℕ × Option (Bytes × (C.suite N).ClientState) => ∀ a ∈ o.2, a.2.tag.1.1 = t)
    (c := liftR ((C.seeding N).wBlind T.W ck t xs rnd)) (Always.subst ?_ _) ?_) _
  · show Always _ ((C.seeding N).wBlind T.W ck t xs rnd)
    unfold wBlind; split; swap; · exact nofun
    rename_i t' xs' ht _
    refine (always_blindN (C.seeding N) ck t' xs' rnd).map ?_
    rintro ⟨_, _ | a⟩ h _ ⟨⟩
    exact (congrArg T.W.tag (h a rfl).2.1).trans (partialInv_some ht)
  · rintro ⟨_, _ | a⟩ h _ ⟨⟩ _ ⟨⟩
    exact h a rfl

theorem finalize_last (st r) :
    ((T.data setup).spec.finalize st r).Cost (lastW (parse₀ T setup)) P.nMain := by
  cases st; · exact .pure _ _
  show (subst _ (_ <$> _)).Cost _ _
  erw [subst_map]
  exact ((lower_cost (read_last T setup) ((finalize_cost T.W ..).map _)).map _).mono (by simp; rfl)

theorem finalize_other {t st} (h : UnderTag t st) (r) :
    ((T.data setup).spec.finalize st r).Cost (otherW (parse₀ T setup) t) 0 := by
  rcases st with _ | st; · exact .pure _ _
  show (subst _ (_ <$> _)).Cost _ _
  erw [subst_map]
  refine (lower_cost (read_other T setup t) (Cost.map ?_ _)).map _
  unfold wFinalize; split; swap; · exact .pure _ _
  simp only [Seeding.lift, Suite.finalize, subst_bind]
  refine .bind' (n := 0) (m := 0) ?_ (fun b => ?_) le_rfl
  · unfold accept; split_ifs
    exacts [.pure _ _, .pure _ _, Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl]
  · split_ifs; swap; · exact .pure _ _
    refine Cost.subst (w := fun q => otherT t (.inl q)) (fun q => ?_)
      (((cost_forFin (m := 0) fun i => (Cost.ask (Sum.inl (HQ.h2 st.kid st.tag (st.inputs i) _))).mono
        ?_).map _).mono (by simp))
    · rcases q with (_ | _ | _ | _ | _ | _) | _
      case inl.kid =>
        exact .bind' (n := 0) (m := 0) (Cost.ask _) (fun _ => .bind' (n := 0) (m := 0) (Cost.ask _)
          (fun _ => Cost.ask _) le_rfl) le_rfl
      all_goals exact Cost.ask _
    · simp [otherT, h st rfl]

/-- The client of the specification. -/
noncomputable def tidy (t : Bytes) : Tidy (parse₀ T setup) (T.data setup).spec t P.nMain :=
  ⟨UnderTag t, validate_quiet T setup, fun ck xs => blind_quiet T setup ck t xs,
    fun ck xs => blind_state T setup ck t xs,
    finalize_last T setup, fun _ r h => finalize_other T setup h r⟩

variable {t t' : Bytes}

theorem paid_honest (xs k) : Paid (T.data setup).spec (parse₀ T setup)
    ((Live.spec T).omu (Omu.client (Live.spec T) Rom t t' [xs] k)) :=
  (paid_client (S := (T.data setup).spec) (tidy T setup t) ..).omu _

theorem paid_lessOne (xs k) : Paid (T.data setup).spec (parse₀ T setup)
    ((Omu.lessOne (Live.spec T)).omu (Omu.client (Omu.lessOne (Live.spec T)) Rom t t' [xs] k)) :=
  (paid_client (S := (T.data setup).spec) (S' := Omu.lessOne (Live.spec T)) { tidy T setup t with } ..).omu _

theorem paid_noTag (xs k) : Paid (T.data setup).spec (parse₀ T setup)
    ((Omu.noTag (Live.spec T) t).omu (Omu.client (Omu.noTag (Live.spec T) t) Rom t t' [xs] k)) :=
  (paid_client (S := (T.data setup).spec) (S' := Omu.noTag (Live.spec T) t) { tidy T setup t with } ..).omu _

/-- An honest client that predicts an output from one session under the tag `t` pays for its last queries. -/
theorem paid_predict (xs p) : Paid (M := Rom) (T.data setup).spec (parse₀ T setup)
    (predict (viaTag t (clientStart (Live.spec T) t xs) (clientFin (Live.spec T))) p) :=
  (paid_viaTag (S := (T.data setup).spec) (tidy T setup t) xs).predict p

theorem watcher_stuck_quiet {w : (Empty ⊕ Bytes) ⊕ Pw → ℕ}
    (h1 : ∀ q, w (.inl (.inr q)) ≤ lastW (parse₀ T setup) q) (h2 : w (.inr (.srv (.key none))) = 0)
    (h3 : ∀ D, w (.inr (.enrol D)) = 0) (h4 : w (.inr (.watch 0 t)) = 0) (D l) :
    (watcher (M := Rom) (stuckRnd (Live.spec T)) D t l).Cost w 0 :=
  watcher_quiet (M := Rom) (w := w) (S := stuckRnd (Live.spec T)) (validate_quiet T setup)
    (fun _ _ => stuck_cost (blind_quiet T setup ..)) h1 h2 h3 h4 D l

theorem misses_lessOne (xs) : Misses (Parses (T.data setup)) P.nMain
    (Omu.client (Omu.lessOne (Live.spec T)) Rom t t [xs] P.nMain) := misses_client le_rfl xs

/-- A ciphertext without a proof is not a request. -/
theorem ct_not_parses (hw : ∀ π, T.wcl π ≠ []) (ct : P.Ct) : ¬ Parses (T.data setup) ct.enc := by
  intro h
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 h
  have e := congrArg List.length (partialInv_some e)
  have : (Final.cut ct.enc).length ≤ 8 * P.ctWords := by
    unfold Final.cut; split_ifs <;> simp [Ct.length_enc]
  have := List.length_pos_iff.2 (hw r.π)
  change (Ct.enc (P := P) r.ct ++ Hash.bytes (T.wcl r.π)).length = _ at e
  erw [List.length_append, Ct.length_enc (P := P)] at e
  simp at e
  omega

theorem misses_probes (hw : ∀ π, T.wcl π ≠ []) (A : Probe P) (hA : probeReqs A ≠ []) {Y F xs}
    (hx : 2 ≤ xs.length) : Misses (Parses (T.data setup)) P.nMain
      (Prober.prober (Live.withParties T Y) Rom t (probeReqs A) F xs) := by
  refine misses_prober (fun r m => ?_) ?_
  · simp only [probeReqs, flat3, List.mem_flatMap, List.mem_ofFn] at m
    obtain ⟨_, -, _, -, _, rfl⟩ := m
    exact ct_not_parses T setup hw _
  · have := need_ge (S := Live.withParties T Y) (t := t) hA C.hmain
    rw [List.length_take]; omega

theorem words_ne_nil {St Msg Leaf Part} (c : Nizk.Codec St Msg Leaf Part) [Countable Msg]
    [Countable Part] (π) : c.words π ≠ [] := by
  unfold Nizk.Codec.words; split_ifs
  · simp [Nizk.Codec.encProof]
  · simp

theorem probeReqs_ne_nil (A : Probe P) (hn : 0 < P.n) (hM : 0 < A.M) : probeReqs A ≠ [] :=
  List.ne_nil_of_mem (a := probeReq A ⟨0, hn⟩ 0 ⟨0, by omega⟩) (by
    simp only [probeReqs, flat3, List.mem_flatMap, List.mem_ofFn]
    exact ⟨_, List.mem_finRange _, _, List.mem_finRange _, _, rfl⟩)

set_option maxRecDepth 8000

open Suites in
theorem P192T_misses_probes {t Y F xs} (hx : 2 ≤ xs.length) : Misses (Parses SuiteId.P192T.D) 1
    (Prober.prober (Live.withParties SuiteId.P192T.setting Y) Rom t (probeReqs probe_P192T) F xs) :=
  misses_probes SuiteId.P192T.setting (SuiteId.P192T.setup ·) (words_ne_nil _) _
    (probeReqs_ne_nil _ (by decide) (by decide +kernel)) hx

end Sylvanite.Witness
