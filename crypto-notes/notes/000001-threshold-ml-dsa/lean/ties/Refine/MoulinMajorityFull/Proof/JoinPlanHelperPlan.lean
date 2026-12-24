import Refine.MoulinMajorityFull.Proof.JoinPlanHelperEarly
import Refine.MoulinMajorityFull.Proof.JoinPlanKeysPacked
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {X : Tables} {K : Kem} {t : MoulinMajority.Task G} {r : RunOf G} {H : Here G} {c p : Bytes} {x : Cut G}

open MoulinMajority.Linking MoulinMajority.Linking.Core in
theorem early_turn_helper {d : Duty G} {key : KeyInfo} {S : Finset (Party G)} {sz : Size} {P : RunOf G → Prop}
    {Q : PrepResult G → Prop} {I : RunOf G → Cont G (Last (ReadyBatch × OutputShares)) → Prop} (ok : (Task.batch S key sz : MoulinMajority.Task G).Ok)
    (hI : ∀ r k, EarlyI K (.batch S key sz) P Q (batchRestK K d key) r k → I r k)
    (seam : Seam X (.batch S key sz) P Q (batchRestK K d key) I)
    (keep : ∀ r c p m, P r → r.round < passAt (.batch S key sz : MoulinMajority.Task G) → P ((r.heard X c p).kept (.batch S key sz) m))
    (hk : sz.slots ≠ 0) (hh : r.party ∉ (Task.batch S key sz : MoulinMajority.Task G).signers) {k}
    (h : EarlyI K (.batch S key sz) P Q (batchRestK K d key) r k) (c p : Bytes) (φ : ℕ) (h₀ : Host) (hs : h₀.sound = true) :
    TurnH X poolView d (.batch S key sz) I r k c p φ h₀ := by
  obtain ⟨H, kf, past, hS, k5, hP, hkc, len, lt, flow⟩ := h
  obtain ⟨n1, n2, n3, n4, wide, one⟩ := plain_early hS k5 lt
  have w : ¬ r.Wide := fun w => by obtain ⟨-, ρ, e⟩ := wide.1 w; cases e
  have hk2 : r.kind = 2 := by have := hS.kind; dsimp only at this; omega
  have run := hS.run k5
  refine turnH_of hS ok (fun p => hkc c p φ) (absurd · n1) (absurd · n2) (fun p x hx _ h hs => ?_) h₀ hs
  have fin {H' L} (hK : Kept (landing X H c x) (headed X H c x) H') (st : Still h L)
      (e : next X (Run.prog (Here.takeTail K (landing X H c x) >>= fun y => early K (kf y.1 y.2) >>= batchRestK K d key)
        (headed X H c x)) (stepLine h) =
        next X (Run.prog (early K (kf (commonL X H x c) (headList X c H x)) >>= batchRestK K d key) H') L) :
      AfterH X poolView d (.batch S key sz) I r c p (fun h => next X (Run.prog (Here.takeTail K (landing X H c x) >>=
        fun y => early K (kf y.1 y.2) >>= batchRestK K d key) (headed X H c x)) (stepLine h)) h := by
    unfold AfterH
    dsimp only
    rw [e]
    by_cases fl : H.l.n + 1 = 17
    · have hl : LastAt (.batch S key sz) r.party (H.l.n + 1) = true := by rw [fl]; exact lastAt_helper_17 S key sz hk r.party hh
      have hnd : ∀ κ, kf (commonL X H x c) (headList X c H x) ≠ .done κ := fun κ e' => by
        have tm := (flow (commonL X H x c) (headList X c H x)).1.1
        rw [e'] at tm
        have := tm.1
        rw [passAt_of_k (.batch S key sz) hk] at this
        simp only [List.length_cons] at this
        omega
      rcases early_last hS k5 hK L _ d key hl hnd with z | ⟨m, H'', z, z1⟩ <;> rw [z]
      · exact ⟨st.2.1, st.2.2.2, (absurd · n1), n2⟩
      · refine ⟨st.2.1, z1, (absurd · n1), .inr ⟨hk2, hk, hh, ?_⟩⟩
        have := run.2.1
        show r.round + 1 = 18
        omega
    · have step := early_step ok hI seam keep (fun _ => .inr (lastAt_helper S key sz hk r.party _ fl)) hS k5 hP hx.1 hK L
        (kf (commonL X H x c) (headList X c H x)) (past := _ :: past) (by simp [len]) (flow _ _).1.1 (flow _ _).1.2
        fun u => ((flow _ _).2 u).1
      rcases step with ⟨z, -⟩ | ⟨m, k', z, z2, z3, -⟩ <;> rw [z]
      · exact ⟨st.2.1, st.2.2.2, (absurd · n1), n2⟩
      · exact ⟨z2, n3, z3, fun u => by rcases u with u | u | u <;> contradiction, h, st.2.1, by rw [if_neg n4, if_neg w]⟩
  unfold AfterH
  dsimp only
  by_cases low : H.l.n ≤ 1
  · rcases tail_first (X := X) (K := K) (H := headed X H c x) (landing X H c x) low
      (fun y => early K (kf y.1 y.2) >>= batchRestK K d key) h with ⟨L, a, st⟩ | ⟨H', L, a, st, hK⟩
    · rw [a]; exact ⟨st.2.1, st.2.2.2, (absurd · n1), n2⟩
    · exact fin hK st a
  · exact fin (kept_late_hands _ _ _) ⟨rfl, rfl, rfl, rfl⟩ (next_run_bind_ok X (tail_late_hands X K _ _ _
      (by show 2 ≤ H.l.n; omega) fun u => by
        have := u.2
        rw [show (headed X H c x).l.task = (.batch S key sz : MoulinMajority.Task G) from hS.task] at this
        cases this))

open MoulinMajority.Linking MoulinMajority.Linking.Core in
theorem batch_plan_helper' (K : Kem) (X : Tables) (d : Duty G) (hG : G.Ok) {r : RunOf G} {l m l'} {S : Finset (Party G)}
    {key : KeyInfo} {sz : Size} (ht : (Task.batch S key sz : MoulinMajority.Task G).Ok) (hk0 : sz.slots ≠ 0) (hj : r.party ∈ S)
    (hh : r.party ∉ (Task.batch S key sz : MoulinMajority.Task G).signers) (hk : r.kind = 2) (hf : r.round = 1) (hp0 : r.passed = false) {k}
    (e : next X (Run.prog (startRun K d (batchRestK K d key)) (Here.begin r.party (.batch S key sz) r.parts)) l = .wait m k l') :
    RoundPlanAll X poolView d (.batch S key sz) r k := by
  let t : MoulinMajority.Task G := .batch S key sz
  let P (r' : RunOf G) : Prop := r'.kind = 2 ∧ r'.party = r.party ∧ r'.passed = false
  let I (r' : RunOf G) (k' : Cont G (Last (ReadyBatch × OutputShares))) : Prop := EarlyI K t P (fun _ => False) (batchRestK K d key) r' k'
  have keep : ∀ r' c p m', P r' → r'.round < passAt t → P ((r'.heard X c p).kept t m') := by
    intro r' c p m' hP hl
    have hpass : ¬ (t.slots ≠ 0 ∧ (r'.heard X c p).kind = 2 ∧ (r'.heard X c p).slots ≠ 0 ∧ ¬ (r'.heard X c p).passed ∧
        (r'.heard X c p).round = packedPassAt) := fun h' => by
      have e1 := (heard_kind (X := X) (r := r') c p).2.1
      have := h'.2.2.2.2
      rw [e1, show passAt t = 18 from passAt_of_k t hk0] at *
      simp only [packedPassAt] at this
      omega
    obtain ⟨a1, a2, a3⟩ := kept_kind (t := t) (r := r'.heard X c p) m' (hpass := fun h' => hpass ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩)
    obtain ⟨b1, -, b3⟩ := heard_kind (X := X) (r := r') c p
    exact ⟨a1.trans (b1.trans hP.1), a3.trans (b3.trans hP.2.1), (heard_kept_marks r' t c p m' hpass).1.trans hP.2.2⟩
  refine ⟨I, early_start hG ht (mem_union_left _ hj) d hf (by omega) (.inl hk) ⟨hk, rfl, hp0⟩
    (endsIn_party_helper t r.party hk0 hh) (fun _ => .inr (lastAt_helper S key sz hk0 r.party 0 (by decide))) e,
    fun r' k' h' => ⟨?_, fun c p φ h₀ hs => ?_⟩⟩
  · obtain ⟨_, _, _, hS, -⟩ := h'; exact hS.kind
  · obtain ⟨H, -, -, hS, k5, hP, -, -, lt, -⟩ := id h'
    have hn := (hS.run k5).2.1
    have T := early_turn_helper (X := X) (K := K) (d := d) (key := key) (P := P) (Q := fun _ => False) (I := I) ht
      (fun _ _ => id) (fun _ _ _ _ _ _ _ _ _ _ _ hq => hq.elim) keep hk0 (by rw [hP.2.1]; exact hh) h' c p φ h₀ hs
    exact T.all hP.2.2 (by have := passAt_of_k t hk0; show _ ≠ 19; omega)

end Refine.MoulinMajorityFull.Send
