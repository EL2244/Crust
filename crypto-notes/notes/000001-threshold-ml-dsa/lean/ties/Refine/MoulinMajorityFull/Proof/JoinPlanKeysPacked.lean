import Refine.MoulinMajorityFull.Proof.JoinPlanKeysEarly
import Refine.MoulinMajorityFull.Proof.StartOpenLast
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core
variable {G : Setup} {β γ : Type} {X : Tables} {K : Kem}
variable {t : MoulinMajority.Task G} {P : RunOf G → Prop} {Q : PrepResult G → Prop} {rest : Last (PrepResult G) → Run G β} {I : RunOf G → Cont G β → Prop}

theorem tail_late_hands (X' : Tables) (K' : Kem) (y : Landing G) (H : Here G) (L : Line) (hn : 2 ≤ y.n)
    (hw : ¬ (y.n = 22 ∧ (H.l.task matches .keygen _) = true)) :
    EndsR X' (Here.takeTail K' y) H L (.ok ((y.r, y.lst), { lateMid y.r H with received := H.l.task.receives y.n H.received (H.l.received y.x) })) L := by
  have h0' : y.n ≠ 0 := by omega
  have h1 : y.n ≠ 1 := by omega
  unfold Here.takeTail
  refine endsR_bind_ok (endsR_get (X := X') H L) ?_
  simp only [h0', h1, false_and, ↓reduceIte]
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (a := H.wide) (l₁ := L) (H₁ := H) (endsR_lift ?_) ?_
  · rw [if_neg]
    · exact endsP_pure _ _
    · exact fun h => hw h
  · exact endsR_bind_ok (endsR_set _ _ _) (endsR_pure _ _ _)
theorem kept_late_hands (y : Landing G) (H : Here G) (v : Bool → Party G → Vals) : Kept y H { lateMid y.r H with received := v } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem early_turn_packed {r} {view : β → Ending} {d} (ok : t.Ok) (hI : ∀ r k, EarlyI K t P Q rest r k → I r k) (seam : Seam X t P Q rest I)
    (keep : ∀ r c p m, P r → r.round < passAt t → P ((r.heard X c p).kept t m))
    (hk : t.slots ≠ 0) (hw : r.party ∈ t.signers) {k} (h : EarlyI K t P Q rest r k) (c p φ)
    (h₀ : Host) (hs : h₀.sound = true) : Turn X view d t I r k c p φ h₀ := by
  have last : ∀ m, rest (.last m) = lift (halt .fail) ∨ ∀ n, LastAt t r.party n = false := fun _ => Or.inr (by
    cases t with
    | keygen ρ => exact absurd rfl hk
    | batch S key K' => exact fun n => lastAt_signer S key K' hk r.party hw n
    | reshare S key ρ => exact absurd rfl hk)
  obtain ⟨H, kf, past, hS, k5, hP, hkc, len, lt, flow⟩ := h
  obtain ⟨n1, n2, n3, n4, wide, one⟩ := plain_early hS k5 lt
  refine turn_of hS ok (fun p => hkc c p φ) (absurd · n1) (absurd · n2) (fun p x hx _ h hs => ?_) h₀ hs
  have step {H'} (hK : Kept (landing X H c x) (headed X H c x) H') (L) := early_step ok hI seam keep (fun m => (last m).imp id (· _)) hS k5 hP hx.1 hK L
    (kf (commonL X H x c) (headList X c H x)) (past := _ :: past) (by simp [len]) (flow _ _).1.1 (flow _ _).1.2 fun u => ((flow _ _).2 u).1
  unfold After
  dsimp only
  by_cases w : r.Wide
  · obtain ⟨e, ρ, rfl⟩ := wide.1 w
    have tail (h : Host) (hs : h.sound = true) := tail_wide (X := X) (K := K) (H := headed X H c x) (landing X H c x) e hS.task
      (fun y => early K (kf y.1 y.2) >>= rest) h hs
    have done := ((flow (commonL X H x c) (headList X c H x)).2 w.1).2 e
    have sends (h : Host) (u : h.Gives ∧ h.Draws X) : ∃ m k' L, next X (Run.prog (Here.takeTail K (landing X H c x) >>=
        fun y => early K (kf y.1 y.2) >>= rest) (headed X H c x)) (stepLine h) = .wait (some m) k' L ∧ L.host = some (h.aim 3).fresh.2 ∧
        I ((r.heard X c p).kept (.keygen ρ) m) k' ∧ m.length ≠ 1 ∧ m ≠ [] := by
      obtain ⟨H', L, a, b, hK⟩ := (tail h u.1.1).1 u
      rcases step hK L with ⟨-, z⟩ | ⟨m, k', z1, z2, z3, z4⟩
      · exact done.elim fun κ e => absurd e (z κ)
      · obtain ⟨m', rfl, ne⟩ := z4 w.1 done
        exact ⟨m', k', L, a.trans z1, b.2.1, z2, z3, ne⟩
    by_cases u : h.Gives ∧ h.Draws X
    · obtain ⟨m, k', L, a, b, i, z, ne⟩ := sends h u
      rw [a]
      exact ⟨i, n3, z, fun _ => ne, _, b, by rw [if_neg n4, if_pos w]; exact ⟨u.1, rfl⟩⟩
    · obtain ⟨L, h₁, a, b⟩ := (tail h hs).2 u
      rw [a]
      exact ⟨w, u, fun h' g1 g2 => let ⟨m, k', L, a, _⟩ := sends h' ⟨g1, g2⟩; ⟨m, k', L, a⟩, h₁, b⟩
  have fin {H' L} (hK : Kept (landing X H c x) (headed X H c x) H') (st : Still h L)
      (e : next X (Run.prog (Here.takeTail K (landing X H c x) >>= fun y => early K (kf y.1 y.2) >>= rest) (headed X H c x)) (stepLine h) =
        next X (Run.prog (early K (kf (commonL X H x c) (headList X c H x)) >>= rest) H') L) :
      After X view d t I r c p (fun h => next X (Run.prog (Here.takeTail K (landing X H c x) >>=
        fun y => early K (kf y.1 y.2) >>= rest) (headed X H c x)) (stepLine h)) h := by
    unfold After
    dsimp only
    rw [e]
    rcases step hK L with ⟨z, -⟩ | ⟨m, k', z, z2, z3, -⟩ <;> rw [z]
    · exact ⟨st.2.1, st.2.2.2, (absurd · n1), n2⟩
    · exact ⟨z2, n3, z3, fun u => by rcases u with u | u | u <;> contradiction, h, st.2.1, by rw [if_neg n4, if_neg w]⟩
  by_cases low : H.l.n ≤ 1
  · rcases tail_first (X := X) (K := K) (H := headed X H c x) (landing X H c x) low (fun y => early K (kf y.1 y.2) >>= rest) h with
      ⟨L, a, st⟩ | ⟨H', L, a, st, hK⟩
    · rw [a]; exact ⟨st.2.1, st.2.2.2, (absurd · n1), n2⟩
    · exact fin hK st a
  · refine fin (kept_late_hands _ _ _) ⟨rfl, rfl, rfl, rfl⟩ (next_run_bind_ok X (tail_late_hands X K _ _ _
      (by show 2 ≤ H.l.n; omega) fun u => w (wide.2 ⟨u.1, ?_⟩)))
    have := u.2
    rw [show (headed X H c x).l.task = t from hS.task] at this
    cases t <;> simp at this ⊢

end Refine.MoulinMajorityFull.Send
