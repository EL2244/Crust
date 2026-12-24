import Rime.Estimates.Repair.Proof.MoveWrapOneLate
import Rime.Estimates.Repair.Proof.MoveWrapTwoLog
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind leaves_mono leaves_fmap serve_bind')
variable {G : Setting} {T : Signer G}

def giftOf (s : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (ct : G.W.kem.CT) : Sent G :=
  (s.sent.find? (·.m = m)).getD ⟨m, k, gid, i, q, ct, n⟩
def sentAfter (s : Over G) (q : Party G) (m : ℕ) (o : Sent G) : Over G :=
  if Honest q ∧ (s.sent.find? (·.m = m)).isNone then { s with sent := s.sent ++ [o] } else s
def giveAt (lv : ℕ) (s : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (c : G.W.kem.CT × Key) :
    Mid T (Option (Parcel G) × Over G) :=
  if 5 ≤ lv ∧ Honest q then do
    let y := (List.ofFn (← side (.pad m))).take (common i q).length
    let y ← if (s.sent.find? (·.m = m)).isSome then
        (fun d => List.zipWith xor y (d.getD [])) <$> below (.spare n (some (giftOf s n gid i q m k c.1).n) q) else pure y
    pure (some (c.1, y), sentAfter s q m (giftOf s n gid i q m k c.1))
  else do
    let x := (← below (.spare n none q)).getD []
    let y := hide x (← if 2 ≤ lv ∧ Honest q then streamOf lv (giftOf s n gid i q m k c.1) i else plain c.2 gid i q c.1)
    pure (if y = x then none else some (c.1, y), sentAfter s q m (giftOf s n gid i q m k c.1))
theorem give_at (lv : ℕ) (s : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ) :
    (give lv s n h gid i q ek m k : Mid T _) = if G.W.kem.valid ek then
      side (.mend h gid (.coin (number i) (number q) ek)) >>= fun cm => giveAt lv s n gid i q m k (G.W.kem.enc ek cm)
    else pure (none, s) := rfl
theorem serve_one {Z' : Type} {V' : Z' → Type} {τ : Type}
    (H : (y : Still.Call T ⊕ Spot G) → τ → Prog Z' V' (Two Still.Call.Reply Spot.Ans y × τ)) (y : Still.Call T ⊕ Spot G) (t : τ) :
    (call y : Mid T _).serve H t = H y t := by
  show H y t >>= (fun r => Prog.ret (r.1, r.2)) = H y t
  exact bind_pure _
theorem sent_after {s : Over G} {q : Party G} {m : ℕ} {o : Sent G} : ∀ o' ∈ s.sent, o' ∈ (sentAfter s q m o).sent := by
  intro o' h; unfold sentAfter; split_ifs
  · exact List.mem_append_left _ h
  · exact h
theorem fine_new {l l' : List (Sent G)} {o : Sent G} (hl : l.find? (·.m = o.m) = none) (ho : o ∈ l') :
    Asks (Fine l l') (streamOf 3 o o.i : Mid T _) := by
  simp only [streamOf, show ¬ 4 ≤ 3 by decide, false_and, if_false, le_refl, if_true]
  refine asks_bind ⟨fun c hc => ?_, fun _ => trivial⟩ fun _ => ⟨fine_quiet trivial, fun _ => trivial⟩
  simp only [logOf, List.mem_singleton] at hc; subst hc
  exact fits_new hl ho
theorem logged_give (b : Bool) {s : Over G} {l : List (Sent G)} (hl : s.sent = l) {n : ℕ} {h : Home G} {gid : Dig}
    {i q : Party G} {ek : G.W.kem.EK} {m k : ℕ} (t : Still.State T) {u : List (RQ G)} (hu : Logged l u) :
    Leaves (fun r => Logged r.1.2.sent r.2.2) ((give 3 s n h gid i q ek m k).serve (renDown l b) (t, u)) := by
  subst hl
  rw [give_at]
  split_ifs with hv
  · rw [serve_bind', show (side (.mend h gid (.coin (number i) (number q) ek)) : Mid T _) = call (Sum.inr (Spot.mend h gid (.coin (number i) (number q) ek)))
      from rfl, serve_one]
    refine leaves_bind (renDown_log s.sent b (Sum.inr (Spot.mend h gid (.coin (number i) (number q) ek))) t u) fun r hr => ?_
    have hr' : r.2.2 = u := hr
    have hs : Logged (sentAfter s q m (giftOf s n gid i q m k (G.W.kem.enc ek r.1).1)).sent r.2.2 :=
      ⟨unique_step hu.1, fun c hc => fits_mono sent_after (hu.2 c (hr' ▸ hc))⟩
    unfold giveAt
    rw [if_neg fun h5 => absurd h5.1 (by decide)]
    refine leaves_mono (logged_keep (P := fun y => y = sentAfter s q m (giftOf s n gid i q m k (G.W.kem.enc ek r.1).1)) b ?_ ?_
      r.2.1 hs) fun y hy => hy.1 ▸ hy.2
    · refine asks_bind (asks_mono (fun _ => fine_quiet) (asks_below _)) fun _ => ?_
      refine asks_ite (fun hq => asks_bind ?_ fun _ => trivial) fun _ =>
        asks_bind (asks_mono (fun _ => fine_quiet) (plain_quiet ..)) fun _ => trivial
      rcases e : s.sent.find? (·.m = m) with _ | o'
      · have ho : giftOf s n gid i q m k (G.W.kem.enc ek r.1).1 = ⟨m, k, gid, i, q, (G.W.kem.enc ek r.1).1, n⟩ := by
          simp [giftOf, e]
        rw [ho]
        refine fine_new (o := ⟨m, k, gid, i, q, (G.W.kem.enc ek r.1).1, n⟩) e ?_
        simp [sentAfter, e, hq.2]
      · have ho : giftOf s n gid i q m k (G.W.kem.enc ek r.1).1 = o' := by simp [giftOf, e]
        rw [ho]
        exact fine_stream hu.1 sent_after (List.mem_of_find?_eq_some e) i
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_if (fun _ => leaves_bind (leaves_true _) fun _ _ => rfl)
        fun _ => leaves_bind (leaves_true _) fun _ _ => rfl
  · exact hu
theorem asks_refused' (x : Call T) : Asks Quiet (refused x) := by
  cases x <;> first | trivial | exact asks_below _
variable [M : Caps]
theorem asks_fine_act (x : Call T) (hx : ∀ n q ek, x ≠ .give n q ek) {s : Over G} (hU : Unique s.sent) :
    Asks (Fine s.sent s.sent) (act 3 x s) := by
  cases x with
  | give n q ek => exact (hx n q ek rfl).elim
  | take k r q l =>
    unfold act; dsimp only
    refine asks_ite (fun _ => asks_checked_of (fun _ => fine_quiet) fun g s' hg => ?_) fun _ => trivial
    split
    · refine asks_bind (asks_mono (fun _ => fine_quiet) (asks_pairOf ..)) fun e => ?_
      refine asks_bind (asks_mapM fun b => fine_offers (s := { s' with pairs := _, takes := _ }) hg.2 hU _ _ _ _ b)
        fun _ => asks_bind (asks_mono (fun _ => fine_quiet) (asks_below _)) fun _ =>
          asks_ite (fun _ => asks_map _ (asks_mono (fun _ => fine_quiet) (asks_cover ..))) fun _ => trivial
    · trivial
  | _ => exact asks_mono (fun _ => fine_quiet) (asks_act _ (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) s)
theorem logged_step (b : Bool) (x : Call T) {s : Over G} (t : Still.State T) {u : List (RQ G)} (hu : Logged s.sent u) :
    Leaves (fun r => Logged r.1.2.sent r.2.2) ((mhost 3 x s).serve (renDown s.sent b) (t, u)) := by
  unfold mhost
  by_cases hl : s.lost = true
  · rw [if_pos hl]
    exact leaves_mono (logged_keep (P := fun y => y = s) b (asks_map _ (asks_mono (fun _ => fine_quiet) (asks_refused' x)))
      (leaves_map _ fun _ => rfl) t hu) fun r h => h.1 ▸ h.2
  · rw [if_neg hl]
    cases x with
    | give n q ek =>
      unfold act; dsimp only
      split
      · split_ifs
        · split
          · exact logged_give b (by rfl) t hu
          · exact hu
        · exact logged_give b (by rfl) t hu
      · exact hu
    | _ => exact leaves_mono (logged_keep (P := fun y => y.sent = s.sent) b (asks_fine_act _ (by intro _ _ _ h; cases h) hu.1)
        (leaves_mono (act_gifted _ (by intro _ _ _ h; cases h) s) fun y hy => hy.2) t hu) fun r h => h.1 ▸ h.2
end Rime.Estimates.Repair.Moves.Wrap
