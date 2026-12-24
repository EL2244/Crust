import MoulinMajority.Proof.ByteAudit
import MoulinMajority.Proof.CallWalkHand
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {g : Fix'} {z z' : St G} {l : Link G} {t : Task G} {h : RoundLog G} {i j : Party G} {key : KeyInfo}

def typed (t : Task G) (h : RoundLog G) : MoulinMajority.RoundLog G := { rounds := h.map fun y => (fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 }) }
def bodies (t : Task G) (M : Party G → Parts G) (j : Party G) : Message G := (M j).body t j
def imaged (l : Link G) (h : RoundLog G) (r : Broadcast G) (A : Mat) : Bytes := pack [(true, 1536 * l.task.attempts)] (if l.task.slots ≠ 0 then (typed l.task h).word l.task A
  else ofQ fun k => nth (imageOf A (after (2816 * candidateOf l.task r (k / 1536)) ((typed l.task h).roundingSum l.task))) (k % 1536))
def cleared (l : Link G) (h : RoundLog G) (M : Party G → Parts G) : Bytes :=
  pack [(false, l.task.slots * Packed.openedIn l.task 11)] ((typed l.task h).clear l.task (bodies l.task M))
def wording (key : KeyInfo) (l : Link G) (h : RoundLog G) (r : Broadcast G) (M : Party G → Parts G) : Coordinator G Bytes := if l.n = 1 ∨ l.n = 2 then drawn 64 else
  if l.n = (if l.task.slots = 0 then 3 else 6) then imaged l h r <$> oracles (call (Ora.a key.rho)) else pure (cleared l h M)
def viewOf (l : Link G) (h : RoundLog G) (M : Party G → Parts G) (word : Bytes) : View G :=
  formReply l M word ((typed l.task h).gives l.task (l.n + 1) (bodies l.task M))
abbrev Result (G : Setup) := Finding G ⊕ PrepResult G × Link G × RoundLog G × (Party G → ℕ)
def seedsAt (l : Link G) (M : Party G → Parts G) (i : Party G) : List (ℕ × Bytes) := (l.audited.sort (· ≤ ·)).zip (M i).octets
def auditStep (l : Link G) (h h' : RoundLog G) (M : Party G → Parts G) (r : Broadcast G) (c : Party G → ℕ) (p : Coordinator G (Result G)) : Coordinator G (Result G) :=
  (l.task.rounders.sort (· ≤ ·)).filterM (fun i => h.fails l i (seedsAt l M i)) >>= fun names =>
    if names ≠ [] then pure (.inl { blamed := names }) else
    ((l.task.rounders.sort (· ≤ ·)).mapM fun i => (i, ·) <$> (seedsAt l M i).mapM fun x => (x.1, ·) <$> dithers l i x.1 x.2) >>= fun d =>
      if ¬ ((typed l.task h).audit l.task r fun i => { toCoordinator := (M i).toCoordinator, seeds := fun c => ((d.lookup i).getD []).lookup c }).2 then
        h'.discloseAndReplay l c >>= fun y => pure (.inl y) else p
theorem early_fly_eq (task s f v r c) : coordBeforeCommit key task (.send s f) l h v r c =
    gather l v (l.n = 0) (fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)) >>= fun y =>
      let x := sortMessages l y.1 fun j d => (parts l j d).isSome; let c := if l.n = 0 then y.2 else c; let M := cutAll l y.1
      if x.Nonempty then pure (.inl x) else wording key l h r M >>= fun word => taking l (viewOf l h M word) >>= fun u =>
        let h' : RoundLog G := h ++ [(l, M, viewOf l h M word, u.2.1)]
        let p := coordBeforeCommit key task (f u.2.1 u.2.1.list) u.1 h' (viewOf l h M word) u.2.1 c
        if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (bodies l.task M) then h'.discloseAndReplay l c >>= fun y => pure (.inl y) else
        if l.n = 3 then auditStep l h h' M r c p else p := by
  rw [coordBeforeCommit]
  congr 1
  funext ⟨w, at'⟩
  refine if_congr Iff.rfl rfl ?_
  rw [wording, apply_ite (fun p : Coordinator G Bytes => p >>= _), apply_ite (fun p : Coordinator G Bytes => p >>= _)]
  rfl
theorem early_done (task κ v r c) : coordBeforeCommit key task (.done κ) l h v r c = pure (.inr (κ, l, h, c)) := by rw [coordBeforeCommit]
theorem early_fail (task v r c) : coordBeforeCommit key task .fail l h v r c = .inl <$> h.discloseAndReplay l c := by rw [coordBeforeCommit] <;> nofun
theorem lock_far {n : ℕ} (h : n < 16) : n ≠ lockAt t := by unfold lockAt; split_ifs <;> omega
variable (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz
variable (g t h i l) in
structure Stands' : Prop where
  (task : l.task = t) (seat : l.party = i) (n : l.n = h.length) (tries : l.attempts = 0) (start : l.start = 0) (live : l.live = 0)
  (last : l.last = {}) (nu : 2 ≤ h.length → l.ditherSalt ≠ []) (audited : ∀ c ∈ l.audited, c < t.candidates)
omit law hz in
theorem stands_next (b : Batch t) {y : Flown G} {word} (H : Holding g t h y word) : Stands' (y.next g) t (h ++ [y]) y.1.party := by
  obtain rfl := H.task
  refine ⟨rfl, rfl, by simp [next, took, H.n], H.tries, H.start, H.live, H.last, fun two => ?_, fun c hc => ?_⟩
  · show (if y.1.n + 1 = 2 then (cutOf y.1 y.2.2.1).word else y.1.ditherSalt) ≠ []
    split_ifs with e
    · obtain ⟨given, view⟩ := H.view
      obtain ⟨cs, all⟩ := F.cuts G g _ _ word given ok.1 b H.fitted H.fits
      obtain ⟨ps, c, -⟩ := all _ rfl rfl rfl H.seat
      rw [← view] at c
      have := (cut_parts c).1
      rw [Link.fields, if_pos H.tries, show y.1.n = 1 by omega] at this
      rw [cutOf, c]; exact word_second this b.old.tries
    · exact H.nu (by have := H.n; simp at two; omega)
  · simp only [Flown.next, next] at hc
    split_ifs at hc
    exacts [mem_range.1 ((Byte.audit_count' _ (Nat.le_add_left ..) 0).1 hc), H.audited c hc]
end MoulinMajority.ByteBlame.Road
