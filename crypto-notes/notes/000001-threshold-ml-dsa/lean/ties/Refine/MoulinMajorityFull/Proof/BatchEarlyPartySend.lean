import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyHead
import Refine.MoulinMajorityFull.Proof.BatchSpreadFrame
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

theorem party_sendAfter_eq (K : Kem) (b : Message G) (e : Finset (Party G)) (li sp : Bool) (st : Step) :
    sendAfter (partyRole K) b e li sp st = (partyRole K).oneRound b e li sp st := by
  unfold sendAfter
  conv_rhs => rw [← bind_pure ((partyRole K).oneRound b e li sp st)]
  congr 1; funext v
  rcases v with m | r <;> simp [partyRole]

def quietState (H : Here G) (y : Landing G) : Here G :=
  { H with l := { H.l with taken := (fit G.point H.l.task.parties H.l.task.f y.r.list).elim 0 fun z =>
      (List.range H.l.live).countP fun n => (z 0 n).1 = 1 }, received := H.l.task.receives y.n H.received (H.l.received y.x), past := y.r :: H.past }

structure HeadKeeps (H H' : Here G) (y : Landing G) : Prop where
  (kept : Kept H H') (n : y.n = H.l.n) (next : H'.l.n = H.l.n + 1) (named : H'.streams = H.streams)
  (received : H'.received = H.received) (dither : H'.dither = H.dither) (past : H'.past = H.past) (nu : H'.l.ditherSalt = H.l.ditherSalt)
  (aud : (H.l.n = 2 → H'.l.audited = y.r.audited) ∧ (H.l.n ≠ 2 → H'.l.audited = H.l.audited))

theorem quiet_own {H H' : Here G} {y : Landing G} (hk : HeadKeeps H H' y) (hk0 : H.l.task.slots = 0) (hn : H.l.n ≠ 1) :
    (quietState H' y).own = H.own := by
  simp only [quietState, Here.own, hk.named, hk.received, hk.dither, Task.hands_plain (hk.kept.t ▸ hk0 : H'.l.task.slots = 0), hk.n, hn,
    if_false]

theorem meets_party_send {T L : Type} {X : Tables} {line : L → Line} (K : Kem)
    {c : Aeneas.Std.Result (core.result.Result T End × L)} {b : Message G} {e : Finset (Party G)} {li sp : Bool}
    {st : Step} {H : Here G} {l : Line} {Q : T → L → Landing G → Here G → Prop}
    (h : Meets X line endKind c ((Here.sendHead b e li sp st).run H) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ Q d L' y v.2)
    (hn2 : 2 ≤ H.l.n) (hmk : ¬ (H.l.task matches .keygen _)) :
    Meets X line endKind c ((sendAfter (partyRole K) b e li sp st).run H) l fun r L' v => ∃ d y H', r = .Ok d ∧
      v.1 = .done (y.r, y.lst) ∧ Q d L' y H' ∧ v.2 = quietState H' y ∧ HeadKeeps H H' y := by
  rw [party_sendAfter_eq]
  unfold Meets at h ⊢
  intro hg
  rw [send_prog] at hg ⊢
  rw [pointsAsked_bind] at hg
  have hh := h fun z hz => hg z (List.mem_append_left _ hz)
  rw [exec_bind]
  rcases he : exec X ((Here.sendHead b e li sp st).run H).run l with ⟨(hr | ⟨v, s1⟩) | _ | _, l1⟩ <;>
    simp only [partyRole] at he ⊢ <;> rw [he] at hh ⊢
  · exact hh
  · obtain ⟨t, L', hc, hl, d, y, rfl, rfl, hQ⟩ := hh
    obtain ⟨hk, hnx, hyn⟩ := sendHead_kept X b e li sp st H s1 y l l1 (by omega) he
    obtain ⟨k1, k2, k3, k4⟩ := sendHead_keeps X b e li sp st H s1 y l l1 he
    have h2 : 2 ≤ y.n := by omega
    have hw : ¬ (y.n = 22 ∧ s1.l.task matches .keygen _) := by rw [hk.t]; exact fun ⟨_, m⟩ => hmk m
    simp only [party_quiet K y s1 h2 hw, map_pure]
    have hnu := sendHead_keeps_nu X b e li sp st H s1 y l l1 (by omega) he
    have haud := sendHead_keeps_aud X b e li sp st H s1 y l l1 he
    exact ⟨_, L', hc, hl, d, y, s1, rfl, rfl, hQ, rfl, ⟨hk, hyn, hnx, k1, k2, k3, k4, hnu, haud⟩⟩
  · exact hh
  · trivial
end Refine.MoulinMajorityFull.Batch
