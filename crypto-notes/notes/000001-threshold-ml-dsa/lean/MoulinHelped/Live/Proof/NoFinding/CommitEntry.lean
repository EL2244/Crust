import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Blame.Load
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z : St (later G g)} {t : Task G} {m : CoordRuns G}
variable {key : KeyInfo} {u : ℕ → Vals}
theorem door_load_with (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (h0 : t.slots = 0)
    (hz : Reached g z) {h : RoundLog G} {c : Party G → ℕ} (tied : Tied t h c m z.1) {i : Party G} {κ : PrepResult G}
    (done : (t.plan.party t i).after h.gots = .done κ) (u : ℕ → Vals) (O : Party G → PartyState G)
    (hO : ∀ j ∈ t.parties \ G.corrupt, O j = (z.1.runs[c j]?).elim ⟨0, 0, 0⟩ z.1.own) :
    ∃ d, d.task = t ∧ Door t g (loadPoints t κ O u) d key u h.last (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c none True
      (fun j => some <$> openMaskedKey t j key (h.rounds[3]?.elim 0 (·.2.broadcast.word)) κ.revealed) m z := by
  have hb : t.Batch := ⟨ok, S, key, K, ht⟩
  have sane := (glob hG hρ hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  obtain ⟨-, σ, -, -, -, -, hσ, -⟩ := (tied.runs j₀ hj₀).run h0 sane e
  have st := (member_done h0).1 done
  have two : 2 ≤ l.length := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots, e]; omega)
    cases st.symm.trans hσ
  obtain ⟨out, r₃, hκ, hout⟩ := done_ended (hρ t ok h0) hb.new st
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := ⟨_, rfl⟩
  have dt : d.task = t := by rw [hd]
  have held : ∀ {w' : World G}, w'.Sane Task.plan → z.1.Grows w' → ∀ {j}, j ∈ t.parties \ G.corrupt → w'.holds d j = O j := by
    intro w' hw' gr j hj
    rw [hO j hj]
    obtain ⟨-, a, ha, rfl, da, -⟩ := tied.runs j hj
    have len : a.transcript.past.length = l.length := by rw [da, (digest_gots e).2.1]
    rw [holds_of_grows sane hw' gr ha (by omega) (by rw [da]; exact h0) (Glob.rid_suffix (by rw [da, hd]; rfl) (by rw [da, hd]; exact List.suffix_cons _ _)
      fun h0 => by simp [h0] at len; omega).symm]
    simp only [ha, Option.elim]
  have word : h.rounds[3]?.elim 0 (·.2.broadcast.word) = (d.reply 4).word := by
    have : d.past.reverse = h.rounds.map (·.2.broadcast) := by simp [hd, RoundLog.digest, e]
    rw [Transcript.reply, this, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h.rounds[3]? <;> rfl
  refine ⟨d, dt, ?_⟩
  rw [(digest_gots (t := t) e).2.2.2, word]
  refine (Gives.gather (fun _ z' => Reached g z' ∧ z.1.Grows z'.1 ∧ TagsStand t h y c (t.plan.sentAt t i (l.length + 1) σ).echo z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => Bad g key u z ∨ Raw t g (loadPoints t κ O u) d j x.2.2 true false none
      True (some <$> openMaskedKey t j key (d.reply 4).word κ.revealed) x.1 m z.2.1)
    (fun j hj m z₁ hI hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI => have s₁ := (glob hG hρ hI.1).sane; ⟨⟨reached_steady.free hf hI.1, hI.2.1.trans (free_grows hG hρ hf s₁),
      hI.2.2.grows (free_grows hG hρ hf s₁)⟩, fun j _ y => Or.imp ((bad_steady key u).free hf) fun h => h.free hf le⟩)
    ⟨hz, .refl _, tied_ready h0 sane e tied hσ i⟩ tied.runs).mono fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, ?_⟩
  swap
  · by_cases hB : Bad g key u z'
    · exact .inl hB
    · exact .inr ⟨said, hd, fun j hj => (hp j hj).resolve_left hB⟩
  have g₁ := glob hG hρ hI.1
  have z₂ := reached_steady _ _ hI.1 r hr
  have g₂ := glob hG hρ z₂
  have gr := grows_step hG hρ g₁.sane hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨z₂, hI.2.1.trans gr, hI.2.2.grows gr⟩, ?_, fun j' hj' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y =>
      Or.imp (fun h => bad_steady key u _ _ h r hr) fun h => h.spared (spares_early (x := .reply _ _ _) nofun hr _) (List.subset_append_left _ _)⟩⟩
  obtain ⟨-, a, ha, sa, da, -⟩ := id hP
  rcases hears_tied h0 g₁.sane hb e ((tied.formed l.length y (by simp [e])).congr (by simp [e])) (fun hl0 => by simp [hl0] at two) hj hP hσ
    (by rw [(sentAt_echo i _ σ).1]; exact hI.2.2) with h' | ⟨i, hi, h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    exact .inr (.inr (.inl ⟨⟨i, hi, (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm⟩, nofun⟩))
  rw [(member_done h0).2 st] at h'
  obtain ⟨a', b, κ', I, x⟩ := (strict_reply hr).resolve_left fun n => n.2 κ h'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans x.get)
  obtain rfl : κ = κ' := PartySteps.done.inj (Sum.inr.inj (Option.some.inj (h'.symm.trans x.hears)))
  by_cases hB : Bad g key u r.2
  · exact .inl hB
  obtain ⟨v, -, hb'⟩ := x.form
  have db : b.transcript = d := by rw [hb', heard, da, hd]; rfl
  have mem : b ∈ r.2.1.runs := by rw [x.runs]; exact List.mem_set (List.getElem?_eq_some_iff.1 ha).1 _
  refine .inr (.inr (.inr ⟨trivial, nofun, ?_⟩))
  subst sa
  rw [← dt]
  exact pass_settles (dt.trans ht) (dt ▸ ok) (dt ▸ h0) g₁ g₂ x db (dt ▸ hj) (held g₂.sane (hI.2.1.trans gr) hj)
    (fun h => hB (bad_steady key u _ _ h r hr)) fun h => by simp [h]
end MoulinHelped
