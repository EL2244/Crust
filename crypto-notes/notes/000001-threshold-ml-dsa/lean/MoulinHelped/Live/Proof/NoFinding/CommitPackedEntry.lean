import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Packed.NameLoad
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Name
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z : St (later G g)} {t : Task G} {m : CoordRuns G}
variable {key : KeyInfo} {u : ℕ → Vals}
theorem door_load_packed_with (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {S key K} (ht : t = .batch S key K) (ok : t.Ok)
    (hk : t.slots ≠ 0) (hz : Reached g z) {h : RoundLog G} {c : Party G → ℕ} (tied : Tied t h c m z.1) {i : Party G} (hi : i ∈ t.holders)
    {κ : PrepResult G} (done : (t.plan.party t i).after h.gots = .done κ) (u : ℕ → Vals) (O : Party G → PartyState G)
    (hO : ∀ j ∈ t.parties \ G.corrupt, O j = (z.1.runs[c j]?).elim ⟨0, 0, 0⟩ z.1.own) :
    ∃ d, d.task = t.afterCommit ∧ Door t.afterCommit g (loadPoints t κ O u) d key u h.last (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c none
      True (fun j => some <$> openMaskedKey t.afterCommit j key (h.rounds[6]?.elim 0 (·.2.broadcast.word)) κ.revealed) m z t.parties := by
  have hb : t.Batch := ⟨ok, S, key, K, ht⟩
  have pok : Ok t := ⟨hG, ok, hk⟩
  have sane := (glob hG hρ hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  obtain ⟨-, -, -, -, -, short, -⟩ := waits_run pok sane e (tied.runs j₀ hj₀)
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := ⟨_, rfl⟩
  obtain ⟨len, go, hκ, doneAt⟩ := lock_done pok e short hi done
  rw [← hd] at go hκ
  have dt : d.task = t := by rw [hd]
  have dk : d.task.slots ≠ 0 := dt ▸ hk
  have dlen : d.past.length = 18 := by rw [hd]; simp [(digest_gots (t := t) e).2.1, len]
  have held : ∀ {w' : World G}, w'.Sane Task.plan → z.1.Grows w' → ∀ {j}, j ∈ t.parties \ G.corrupt → w'.holds d j = O j := by
    intro w' hw' gr j hj
    rw [hO j hj]
    obtain ⟨-, a, ha, rfl, da, -⟩ := tied.runs j hj
    have la : a.transcript.past.length = l.length := by rw [da, (digest_gots e).2.1]
    rw [holds_of_grows' sane hw' gr ha (by rw [la, da]; show (if t.slots = 0 then 2 else 10) ≤ l.length; rw [if_neg hk]; omega)
      (Glob.rid_suffix (by rw [da, hd]; rfl) (by rw [da, hd]; exact List.suffix_cons _ _) fun h0 => by simp [h0] at la; omega).symm]
    simp only [ha, Option.elim]
  have word : h.rounds[6]?.elim 0 (·.2.broadcast.word) = (d.afterCommit.reply 4).word := by
    have : d.past.reverse = h.rounds.map (·.2.broadcast) := by simp [hd, RoundLog.digest, e]
    rw [after_reply_four dk (by omega), Transcript.reply, this, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h.rounds[6]? <;> rfl
  have echoed (j : Party G) (hj : j ∈ t.holders) : (sentAt t (h.digest t).reply j (l.length + 1)).echo = t.parties := by
    rw [sentAt_echo, if_pos (by omega), echo_holder hj]
  have sub (j : Party G) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : j ∈ t.parties \ G.corrupt := by
    rw [Task.after_old] at hj
    exact mem_sdiff.2 ⟨Task.holders_subset _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  have kept (j : Party G) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : j ∈ t.holders := by rw [Task.after_old] at hj; exact (mem_sdiff.1 hj).1
  refine ⟨d.afterCommit, by rw [Transcript.after_t, dt], ?_⟩
  rw [(digest_gots (t := t) e).2.2.2, word]
  refine (Gives.gather (fun _ z' => Reached g z' ∧ z.1.Grows z'.1 ∧ TagsStand t h y c t.parties z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => Bad g key u z ∨ Raw t.afterCommit g (loadPoints t κ O u) d.afterCommit j x.2.2 true
      false none True (some <$> openMaskedKey t.afterCommit j key (d.afterCommit.reply 4).word κ.revealed) x.1 m z.2.1 t.parties)
    (fun j hj m z₁ hI hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI => have s₁ := (glob hG hρ hI.1).sane; ⟨⟨reached_steady.free hf hI.1, hI.2.1.trans (free_grows hG hρ hf s₁),
      hI.2.2.grows (free_grows hG hρ hf s₁)⟩, fun j _ y => Or.imp ((bad_steady key u).free hf) fun h => h.free hf le⟩)
    ⟨hz, .refl _, echoed i hi ▸ tied_ready pok sane e tied i⟩ fun j hj => tied.runs j (sub j hj)).mono
      fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, ?_⟩
  swap
  · by_cases hB : Bad g key u z'
    · exact .inl hB
    · exact .inr ⟨said, hd, fun j hj => (hp j hj).resolve_left hB⟩
  have hj' := sub j hj
  have g₁ := glob hG hρ hI.1
  have z₂ := reached_steady _ _ hI.1 r hr
  have g₂ := glob hG hρ z₂
  have gr := grows_step hG hρ g₁.sane hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨z₂, hI.2.1.trans gr, hI.2.2.grows gr⟩, ?_, fun j' hj'' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied (sub j' hj'') hj' (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y =>
      Or.imp (fun h => bad_steady key u _ _ h r hr) fun h => h.spared (spares_early (x := .reply _ _ _) nofun hr _) (List.subset_append_left _ _)⟩⟩
  obtain ⟨-, a, ha, sa, da, -⟩ := id hP
  rcases hears_tied pok g₁.sane hb e ((tied.formed l.length y (by simp [e])).congr (by simp [e])) (fun hl0 => by simp [hl0] at len)
    hj' hP (by rw [echoed j (kept j hj)]; exact hI.2.2) with h' | ⟨i', hi', h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    exact .inr (.inr (.inl ⟨⟨i', hi', (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm⟩, nofun⟩))
  rw [doneAt j (kept j hj)] at h'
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
  have hk' : a.party ∈ d.task.holders \ G.corrupt := by rw [dt]; exact mem_sdiff.2 ⟨kept _ hj, (mem_sdiff.1 hj).2⟩
  rw [← dt]
  exact pass_settles_packed (dt.trans ht) (dt ▸ ok) dk g₁ g₂ x db hk' (held g₂.sane (hI.2.1.trans gr) hj')
    (fun h => hB (bad_steady key u _ _ h r hr)) fun h => by simp [h]
end MoulinHelped.Packed.Name
