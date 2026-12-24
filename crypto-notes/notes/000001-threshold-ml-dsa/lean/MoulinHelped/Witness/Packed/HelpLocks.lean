import MoulinHelped.Witness.Packed.HelpLock
import MoulinHelped.Witness.Packed.HelpShow
import MoulinHelped.Witness.Packed.LatePlan
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair}

theorem help_kept (ht : Ok t) (h : HubOk rH) (hg : Goes t (γOf t rH T (dithOf t δ)) 17) (j : Party G) :
    ∀ n ≤ 17, (runK t T δ (vw t rH T δ) n j).result = none
  | 0, _ => by simp only [runK]; split <;> rfl
  | n + 1, hn => by
    obtain ⟨k, hk⟩ := after_runK ht h (T := T) (δ := δ) (show n + 1 < 18 by omega) (hg.mono (by omega)) j
    have ih := help_kept ht h hg j n (by omega)
    simp only [runK, vw] at ih ⊢
    rw [hk]
    simpa [heard] using ih

theorem help_fail (ht : Ok t) (h : HubOk rH) (hg : Goes t (γOf t rH T (dithOf t δ)) 17) {j : Party G}
    (hj : j ∉ t.holders) {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)}
    (hk : Witness.after t j (LK (vw t rH T δ) 17) = .send m k) (r : Broadcast G) : k r r.list = .fail := by
  set d : Transcript G := ⟨t, r :: (DK t (vw t rH T δ) 17).past⟩
  have hs := stages G t ht t.plan j d rfl
  have hlen : d.past.length = 18 := by simp [d, DK, LK_length]
  simp only [hlen] at hs
  have hrep : ∀ e ≤ 17, d.reply e = γOf t rH T (dithOf t δ) e := fun e he => by
    rw [← DK_reply h (show 1 ≤ 17 by omega) he]
    simp only [d, Transcript.reply, List.reverse_cons]
    rw [List.getD_append _ _ _ _ (by simp [DK, LK_length]; omega)]
  have hgd : Goes t d.reply 17 := (goes_congr hrep).2 hg
  have e1 := (hs.2.1 le_rfl hgd).1
  rw [if_neg hj] at e1
  have e2 : (t.plan.party t j).after d.gots = (Witness.after t j (LK (vw t rH T δ) 17)).after [(r, r.list)] := by
    simp only [Witness.after, d, Transcript.gots, DK, List.reverse_cons, List.reverse_reverse, List.map_append, List.map_cons,
      List.map_nil, PartySteps.after_append]
  rw [e2, hk] at e1
  simpa [PartySteps.after_nil] using e1

theorem helpLocks (g : Oracles) : LocksK g := by
  intro z key T δ y₀ y z' x h5 ha σ
  have hhome : key.committee = 0 := h5.2.1
  have ht : Ok (tk key) := tp_pack hhome
  have hs3 : s3 ∈ hon (tk key) := (hon_five hhome).2 (by decide)
  have hs3t : s3 ∉ three := by simp [three, s3]
  have hs3k : s3 ∉ (tk key).holders := by rw [tk_holders hhome]; exact hs3t
  have hr := ha.half₂.runs s3 hs3
  rw [if_neg hs3t] at hr
  obtain ⟨k, hk⟩ := after_runK ht (hubK_ok _ _) (T := T) (δ := δ) (show 17 < 18 by omega) ha.goes s3
  obtain ⟨hwait, hhead⟩ := runK_wait (tk key) T δ _ hk (fun h => absurd h (by omega))
  refine ⟨hr, by rw [runK_dg]; rfl, by rw [runK_seat]; exact hs3k, by rw [runK_seat, mem_C]; decide,
    ⟨_, by rw [hhead]; rfl, by simp [sentAt_step]⟩, by rw [hwait]; rfl, fun r p yy hy => ?_⟩
  exact help_reply_ends (at' Task.plan g) z'.1 σ hr hwait hhead (sentAt_spread _ _ _)
    (help_kept ht (hubK_ok _ _) ha.goes s3 17 le_rfl) (by rw [runK_dg]; simp [DK, LK_length])
    (help_fail ht (hubK_ok _ _) ha.goes hs3k hk) r p yy hy

theorem helpShows (g : Oracles) : ShowsLifts five g := help_shows
end MoulinHelped.Packed.Wit
