import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.JoinLinked
import Refine.MoulinMajorityFull.Proof.StreamHash
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

theorem rf_getD_prefix {α : Type} {l l' : List α} (hp : l <+: l') {i : ℕ} (hi : i < l.length) (d : α) :
    l'.getD i d = l.getD i d := by
  obtain ⟨t, rfl⟩ := hp
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem rf_secrets_framed {s s' : Safe G} {l : Link G} {H : Here G} (h : Secrets s l H) (hk : s.kems <+: s'.kems)
    (hp : s.pairs <+: s'.pairs) (hn : s.names <+: s'.names)
    (hr : 1 ≤ l.n → ∀ j ∈ l.task.partners l.party, l.runs j < s.names.length) : Secrets s' l H := by
  refine ⟨fun j => ?_, ?_, fun c hc => ?_, h.audited, fun j hj hne hn1 => ?_, fun h1 j hj => ?_⟩
  · obtain ⟨e1, e2⟩ := h.sent j
    refine ⟨e1, ?_⟩
    rcases e2 with e2 | e2
    · left
      by_cases hi : (l.sent j).2 < s.kems.length
      · rw [rf_getD_prefix hk hi]; exact e2
      · exfalso
        rw [List.getD_eq_default _ _ (by omega)] at e2
        have := congrArg List.length e2
        simp at this
    · exact Or.inr e2
  · rw [← h.seeds]
    refine List.map_congr_left fun c hc => rf_getD_prefix hn (h.seedsIn c hc) _
  · exact lt_of_lt_of_le (h.seedsIn c hc) (hn.length_le)
  · obtain ⟨e1, e2⟩ := h.keys j hj hne hn1
    exact ⟨by rw [rf_getD_prefix hp e2]; exact e1, lt_of_lt_of_le e2 hp.length_le⟩
  · rw [rf_getD_prefix hn (hr h1 j hj)]; exact h.runs h1 j hj

section
variable {o : Option ℕ} {os os' : OnState G} (hF : Framed o os os') (hN : NamesIn os)
include hF hN

theorem rf_mirrorE_framed {K : Kem} {c : ℕ} (hc : o ≠ some c) {β : Type} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (h : MirrorE K os c p rest) : MirrorE K os' c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  obtain ⟨hl', he, -⟩ := hF.links c l hc h1
  refine ⟨l, e, a, kf, lock, hl', h2, rf_secrets_framed h3 hF.kems hF.pairs hF.names (hN c l h1), h4,
    (by rw [he e h4]; exact h5), h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, fun hn j hj => ?_⟩
  have e18 := h18 hn j hj
  by_cases hi : (l.sent j).2 < os.2.1.kems.length
  · rw [rf_getD_prefix hF.kems hi]; exact e18
  · exfalso
    rw [List.getD_eq_default _ _ (by omega)] at e18
    have := congrArg List.length e18
    simp at this

theorem rf_mirrorEH_framed {K : Kem} {c : ℕ} (hc : o ≠ some c) {β : Type} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (h : MirrorEH K os c p rest) : MirrorEH K os' c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  obtain ⟨hl', he, -⟩ := hF.links c l hc h1
  refine ⟨l, e, a, kf, lock, hl', h2, rf_secrets_framed h3 hF.kems hF.pairs hF.names (hN c l h1), h4,
    (by rw [he e h4]; exact h5), h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, fun hn j hj => ?_⟩
  have e18 := h18 hn j hj
  by_cases hi : (l.sent j).2 < os.2.1.kems.length
  · rw [rf_getD_prefix hF.kems hi]; exact e18
  · exfalso
    rw [List.getD_eq_default _ _ (by omega)] at e18
    have := congrArg List.length e18
    simp at this

theorem rf_mirrorL_framed {K : Kem} {c : ℕ} (hc : o ≠ some c) {β γ : Type} {p : Paused G β} {keep : OutputShares}
    {serve : (x : Ask) → Run G x.Ans} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β}
    (h : MirrorL K os c p keep serve fin rest) : MirrorL K os' c p keep serve fin rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, hr⟩ := h
  obtain ⟨hl', -, he⟩ := hF.links c l hc h1
  exact ⟨l, e, a, kf, lock, hl', h2, rf_secrets_framed h3 hF.kems hF.pairs hF.names (hN c l h1), h4,
    (by rw [he e h4]; exact h5), hr⟩
end

theorem rf_share_recs {z z' : State G} (hr : z'.stored = z.stored) (t : MoulinMajority.Task G) (j : Party G) : z'.share t j = z.share t j := by
  cases t <;> simp only [State.share, hr]

section
variable {o : Option ℕ} {os os' : OnState G} (hF : Framed o os os') (hN : NamesIn os) (hrecs : os'.1.2.2.2.stored = os.1.2.2.2.stored)
include hF hN hrecs

theorem rf_joined_framed {K : Kem} {β : Type} {view : β → Ending} {d : Duty G} {c : ℕ} (hc : o ≠ some c) {p : Paused G β}
    (h : Joined K view d os c p) : Joined K view d os' c p :=
  Joined.frame h (fun rest m => rf_mirrorE_framed hF hN hc m) (fun _ _ _ _ _ m => rf_mirrorL_framed hF hN hc m)
    (fun v e => by rw [rf_share_recs hrecs]; exact e)

theorem rf_joinedAny_framed {K : Kem} {β : Type} {view : β → Ending} {d : Duty G} {c : ℕ} (hc : o ≠ some c) {p : Paused G β}
    (h : JoinedAny K view d os c p) : JoinedAny K view d os' c p := by
  rcases h with ⟨hnh, hj⟩ | ⟨hh, rest, hm, hr⟩
  · exact .inl ⟨hnh, rf_joined_framed hF hN hrecs hc hj⟩
  · exact .inr ⟨hh, rest, rf_mirrorEH_framed hF hN hc hm, hr⟩

variable {B W : Type}
theorem rf_chainTied_framed {pq : QParts B W} {K : Kem} {X : Tables} {rs : List (ℕ × Bytes × Bytes)} {r : RunOf G}
    {ch : Chain (DutyQ B W)} (hc : o ≠ some r.c) (h : ChainTied pq K X rs os r ch) : ChainTied pq K X rs os' r ch := by
  obtain ⟨γ, P, p, R, view, d, t, hR, hm, hat, hj, hhelp, hr, hns, hsw, hfp, hAt, hst, hl, hsp⟩ := h
  exact ⟨γ, P, p, R, view, d, t, hR, hm, hat, rf_joinedAny_framed hF hN hrecs hc hj, hhelp, hr, hns, hsw, hfp, hAt, hst, hl, hsp⟩

theorem rf_runsTied_framed {pq : QParts B W} {K : Kem} {X : Tables} {rs : List (ℕ × Bytes × Bytes)} {p : Proc G}
    {q : PartyQ (DutyQ B W) B ApprovalsQ} (hc : ∀ e ∈ p.runs, o ≠ some e.2.c) (h : RunsTied pq K X rs os p q) :
    RunsTied pq K X rs os' p q :=
  fun c0 o0 f ch hw => let ⟨r, hr, e1, e2, e3, e4⟩ := h c0 o0 f ch hw
    ⟨r, hr, e1, e2, e3, rf_chainTied_framed hF hN hrecs (hc r hr) e4⟩

theorem rf_procTied_framed {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d : Approvals.Hosts G} {h : Party G}
    {p : Proc G} {q : SignerQ B W} (hp : ProcTied pq K X s d os h p q) (hc : ∀ e ∈ p.runs, o ≠ some e.2.c)
    (hlt : ∀ e ∈ p.runs, e.2.c < os.1.1.links.length) : ProcTied pq K X s d os' h p q := by
  refine { hp with
    runs := rf_runsTied_framed hF hN hrecs hc hp.runs
    closed := fun e he hw => ⟨fun l hl => ?_, (hp.closed e he hw).2⟩
    seeded := ?_ }
  · have hl0 : os.1.1.links[e.2.c]? = some (os.1.1.links[e.2.c]'(hlt e he)) := List.getElem?_eq_getElem _
    obtain ⟨hl1, -⟩ := hF.links e.2.c _ (hc e he) hl0
    rw [hl1] at hl; obtain rfl := Option.some_inj.mp hl
    exact (hp.closed e he hw).1 _ hl0
  · rw [hF.seeds]; exact hp.seeded
end
end Refine.MoulinMajorityFull
