import MoulinHelped.Proof.KeyConsistency.StepWorldStay
import MoulinHelped.Adaptive.Witness.RoundRoad
import MoulinHelped.Witness.Runs.MoreSigEarly
/-! # Runs of the static game, cut after the second reply -/
open Moulin.Engine
noncomputable section
open MoulinMajority
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness MoulinHelped.Witness.More
variable {G : Setup}

/-- From K, where no run waits, the parties of t begin a session I, and at M each has got two replies. No run begins between M and z. -/
structure Cut (g : Oracles) (t : Task G) (K M z : Play G) (I : SessionId G) (T : Table G) : Prop where
  first : ∃ xs, PathN g Play.init xs K
  idle : ∀ a ∈ K.1.runs, a.wait = none ∧ a.transcript.sid ≠ some I
  second : ∃ xs, PathN g K xs M
  third : ∃ xs, PathN g M xs z
  len : z.1.runs.length = M.1.runs.length
  table : M.1.tables.lookup I = some T
  named : ∀ a ∈ M.1.runs, a.own.1.named = fun _ => none
  fresh : ∀ c a, K.1.runs.length ≤ c → M.1.runs[c]? = some a → a.transcript.sid = some I ∧ 3 ≤ a.log.length ∧ a.result = none
  each : ∀ j ∈ hon t, ∃ a ∈ M.1.runs, a.party = j ∧ a.transcript.task = t ∧ a.transcript.past.length = 2 ∧ a.wait.isSome ∧ a.transcript.sid = some I
  committed : M.1.committed = K.1.committed
  same : M.2 = K.2
  passed : z.1.committed = passedAfter K.1.committed I
  ended : ∀ j ∈ hon t, ∃ a ∈ z.1.runs, a.party = j ∧ a.transcript.sid = some I ∧ a.result.isSome
theorem Cut.more {g : Oracles} {t : Task G} {K M z z' I T xs} (h : Cut g t K M z I T) (p : PathN g z xs z') (l : z'.1 = z.1) : Cut g t K M z' I T :=
  { h with third := h.third.elim fun _ q => ⟨_, PathN.append g q p⟩, len := l ▸ h.len, passed := l ▸ h.passed, ended := l ▸ h.ended }

variable (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
theorem early_cut (hr : ∀ n, Terse (r n)) (hn : t.receivers = ∅) (hG : G.Ok) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (hne : (hon t).Nonempty) {N : ℕ} (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ (hon t), Witness.after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool) (s' : State G)
    (hs : ∀ j ∈ (hon t), (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #(hon t) ≤ G.maxRuns)
    (hcap : ∀ j ∈ (hon t), t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ (hon t), (r 0).nonces j = .inl (numberedC t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #(hon t))
    (he : Witness.Enters g t T δ r w₀.committed (N - 1) κ ((hon t).sort (· ≤ ·)) s₀ s') :
    ∃ w' M, Road g ((N + 1) * #(hon t)) (w₀, (s₀, b)) (w', (s', b)) ∧
      HalfC t T δ r (numberedC t w₀.runs.length) (N - 1) (hon t) w' ∧ w'.runs.length = w₀.runs.length + #(hon t) ∧
      w'.committed = passedAfter w₀.committed (rid₀ t T δ r) ∧ (G.corrupt = ∅ → (∃ xs, PathN g Play.init xs (w₀, (s₀, b))) →
        (∀ a ∈ w₀.runs, a.wait = none) → Cut g t (w₀, (s₀, b)) M (w', (s', b)) (rid₀ t T δ r) T) := by
  have hN : 3 ≤ N := by simpa [L_length] using Key.SW.kept_long (hdone _ hne.choose_spec)
  have hsort : ∀ j ∈ (hon t).sort (· ≤ ·), j ∈ (hon t) := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, htg₁, htb₁, hpa₁⟩ := Packed.Wit.startsCN g t T δ r pins hδ ht (s₀, b) hs ((hon t).sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hp₁' : Road g #(hon t) _ _ := ⟨_, hp₁, fun x m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨trivial, .start _ hn⟩, by simp⟩
  have hlen₁ : w₁.runs.length = w₀.runs.length + #(hon t) := by rw [hr₁]; simp
  have hw₁ : HalfC t T δ r (numberedC t w₀.runs.length) 0 ∅ w₁ := first_halfC t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  have fly (m) (hm : m < N) (j) (hj : j ∈ (hon t)) : ∃ m' k', Witness.after t j (L t T δ r m) = .send m' k' :=
    let ⟨m', k', h, _⟩ := hcalm.fly m hm j hj; ⟨m', k', h⟩
  obtain ⟨wa, hpa, hwa, hla, hqa⟩ := rounds_road g t T δ r ht hr hδ (numberedC t w₀.runs.length) (numberedC_inj t _) hne
    hcalm (s₀, b) 2 0 w₁ (by omega) hw₁ (fun m _ hm => fly _ (by omega)) (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨w₂, hp₂, hw₂, hl₂, hq₂⟩ := rounds_road g t T δ r ht hr hδ (numberedC t w₀.runs.length) (numberedC_inj t _) hne
    hcalm (s₀, b) (N - 3) 2 wa (by omega) hwa (fun m _ hm => fly _ (by omega)) nofun
  rw [show 2 + (N - 3) = N - 1 by omega] at hw₂
  obtain ⟨w₃, hp₃, hw₃, hl₃, hq₃⟩ := pass_road g t T δ r ht hr hδ (numberedC t w₀.runs.length) (numberedC_inj t _)
    (N := N) (n := N - 1) (by omega) (by omega) hcalm κ b ((hon t).sort (· ≤ ·)) ∅ w₂ s₀ s' (sort_nodup _ _)
    (fun j hj => ⟨hsort j hj, notMem_empty _⟩) hw₂
    (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hqa, hpa₁]; exact he)
  have hne' : ((hon t).sort (· ≤ ·)) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_sort] at this; exact hne.card_pos.ne' this
  have at2 (j) (hj : j ∈ (hon t)) : wa.runs[numberedC t w₀.runs.length j]? = some (runAt t T δ r 2 j) := by simpa using hwa.runs j hj
  have sid (j) : (runAt t T δ r 2 j).transcript.sid = some (rid₀ t T δ r) := by rw [runAt_dg]; exact D_rid ..
  have pass : w₃.committed = passedAfter w₀.committed (rid₀ t T δ r) := by rw [hq₃, if_neg hne', hq₂, hqa, hpa₁]
  refine ⟨w₃, (wa, (s₀, b)), (hp₁'.trans (hpa.trans (hp₂.trans hp₃))).le (by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN; rw [length_sort, Nat.add_sub_cancel]; exact le_of_eq (by ring)), by simpa using hw₃, by rw [hl₃, hl₂, hla, hlen₁],
    pass, fun hC first idle => ⟨first, fun a m => ⟨idle a m, fun e => ?_⟩, (hp₁'.trans hpa).imp fun _ h => h.1, (hp₂.trans hp₃).imp fun _ h => h.1, hl₃.trans hl₂, hwa.table (.inl (by omega)),
    fun a m => funext fun i => hwa.named a m i (hC ▸ notMem_empty i), fun c a l e => ?_, fun j hj => ?_, hqa.trans hpa₁, rfl, pass, fun j hj => ?_⟩⟩
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem m
    have := (((sane_reached hG (first.imp fun _ h => h.1)).runs c a hc).mate (by rintro q; simp [Transcript.sid, q] at e)).2
    simp only [World.index, e, Option.bind_some, List.isSome_idxOf?, List.map_reverse, List.mem_reverse] at this
    have := lookup_isSome_iff.2 this
    rw [hun] at this; cases this
  · have lt : c - w₀.runs.length < ((hon t).sort (· ≤ ·)).length := by
      have := (List.getElem?_eq_some_iff.1 e).1
      rw [length_sort]; simp only [hla, hlen₁] at this l; omega
    have hj := hsort _ (List.getElem_mem lt)
    have := at2 _ hj
    rw [numberedC, List.Nodup.idxOf_getElem (sort_nodup _ _), Nat.add_sub_cancel' l] at this
    obtain rfl := Option.some.inj (e.symm.trans this)
    refine ⟨sid _, ?_⟩
    obtain ⟨_, _, e₁⟩ := fly 1 (by omega) _ hj
    obtain ⟨_, _, e₂⟩ := fly 2 (by omega) _ hj
    obtain ⟨k, e₀⟩ := Witness.member_first t ((hon t).sort (· ≤ ·))[c - w₀.runs.length]
    simp [runAt, e₀, e₁, e₂, Witness.heard, Witness.fresh]
  · obtain ⟨_, _, e₂⟩ := fly 2 (by omega) _ hj
    exact ⟨_, List.mem_of_getElem? (at2 j hj), runAt_seat .., by rw [runAt_dg]; rfl, by simp [runAt_dg, D, L_length],
      by rw [(runAt_wait t T δ r e₂ nofun).1]; rfl, sid j⟩
  · have e := hw₃.runs j hj
    rw [if_pos (by simpa using hj)] at e
    refine ⟨_, List.mem_of_getElem? e, runAt_seat .., by rw [runAt_dg]; exact D_rid .., ?_⟩
    have d := hdone j hj
    rw [show N = N - 1 + 1 by omega] at d
    simp only [runAt, d]; rfl

end MoulinHelped.Fast.Witness
