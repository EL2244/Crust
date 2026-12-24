import SeedEngine.Proof.Game.MidCloseInv
/-! What the middle game does at an outsider's empty round and at a message of Verdict. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Close

theorem upto_full (v : G.View) : v.upto v.len = v := by simp [View.upto, View.len]

/-- The log of Verdict after the messages `y`. -/
def toldAfter (m : Mid G) (i : G.H) (h : Past G) (y : G.H → G.Ver) : G.Dg → G.H → Option (G.H → G.Ver) :=
  if i ∈ h.P.preparers then update m.1.told h.v.now (update (m.1.told h.v.now) i (some y)) else m.1.told

theorem note_same {s : G.Sim} {rid : G.Dg} (hT : s.tracks rid = some T) : s.note rid T = s := by
  unfold Sim.note; rw [← hT, update_eq_self]

theorem right_round (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) (hB : m.2.1.F.records h.rid = some B)
    (hT : m.1.tracks h.rid = some T) (lt : h.v.len < h.P.last) (hp : i ∉ h.P.preparers) :
    sendRight X M m i n h T = .pure (.round 0, closed m i n h (.round 0) m.1.told B B.given m.2.1.F.entry) := by
  obtain ⟨-, -, -, -, -, -, -, c4, -⟩ := pending_of hs hh
  have e : sends₀ X (M h.P) m.1 i n (copy h.L) T = pure (.round 0, { m.1.note h.rid T with
      runs := put m.1.runs i n (.live { copy h.L with sent := 0 }) }) := by
    rw [sends₀, if_neg fun c => hp c.2, sends, if_pos (by exact lt), if_neg (by exact hp)]; rfl
  rw [sendRight, e, onInner_pure, note_same hT, closed, if_neg hp, put_eq (c4.trans (by rw [if_neg hp])), ← hB, update_eq_self]
  rfl

theorem enter_last {t : G.Sets → G.Stream} {x : G.Priv} {r : ℕ} (hr : ∀ p, B.req.prog.round p ≠ r) (e : G.Replies) (y : G.Entry)
    (off u : G.Replies) : (B.enter t x i r e y off u).2 = { B with given := put B.given i r (some e) } := by
  simp only [Record.enter, hr, if_false, Option.none_or, false_and]
  congr 1
  funext p
  split <;> rfl

theorem right_verdict (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) (hl : h.v.len = h.P.last) :
    ∃ g en, (∀ j, j ≠ i → g j = B.given j) ∧ (∀ j, g j 0 = B.given j 0) ∧
      (i ∈ h.P.preparers → ∀ r, 1 ≤ r → r ≤ h.sent + 1 → r ≤ h.P.depth + 1 → g i r = some (h.P.replies (h.on r).view.seen)) ∧
      sendRight X M m i n h T = (sendsVerdict X (M h.P) m.1 i (copy h.L) T (pointsF m.2.1.F)).map fun y =>
        (.verdict y, closed m i n h (.verdict y) (toldAfter m i h y) B g en) := by
  obtain ⟨B', T', hB', hT', hr, c1, c3, c4, f, c5, c6⟩ := pending_of hs hh
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  have hq : B'.req = h.L.req := hr.record.2.1
  have sh : h.P.Shape X := by have := (hs.good hX hB').shape; rwa [hq] at this
  have dl := depth_le_last h.P
  have e : sends₀ X (M h.P) m.1 i n (copy h.L) T = adv (.enter i n (h.P.replies h.v.seen) 0) >>= fun _ => adv .points >>= fun las =>
      (fun y => (.verdict y, { m.1 with runs := put m.1.runs i n (.live (copy h.L)), told := toldAfter m i h y })) <$>
        sample (sendsVerdict X (M h.P) m.1 i (copy h.L) T las) := by
    rw [sends₀, if_neg fun c => absurd hl (ne_of_lt c.1), sends, if_neg (by rw [not_lt]; exact hl.ge), plain_bind, plain_call]
    refine congrArg _ (funext fun _ => ?_)
    rw [plain_bind, plain_call]
    refine congrArg _ (funext fun _ => ?_)
    rw [plain_bind, plain_sample, ← bind_pure_comp]
    refine congrArg _ (funext fun y => ?_)
    rw [plain_pure]
    show pure (_, ({ m.1.note h.rid T with runs := _, told := _ } : G.Sim)) = _
    rw [note_same hT]; rfl
  by_cases hc : i ∈ h.P.preparers ∧ h.sent = h.P.depth
  · obtain ⟨hp, hd⟩ := hc
    have r1 : min h.sent (h.P.depth + 1) + 1 = h.P.depth + 1 := by omega
    rw [if_pos hp, r1] at c4
    obtain ⟨T₁, hT₁, hn⟩ := hs.name _ _ hB'
    obtain rfl : T₁ = T' := Option.some.inj (hT₁.symm.trans hT')
    have st : h.P.depth ≤ B'.stage := by
      have := (hr.main hp).1
      have := h.P.depth_le_span
      rw [hn.stage.1] at *
      omega
    refine ⟨put B'.given i (h.P.depth + 1) (some (B'.extend i (h.P.depth + 1) (h.P.replies h.v.seen))),
      put m.2.1.F.entry i n none, fun j hj => update_of_ne hj _ _,
      fun j => put_other _ _ fun k => by omega, fun _ r h1 h2 h3 => ?_, ?_⟩
    · by_cases c : r = h.P.depth + 1
      · subst c
        rw [put_same]
        congr 1
        have full : (h.on (h.P.depth + 1)).view = h.v := by
          show h.v.upto (h.P.depth + 1 - 1) = h.v
          rw [show h.P.depth + 1 - 1 = h.v.len by omega, upto_full]
        funext p
        rw [full, Record.extend, hq]
        split_ifs with k
        · rfl
        · have d1 := sh.depth
          have := sh.round_last p
          rw [Nat.add_sub_cancel, hr.given hp _ d1 hd.ge (Nat.le_succ _)]
          exact (Agree.upto h.v (h.P.depth - 1)).replies_at (by show h.P.round p ≤ _; change ¬ h.P.round p + 1 = _ at k; omega)
      · rw [put_other _ _ fun k => c k.2]
        exact hr.given hp r h1 (by omega) h3
    · rw [sendRight, e, onInner, seq_enter c4 c5 hB' hr.record.2.2.1 (by rw [hq]; exact ⟨hp, le_rfl, by omega⟩)]
      have nr : ∀ p, B'.req.prog.round p ≠ h.P.depth + 1 := fun p => by
        rw [hq]; have := sh.round_last p; change h.P.round p ≠ _; omega
      simp only [enter_last nr, PMF.bind_const]
      rw [seq_points]
      simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun y => ?_)
      simp only [comp, closed, if_pos hp, show min (h.sent + 1) (h.P.depth + 1) + 1 = h.P.depth + 1 + 1 by omega]
      rfl
  · refine ⟨B'.given, m.2.1.F.entry, fun _ _ => rfl, fun _ => rfl, fun hp r h1 h2 h3 => hr.given hp r h1 ?_ h3, ?_⟩
    · have : h.sent ≠ h.P.depth := fun k => hc ⟨hp, k⟩
      omega
    · have same : (if i ∈ h.P.preparers then min (h.sent + 1) (h.P.depth + 1) + 1 else 1) =
          if i ∈ h.P.preparers then min h.sent (h.P.depth + 1) + 1 else 1 := by
        split_ifs with hp
        · have : h.sent ≠ h.P.depth := fun k => hc ⟨hp, k⟩
          omega
        · rfl
      rw [sendRight, e, onInner, seq_enter_void c4 hB' (by
        rw [hq]
        rintro ⟨hp, k, -⟩
        have : h.sent ≠ h.P.depth := fun k => hc ⟨hp, k⟩
        change _ ≤ h.P.depth + 1 at k
        rw [if_pos hp] at k
        omega), seq_points]
      simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun y => ?_)
      simp only [comp, closed, same, put_eq c4]
      rw [← hB', update_eq_self]
      rfl

theorem inv_close' (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) (hc : ¬ (h.v.len < h.P.last ∧ i ∈ h.P.preparers)) :
    ∀ r ∈ (sendRight X M m i n h T).support, Inv X M r.2 (Γ.set i n (h.after r.1)) none := by
  obtain ⟨B, T', hB, hT', hr, -⟩ := pending_of hs hh
  intro r hm
  rcases hr.leads.len_le.lt_or_eq with lt | hl
  · have hp : i ∉ h.P.preparers := fun k => hc ⟨lt, k⟩
    rw [right_round hs hh hB hT lt hp, PMF.mem_support_pure_iff] at hm
    subst hm
    exact inv_after hX hs hh hB (.inl ⟨rfl, hp, rfl⟩) (fun _ _ => rfl) (fun _ => rfl) fun k => absurd k hp
  · obtain ⟨g, en, g1, g0, g2, e⟩ := right_verdict hX hs hh hB hT hl
    rw [e, PMF.mem_support_map_iff] at hm
    obtain ⟨y, -, rfl⟩ := hm
    exact inv_after hX hs hh hB (.inr ⟨y, rfl, hl, rfl⟩) g1 g0 g2

end Close
end SeedEngine.Proof.Game
