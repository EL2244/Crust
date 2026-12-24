import SeedEngine.Proof.Game.MidRoundDone
/-! The other runs. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {y : G.Entry}
  {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ}

theorem other_upto_self (v : G.View) : v.upto v.len = v := by simp [View.upto, View.len]

theorem other_senders {P : G.Program} {x : G.Spot} {j : G.H} (ho : P.owner x = some j) : P.senders x = ∅ := by
  cases x with
  | prog p => simp only [Program.owner, Program.senders] at ho ⊢; split at ho <;> simp_all
  | _ => first | rfl | exact nomatch ho

/-- A run whose label is the newest digest of the run that sends is on its name. -/
theorem At.label_rid (c : At X M m Γ i n h B T y) {j : G.H} {n' : ℕ} {k : Past G} (hk : Γ.hist j n' = some k) {r : ℕ}
    (hr : r - 1 ≤ k.v.len) (e : k.label r = h.v.now) : k.rid = h.rid := by
  have := (c.hs.same_label c.hX hk c.hh hr le_rfl (by rw [other_upto_self]; exact e)).2.2.2
  exact (congrArg View.rid this : (k.v.upto (r - 1)).rid = (h.v.upto h.v.len).rid)

theorem At.msg_other (c : At X M m Γ i n h B T y) {j : G.H} {n' : ℕ} {k : Past G} (hk : Γ.hist j n' = some k)
    (ne : (j, n') ≠ (i, n)) {r : ℕ} (hr : r - 1 ≤ k.v.len) :
    msg (newMid m i n h B T hit y u' w z pt m.2.2).1 r (k.label r) j = msg m.1 r (k.label r) j := by
  rw [new_msg, if_neg]
  rintro ⟨-, b, rfl⟩
  exact ne (by rw [(c.hs.same_run c.hX hk c.hh (c.label_rid hk hr b)).1])

theorem At.sent_apart (c : At X M m Γ i n h B T y) {j : G.H} {n' : ℕ} {k : Past G} (hk : Γ.hist j n' = some k)
    (e : k.rid ≠ h.rid) {r : ℕ} (hr : r - 1 ≤ k.v.len) (l : G.H) :
    (newMid m i n h B T hit y u' w z pt m.2.2).1.sent r (k.label r) l = m.1.sent r (k.label r) l := by
  rw [new_sent, if_neg]
  exact fun a => e (c.label_rid hk hr a.2.1)

theorem other_state (hit : Bool → Prop) {j : G.H} {n' : ℕ} (ne : (j, n') ≠ (i, n)) :
    (newMid m i n h B T hit y u' w z pt m.2.2).1.runs j n' = m.1.runs j n' ∧ (newMid m i n h B T hit y u' w z pt m.2.2).2.1.F.stand j n' = m.2.1.F.stand j n' := by
  have a : ¬ (j = i ∧ n' = n) := fun a => ne (by rw [a.1, a.2])
  exact ⟨by rw [new_runs, if_neg a], by rw [new_F, rFunc_stand, if_neg fun b => a ⟨b.1, b.2.1⟩]⟩

theorem run_same (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) {j : G.H} {n' : ℕ} {k : Past G}
    (hk : Γ.hist j n' = some k) (ne : (j, n') ≠ (i, n)) (e : k.rid = h.rid) :
    RunOk X (newMid m i n h B T hit y u' w z pt m.2.2) none j n' k (rEnter m i h B T y u' w).2 (newTrack m i h B T y u' w pt) := by
  have r : RunOk X m (some (i, n)) j n' k B T := c.hs.runAt hk (e ▸ c.hB) (e ▸ c.hT)
  have ji : j ≠ i := by
    rintro rfl
    exact ne (by rw [(c.hs.same_run c.hX hk c.hh e).1])
  have np : ¬ some (i, n) = some (j, n') := fun a => ne (Option.some.inj a).symm
  have eP : k.P = h.P := congrArg (·.prog) (c.hs.same_req hk c.hh e).2
  have le := r.sent_le
  obtain ⟨s1, s2, s3, s4, s5, -, -, -, s9⟩ := rEnter_same (m := m) (i := i) (h := h) (B := B) (T := T) (y := y) (u' := u') (w := w)
  obtain ⟨q1, q2⟩ := other_state (m := m) (h := h) (B := B) (T := T) (y := y) (u' := u') (w := w) (z := z) (pt := pt) hit ne
  have tm : ∀ p, (rEnter m i h B T y u' w).2.terms p j = B.terms p j := fun p => rEnter_terms_ne c p j fun a => ji a.1
  have cnt := r.count
  rw [if_neg np] at cnt
  refine { honest := r.honest, name := r.name, salt := ?_, leads := r.leads, clear := r.clear, tests := r.tests, record := ?_,
           count := ?_, joined := ?_, entries := r.entries, state := ?_, went := ?_, car := ?_, las := ?_, last := ?_,
           stands := ?_, given := ?_, terms := ?_, zero := ?_, lists := ?_, own := ?_, done := ?_, main := r.main, first := ?_ }
  · rw [new_F, rFunc_count]; exact r.salt
  · rw [s1, s2, s5]; exact r.record
  · rw [if_neg (fun a => nomatch a)]; exact cnt
  · intro a
    have := r.joined (a.imp_right fun b => nomatch b)
    unfold Record.Joined at this ⊢
    rw [s2, s5]; exact this
  · have := r.state
    rw [q1, q2, s9]
    revert this
    cases m.1.runs j n' with
    | live d => exact fun a => ⟨a.1, .inl (a.2.1.resolve_right np), a.2.2⟩
    | _ => exact id
  · rw [new_F, rFunc_went]; exact r.went
  · rw [s3]; exact r.car
  · rw [new_F, rFunc_store, s4]; exact r.las
  · rw [c.msg_other hk ne (by omega)]; exact r.last
  · intro x a b d
    rw [c.msg_other hk ne (by omega)]; exact r.stands x a b d
  · intro a r' b d f
    rw [rEnter_given, if_neg fun g => ji g.1]; exact r.given a r' b d f
  · intro a p b d
    have := r.terms a p b d
    rw [tm, new_world, rEnter_world]
    split_ifs at this ⊢ with f
    · rw [c.msg_other hk ne (by omega)]; exact this
    · exact this
  · intro a r' x b d f g
    rw [c.msg_other hk ne (by omega)]; exact r.zero a r' x b d f g
  · intro a r' b d f
    obtain ⟨z', g1, g2⟩ := r.lists a r' b d f
    rw [c.msg_other hk ne (by omega), new_world, rEnter_world]
    refine ⟨z', g1, fun x hx ho => ⟨?_, fun hr => ?_⟩⟩
    · have : termsAt k.P (rEnter m i h B T y u' w).2 j r' = termsAt k.P B j r' := by
        funext p; simp only [termsAt, tm]
      rw [this]; exact (g2 x hx ho).1
    · rw [← (g2 x hx ho).2 hr]
      rw [eP] at ho
      show rRecord m i h T _ _ x = _
      unfold rRecord
      rw [if_neg, if_neg]
      · exact fun g => ji (Option.some.inj (ho.symm.trans g.2.2))
      · intro g
        rw [owner_of_ends g.2.2] at ho
        cases ho
  · intro p b ho hb
    rw [rEnter_own (pt := pt) c, if_neg fun g => ji (Option.some.inj ((eP ▸ ho).symm.trans g.2.1))] at hb
    obtain ⟨g1, g2⟩ := r.own p b ho hb
    rw [c.msg_other hk ne (by omega)]; exact ⟨g1, g2⟩
  · intro a x b d f g
    have hk' : (newGhost m Γ i n h B T y u' w pt).hist j n' = some k := by rw [new_hist, if_neg fun g => ji g.1]; exact hk
    cases x <;> exact done_new c t hk' e a _ b d f g
  · rw [s9]; exact r.first

theorem run_apart (c : At X M m Γ i n h B T y) {j : G.H} {n' : ℕ} {k : Past G} (hk : Γ.hist j n' = some k) (e : k.rid ≠ h.rid)
    {B' : G.Record} {T' : G.Track} (r : RunOk X m (some (i, n)) j n' k B' T') : RunOk X (newMid m i n h B T hit y u' w z pt m.2.2) none j n' k B' T' := by
  have ne : (j, n') ≠ (i, n) := by
    rintro ⟨⟩
    exact e (by rw [Option.some.inj (hk.symm.trans c.hh)])
  have np : ¬ some (i, n) = some (j, n') := fun a => ne (Option.some.inj a).symm
  have le := r.sent_le
  obtain ⟨q1, q2⟩ := other_state (m := m) (h := h) (B := B) (T := T) (y := y) (u' := u') (w := w) (z := z) (pt := pt) hit ne
  have cnt := r.count
  rw [if_neg np] at cnt
  refine { honest := r.honest, name := r.name, salt := ?_, leads := r.leads, clear := r.clear, tests := r.tests,
           record := r.record, count := ?_, joined := ?_, entries := r.entries, state := ?_, went := ?_, car := r.car,
           las := ?_, last := ?_, stands := ?_, given := r.given, terms := ?_, zero := ?_, lists := ?_, own := ?_, done := ?_,
           main := r.main, first := r.first }
  · rw [new_F, rFunc_count]; exact r.salt
  · rw [if_neg (fun a => nomatch a)]; exact cnt
  · exact fun a => r.joined (a.imp_right fun b => nomatch b)
  · have := r.state
    rw [q1, q2]
    revert this
    cases m.1.runs j n' with
    | live d => exact fun a => ⟨a.1, .inl (a.2.1.resolve_right np), a.2.2⟩
    | _ => exact id
  · rw [new_F, rFunc_went]; exact r.went
  · rw [new_F, rFunc_store]; exact r.las
  · rw [c.msg_other hk ne (by omega)]; exact r.last
  · intro x a b d
    rw [c.msg_other hk ne (by omega)]; exact r.stands x a b d
  · intro a p b d
    have := r.terms a p b d
    rw [new_world]
    split_ifs at this ⊢ with f
    · rw [c.msg_other hk ne (by omega)]; exact this
    · exact this
  · intro a r' x b d f g
    rw [c.msg_other hk ne (by omega)]; exact r.zero a r' x b d f g
  · intro a r' b d f
    rw [c.msg_other hk ne (by omega), new_world]
    exact r.lists a r' b d f
  · intro p b ho hb
    obtain ⟨g1, g2⟩ := r.own p b ho hb
    rw [c.msg_other hk ne (by omega)]; exact ⟨g1, g2⟩
  · intro a x b d f g
    have s : ∀ l, (newMid m i n h B T hit y u' w z pt m.2.2).1.sent (k.P.when x) (k.label (k.P.when x)) l = m.1.sent (k.P.when x) (k.label (k.P.when x)) l :=
      c.sent_apart hk e (by omega)
    have s' : ∀ l, msg (newMid m i n h B T hit y u' w z pt m.2.2).1 (k.P.when x) (k.on (k.P.when x)).view.now l =
        msg m.1 (k.P.when x) (k.on (k.P.when x)).view.now l := fun l => congrArg (·.getD 0) (s l)
    have := r.done a x b d f ⟨g.1, fun l hl => s l ▸ g.2.1 l hl, fun q => funext s ▸ g.2.2 q⟩
    simp only [s', new_world, new_log_ne e, new_table, new_F, rFunc_store]
    exact this

end SeedEngine.Proof.Game
