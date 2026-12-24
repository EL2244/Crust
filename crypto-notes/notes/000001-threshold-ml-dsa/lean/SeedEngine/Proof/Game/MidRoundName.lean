import SeedEngine.Proof.Game.MidRoundNameTools
/-! The names. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {y : G.Entry}
  {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ}

namespace RoundName

theorem worlds_new {rid : G.Dg} {a : G.Stream} (hB : m.2.1.F.records h.rid = some B)
    (k : worlds M true m.2.1 rid (fun _ => True) a) : worlds M true (newMid m i n h B T hit y u' w z pt m.2.2).2.1 rid (fun _ => True) a := by
  unfold worlds at k ⊢
  simp only [if_true] at k ⊢
  intro B' e
  rw [new_F, rFunc_records hB] at e
  rw [new_handAt, new_F, rFunc_streams]
  split_ifs at e with d
  · obtain rfl := Option.some.inj e
    subst d
    have s := (rEnter_same (m := m) (i := i) (h := h) (B := B) (T := T) (y := y) (u' := u') (w := w)).2.1
    have q : handAt m.2.1 h.rid (rEnter m i h B T y u' w).2 a = handAt m.2.1 h.rid B a := by unfold rEnter; split_ifs <;> rfl
    rw [q, s]
    exact k B hB
  · exact k B' e

theorem calm_new (c : At X M m Γ i n h B T y) (hd : ¬ T.doomed) (p : G.Place) (hl : ((newMid m i n h B T hit y u' w z pt m.2.2).2.1.log h.rid (.prog p)).isSome)
    (hp : h.P.Loose p ∨ h.P.Opens p .covered) : (newMid m i n h B T hit y u' w z pt m.2.2).2.1.asked h.rid p := by
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 hl
  rw [new_asked]
  rcases log_cases e with a | a | ⟨k, a, -⟩
  · refine .inl ((c.name.calm hd).2.2.1 p (by rw [a]; rfl) ?_)
    rw [c.req]; exact hp
  · obtain ⟨-, r, o, wa⟩ := mem_filter.1 a
    have hs := c.name.no_spoil hd
    have ho : h.P.owner (.prog p) = none := by
      rcases hp with ⟨S, φ, t, q⟩ | ⟨S, φ, q⟩ <;> simp only [Program.owner, q]
    have he : rEnds m i h (.prog p) := o.elim id fun o => by rw [ho] at o; exact nomatch o.2
    have wa' : h.P.Matched p ∧ T.record (.prog p) = none := by simpa only [Wanted, hs, Option.isSome_none, Bool.false_eq_true, if_false] using wa
    exact .inr ⟨rfl, mem_filter.2 ⟨mem_univ _, ⟨he, hs, wa'.2, .inr ⟨hd, hp.imp id fun o => ⟨_, o⟩⟩⟩, wa'.1⟩, a⟩
  · cases a

theorem matched_new (c : At X M m Γ i n h B T y) (hs : T.spoil = none) (p : G.Place) (b) (hm : h.P.Matched p)
    (e : (newTrack m i h B T y u' w pt).record (.prog p) = some b) :
    ∃ v z', (newMid m i n h B T hit y u' w z pt m.2.2).2.1.log h.rid (.prog p) = some (v, z', b) ∧ (¬ T.doomed ∨ ¬ h.P.Sealed →
      h.P.before (h.P.round p) (h.P.replies v) = h.P.before (h.P.round p) (h.P.replies T.main.seen)) := by
  have old : T.record (.prog p) = some b → ∃ v z', (newMid m i n h B T hit y u' w z pt m.2.2).2.1.log h.rid (.prog p) = some (v, z', b) ∧ (¬ T.doomed ∨ ¬ h.P.Sealed →
      h.P.before (h.P.round p) (h.P.replies v) = h.P.before (h.P.round p) (h.P.replies T.main.seen)) := fun a => by
    have k := c.name.matched hs p b
    rw [c.req] at k
    obtain ⟨v, z', l, q⟩ := k hm a
    exact ⟨v, z', log_keep l, q⟩
  rw [record_prog] at e
  split_ifs at e with d
  · obtain rfl := Option.some.inj e
    cases r : T.record (.prog p) with
    | some b => rw [tau_kept hs r] at old ⊢; exact old r
    | none =>
      have wa : Spot.prog p ∈ rWant m i h T := mem_filter.2 ⟨mem_univ _, d.1, d.2, by
        simp only [Wanted, hs, Option.isSome_none, Bool.false_eq_true, if_false]; exact ⟨hm, r⟩⟩
      refine ⟨h.v.seen, 0, ?_, fun a => ?_⟩
      · rw [new_log, if_pos wa, c.unlogged (.inl wa), tau_fresh hs r hm]; rfl
      · have sp := c.name.spoil
        rw [hs, c.req] at sp
        have hd : ¬ T.doomed := a.elim id fun a d => a (sp.2.2 d)
        have hw : h.P.when (.prog p) = h.v.len + 1 := d.2.elim (·.1) (·.1)
        exact before_main c hd (by rw [← when_prog d.1.1]; omega)
  · exact old e

theorem truths_new (c : At X M m Γ i n h B T y) (hs : T.spoil = none) (ns : ¬ h.P.Sealed) (p : G.Place) (b) (x : G.Priv)
    (e : (newTrack m i h B T y u' w pt).record (.prog p) = some b) (nl : ¬ h.P.Loose p) :
    h.P.round p ≤ T.main.len + 1 ∧
      b = h.P.truth (m.2.1.world h.rid B).toHand (B.privs x) (h.P.replies T.main.seen) p := by
  rw [record_prog] at e
  split_ifs at e with d
  · obtain rfl := Option.some.inj e
    have sp := c.name.spoil
    rw [hs, c.req] at sp
    have hd : ¬ T.doomed := fun d => ns (sp.2.2 d)
    have hw : h.P.round p = h.v.len + 1 := by rw [← when_prog d.1.1]; exact d.2.elim (·.1) (·.1)
    have hf := formed_of d.1 nl
    refine ⟨by have := ((c.run.main c.hp).2 hd).2; omega, ?_⟩
    rw [newTau_true c d.1 d.2 (fun _ _ e => nomatch e), actual_prog (.inr hf), truth_before (before_main c hd hw.le),
      truth_privs c hf _ _ x]
  · have k := c.name.truths hs
    rw [c.req] at k
    exact k ns p b x e nl

end RoundName
open RoundName

theorem name_same (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) :
    NameOk X M (newMid m i n h B T hit y u' w z pt m.2.2) (newGhost m Γ i n h B T y u' w pt) h.rid (rEnter m i h B T y u' w).2 (newTrack m i h B T y u' w pt) := by
  have k := c.name
  have q := c.req
  have qP : B.req.prog = h.P := congrArg Request.prog q
  have quiet : ∀ p j, ((rEnter m i h B T y u' w).2.terms p j).isSome → (B.priv j).isSome ∧ j ∈ B.req.prog.preparers ∧
      j ∈ B.req.prog.senders (.prog p) ∧ B.req.prog.IsSum (.prog p) := fun p j e => by
    by_cases a : j = i ∧ h.P.IsSum (.prog p) ∧ h.P.round p = h.v.len + 1 ∧ i ∈ h.P.senders (.prog p)
    · rw [a.1, q, c.run.record.2.2.1]; exact ⟨rfl, c.hp, a.2.2.2, a.2.1⟩
    · rw [rEnter_terms_ne c p j a] at e; exact k.quiet p j e
  have owned : ∀ p, ((rEnter m i h B T y u' w).2.own p).isSome → B.req.prog.Given (.prog p) ∧
      ∃ j, B.req.prog.owner (.prog p) = some j ∧ (B.priv j).isSome := fun p e => by
    rw [rEnter_own (pt := pt) c] at e
    split_ifs at e with a
    · rw [q]; exact ⟨a.2.2, i, a.2.1, by rw [c.run.record.2.2.1]; rfl⟩
    · exact k.owned p e
  have unborn : ∀ j, (rEnter m i h B T y u' w).2.given j 0 = none := fun j => by
    rw [rEnter_given, if_neg fun a => nomatch a.2.1]; exact k.unborn j
  have nf : B.first = none := c.hs.not_first c.hh c.hp (by rw [c.sent]; exact c.lt.le) c.hB
  have e : (rEnter m i h B T y u' w).2 = { B with
      given := (rEnter m i h B T y u' w).2.given, terms := (rEnter m i h B T y u' w).2.terms,
      own := (rEnter m i h B T y u' w).2.own } := by unfold rEnter; split_ifs <;> rfl
  rw [e]
  generalize (rEnter m i h B T y u' w).2.given = gv at unborn ⊢
  generalize (rEnter m i h B T y u' w).2.terms = tm at quiet ⊢
  generalize (rEnter m i h B T y u' w).2.own = ow at owned ⊢
  refine ⟨?_, ?_, fun j => ⟨(k.started j).1.trans (started c.hh j _), (k.started j).2⟩, k.one, quiet, owned, ?_, ?_, ?_, ?_, ?_,
    fun hd => ?_, fun hd => ?_, ?_, fun x b r => ?_, fun hs ns p b x r nl => ?_, fun x l r => ?_, fun hs p b hm r => ?_,
    fun g ys r => (nomatch nf.symm.trans r), fun g ys r => (nomatch nf.symm.trans r), unborn⟩
  · rw [new_streams]; exact k.carries
  · rw [new_world]; exact k.values
  · rw [new_world]; exact k.track
  · rw [new_F, rFunc_made]; exact k.source
  · rw [new_F, rFunc_streams]; exact k.pin
  · refine ⟨k.stage.1, k.stage.2.1, k.stage.2.2.1, k.stage.2.2.2.1, k.stage.2.2.2.2.imp id ?_⟩
    rintro ⟨j, n', g, a1, a2, a3, a4⟩
    obtain ⟨g', b1, b2, b3, -⟩ := RoundName.lift (m := m) (B := B) (T := T) (y := y) (u' := u') (w := w) (pt := pt) c.hh a1
    exact ⟨j, n', g', b1, (congrArg View.rid b3).trans a2, (by show j ∈ g'.L.req.prog.preparers; rw [b2]; exact a3), b3 ▸ a4⟩
  · refine k.main.imp id ?_
    rintro ⟨j, n', g, a1, a2, a3, a4⟩
    obtain ⟨g', b1, b2, b3, -⟩ := RoundName.lift (m := m) (B := B) (T := T) (y := y) (u' := u') (w := w) (pt := pt) c.hh a1
    exact ⟨j, n', g', b1, (congrArg View.rid b3).trans a2, (by show j ∈ g'.L.req.prog.preparers; rw [b2]; exact a3), b3 ▸ a4⟩
  · obtain ⟨c1, c2, -, c4⟩ := k.calm hd
    refine ⟨c1, c2, fun p hl hp => calm_new c hd p hl (by rw [← qP]; exact hp), fun ns p hf hr => ?_⟩
    have r := c4 ns p hf hr
    rw [record_prog]
    split_ifs
    · rw [tau_kept (k.no_spoil hd) r]; rfl
    · exact r
  · rw [new_world]
    refine (k.doom hd).imp ?_ id
    rintro ⟨j, n', g, r, a1, a2, a3, a4⟩
    obtain ⟨g', b1, b2, b3, -⟩ := RoundName.lift (m := m) (B := B) (T := T) (y := y) (u' := u') (w := w) (pt := pt) c.hh a1
    exact ⟨j, n', g', r, b1, (congrArg View.rid b3).trans a2, (by show j ∈ g'.L.req.prog.preparers; rw [b2]; exact a3), b3 ▸ a4⟩
  · have sp := k.spoil
    show match T.spoil with | none => _ | some W => _
    cases hs : T.spoil with
    | none => rw [hs] at sp; exact sp
    | some W =>
      rw [hs] at sp
      obtain ⟨s1, s2, s3, s4, s5, a, s6, s7, s8⟩ := sp
      exact ⟨s1, s2, s3, s4, s5, a, s6, by rw [new_handAt]; exact s7, worlds_new c.hB s8⟩
  · rcases record_cases r with a | a
    · exact ⟨q ▸ a.1, .inl (closed_new c a.2)⟩
    · exact ⟨(k.recorded x b a).1, (k.recorded x b a).2.imp (closed_lift c.hh) id⟩
  · rw [new_world]
    have := truths_new (u' := u') (w := w) (pt := pt) c hs (by rw [← qP]; exact ns) p b x r (by rw [← qP]; exact nl)
    rw [← qP] at this; exact this
  · show Hidden B.req.prog x ∧ _
    rcases log_cases r with a | a | ⟨j, rfl, a1, a2⟩
    · exact ⟨(k.logged x l a).1, record_keep (k.logged x l a).2⟩
    · obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 a
      refine ⟨?_, record_new a1 a2⟩
      rw [q]
      cases x with
      | prog p => exact a3.1
      | _ => exact a1
    · obtain ⟨b1, b2⟩ := part_recorded a1 a2
      exact ⟨q ▸ b1, record_new b1 (.inr ⟨b2, rfl⟩)⟩
  · have := matched_new (hit := hit) (z := z) c hs p b (by rw [← qP]; exact hm) r
    show ∃ v z', _ ∧ (_ ∨ ¬ B.req.prog.Sealed → B.req.prog.before (B.req.prog.round p) (B.req.prog.replies v) =
      B.req.prog.before (B.req.prog.round p) (B.req.prog.replies _))
    rw [q]; exact this

theorem name_apart (c : At X M m Γ i n h B T y) {rid : G.Dg} (e : rid ≠ h.rid) {B' : G.Record} {T' : G.Track}
    (hB : m.2.1.F.records rid = some B') (r : NameOk X M m Γ rid B' T') : NameOk X M (newMid m i n h B T hit y u' w z pt m.2.2) (newGhost m Γ i n h B T y u' w pt) rid B' T' := by
  refine ⟨?_, ?_, fun j => ⟨(r.started j).1.trans (started c.hh j _), (r.started j).2⟩, r.one, r.quiet, r.owned, ?_, ?_, ?_, ?_,
    ?_, fun hd => ?_, fun hd => ?_, ?_, fun x b a => ?_, ?_, ?_, ?_, fun g ys a => ?_, r.peak, r.unborn⟩
  · rw [new_streams]; exact r.carries
  · rw [new_world]; exact r.values
  · rw [new_world]; exact r.track
  · rw [new_F, rFunc_made]; exact r.source
  · rw [new_F, rFunc_streams]; exact r.pin
  · refine ⟨r.stage.1, r.stage.2.1, r.stage.2.2.1, r.stage.2.2.2.1, r.stage.2.2.2.2.imp id ?_⟩
    rintro ⟨j, n', g, a1, a2, a3, a4⟩
    obtain ⟨g', b1, b2, b3, -⟩ := RoundName.lift (m := m) (B := B) (T := T) (y := y) (u' := u') (w := w) (pt := pt) c.hh a1
    exact ⟨j, n', g', b1, (congrArg View.rid b3).trans a2, (by show j ∈ g'.L.req.prog.preparers; rw [b2]; exact a3), b3 ▸ a4⟩
  · refine r.main.imp id ?_
    rintro ⟨j, n', g, a1, a2, a3, a4⟩
    obtain ⟨g', b1, b2, b3, -⟩ := RoundName.lift (m := m) (B := B) (T := T) (y := y) (u' := u') (w := w) (pt := pt) c.hh a1
    exact ⟨j, n', g', b1, (congrArg View.rid b3).trans a2, (by show j ∈ g'.L.req.prog.preparers; rw [b2]; exact a3), b3 ▸ a4⟩
  · obtain ⟨c1, c2, c3, c4⟩ := r.calm hd
    refine ⟨c1, c2, fun p hl hp => ?_, c4⟩
    rw [new_log_ne e] at hl
    exact (new_asked _ _).2 (.inl (c3 p hl hp))
  · rw [new_world]
    refine (r.doom hd).imp ?_ id
    rintro ⟨j, n', g, k, a1, a2, a3, a4⟩
    obtain ⟨g', b1, b2, b3, -⟩ := RoundName.lift (m := m) (B := B) (T := T) (y := y) (u' := u') (w := w) (pt := pt) c.hh a1
    exact ⟨j, n', g', k, b1, (congrArg View.rid b3).trans a2, (by show j ∈ g'.L.req.prog.preparers; rw [b2]; exact a3), b3 ▸ a4⟩
  · have sp := r.spoil
    cases hs : T'.spoil with
    | none => rw [hs] at sp; exact sp
    | some W =>
      rw [hs] at sp
      obtain ⟨s1, s2, s3, s4, s5, a, s6, s7, s8⟩ := sp
      exact ⟨s1, s2, s3, s4, s5, a, s6, by rw [new_handAt]; exact s7, worlds_new c.hB s8⟩
  · exact ⟨(r.recorded x b a).1, (r.recorded x b a).2.imp (closed_lift c.hh) id⟩
  · rw [new_world]; exact r.truths
  · rw [new_log_ne e]; exact r.logged
  · rw [new_log_ne e]; exact r.matched
  · obtain ⟨v, a1, a2, a3, a4, a5, a6, ⟨j, k, g, out, b1, b2, b3, b4⟩, a8⟩ := r.first g ys a
    have ne : ¬ (j = i ∧ k = n) := by
      rintro ⟨rfl, rfl⟩
      obtain rfl := Option.some.inj (c.hh.symm.trans b1)
      exact e b2.symm
    refine ⟨v, a1, a2, a3, a4, a5, a6, ⟨j, k, g, out, by rw [new_hist, if_neg ne]; exact b1, b2,
      by rw [new_runs, if_neg ne]; exact b3, by rw [new_F, rFunc_stand, if_neg fun d => ne ⟨d.1, d.2.1⟩]; exact b4⟩, ?_⟩
    rw [new_world, new_F, rFunc_made, rFunc_holds]
    exact a8

end SeedEngine.Proof.Game
