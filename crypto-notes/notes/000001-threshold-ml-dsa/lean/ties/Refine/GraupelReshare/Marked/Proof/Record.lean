import Refine.GraupelReshare.Marked.Proof.Seat
import Graupel.Reshare.Last.Witness
/-! # The record of round 7 against the model's record -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Deployment (vector)
namespace Deployment
open Refine.GraupelReshare.Field GameSign Graupel.Reshare.Last
variable {D : Deployment} {W : Tables} {s : Seat D.L} {r : ℕ} {z : Command D.τ ⊕ Sent} {seed : Seed} {m : D.Machine} {x : D.model.State}
  {w : D.Record} {started : ℕ → Prop}

/-! ## The model's step keeps the keys of a run that has ended -/
theorem made_kept {α : Type} {p : Reshare.Steps D.E D.L Capsule α} (q : ℕ) (h : Law.Calls (fun | .key (.link r ..) => r = q | _ => false) p 0)
    (ek i) (g : Reshare.Ring D.M.kem) : ∀ y ∈ (Common.fixed W (p.serve (answer (kem := D.M.kem) D.F ek i) g)).support, y.2.made q = g.made q := by
  induction p generalizing g with
  | ret a => intro y m; rw [(PMF.mem_support_pure_iff ..).1 m]
  | draw d k ih => intro y m; obtain ⟨b, n, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b n) g y m
  | ask a k ih =>
    have next (b) := ih b ((Nat.zero_sub _) ▸ h.2 b)
    have off := h.1
    rcases a with a | a | a
    exacts [next _ g, next _ g, fun y m => (next _ _ y m).trans (by
      cases a <;> try rfl
      rename_i r _ j _ _
      have ne : q ≠ r := fun e => by simp [e] at off
      simp only [Ring.answer]
      cases g.sent r j
      exacts [rfl, update_of_ne ne ..])]
theorem model_keeps (y : Command D.τ ⊕ Input ⊕ Msg Capsule) (q : ℕ) (idle : x.1.runs q = .idle) (old : y.isLeft → q ≠ r) :
    (D.modelStep W x r y seed).2.2.1.made q = x.2.1.made q ∧ (D.modelStep W x r y seed).2.1.runs q = .idle := by
  have mem : value W seed ((x.1.step r y).serve (answer (kem := D.M.kem) D.F x.2.2 x.1.seat.2) x.2.1) ∈
      (Common.fixed W ((x.1.step r y).serve (answer (kem := D.M.kem) D.F x.2.2 x.1.seat.2) x.2.1)).support := by
    rw [D.fixed_served W _ _ (atMost_core x.1 r y)]
    exact (PMF.mem_support_map_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, rfl⟩
  have kept := Graupel.Out.leaves_fixed W (Proof.Text.leaves_serve (Out.step_kept x.1 r y) _ _) _ mem
  refine ⟨made_kept q ?_ _ _ _ _ mem, ?_⟩
  · have less {α : Type} {p : Reshare.Steps D.E D.L Capsule α} (h : Law.Calls Out.loud p 0) :
        Law.Calls (fun | .key (.link r ..) => r = q | _ => false) p 0 := by
      induction p with
      | ret => trivial
      | draw _ k ih => exact fun b m => ih b (h b m)
      | ask a k ih =>
        refine ⟨le_trans ?_ h.1, fun y => (Nat.zero_sub _).symm ▸ ih y ((Nat.zero_sub _) ▸ h.2 y)⟩
        rcases a with _ | _ | a
        exacts [Nat.zero_le _, Nat.zero_le _, by cases a <;> first | exact Nat.zero_le _ | exact Bool.toNat_le _]
    open Common.Hop Proof.Hops.Tool Out in
    rcases step_kinds x.1 r y with ⟨h, -⟩ | ⟨_, _, -, -, e⟩ | ⟨_, _, _, _, caps, now, -, e⟩
    · exact less h
    · rw [e]
      exact Law.calls_map.2 (calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (free_call rfl) fun _ =>
        calls_add (n := 0) (m := 0) (free_call rfl) fun _ => calls_add (n := 0) (m := 0) (free_whenever fun _ => free_call rfl)
          fun _ => calls_pure _)
    · have ne : r ≠ q := fun e => by rw [e, idle] at now; cases now
      rw [e]
      exact Law.calls_map.2 (calls_add (n := 0) (m := 0) (free_call rfl) fun _ => calls_add (n := 0) (m := 0)
        (calls_each (n := 0) fun j => by cases caps j; exacts [calls_pure _, free_call (decide_eq_false ne)]) fun _ =>
          Law.calls_map.2 (less (quiet_tags ..)))
  · by_cases e : q = r
    · subst e
      by_contra no
      exact (kept.born no).elim (· idle) fun ⟨_, _, _, e⟩ => old (by rw [e]; rfl) rfl
    · exact (kept.runs q e).trans idle

/-! ## The record -/
/-- The tags that the record d expects, under the keys made. -/
def owed (D : Deployment) (d : Last.Due D.L) (made : Number → Key) (k : Number) : Option Key := if d.o.q.New k ∧ k ≠ d.o.me then
  some (D.F.prf (made k) (.tag ⟨d.rid, min d.o.me k, max d.o.me k, .stored, k, d.handle⟩)) else none
def Recorded (pub : D.τ.Pub) (s : Seat D.L) (m : D.Machine) (x : D.model.State) (started : ℕ → Prop) (came : Digest) (form : Option Bytes) :
    Option graupel_reshare.NewStored → Option (Last.Due D.L) → Prop
  | none, none => form = none
  | some y, some d => s.1 ≠ 0 ∧ ∃ k ∈ m.sign.share, y.handle = k.group.handle ∧ y.party = k.party ∧ Sizes k.group ∧
      y.expected.val.length = 32 * (k.group.parties.val - 1) ∧ bytes y.expected.val.val = row (entries (owed D d (x.2.1.made d.run))) ∧
      d.o.q.new = s.1 ∧ d.o.me = newNo s.2 ∧ 255 :: List.ofFn (D.R (reportBytes k)) = D.formed pub s d.handle came ∧
      x.1.runs d.run = .idle ∧ started d.run
  | _, _ => False
theorem Recorded.next {pub came form y d m' x'} {started' : ℕ → Prop} (h : Recorded pub s m x started came form y d)
    (share : m'.sign.share = m.sign.share) (grow : ∀ q, started q → started' q)
    (keep : ∀ q, started q → x.1.runs q = .idle → x'.2.1.made q = x.2.1.made q ∧ x'.1.runs q = .idle) :
    Recorded pub s m' x' started' came form y d := by
  cases y <;> cases d <;> try exact h
  obtain ⟨a, k, hk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨a, k, share ▸ hk, h1, h2, h3, h4, (keep _ h10 h9).1 ▸ h5, h6, h7, h8, (keep _ h10 h9).2, grow _ h10⟩
theorem bare_runs : (bare s m).runs = m.runs := by unfold bare; split <;> rfl
theorem bare_offered : (bare s m).offered = m.offered := by unfold bare; split <;> rfl
theorem bare_table : (bare s m).sign.table = m.sign.table := by unfold bare; split <;> rfl
theorem bare_standing : (bare s m).standing = m.standing := by
  unfold bare; split; · rfl
  unfold Machine.standing
  congr 1
  show (Option.map _ (m.sign.share.map unmark)).toList = _
  cases m.sign.share <;> rfl
theorem bare_none (h : (bare s m).sign.share = none) : m.sign.share = none := by
  unfold bare at h; split at h
  exacts [h, Option.map_eq_none_iff.1 h]
theorem held_idle {E B A : Type} {v} {y : Refine.Graupel.Held E B A} (h : held v y = .idle) : y = .idle := by cases y <;> first | rfl | cases h
theorem unheld (h : D.SeatRel W s (bare s m) x w started) (hh : x.1.held = none) : Plain m := by
  obtain ⟨a, b, c, d⟩ := h.unheld hh
  have e := bare_none b
  simp only [bare, if_neg a] at c d
  exact ⟨fun r => held_idle (c r).1, fun q => Option.map_eq_none_iff.1 (d q).1, fun _ z => nomatch e.symm.trans z⟩
theorem bare_fresh (h : D.SeatRel W s (bare s m) x w started) (hs : s.1 ≠ 0) (hr : ¬ started r) : m.sign.run r = .idle := by
  cases e : x.1.held with
  | none => exact (unheld h e).1 r
  | some st =>
    have := ((h.held st e).2.2.2.1.fresh r hr).1
    simp only [bare, if_neg hs] at this
    exact held_idle this
/-- The relay's phase of a run tells when the machine's value is opened or bound, and to which batch. -/
theorem phase_held (h : D.SeatRel W s (bare s m) x w started) (hs : s.1 ≠ 0) (r : ℕ) : match m.sign.run r, (w.sign s.1).run s.2 r with
    | .opened _, .opened _ => True | .bound y, .bound _ rid => dig y.batch = rid
    | .opened _, _ | .bound _, _ | _, .opened _ | _, .bound .. => False | _, _ => True := by
  cases e : x.1.held with
  | none => rw [(unheld h e).1 r, ((h.unheld e).2.2.1 r).2]; trivial
  | some st =>
    obtain ⟨a, -, c, d, -⟩ := h.held st e
    have := d.runs r (show st.secrets.id.val < D.L.n s.1 from a ▸ c hs)
    simp only [bare, if_neg hs, dress, comp] at this
    cases e₁ : m.sign.run r <;> cases e₂ : (w.sign s.1).run s.2 r <;> rw [e₁, e₂] at this <;> first | trivial | exact this.elim | exact this.2.1
theorem filing_phases {m' x' w' started' f fb} (h : D.SeatRel W s (bare s m) x w started) (h' : D.SeatRel W s (bare s m') x' w' started') (hs : s.1 ≠ 0) :
    filing f fb (m.sign.run r) (m'.sign.run r) = match (w.sign s.1).run s.2 r, (w'.sign s.1).run s.2 r with
      | .opened _, .bound _ rid => update fb rid f | _, _ => fb := by
  have a := phase_held h hs r
  have b := phase_held h' hs r
  cases e₁ : m.sign.run r <;> cases e₂ : (w.sign s.1).run s.2 r <;> rw [e₁, e₂] at a <;> try exact a.elim
  case opened.opened =>
    cases e₃ : m'.sign.run r <;> cases e₄ : (w'.sign s.1).run s.2 r <;> rw [e₃, e₄] at b <;> first | rfl | exact b.elim | exact b ▸ rfl
  all_goals rfl
/-- A step that stores no share keeps the share and notes no key. -/
theorem unstored (st : D.storing W r z m = none) :
    (D.step W s r z seed m).2.sign.share = m.sign.share ∧ ∀ k, .key k ∉ (D.step W s r z seed m).1.2 := by
  rcases step_split (s := s) (seed := seed) st with ⟨y, -, -, e⟩ | ⟨e, -⟩
  · rw [show D.step W s r z seed m = _ from e m.sign rfl]
    refine ⟨step_share .., fun k h => ?_⟩
    obtain ⟨n, -, h⟩ := List.mem_filterMap.1 h
    cases n <;> cases h
  refine ⟨congrArg (·.share) e, fun k => ?_⟩
  let P (o _o' : D.Outcome) := Note.key k ∉ o.1.2
  have one {α ε : Type} {c : Result (core.result.Result α ε)} {ok err} (a : ∀ y, c = .ok (.Ok y) → Note.key k ∉ (ok y : D.Outcome).1.2)
      (b : Note.key k ∉ err.1.2) : Note.key k ∉ (after c ok err).1.2 := after_map (ok' := ok) (err' := err) P a fun _ => b
  have release (l : List (Note _root_.Graupel.types)) :
      Note.key k ∉ (l.filterMap fun | .release v => some (.release v) | _ => none : List (Note D.τ)) := fun h => by
    obtain ⟨n, -, h⟩ := List.mem_filterMap.1 h
    cases n <;> cases h
  rcases z with c | y | _ | d
  · simp only [step]
    cases D.request m.sign.table.pk c with
    | none => cases D.signed m.sign.table.pk s c; exacts [List.not_mem_nil, release _]
    | some q =>
      simp only [Option.elim, start]
      repeat' first | exact List.not_mem_nil | exact one (fun _ _ => List.not_mem_nil) List.not_mem_nil | split
  · simp only [storing] at st
    simp only [step]
    cases hr : m.runs r
    case idle => exact release _
    all_goals
      dsimp only
      cases hv : vector y; · exact List.not_mem_nil
      simp only [Option.elim, advance, hr]
      refine one (fun a e => ?_) List.not_mem_nil
    iterate 6 exact List.not_mem_nil
    simp only [hr, hv, Option.bind_some, Option.map_eq_none_iff] at st
    exact (some'_none.1 st a e).elim
  · simp only [step]
    cases m.runs r
    exacts [release _, List.not_mem_nil, List.not_mem_nil, List.not_mem_nil, List.not_mem_nil, List.not_mem_nil, List.not_mem_nil, List.not_mem_nil]
  · exact List.not_mem_nil
/-- A step that returns a record takes lists of the due shape, on which both sides store. -/
theorem stores (hR : Participants) (h : D.SeatRel W s (bare s m) x w started) {o : ℕ → Digest} (org : Origins m o) {kept}
    (st : D.storing W r z m = some kept) : ∃ b q me, z = .inr (.bytes b) ∧ w.runs s r = some (q, me, .seven) ∧ b.length + 321 ≤ Usize.max ∧
      (∃ l, D.Due q me b .seven l) ∧ m.sign.share = none ∧ Plain m ∧ s.1 ≠ 0 ∧ ∀ l, D.Due q me b .seven l → ∀ seed seed' u (cs : Seat D.L → Core D.E D.L), cs s = x.1 →
        let a := D.step W s r z seed m; let y := D.modelStep W x r (.inr (.inr l)) seed'
        (∃ k, .key k ∈ a.1.2) ∧ Plain a.2 ∧ Recorded w.pub s a.2 y.2 (update started r True) (o r) none (some kept)
          (noted (kem := D.M.kem) D.F cs u (.step s r (.inr (.inr l))) (some y.1) s) := by
  unfold storing at st
  split at st
  swap; · cases st
  rename_i b c hm
  obtain ⟨v, hv, st⟩ := Option.bind_eq_some_iff.1 st
  obtain ⟨⟨k, kept', said⟩, st', rfl⟩ := Option.map_eq_some_iff.1 st
  have eo : @graupel_reshare.NewListed.store (D.X W) c (D.load m.sign.table).ring m.standing v.deref = .ok (.Ok (k, kept', said)) := by
    obtain ⟨a, e₁, e₂⟩ := some'_eq (by_contra fun n => by rw [some'_none.2 fun a e => n ⟨a, e⟩] at st'; cases st')
    exact Option.some.inj (e₁.symm.trans st') ▸ e₂
  have ha : D.Apart w.pub.2 := by_contra fun n => by have := (h.clash n r).1; rw [bare_runs, hm] at this; cases this
  have rel := h.runs r ha
  rw [bare_runs, hm] at rel
  obtain ⟨q, me, hw⟩ : ∃ q me, w.runs s r = some (q, me, .seven) := by
    rcases e : w.runs s r with _ | ⟨q, me, _ | _ | _ | _ | _ | _⟩ <;> rw [e] at rel <;> first | exact rel.elim | exact ⟨_, _, rfl⟩
  rw [hw] at rel
  obtain ⟨lst, ⟨fresh, role⟩, place, rfl⟩ := rel
  obtain ⟨o', rid, view, share, list, ho, hj, tk, -, hview, -⟩ := id lst
  obtain rfl : o' = ⟨q, newNo x.1.seat.2, fresh⟩ := by unfold Setting.role at role; rw [ho] at role; exact Option.some.inj role
  have seat := h.seat
  have inside : s.2.val < D.L.n s.1 := by rw [← seat, place]; exact new_mem.1 hj.1.2.2.2.2.1
  have place' : q.new = s.1 := by rw [← place, seat]
  have table : m.sign.table = w.pub.1 := bare_table.symm.trans h.loaded
  obtain ⟨v', e₁, e₂⟩ := GameStepW1.vector_bytes b (GameStepW1.vector_le hv)
  obtain rfl : v' = v := Option.some.inj (e₁.symm.trans hv)
  have hb : bytes v'.deref.val = b := (congrArg bytes (Rust.deref_val v')).trans e₂
  have claim := (hR.1 (D.setting W w.pub h.valid ha) x.1 x.2.1 r h.table).2.2.2.2.2.2.2 c m.standing v'.deref _ lst
    (place' ▸ bare_standing ▸ h.stands ha inside) role
  have call : @graupel_reshare.NewListed.store (D.X W) c (D.load w.pub.1).ring m.standing v'.deref = .ok (.Ok (k, kept', said)) := table ▸ eo
  have each (l) (due : D.Due q (newNo x.1.seat.2) b .seven l) : ∃ l', l = .lists l' := by cases l <;> first | exact due.elim | exact ⟨_, rfl⟩
  have post (l) (due : D.Due q (newNo x.1.seat.2) b .seven (.lists l)) := by
    have := claim.1 (.lists l) ⟨⟨_, rfl⟩, _, role, hb ▸ due⟩
    erw [call, spec_ok] at this
    exact this
  obtain ⟨l₀, due₀⟩ : ∃ l, D.Due q (newNo x.1.seat.2) b .seven (.lists l) := by_contra fun n => by
    have := claim.2 (by rintro _ ⟨⟨l, rfl⟩, _, e, d⟩; cases role.symm.trans e; exact n ⟨l, hb ▸ d⟩)
    erw [call, spec_ok] at this
    cases this
  have hh : x.1.held = none := by
    rcases (Refine.GraupelReshare.Rounds.seven (C := D.setting W w.pub h.valid ha) (l := l₀) ho x.2.1 0).2 with e | ⟨hh, -⟩
    · have := (post l₀ due₀).1; erw [e] at this; cases this
    · exact hh
  refine ⟨b, q, _, rfl, hw, GameStepW1.vector_le hv, ⟨_, due₀⟩, bare_none (h.unheld hh).2.1, unheld h hh, (h.unheld hh).1, fun l due seed seed' u cs hc => ?_⟩
  obtain ⟨l, rfl⟩ := each l due
  obtain ⟨e0, e | ⟨-, t, nm, K, e⟩⟩ := Refine.GraupelReshare.Rounds.seven (C := D.setting W w.pub h.valid ha) (l := l) ho x.2.1 seed'
  · have := (post l due).1; erw [e] at this; cases this
  have facts := (post l due).2
  erw [e] at facts
  obtain ⟨keeps, k1, k2, k3, k4, k5, k6, k7, k8, k9, ⟨k10, k11⟩, -, -, k12, k13⟩ := facts
  obtain ⟨s', hs', fine, named, -⟩ := id keeps
  obtain ⟨d, ed, -⟩ := spec_imp_exists (named_id_spec (D.setting W w.pub h.valid ha) k.group _ named)
  have ed' : @graupel.key.GroupKey.id (D.X W).toExt k.group = .ok d := ed
  have handle := k9 l ⟨_, role, hb ▸ due⟩
  rw [Rounds.model_msg h ha (e0.trans e)]
  simp only [step, hm, hv, Option.elim, advance, noted, hc, ho, update_self]
  rw [after_ok eo, after_ok (z := d) ((congrArg (core.result.Result.Ok (E := Unit) <$> ·) ed').trans (map_pure _ _))]
  refine ⟨⟨_, List.mem_singleton_self _⟩, ⟨fun _ => rfl, fun _ => rfl, by rintro _ ⟨⟩; exact k8⟩, (h.unheld hh).1, k, rfl, k10, k11, fine.1, k2 ▸ k12, ?_,
    place', congrArg (newNo ·.2) seat, ?_, update_self .., by simp⟩
  · rw [k13, k10, handle, hview, hj.2.1]; rfl
  · have arr (a : Str 64#usize) : bytes a.val = List.ofFn (dig a) := (ofFn_fixed 64 _ (by simp)).symm
    have one (a : U8) {n} (e : a.val = n) : byte a = .ofNat 256 n := Fin.ext (by subst e; exact (Nat.mod_eq_of_lt (byte a).2).symm)
    rw [formed, reportBytes, groupBytes, arr k.committee, arr k.group.handle, arr k.origin, k5, k6, k7, handle, hview, one _ k1, one _ k2, k3, k4,
      tk.2.1, tk.2.2, org r c.group (by rw [hm]; rfl), ← place']
    rfl
end Deployment
end Refine.GraupelReshare
