import Refine.FrazilLarge.Proof.Joined.Runs
import Refine.FrazilLarge.Proof.Batch
import Refine.FrazilLarge.Proof.Party
/-! # A holder's calls on batches return -/
noncomputable section
namespace Refine.FrazilLarge.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.batch (Batch)
open large_engine.base (Ring Data)
open large_engine.program (Plan Wire)
open large_engine.keys (Keys Request Salt)
open large_engine.run (Run)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes)

theorem then_ok {α β : Type} {x : Except Abort α} {f : α → Except Abort β} {y} (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x
  exacts [(nomatch h), ⟨_, rfl, h⟩]
theorem admitted_ok [W : Fact Words64] {P b q o seat salt} (hk : Listed P.signer.share.group.profile) (h : Holder.admitted P b = .ok (q, o, seat, salt)) :
    q.body.val.length < 2 ^ 56 ∧ Bounded o ∧ Part P.signer.share.group.profile seat.profile := by
  unfold Holder.admitted at h
  dsimp only at h
  split at h
  all_goals
    split at h
    swap; · cases h
    rename_i c
    obtain ⟨_, e, h⟩ := then_ok h
    cases e
    obtain ⟨x, e, h⟩ := then_ok h
    obtain ⟨_, -, h⟩ := then_ok h
    obtain ⟨_, -, h⟩ := then_ok h
    cases h
    exact ⟨c.choose_spec.2.1.trans (by norm_num), (Calls.seatOf_ok hk e).imp_right (·.1)⟩
theorem wires_ok {s o seat ring} (hs : FitSigner s) (h : Holder.wiresOf s o seat = .ok ring) : Holds .Small ring (seen .Small ring) := by
  unfold Holder.wiresOf at h
  split at h
  · obtain ⟨x, e, h⟩ := then_ok h
    obtain ⟨_, -, h⟩ := then_ok h
    cases h
    rcases l : (loadAt s.loads.val (bytes seat.load.val)).bind (s.loads.val[·]?) with _ | y <;> rw [l] at e <;> cases e
    obtain ⟨i, -, l⟩ := Option.bind_eq_some_iff.1 l
    exact (hs.loads.2 _ (List.mem_of_getElem? l)).ring.1
  · cases h
    exact hs.share.1.vectors.ring.1.1

variable [W : Fact Words64]
/-- The start of a batch returns, with a run in shape. -/
theorem batch_starts (plans : Plans) {s ring salt q o} {seat : Seat} (fresh : Array U8 32#usize) (hs : FitSigner s)
    (part : Part s.share.group.profile seat.profile) (hq : q.body.val.length < 2 ^ 56) (hr : Holds .Small ring (seen .Small ring))
    (wet : ∀ k w G, Keys.among s.keys seat.profile.terms = ok (some k) → batch.layout seat.profile o = ok (.Ok (w, G)) → WetStart k G q salt (bytes fresh.val)) :
    ∃ x, Batch.start (s.share, s.keys, ring) salt q (o, seat) fresh = ok x ∧ ∀ B out, x = .Ok (B, out) → B.seat = seat ∧ B.order = o ∧
      Running B.run B.keys fun G => Laid B.seat.profile G B.wires.val (outsOf B.seat.profile B.order) := by
  have row : Seated seat.profile := ⟨_, hs.share.1.group.row, part⟩
  have sz := row.sizes
  obtain ⟨x, ex, hx⟩ := spec_imp_exists ((plans W.out).1 _ o row)
  have start := (Script.batches_holds W.out).1 s.share s.keys ring salt q o seat fresh x hs.share.1 hs.keys.1 part hr ex
  rcases x with ⟨w, G⟩ | e <;> dsimp only at start
  swap; · exact ⟨_, start, fun _ _ h => by cases h⟩
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (LargeEngine.Calls.Keys.among_spec s.keys seat.profile.terms hs.keys.1 (by omega) (by omega))
  replace start := start y ey
  rcases y with _ | k <;> dsimp only at start
  · exact ⟨_, start, fun _ _ h => by cases h⟩
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨z, ez, hz⟩ := start_runs (c := fun G => Laid seat.profile G w.val (outsOf seat.profile o)) D (.new _) fresh hy.2.fit hx.2.1 hq hD .nil
    (wet k w G ey ex) hx.2
  rw [ez] at start
  refine ⟨_, start.trans (map_pure ..), ?_⟩
  rcases z with z | _
  · rintro _ _ ⟨⟩
    exact ⟨rfl, rfl, hz z rfl⟩
  · exact fun _ _ h => by cases h
theorem gave {B : Batch} (h : Done B.run fun G => Laid B.seat.profile G B.wires.val (outsOf B.seat.profile B.order)) : ∃ y, Script.Gave B y := by
  have one (i) {ρ n} (e : (outsOf B.seat.profile B.order)[i]? = some (ρ, n)) := h.shows (fun _ c => c.2.2) i e rfl
  simp only [Script.Gave]
  simp only [outsOf] at one
  split <;> rename_i kits
  · simp only [if_pos kits] at one
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := And.intro (one 0 rfl) (And.intro (one 1 rfl) (one 2 rfl))
    exact ⟨_, a, b, c, ha, hb, hc, rfl⟩
  split <;> rename_i loads
  · simp only [if_neg kits, if_pos loads] at one
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (one 0 rfl) (one 1 rfl)
    exact ⟨_, a, b, ha, hb, rfl⟩
  · simp only [if_neg kits, if_neg loads] at one
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, d, hd⟩ := And.intro (one 0 rfl) (And.intro (one 1 rfl) (And.intro (one 2 rfl) (one 3 rfl)))
    exact ⟨_, a, b, c, d, ha, hb, hc, hd, rfl⟩
/-- A step of a batch returns, and a pass gives items in shape. -/
theorem batch_steps {key} (hk : Listed key) {B : Batch} (part : Part key B.seat.profile) (ho : Bounded B.order)
    (h : Running B.run B.keys fun G => Laid B.seat.profile G B.wires.val (outsOf B.seat.profile B.order)) (b : Slice U8) (fresh : Array U8 32#usize)
    (hb : b.val.length < 2 ^ 56) (wet : WetStep B.run B.keys (bytes b.val) (bytes fresh.val)) : ∃ x r, Batch.step B b fresh = ok (x, { B with run := r }) ∧
      (∀ out, x = .Ok (some out) → Running r B.keys fun G => Laid B.seat.profile G B.wires.val (outsOf B.seat.profile B.order)) ∧
      (x = .Ok none → (∃ y, Script.Gave { B with run := r } y) ∧ ∃ made, Batch.made { B with run := r } = ok (.Ok made) ∧ FitMade key made) := by
  obtain ⟨x, r, e, h1, h2⟩ := h.step b fresh hb wet
  refine ⟨x, r, by rw [((Script.batches_holds W.out).2 B).1, e]; exact map_pure .., h1, fun c => ?_⟩
  obtain ⟨y, hy⟩ := gave (B := { B with run := r }) (h2 c)
  obtain ⟨g, hg⟩ := (h2 c).digest
  obtain ⟨_, em, m, rfl, hm⟩ := spec_imp_exists (((Script.batches_holds W.out).2 { B with run := r }).2.2 key y g hk part ho hy hg)
  exact ⟨⟨y, hy⟩, m, em, hm.2.2.2.2⟩

omit W in
theorem holders [X : frazil.Ext] (plans : Plans) : Holders := by
  intro hX P b hP alive hb
  have : Fact Words64 := ⟨hX.words⟩
  have key := hP.signer.share.1.group.row
  refine ⟨fun fresh used wet => ?_, fun fresh => ?_⟩
  · have start {q o seat salt ring} (e : Holder.admitted P (bytes b.val) = .ok (q, o, seat, salt)) (e' : Holder.wiresOf P.signer o seat = .ok ring) :=
      batch_starts plans (salt := salt) fresh hP.signer (admitted_ok key e).2.2 (admitted_ok key e).1 (wires_ok hP.signer e') fun k w G => wet q o seat salt k w G e
    refine ⟨fun q o seat salt ring e e' => (start e e').imp fun _ h => h.1, ?_⟩
    have join := (Holder.joins_holds hX P hP).2 fresh b used
    split at join
    · exact spec_mono join fun ⟨_, _⟩ h => h.2 ▸ ⟨hP, alive⟩
    rename_i q o seat salt e
    split at join
    · exact spec_mono join fun ⟨_, _⟩ h => ⟨h.2.2, h.2.1 ▸ alive⟩
    obtain ⟨x, ex, hx⟩ := start e (Holder.spending_ok ‹_›)
    refine spec_mono (join x ex) fun ⟨_, P'⟩ h => ⟨h.1, ?_⟩
    rcases x with ⟨B, out⟩ | _
    · obtain ⟨rfl, rfl, run⟩ := hx B out rfl
      rw [show P' = _ from h.2.2.1]
      rintro _ ⟨⟩
      exact ⟨(admitted_ok key e).2.2, (admitted_ok key e).2.1, run⟩
    · exact h.2.2 ▸ alive
  intro note wet
  have step (B) (hB : B ∈ P.work) := batch_steps key (alive B hB).1 (alive B hB).2.1 (alive B hB).2.2 b note hb (wet B hB)
  refine ⟨fun B hB => let ⟨x, _, e, h⟩ := step B hB; ⟨x, _, e, h.2⟩, fun commits => ?_⟩
  obtain ⟨fit, -, idle, round⟩ := Holder.rounds_holds hX P b fresh hP
  rcases work : P.work with _ | B
  · exact spec_mono (idle work) fun ⟨_, _⟩ h => h.2 ▸ ⟨hP, alive⟩
  obtain ⟨x, r, e, h1, h2⟩ := step B work
  replace round := round B work x _ e
  rcases x with (_ | out) | _
  · obtain ⟨-, made, em, hm⟩ := h2 rfl
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (commits B work _ made e em)
    replace round := round _ em
    dsimp only at round
    split at round
    · exact spec_mono round fun ⟨_, P'⟩ h => by rw [show P' = _ from h.2]; exact ⟨fit, fun _ h => by cases h⟩
    refine spec_mono (round hm z hz) fun ⟨_, P'⟩ ⟨_, m, _, h⟩ => ⟨h.2.2, ?_⟩
    rw [show P' = _ from h.1]
    exact fun _ h => by cases h
  · refine spec_mono round fun ⟨_, P'⟩ h => ⟨h.2.2, ?_⟩
    rw [show P' = _ from h.2.1]
    rintro _ ⟨⟩
    exact ⟨(alive B work).1, (alive B work).2.1, h1 out rfl⟩
  · exact spec_mono round fun ⟨_, P'⟩ h => by rw [show P' = _ from h.2]; exact ⟨fit, fun _ h => by cases h⟩

end Refine.FrazilLarge.Joined
