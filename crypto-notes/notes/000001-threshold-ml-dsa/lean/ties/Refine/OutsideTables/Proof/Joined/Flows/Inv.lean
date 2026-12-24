import Refine.OutsideTables.Statement.Joined
import Refine.OutsideTables.Proof.Batch
import Refine.OutsideTables.Proof.Helper
import Refine.Frazil.Proof.Joined
import Refine.Frazil.Proof.Joined.Holds
/-! # The invariant of a batch -/
noncomputable section
namespace Refine.OutsideTables.Proof.Flows
open Rust hiding words
open Aeneas Aeneas.Std Aeneas.Std.WP outside_tables Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.run (Run)
open seed_engine.keys (Keys)
open outside_tables.key (Share)
open outside_tables.profile (Profile)
open Refine.OutsideTables.Joined
open Refine.Frazil.Batch (Laid Took Passed Shaped Refuses dueNonces)
open Refine.Frazil.Joined (Lays engine laysOut ok_inj map_ok took passed welcome gifted mem_zipIdx given_wire node_eq gives gives_all run_take
  run_send run_finish take_ok send_ok finish_ok start_ok svec_val Dense)
variable {x : SeedEngine.Batch.Party} {r : Run} {aes : Cipher} {p : Profile} {sh : Share} {k : Keys} {B : batch.Batch}

/-- The nonces are formed after t rounds of work. -/
def Grown (p : Profile) (G : seed_engine.program.Plan) (B : batch.Batch) (t : ℕ) : Prop :=
  if ∃ l ∈ B.layout.nonces.val, (node G l.x.val).ready.val < t then Nonces p B else B.x.val.val = []
structure Inv (aes : Cipher) (sh : Share) (k : Keys) (B : batch.Batch) (x : SeedEngine.Batch.Party) : Prop where
  reached : Reached aes x
  runs : Runs B.run x
  fits : Fits (pro sh) B.order
  terms : x.plan.terms = k.terms
  lays : Lays (pro sh).inner (inner B.order) B.layout x.plan
  me : x.me = k.me.val
  phase : x.stage = .Joined ∧ x.done = 0 ∧ B.x.val.val = [] ∨ (x.stage = .Sent ∨ x.stage = .Verdict ∧ x.done = rounds x.plan) ∧
    Drawn (pro sh) B ∧ Grown (pro sh) x.plan B (x.done + 1)

theorem grown_le {G t} (h : Grown p G B t) (s : Shaped p.inner (inner B.order) B.layout) (row : Row p) : B.x.val.val.length < 2 ^ 30 := by
  have := row.base.1.sizes
  unfold Grown at h; split at h
  · rw [h.1, s.slots.1]; omega
  · simp [h]
/-- The work of round t keeps Grown. -/
theorem grown_next (W : Words64) (hs : FitShare sh) (f : Fits (pro sh) B.order) (R : Runs r x) (l : Lays (pro sh).inner (inner B.order) B.layout x.plan)
    (g : Grown (pro sh) x.plan B x.done) (no : ¬ Refuses B.layout r) (d) (r') :
    Grown (pro sh) x.plan { worked sh B d r with run := r' } (x.done + 1) := by
  have pl := R.fixed.1
  have F := Batch.forms_of W sh hs B d r f (pl ▸ l.laid) no
  have given {y} (hy : y ∈ B.layout.nonces.val) : y.x.val < x.plan.nodes.val.length :=
    let ⟨i, m⟩ := mem_zipIdx hy; (given_wire (l.laid.nonces _ m).1).1.1
  have due {y} : y ∈ dueNonces B.layout r ↔ y ∈ B.layout.nonces.val.zipIdx ∧ (node x.plan y.1.x.val).ready.val = x.done := by
    simp only [dueNonces, List.mem_filter, decide_eq_true_eq, and_congr_right_iff]
    intro m
    rw [pl, node_eq (given (List.fst_mem_of_mem_zipIdx m)), ← R.view.2.2.1]
    exact ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  unfold Grown at g ⊢
  split at F
  · rename_i none
    have same : (∃ l ∈ B.layout.nonces.val, (node x.plan l.x.val).ready.val < x.done + 1) ↔
        ∃ l ∈ B.layout.nonces.val, (node x.plan l.x.val).ready.val < x.done := by
      refine exists_congr fun y => and_congr_right fun hy => ⟨fun t => ?_, fun t => by omega⟩
      obtain ⟨i, m⟩ := mem_zipIdx hy
      have : (node x.plan y.x.val).ready.val ≠ x.done := fun c => by simpa [none] using (due (y := (y, i))).2 ⟨m, c⟩
      omega
    show if ∃ l ∈ B.layout.nonces.val, _ then _ else _
    simp only [same]
    split
    · rename_i c; rw [if_pos c] at g
      exact ⟨F ▸ g.1, fun y hy => g.2 y (F ▸ hy)⟩
    · rename_i c; rw [if_neg c] at g
      exact F ▸ g
  · rename_i some
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨m, t⟩ := due.1 hy
    have my := List.fst_mem_of_mem_zipIdx m
    rw [if_neg fun ⟨z, hz, c⟩ => by
      have := l.laid.level z hz _ my
      rw [node_eq (given hz), node_eq (given my)] at this
      rw [this] at c; omega] at g
    exact (if_pos ⟨y.1, my, by omega⟩).mpr (F g)

variable [X : Ext] (A : Outside aes) (hs : FitShare sh) (hk : Fit k) (on : k.me = sh.me)
include A hs hk on
theorem Inv.take (h : Inv aes sh k B x) (b : Slice U8) (wet : WetReply aes k B b) : ∃ a r, Run.take B.run k b = .ok (a, r) ∧
    (a = .Ok () → ∃ x', Reached aes x' ∧ Runs r x' ∧ x'.plan = x.plan ∧ x'.me = x.me ∧ x'.stage = .Ready ∧
      Took (pro sh).inner (inner B.order) B.layout r ∧ (r.done.val ≠ 0 → Drawn (pro sh) B) ∧ Grown (pro sh) x.plan B x'.done) := by
  obtain ⟨a, r, e, x', c1, c2, h', R', m⟩ := run_take engine A.1.words A.1.cipher A.2 h.reached h.runs hk b (wet x h.reached h.runs)
  refine ⟨a, r, c1, ?_⟩
  rintro rfl
  obtain _ | ⟨⟨⟩⟩ := e
  · exact m.elim
  obtain ⟨e1, e2, e3, e4⟩ := take_ok c2
  have me : x'.me < (pro sh).inner.n.val := by rw [e2, h.me, on, Helping.inner_n hs.record.row]; exact hs.me
  refine ⟨x', h', R', e1, e2, e3, took engine A.1.words hs.record.row.base.1.eleven h' R' (e1 ▸ h.lays) me e3, ?_⟩
  rcases e4 with ⟨s, d⟩ | ⟨s, d⟩ <;> rcases h.phase with ⟨s', d', z⟩ | ⟨s', D, g⟩
  · exact ⟨fun t => absurd (R'.view.2.2.1.trans (d.trans d')) t, by rw [d, d']; simpa [Grown] using z⟩
  · rcases s' with s' | ⟨s', -⟩ <;> cases s.symm.trans s'
  · cases s.symm.trans s'
  · exact ⟨fun _ => D, d ▸ g⟩
theorem Inv.step (h : Inv aes sh k B x) (b : Slice U8) (wet : Wet aes sh k B b) :
    ∃ a B', batch.Batch.step B sh k b = .ok (a, B') ∧ ∀ out, a = .Ok out → ∃ y, Inv aes sh k B' y := by
  obtain ⟨a, r, e, t⟩ := h.take A hs hk on b wet.1
  have S := steps_holds aes A.1 sh k B b a r hs hk.seeded (h.terms ▸ h.lays.fits.1) h.fits e
  obtain ⟨⟨⟩⟩ | _ := a
  swap
  · exact ⟨_, _, S, nofun⟩
  obtain ⟨x', h', R', e1, e2, e3, T, D, g⟩ := t rfl
  have l : Lays _ (inner B.order) B.layout x'.plan := e1 ▸ h.lays
  replace S := S (R'.fixed.1 ▸ l.laid) T D (grown_le g l.laid.shaped hs.record.row)
  split at S
  · obtain ⟨⟨a, B'⟩, e, rfl⟩ := spec_imp_exists S
    exact ⟨_, _, e, nofun⟩
  rename_i no
  obtain ⟨d, hd, D', S, -⟩ := S
  obtain ⟨y, hy, Ry, same, sy⟩ := gives _ h' R' e3 (welcome (sh := asBase sh) hs.record.row.base.1.eleven R' l (asDrawn d))
  obtain ⟨a, r', e', y', c1, c2, h2, R2, m⟩ := run_send engine A.1.words A.1.cipher A.2 hy Ry hk (wet.2 r d y e hd hy Ry)
  refine ⟨a, { worked sh B d r with run := r' }, by rw [S]; exact (congrArg _ c1).trans (map_ok ..), ?_⟩
  rintro out rfl
  obtain _ | u := e'
  · exact m.elim
  obtain ⟨s2, st⟩ := send_ok c2
  have pl : y'.plan = x'.plan := s2.1.trans same.1
  refine ⟨y', h2, R2, h.fits, by rw [pl, e1, h.terms], pl ▸ l, s2.2.1.trans (same.2.1.trans (e2.trans h.me)),
    .inr ⟨st.imp_right fun t => ⟨t.1, ?_⟩, D', ?_⟩⟩
  · rw [s2.2.2, s2.1]; exact t.2
  · rw [pl, s2.2.2, same.2.2]
    exact grown_next A.1.words hs h.fits R' l (e1 ▸ g) no d r'
omit hk in
theorem Inv.finish (h : Inv aes sh k B x) (b : Slice U8) : ∃ a r, Run.finish B.run b = .ok (a, r) ∧ ∀ g, a = .Ok g →
    Shaped (pro sh).inner (inner B.order) B.layout ∧ Passed (pro sh).inner (inner B.order) B.layout r ∧ Drawn (pro sh) B ∧ Nonces (pro sh) B := by
  obtain ⟨a, r, e, h', R', m⟩ := run_finish engine A.1.words h.reached h.runs b
  refine ⟨a, r, e, ?_⟩
  rintro g rfl
  generalize ef : x.finish (bytes b.val) = z at *
  obtain ⟨_ | u, x'⟩ := z
  · exact m.elim
  obtain ⟨s, s', same⟩ := finish_ok ef
  have me : x'.me < (pro sh).inner.n.val := by rw [same.2.1, h.me, on, Helping.inner_n hs.record.row]; exact hs.me
  obtain ⟨⟨t, -⟩ | ⟨t | ⟨-, d⟩, D, g⟩⟩ := id (Nonempty.intro h.phase)
  · cases s.symm.trans t
  · cases s.symm.trans t
  refine ⟨h.lays.laid.shaped, passed engine A.1.words hs.record.row.base.1.eleven h' R' (same.1 ▸ h.lays) me s' (by rw [same.2.2, same.1]; exact d), D, ?_⟩
  unfold Grown at g
  split at g
  · exact g
  · rename_i no
    have : B.layout.nonces.val = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => no ⟨y, hy, by
      obtain ⟨i, m⟩ := mem_zipIdx hy
      have := (h.lays.nonces _ m).1
      dsimp only at this; omega⟩
    exact ⟨by simp [g, this], by simp [g]⟩
omit on in
theorem start_inv (s q o without) (fq : SeedEngine.Formed q) : ∃ a, batch.Batch.start sh k s (q, o) without = .ok a ∧
    ∀ B out, a = .Ok (B, out) → Fits (pro sh) o → ∃ x, Inv aes sh k B x := by
  rw [starts_holds]
  obtain ⟨a, e, t⟩ := spec_imp_exists (laysOut engine A.1.words _ k.terms (inner o) 0#u64 hs.record.row.base.1.eleven)
  rw [e, bind_tc_ok]
  obtain ⟨L, G⟩ | _ := a
  swap
  · exact ⟨.Err _, rfl, fun _ _ e => by cases e⟩
  obtain ⟨tm, ok, fl, l⟩ := t L G rfl
  dsimp only
  obtain ⟨a, e, m⟩ := spec_imp_exists (engine.joins A.1.words k s q (Frazil.Script.vec []).deref G hk ok fq.1)
  rw [e, bind_tc_ok]
  obtain ⟨r, out⟩ | _ := a
  swap
  · exact ⟨.Err _, rfl, fun _ _ e => by cases e⟩
  refine ⟨_, rfl, ?_⟩
  rintro _ _ ⟨⟩ f
  generalize es : SeedEngine.Batch.start k s q _ G = z at m
  obtain _ | ⟨x, o'⟩ := z
  · exact m.elim
  obtain ⟨e1, e2, e3, e4⟩ := start_ok es
  exact ⟨x, .start k s q _ G x o' hk ok fl fq.1 es, m.1, f, e1 ▸ tm, e1 ▸ l, e2, .inl ⟨e3, e4, svec_val (by simp)⟩⟩
theorem reaches_inv (h : Reaches aes sh k B) : ∃ x, Inv aes sh k B x := by
  induction h with
  | start s q o w B out fq f e =>
    obtain ⟨a, e', t⟩ := start_inv A hs hk s q o w fq
    exact t B out (ok_inj (e'.symm.trans e)) f
  | step B b out B' _ wet e ih =>
    obtain ⟨x, h⟩ := ih
    obtain ⟨a, B'', e', t⟩ := h.step A hs hk on b wet
    cases ok_inj (e'.symm.trans e)
    exact t out rfl
omit hs hk on in
theorem Inv.wet (h : Inv aes sh k B x) (D : Dense) (b : Slice U8) : Wet aes sh k B b := by
  have n : B.run.plan.link = none := h.runs.fixed.1 ▸ h.lays.closed.2
  have lo := h.runs.seals.1
  have M {r x} (h : Reached aes x) (R : Runs r x) (n : r.plan.link = none) :=
    Frazil.Joined.Dry.machine (k := k) D engine A.1.words h (R.fixed.1 ▸ n)
  exact ⟨fun x h R => (M h R n).2 _, fun r d y e _ h R => (M h R (by
    rw [worked, Frazil.Joined.Dry.gives_plan, Frazil.Joined.Dry.taken_plan e lo]; exact n)).1⟩

omit A hs hk on in
theorem flows : Flows := by
  intro aes A sh k hs hk on _
  refine ⟨fun s q o w fq => (start_inv A hs hk s q o w fq).imp fun _ h => h.1, fun B b h => ?_⟩
  obtain ⟨x, h⟩ := reaches_inv A hs hk on h
  obtain ⟨a, r, e, t⟩ := h.finish A hs on b
  refine ⟨⟨h.fits, h.terms ▸ h.lays.fits.1, x, h.reached, h.runs⟩, fun r wet e => ?_, fun g r' e' => ?_, fun wet => ?_, fun D => h.wet A D b, ?_⟩
  · obtain ⟨a, r', e', t⟩ := h.take A hs hk on b wet
    cases ok_inj (e'.symm.trans e)
    obtain ⟨x', h', R', e1, -, e3, T, D, g⟩ := t rfl
    have l : Lays _ (inner B.order) B.layout x'.plan := e1 ▸ h.lays
    refine ⟨R'.fixed.1 ▸ l.laid, T, D, grown_le g h.lays.laid.shaped hs.record.row, fun d no => ?_⟩
    obtain ⟨y, hy, Ry, same, all⟩ := gives_all _ h' R' e3 (welcome (sh := asBase sh) hs.record.row.base.1.eleven R' l (asDrawn d))
    refine ⟨y, hy, Ry, fun w hw due => ?_⟩
    rw [same.1] at hw due ⊢
    rw [same.2.2] at due
    obtain ⟨lt, op⟩ := List.mem_filter.1 hw
    obtain ⟨kn, m⟩ := l.named w (List.mem_range.1 lt) (by simpa using op)
    exact ⟨fun _ => all w (.inr (gifted R' (List.mem_range.1 lt) due m _)), fun c => by simp [Knows, kn] at c⟩
  · cases ok_inj (e.symm.trans e')
    exact t g rfl
  · obtain ⟨a, B', e, -⟩ := h.step A hs hk on b wet
    exact ⟨_, e⟩
  · have F := (finishes_holds A.1.words sh B b a r).2 hs.record.row h.fits e
    obtain g | _ := a
    · obtain ⟨s1, s2, s3, s4⟩ := t g rfl
      refine spec_mono (F s1 s2 s3 s4) ?_
      rintro _ ⟨m, rfl, -, f⟩ _ ⟨⟩
      exact f
    · rw [F]; exact .ret nofun

end Refine.OutsideTables.Proof.Flows
