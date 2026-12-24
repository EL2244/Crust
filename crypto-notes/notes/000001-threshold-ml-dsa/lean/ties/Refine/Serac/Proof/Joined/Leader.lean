import Refine.Serac.Proof.Joined.Plans
import Refine.Serac.Proof.Joined.AttemptsPlan
import Refine.Serac.Proof.Joined.LeaderWork
import Refine.Serac.Proof.Armed
import Refine.Serac.Proof.Attempts
import Refine.Serac.Proof.Programs
import Refine.Serac.Proof.Coordinator.Asking
import Refine.Serac.Proof.Coordinator.Hosts
import Refine.Serac.Proof.Coordinator.Signing
import Refine.NunatakCores.Proof.Batch.Safe.Watch
import Refine.SeedEngine.Proof.Relay
/-! # The coordinator leads on -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open seed_engine.relay (Relay)
open seed_engine.program (Plan)
open Refine.SeedEngine.Batch (Plain Planes)
open Refine.SeedEngine.Batch.Proof (relays_holds)
open Refine.NunatakCores (lists Serves)
open Refine.NunatakCores.Prep.Sound (Heard coordinate_heard)
namespace Leads
variable {c c' : Coordinator} {b : Board}

theorem valid_of {p t} (h : Row p) (s : Serves t p.cores) : Valid t := by
  have q := (by decide +kernel : ∀ l ∈ allRows, (l[1]! - 1).choose l[2]! ≤ 2 ^ 22 ∧ 2 * l[2]! + l[3]! ≤ l[1]!) _ h.mem
  have := h.fields
  obtain ⟨a, b, d⟩ := s
  unfold Valid; rw [a, b, d]
  exact ⟨by omega, by omega, by omega, q.1, by omega, by omega, q.2⟩
/-- The layout of a task fits its plan. -/
def Laid (p : profile.Profile) (l : Option attempts.Layout) (P : Plan) (task : order.Task) : Prop := ∀ τ names, task = .Attempts τ names →
  ∃ L, l = some L ∧ Attempts.Shaped p (Attempts.carries (lists names.val)) L ∧ CutShown P L names.val.length (T p)
/-- The relay of the batch in work runs on a plain plan, and holds the replies of all rounds so far. -/
def Watched (p : profile.Profile) (w : coordinator.Work) : Prop := ∃ P x, Plain P ∧ Batch.Coordinates P w.relay x ∧
  (∀ n ∈ x.next, Heard P x.publics n) ∧ Laid p w.layout P w.order.task
/-- A batch that has ended has a new digest. -/
def New (b : Board) (w : coordinator.Work) : Prop := Relay.ended w.relay = .ok true → Fresh b (bytes w.relay.g.val)
def Leading (c : Coordinator) : Prop := FitCoordinator c ∧ Tracked c (board c) ∧ (∀ w ∈ c.work, Watched c.group.profile w) ∧
  ∀ w ∈ c.work, New (board c) w

theorem leads (B : Becomes c c' b) (T : Tracked c b) (w : ∀ w ∈ b.work, Watched c.group.profile w) (n : ∀ w ∈ b.work, New b w) : Leading c' := by
  obtain ⟨s, f, rfl⟩ := B
  refine ⟨f, ⟨T.apart, s.1 ▸ T.finds, s.1 ▸ T.sums, s.1 ▸ T.work⟩, fun x hx => ?_, n⟩
  rw [s.1]; exact w x hx
theorem stays (h : Leading c) (B : Becomes c c' b) (T : Follows c (board c) b) (w : b.work = (board c).work) : Leading c' :=
  leads B T.1 (fun x hx => h.2.2.1 x (w.symm.trans hx)) fun x hx e => Armed.fresh_on T (h.2.2.2 x (w.symm.trans hx) e)
theorem ends (B : Becomes c c' b) (T : Tracked c b) (w : b.work = none) : Leading c' := leads B T (by simp [w]) (by simp [w])
theorem second {α : Type} {m : Result (α × Coordinator)} {Q : Coordinator → Prop} (h : m ⦃ _ c' => Q c' ⦄) : (·.2) <$> m ⦃ Q ⦄ := by
  obtain ⟨a, e, h⟩ := spec_imp_exists h
  rw [e, ← bind_pure_comp, bind_tc_ok]; exact (spec_ok _).2 h

theorem carries_length {k : ℕ} (l : List (List (Option order.Name))) (h : ∀ a ∈ l, a.length = 1 + k) : (Attempts.carries l).length = l.length * k := by
  induction l with
  | nil => simp [Attempts.carries]
  | cons a l ih =>
    have := ih fun x hx => h x (by simp [hx])
    have := h a (by simp)
    simp only [Attempts.carries, List.flatMap_cons, List.length_append, List.length_map, List.length_tail, List.length_cons, Nat.add_mul] at *
    omega

theorem ended_of (W : Words64) {w} (h : Watched c.group.profile w) : ∃ ended, Relay.ended w.relay = .ok ended := by
  obtain ⟨P, x, hp, hc, -⟩ := h
  obtain ⟨e, he, -⟩ := spec_imp_exists ((relays_holds W P hp).2 _ x hc).2.1
  exact ⟨e, he⟩
theorem round_of (W : Words64) {w} (h : Watched c.group.profile w) (m) : ∃ a ended, Relay.round w.relay m = .ok a ∧ Relay.ended a.2 = .ok ended ∧
    ∀ out, a.1 = .Ok out → Watched c.group.profile { w with relay := a.2 } := by
  obtain ⟨P, x, hp, hc, hh, hl⟩ := h
  obtain ⟨⟨r, y⟩, e, M, hc'⟩ := spec_imp_exists (((relays_holds W P hp).2 _ x hc).1 m)
  obtain ⟨d, ed, -⟩ := spec_imp_exists ((relays_holds W P hp).2 _ _ hc').2.1
  refine ⟨_, d, e, ed, fun out eo => ⟨P, _, hp, hc', ?_, hl⟩⟩
  obtain rfl : r = .Ok out := eo
  generalize ex : (Batch.coordinate P x (owned m.val)).1 = z at M
  cases z with
  | error _ => exact M.elim
  | ok _ => exact coordinate_heard hp hh ex
variable [X : serac.Ext]
omit X in
theorem relayed_of (W : Words64) (f : FitCoordinator c) {w} (hw : w ∈ c.work) (h : Watched c.group.profile w) : Relayed c.group.profile w := by
  obtain ⟨P, x, hp, hc, hh, hl⟩ := h
  refine ⟨⟨P, x, hp, hc⟩, fun τ names t => ?_⟩
  obtain ⟨L, eL, sh, q, m, u1, u2, s1, s2⟩ := hl τ names t
  refine ⟨L, eL, sh, ?_, fun e => ?_⟩
  · rw [carries_length (k := stages c.group.profile) _ fun a ha => ?_, Nat.mul_div_cancel _ f.group.row.stages.1]
    · simp [lists]
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
      simpa using (f.work w hw).parts.2 (v.val.map (·.map nameId)) (by simp only [named, t]; exact List.mem_map_of_mem hv)
  obtain ⟨-, en, -, -, get⟩ := (relays_holds W P hp).2 _ x hc
  obtain ⟨d, ed, nx⟩ := spec_imp_exists en
  obtain rfl : d = true := Result.ok_injective (ed.symm.trans e)
  have H := hh _ (nx.1 rfl) _ q (by have := (hp.steps _ q).2.2.2.2.1; omega)
  obtain ⟨J, eJ, hJ⟩ := spec_imp_exists (get _ s1.1).1
  obtain ⟨-, hJ⟩ := (hc.publics.at s1.1 s1.2.2.2).asQ s1.2.1 hJ
  obtain ⟨V, eV, hV⟩ := spec_imp_exists (get _ s2.1).2.1
  rw [if_pos ⟨s2.2.1, H.2 _ u2⟩] at hV
  refine ⟨J, V, eJ, eV, ?_, by rw [hV.1, s2.2.2.1, one_mul]⟩
  have := (hc.publics.at s1.1 s1.2.2.2).qs_length s1.2.1 (H.1 m _ u1)
  rwa [← hJ, List.length_map, s1.2.2.1] at this
theorem sees_of (W : Words64) (f : FitCoordinator c) {w} (hw : w ∈ c.work) (h : Watched c.group.profile w) (e : Relay.ended w.relay = .ok true) :
    ∃ seen, Sees c w seen := by
  have g := (relayed_of W f hw h).2
  obtain ⟨relay, layout, S, task⟩ := w
  cases task with
  | Nonces => exact ⟨[], rfl, by simp, fun k => by cases k⟩
  | Kits => exact ⟨[], rfl, by simp, fun k => by cases k⟩
  | Attempts τ names =>
  obtain ⟨L, ⟨⟩, sh, hn, g⟩ := g τ names rfl
  obtain ⟨J, V, eJ, eV, lJ, lV⟩ := g e
  have S := sees_holds W _ _ L relay J V f.group.row sh
  simp only [hn] at S
  obtain ⟨v, ev, lv, hv⟩ := spec_imp_exists (S eJ eV lJ lV)
  refine ⟨v.val.map fun a => (a.1, nats a.2.val), by simpa [named, partsOf] using lv, fun a ha => ?_, fun _ l hl => by cases hl; exact ⟨v, ev, rfl⟩⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have : 1536 * (k + 1) ≤ 1536 * names.val.length := Nat.mul_le_mul_left _ (by omega)
  simp only [nats, List.length_map, (hv k hk).2, NunatakCores.Prep.chunk, List.length_take, List.length_drop, lJ]
  omega

variable (pa : PlansAttempts) (pn : PlansNonces) (pk : PlansKits) (W : Words64)
include pa pn pk W
theorem plans_of (f : FitCoordinator c) {want n task} (all : U32) (hn : want = .Attempts → n ≤ 128) (s : b.Sets c n want task) :
    ∃ x, Plans c all x task ∧ ∀ a, x = .ok a → n ≤ 1024 ∧ Plain a.2 ∧ Laid c.group.profile a.1 a.2 task := by
  have row := f.group.row
  have valid := valid_of row f.terms
  cases want <;> cases task <;> try exact s.elim
  · rename_i τ names
    have z : Attempts.Sized c.group.profile names.deref := by
      have e := s.2
      refine ⟨by have := congrArg List.length e; simp [partsOf] at this; simpa [this] using hn rfl, fun a ha => ?_⟩
      have : a.val.map (·.map nameId) ∈ partsOf names.val := List.mem_map_of_mem (f := fun a : alloc.vec.Vec (Option order.Name) => a.val.map (·.map nameId)) (by simpa using ha)
      rw [e] at this
      obtain ⟨k, -, this⟩ := List.mem_map.1 this
      have := congrArg List.length this
      simpa [Board.columns, (Coord.carry_facts ..).1] using this.symm
    obtain ⟨r, er, hr⟩ := pa W _ c.terms c.signers all τ.val names.deref row valid z
    obtain ⟨y, ey, rfl, hy⟩ := spec_imp_exists (attemptsLaysOut_holds W _ _ _ _ τ _ r row valid z er)
    cases y with
    | Err e => exact ⟨.error e, ⟨_, ey, rfl⟩, fun _ z => nomatch z⟩
    | Ok a =>
      refine ⟨.ok (some a.1, a.2), ⟨_, ey, rfl⟩, ?_⟩
      rintro _ ⟨⟩
      have rules := attempts_plan W c.signers all τ.val row valid z
      rw [er, spec_ok] at rules
      refine ⟨by have := hn rfl; omega, rules.2.1.plain, ?_⟩
      rintro _ _ ⟨⟩
      exact ⟨_, rfl, by simpa using hy a rfl, by simpa using (hr a rfl).2⟩
  · rename_i m pool
    obtain ⟨r, er, hr⟩ := pn W _ c.terms c.signers all m row valid
    obtain ⟨y, ey, rfl, -⟩ := spec_imp_exists ((noncesStarts_holds W c.limits _ c.signers m row f.limits).1 _ all r valid er)
    cases y with
    | Err e => exact ⟨.error e, ⟨_, ey, rfl⟩, fun _ z => nomatch z⟩
    | Ok a =>
      refine ⟨.ok (none, a.2), ⟨_, ey, rfl⟩, ?_⟩
      rintro _ ⟨⟩
      refine ⟨?_, hr a rfl, fun _ _ z => nomatch z⟩
      unfold Nonces.program at er
      split at er
      · have := ‹Takes ..›.2.2.2.2.2.2; have := s.1; omega
      · cases Result.ok_injective er
  · rename_i m
    obtain ⟨r, er, hr⟩ := pk W _ c.terms c.signers all m row valid
    obtain ⟨y, ey, hy⟩ := spec_imp_exists ((kitsStarts_holds W _ c.signers m row).1 _ all r valid er).2
    cases r with
    | Err e => exact ⟨.error e, ⟨_, ey, by rw [show y = _ from hy]; rfl⟩, fun _ z => nomatch z⟩
    | Ok a =>
      refine ⟨.ok (none, a.2), ⟨_, ey, by rw [show y = _ from hy]; rfl⟩, ?_⟩
      rintro _ ⟨⟩
      refine ⟨?_, hr a rfl, fun _ _ z => nomatch z⟩
      unfold Kits.program at er
      split at er
      · have := ‹Takes ..›.2.2.2.2.2.2; have : m.val = n := s; omega
      · cases Result.ok_injective er

theorem request_leads (h : Leading c) (hr : Room (board c)) (want n m) : Coordinator.request c want n m ⦃ _ c' => Leading c' ⦄ := by
  have R := (Coord.asking_holds W c h.1 hr).2.2 want n m
  dsimp only at R
  split at R
  · exact spec_mono R fun ⟨_, d⟩ x => (show d = c from x.2) ▸ h
  rename_i idle
  split at R
  · exact spec_mono R fun ⟨_, d⟩ x => (show d = c from x.2) ▸ h
  have hw : (board c).work = none := show c.work = none by simpa using fun k => idle (.inl k)
  obtain ⟨F1, F2, F3⟩ := ((staysArmed_holds c h.1.group.row).2.2 _ h.2.1).2.2.2.2.2.2.2.2.1 hw want n.val
  have w' : ((board c).cleared.locked c want n.val).work = none := (locked_work ..).trans hw
  split at R
  · exact spec_mono R fun ⟨_, d⟩ x => ends x.2 (Armed.still h.2.1) hw
  split at R
  · refine spec_mono R fun ⟨_, d⟩ x => ?_
    have B := x.2
    split at B
    · exact ends B F2.1 w'
    · rename_i k
      exact ends B (by simpa [Board.locked, k] using F1.1) hw
  rename_i long
  obtain ⟨task, all, s, -, bad, q, id, -, -, good⟩ := R
  obtain ⟨x, px, hx⟩ := plans_of pa pn pk W h.1 all (fun k => by by_contra g; exact idle (.inr (.inr ⟨k, by omega⟩))) s
  cases x with
  | error e => exact spec_mono (bad e px) fun ⟨_, d⟩ x => ends x.2 F1.1 w'
  | ok a =>
    obtain ⟨few, hp, hl⟩ := hx a rfl
    obtain ⟨relay, er, hc⟩ := spec_imp_exists ((relays_holds W _ hp).1 id)
    refine spec_mono (good a.1 a.2 relay few px er) fun ⟨_, d⟩ x => leads x.2 (F3 _ ⟨relay, a.1, c.signers, task⟩ long s).1 ?_ ?_
    · rintro _ ⟨⟩
      refine ⟨_, _, hp, hc, ?_, hl⟩
      rintro _ ⟨⟩ _ _ lt
      omega
    · rintro _ ⟨⟩ e
      obtain ⟨d, ed, hd⟩ := spec_imp_exists ((relays_holds W _ hp).2 _ _ hc).2.1
      cases Result.ok_injective (ed.symm.trans e)
      simp at hd

omit X pa pn pk in
theorem ended_ex (h : Leading c) : ∃ ended, Ended (board c) ended := by
  cases e : c.work with
  | none => exact ⟨false, fun w hw => by cases e.symm.trans hw⟩
  | some w =>
    obtain ⟨d, hd⟩ := ended_of W (h.2.2.1 w e)
    exact ⟨d, fun w' hw => by cases e.symm.trans hw; exact hd⟩

theorem lead_leads (h : Leading c) (x : Lead) (wet : x.Wet c) : x.run c ⦃ Leading ⦄ := by
  obtain ⟨hr, wet⟩ := wet
  obtain ⟨armed, a1, a2, a3, a4, a5, a6, a7, -, a9⟩ := (staysArmed_holds c h.1.group.row).2.2 _ h.2.1
  obtain ⟨s1, s2, s3⟩ := Coord.coordinates_holds W c h.1 hr
  obtain ⟨h1, h2, h3⟩ := Coord.hosts_holds W c h.1 hr
  cases x with
  | lacks a n => exact second (spec_mono ((Coord.asking_holds W c h.1 hr).1 a n wet) fun ⟨_, d⟩ x => stays h x.2 (a4 ..) (lacks_work ..))
  | ask => exact second (spec_mono (Coord.asking_holds W c h.1 hr).2.1 fun ⟨_, d⟩ x => stays h x.2 a5 rfl)
  | request want n m => exact second (request_leads pa pn pk W h hr want n m)
  | batch m =>
    refine second ?_
    have H := h3 m
    split at H
    · exact spec_mono H fun ⟨_, d⟩ x => (show d = c from x.2) ▸ h
    rename_i w ew
    obtain ⟨⟨r, relay⟩, ended, e1, e2, next⟩ := round_of W (h.2.2.1 w ew) m
    have F := ((a9 w ew).1 relay).1
    refine spec_mono (H r relay ended e1 e2) fun ⟨_, d⟩ x => ?_
    cases r with
    | Ok out =>
      dsimp only at x
      split at x
      · exact ends x.2 (((staysArmed_holds c h.1.group.row).2.2 _ F).2.2.2.2.2.2.1 false).1 rfl
      · rename_i k
        refine leads x.2 F (by rintro _ ⟨⟩; exact next out rfl) ?_
        rintro _ ⟨⟩ e
        cases Result.ok_injective (e2.symm.trans e)
        exact Armed.fresh_of fun g => k ⟨rfl, g⟩
    | Err e => exact ends x.2 (((staysArmed_holds c h.1.group.row).2.2 _ F).2.2.2.2.2.2.1 ended).1 rfl
  | passed m =>
    refine second ?_
    obtain ⟨ended, he⟩ := ended_ex W h
    have H := (h2 ended he).2 m
    split at H
    · exact spec_mono H fun ⟨_, d⟩ x => ends x.2 (a6 ended).1 rfl
    rename_i sums es
    obtain ⟨w, ew, rfl⟩ : ∃ w ∈ c.work, ended = true := by
      unfold Board.deposits at es
      dsimp only at es
      by_contra k
      rw [(Option.filter_eq_none_iff (o := (board c).work)).2 fun w hw g => k ⟨w, hw, by simp at g; exact g.1⟩] at es
      cases es
    obtain ⟨seen, hs⟩ := sees_of W h.1 ew (h.2.2.1 w ew) (he w ew)
    exact spec_mono (H w ew seen hs) fun ⟨_, d⟩ x => ends x.2 ((a9 w ew).2 _ _ sums seen es hs.1 (h.2.2.2 w ew (he w ew))).1 (pass_work ..)
  | fail =>
    obtain ⟨ended, he⟩ := ended_ex W h
    exact spec_mono (h2 ended he).1 fun d x => ends x (a6 ended).1 rfl
  | discard => exact spec_mono h1 fun d x => ends x a7.1 rfl
  | begin ctx M => exact second (spec_mono (s1 ctx M) fun ⟨_, d⟩ x => stays h x.2 (a1 ..) (begin_work ..))
  | resume => exact second (spec_mono s2 fun ⟨_, d⟩ x => stays h x.2 a2 resume_work)
  | round m =>
    obtain ⟨s, es⟩ := Option.isSome_iff_exists.1 wet
    exact second (spec_mono (s3 m s armed es) fun ⟨_, d⟩ x => stays h x.2 (a3 _ s es) (round_work _ s es))
  | look ahead =>
    have f := h.1
    exact (spec_ok _).2 ⟨⟨f.group, f.key, f.terms, f.limits, f.signers, f.turn, f.items, f.pools, f.asked, f.ready, f.current, f.ahead, f.work⟩,
      ⟨h.2.1.apart, h.2.1.finds, h.2.1.sums, h.2.1.work⟩, h.2.2⟩
  | count k =>
    have f := h.1
    exact (spec_ok _).2 ⟨⟨f.group, f.key, f.terms, f.limits, f.signers, f.turn, f.items, f.pools, f.asked, f.ready, f.current, f.ahead, f.work⟩,
      ⟨h.2.1.apart, h.2.1.finds, fun k => ⟨(h.2.1.sums k).nonces, (h.2.1.sums k).pools, (h.2.1.sums k).flights⟩, h.2.1.work⟩, h.2.2⟩

theorem leader_leading (h : Leader c) : Leading c := by
  induction h with
  | new g terms S c f e =>
    obtain ⟨r, er, hr⟩ := spec_imp_exists (Coord.founds_holds W g terms S f)
    cases Result.ok_injective (er.symm.trans e)
    split at hr
    · obtain ⟨_, ⟨⟩, fc, -, -, -, -, eb, -⟩ := hr
      exact ⟨fc, eb ▸ (staysArmed_holds c fc.group.row).1, fun w hw => (by cases (congrArg Board.work eb).symm.trans hw),
        fun w hw => by cases (congrArg Board.work eb).symm.trans hw⟩
    · cases hr
  | call c x c' _ wet e ih =>
    obtain ⟨d, ed, hd⟩ := spec_imp_exists (lead_leads pa pn pk W ih x wet)
    cases Result.ok_injective (ed.symm.trans e)
    exact hd
end Leads

open Leads in
theorem leadsOn_of [X : serac.Ext] (a : PlansAttempts) (n : PlansNonces) (k : PlansKits) : LeadsOn := fun W _ hc =>
  have h := leader_leading a n k W hc
  ⟨h.1, valid_of h.1.group.row h.1.terms, h.2.1, fun x wet => (spec_imp_exists (lead_leads a n k W h x wet)).imp fun _ e => e.1,
    fun _ _ _ all _ few _ s _ => (plans_of a n k W h.1 all few s).imp fun _ x => ⟨x.1, fun y e =>
      ⟨(x.2 y e).1, fun id => (spec_imp_exists ((relays_holds W _ (x.2 y e).2.1).1 id)).imp fun _ e => e.1⟩⟩,
    fun w hw => ⟨relayed_of W h.1 hw (h.2.2.1 w hw), fun m => let ⟨x, d, e1, e2, _⟩ := round_of W (h.2.2.1 w hw) m; ⟨x, d, e1, e2⟩,
      let ⟨d, e⟩ := ended_of W (h.2.2.1 w hw); ⟨d, e, fun t => sees_of W h.1 hw (h.2.2.1 w hw) (t ▸ e)⟩⟩⟩

end Refine.Serac.Proof.Joined
