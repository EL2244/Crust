import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGameLate
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreKeyFine
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals.Core (μ₀)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Plain Heard' Loaded Flows entries)
variable {g : Fix G} {K : Lens G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinMajority.Adaptive.Approvals.Core (RunOk view at_next at_wave)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (heardBy sendP take_pass took_pass rooted_cons logged_sub eval_proceed eval_send eval_hear)
variable {r₁ r : Broadcast G}

theorem held_at {P : α → Prop} {or : Oracles} {p : X α} {a} (h : ∀ r ∈ (fixed or p).support, P r) (e : fixed or p = .pure a) : P a :=
  h a (by rw [e]; exact (PMF.mem_support_pure_iff ..).2 rfl)
theorem deed_next {c h y s} (e : fixed (ora g) (State.answer realHooks (.next c r ⟨fun _ => none, h, ∅⟩) z.2) = .pure (y, s)) :
    rights g (deed (.next c r h)) (d, z, u, used) = .pure (y, (match (s.stored.map fun y => (y.1, y.2.1)).head?, d.late.lookup c with
      | some k, some x => if z.2.stored.length < s.stored.length then { d with
          stored := { k.2 with runNo := x.1, keyNo := x.2 } :: d.stored, runs := d.runs ++ [(x.1, k.2.runNo)], keys := d.keys ++ [(x.2, k.2.keyNo)] } else d
      | _, _ => d), (z.1, s), u, used) := by
  refine rights_deed ((calls_then _ calls_stores).trans ((calls_then _ (calls_online e)).trans ((calls_then _ calls_stores).trans ?_)))
  simp only [List.length_map]; rfl
/-- A reply after the commit point that passes its tests. -/
theorem late_next (td : Tidy d z) {τ} {b : Phase G} {a' c k s bd h} (at' : z.2.runs[c]? = some a') (lt : OnBytes.Core.Late r₁ b a')
    (rt : Sessions.Rooted b.transcript.past) (w : b.wait = some k) (hd : b.log.head? = some (s, bd)) (q : Batched b.transcript.task → r.request.1 = [])
    (own : s.lists → OnBytes.Core.entries s r h b.party = bd.entry b.party) (auth : ∀ j ∈ s.echo.erase b.party, j ∉ G.corrupt →
      ∃ f, (j, rooted r₁ b.transcript, f) ∈ z.2.tags ∧ f b.party = OnBytes.Core.entries s r h j) :
    let y := Hop.eval (ora g) (asking b.own (k r (OnBytes.Core.entries s r h))); let x := sendP τ (heardBy b r) y.1
    ∃ d' z' e, rights g (deed (.next c r h)) (d, z, u, used) = .pure (x.1.1, d', z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d' z' ∧ d'.sids = d.sids ∧
      (y.2 = none → d' = d) ∧ z'.1 = z.1 ∧ Plain z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.runs[c]? = some e ∧ OnBytes.Core.Late r₁ x.2 e ∧
      z'.2.stored = (y.2.map fun v => (b.party, v)).toList ++ z.2.stored ∧
      (∀ m, x.1.1 = .sent m → ∀ s' ∈ x.2.log.head?, b.party ∈ s'.1.echo → (b.party, rooted r₁ x.2.transcript, m.entry) ∈ z'.2.tags) := by
  intro y x
  have lt' := (List.getElem?_eq_some_iff.1 at').1
  have wk := lt.wait.trans w
  have gd := td.thrift a' (List.mem_of_getElem? at') k wk r (OnBytes.Core.entries s r h)
  obtain ⟨one, kb⟩ := gd.once (or := ora g) (own := b.own)
  let a₀ : OnlineRun G := { a' with wait := none, transcript := ⟨a'.transcript.task, r :: a'.transcript.past⟩ }
  have l₀ : OnBytes.Core.Late r₁ (heardBy b r) a₀ := ⟨lt.seat, by rw [rooted_cons rt, ← lt.dg], lt.own, lt.head, rfl, lt.kept⟩
  obtain ⟨s', e, m, runs, le, st, sp, tg⟩ := key_go (or := ora g) (τ := τ) (c := c) (s := { z.2 with runs := z.2.runs.set c a₀ }) (by simp [lt']) l₀ one
  have tk := take_pass (a := a') (tags := z.2.tags) (apart := fun _ => False) (named := fun _ => none) (r := r) (h := h) wk (lt.head.trans hd)
    (by rw [lt.seat]; exact own) (by rw [lt.seat, lt.dg]; exact fun j mj c => ⟨id, auth j mj c⟩)
  have m' : fixed (ora g) (State.answer realHooks (.next c r ⟨fun _ => none, h, ∅⟩) z.2) = .pure (x.1.1, s') := by
    simp only [State.answer, at', tk]; exact m
  have runs' : s'.runs = z.2.runs.set c e := runs.trans (List.set_set ..)
  have nx : (∀ a ∈ s'.runs, RunOk a) ∧ s'.sessions = z.2.sessions := by
    rcases held_at (at_next (ora g) td.ok c r _) m' with v | ⟨_, _, -, -, -, v, v', -⟩
    exacts [by rw [show s' = z.2 from v]; exact ⟨td.ok, rfl⟩, ⟨v, v'⟩]
  have task : e.transcript.task = a'.transcript.task := by
    rw [le.dg, lt.dg]; exact (congrArg Transcript.task (OnBytes.Core.next_keeps (heardBy b r) b.own y.1).2.1 :)
  have late (d' : Dict G) (el : d'.late = d.late) (c' : ℕ) : (s'.runs.length ≤ c' → d'.late.lookup c' = none) ∧ ∀ a ∈ s'.runs[c']?,
      (¬ isBatch a.transcript.task → (d'.late.lookup c').isSome) ∧ ∀ x ∈ d'.late.lookup c', ∀ k ∈ a.wait, ∀ r l,
        Lineage.Names (fun y => y.runNo = x.1 ∧ y.keyNo = x.2) (k r l) := by
    rw [el, runs', List.length_set]
    refine ⟨(td.late c').1, fun a ha => ?_⟩
    by_cases v : c = c'
    swap; · rw [List.getElem?_set_ne v] at ha; exact (td.late c').2 a ha
    subst v
    rw [List.getElem?_set_self lt'] at ha; cases ha
    refine ⟨task ▸ ((td.late c).2 a' at').1, fun n hn k' hk => ?_⟩
    have nm := (names_asking (or := ora g) (own := b.own) (((td.late c).2 a' at').2 n hn k wk r (OnBytes.Core.entries s r h))).1
    have : x.2.wait = some k' := le.wait.symm.trans hk
    simp only [x, y, sendP] at this
    generalize (Hop.eval (ora g) (asking b.own (k r (OnBytes.Core.entries s r h)))).1 = p at *
    cases p <;> cases this
    exact nm
  have tr : e.party = a'.party ∧ e.transcript = ⟨a'.transcript.task, r :: a'.transcript.past⟩ := by
    obtain ⟨n₁, n₂, -⟩ := OnBytes.Core.next_keeps (heardBy b r) b.own y.1
    exact ⟨le.seat.trans (n₁.trans lt.seat.symm), le.dg.trans ((congrArg _ n₂).trans l₀.dg.symm)⟩
  have tidy (d' : Dict G) (e₁ : d'.tasks = d.tasks) (e₂ : d'.rids = d.rids) (e₃ : d'.late = d.late) (e₄ : d'.stored = s'.stored.map (·.2.1))
      (e₅ : d'.early = d.early) (e₆ : d'.later = d.later) : Tidy d' (z.1, s') := by
    refine ⟨td.unnamed, td.rids, td.tables, td.passed, by rw [e₁, e₂]; exact td.tasks, e₄, e₅.trans td.early, ?_, td.idle,
      by rw [show (z.1, s').2.sessions = _ from nx.2]; exact td.waves, by rw [e₂]; exact td.beyond, nx.1, fun a m => ?_, late d' e₃⟩
    · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 at'
      have := List.set_getElem_self (as := z.2.runs.map (·.party)) (i := c) (by simpa using l)
      dsimp only; rw [runs', List.map_set, tr.1, e₆, td.later, ← this, List.getElem_map, List.set_set]
    · rcases List.mem_or_eq_of_mem_set (runs' ▸ m) with m | rfl
      · exact td.thrift a m
      intro k' hk
      have th := gd.asked (or := ora g) (own := b.own)
      have : x.2.wait = some k' := le.wait.symm.trans hk
      simp only [x, y, sendP] at this
      generalize (Hop.eval (ora g) (asking b.own (k r (OnBytes.Core.entries s r h)))).1 = p at *
      cases p <;> cases this
      rw [task]; exact th _ _ rfl
  have sp' (F) : OnBytes.Core.spentBy F s' ≤ OnBytes.Core.spentBy F z.2 := by
    have := OnBytes.Core.sum_set (f := fun a : OnlineRun G => OnBytes.Core.cost F (a.party, a.transcript)) (b := e) at'
    rw [tr.1, tr.2, OnBytes.Core.cost_cons] at this
    rw [OnBytes.Core.spentBy_eq, OnBytes.Core.spentBy_eq, runs', List.map_map, List.map_map]
    refine le_of_eq (Nat.add_right_cancel (this.trans ?_))
    split_ifs with c₁
    exacts [by rw [q (by have := c₁.1; rwa [lt.dg] at this)]; rfl, rfl]
  have rest : Moved none (some c) z (z.1, s') ∧ Plain z (z.1, s') ∧
      ∀ m, x.1.1 = .sent m → ∀ s₁ ∈ x.2.log.head?, b.party ∈ s₁.1.echo → (b.party, rooted r₁ x.2.transcript, m.entry) ∈ s'.tags := by
    refine ⟨⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun e' _ n => by rw [runs', List.getElem?_set_ne fun v => n (by rw [v])], by simp [runs'],
      List.Subset.refl _, tg ▸ logged_sub _, fun _ _ => id⟩, ⟨sp', fun v mv => ?_⟩, fun mm em s₁ hs mem => ?_⟩
    all_goals
      simp only [x, y, sendP] at *
      rw [tg] at *
      generalize (Hop.eval (ora g) (asking b.own (k r (OnBytes.Core.entries s r h)))).1 = p at *
    · rcases p with _ | _ | _ | _
      iterate 2 exact .inl mv
      swap; · exact .inl mv
      simp only [Sessions.logged] at mv
      split_ifs at mv
      · rcases List.mem_cons.1 mv with rfl | mv
        · exact .inr fun bt r' hr => by rw [rooted_cons rt] at hr; cases hr; exact q bt
        · exact .inl mv
      · exact .inl mv
    · cases p <;> cases em
      cases hs
      simp only [Sessions.logged]; rw [if_pos mem]; exact .head _
  have dn := deed_next (d := d) (u := u) (used := used) m'
  rcases hy : y.2 with _ | v
  · have st' : s'.stored = z.2.stored := by rw [st]; exact congrArg (fun n => (Option.map _ n).toList ++ _) hy
    refine ⟨d, (z.1, s'), e, dn.trans ?_, rest.1, tidy d rfl rfl rfl (st' ▸ td.stored) rfl rfl, rfl, fun _ => rfl, rfl, rest.2.1, by simp [runs'], by simp [runs', lt'], le,
      st', rest.2.2⟩
    rw [st']; split <;> simp
  · have st' : s'.stored = (b.party, v) :: z.2.stored := by rw [st]; exact congrArg (fun n => (Option.map _ n).toList ++ _) hy
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (((td.late c).2 a' at').1 (by rw [kb (by show y.2.isSome; rw [hy]; rfl)]; nofun))
    obtain ⟨n₁, n₂⟩ := (names_asking (or := ora g) (own := b.own) (((td.late c).2 a' at').2 n hn k wk r (OnBytes.Core.entries s r h))).2 v hy
    rw [st', hn] at dn
    simp only [List.map_cons, List.head?_cons, List.length_cons, Nat.lt_succ_self, if_true] at dn
    exact ⟨_, (z.1, s'), e, dn, rest.1, tidy _ rfl rfl rfl (by rw [st', ← n₁, ← n₂, td.stored]; rfl) rfl rfl, rfl, nofun, rfl, rest.2.1, by simp [runs'],
      by simp [runs', lt'], le, st', rest.2.2⟩
/-! ## The loads of batches, and key runs -/
theorem at_batch (bt : isBatch o.t) : runAt W g K o H =
    batchAt (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H) := by
  obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases bt
theorem at_key (bt : ¬ isBatch o.t) : runAt W g K o H = ((keyRun g o (streams g K o) H).1, (keyRun g o (streams g K o) H).2.1) ∧
    wrote g K o H = (keyRun g o (streams g K o) H).2.2 := by
  obtain ⟨t, _⟩ := o; cases t <;> first | exact ⟨rfl, rfl⟩ | exact (bt rfl).elim
theorem Seated.admits (st : Seated o) (bt : isBatch o.t) : Admits o.x.i (mine o.recs o.x.i) o.t := by
  obtain ⟨t, x, ring, sh, sure, _⟩ := o
  cases t <;> first | cases bt | skip
  rename_i S key n
  have mem : x.i ∈ (Task.batch S key n : Task G).parties := by simpa [everyone, Task.receivers] using st.mem
  refine ⟨st.ok, rfl, mem, ?_⟩
  simp [share, mine, Origin.recs, keyIn, State.share, mem]
variable (hG : G.Ok) (td : Tidy d z) {root : Root G} {p : Base G} (st : Seated o)
include hG td st
omit hG in
/-- A reply in the load of a batch. -/
theorem feed_late {c r h v} (bt : isBatch o.t) (ld : p.load = some c) (mi : Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o H) (q : r.request.1 = []) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h) :
    let y := runAt W g K o ((r, h, v) :: H)
    ∃ z', rights g (deed (.next c r h)) (d, z, u, used) = .pure (y.1.1, d, z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d z' ∧ z'.1 = z.1 ∧ Plain z z' ∧
      z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = z.2.stored ∧ Mirror z' (firstOf root o.x.rid) (fun _ => False) p y.2 ∧
      ∀ b, y.1.1 = .sent b → o.x.i ∈ echoOf y.2 → tagAt z' (firstOf root o.x.rid) y.2 o.x.i b := by
  have ad := st.admits bt
  rw [Sent, at_batch bt] at s
  rw [at_batch bt] at mi hd ⊢
  obtain ⟨a, hb, seat, task, -, late⟩ := OnBytes.Core.Sent.fine ad s
  have w₁ := (OnBytes.Core.Sent.waits ad s).1
  rw [show flat ((r, h, v) :: H) = (r, h) :: flat H from rfl, OnBytes.Core.batch_cons (e := (r, h)) q]
  generalize (batchAt (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H)).2 = m at *
  rcases h0 : m.phases 0 with _ | b
  · simp only [Mirror, OnBytes.Core.Mirror, h0, hb, ld] at mi; cases mi.1
  simp only [Mirror, OnBytes.Core.Mirror, h0, ld, OnBytes.Core.spend_none] at mi
  obtain ⟨_, ⟨⟩, a', at', lt⟩ := mi
  obtain ⟨k, ⟨s, bd⟩, w, hh⟩ := w₁ b h0
  obtain ⟨bs, rt, fl⟩ := late b h0
  obtain ⟨own, auth⟩ := hd (s.echo, s.lists, s.spread, bd) (by simp [lastOf, h0, hh])
  obtain ⟨d', z', e, mo, mv, td', -, dd, e₁, pl, ln, at₁, le, sto, tg⟩ := late_next (g := g) (u := u) (used := used) (τ := fun _ _ => 0) td at' lt rt w hh (fun _ => q)
    (by rw [bs]; exact own) (by rw [bs]; intro j mj c; obtain ⟨f, hf, v⟩ := auth j mj c; simp only [OnBytes.Core.tagAt, h0] at hf; exact ⟨_, hf, v⟩)
  have dry := (dry_of (fl k w r (OnBytes.Core.entries s r h))).none (or := ora g) (own := b.own)
  cases dd dry
  rw [dry] at sto; rw [asking_fst] at mo le tg
  rw [OnBytes.Core.later_step hb h0 q, OnBytes.Core.calm, OnBytes.Core.after_eval (ok := fun _ _ _ => true) (tags := 0) (took_pass w hh (by rw [bs]; exact own)),
    eval_proceed]
  erw [show OnBytes.Core.ora (narrow g) = ora g from rfl]
  generalize sendP (fun _ _ => 0) (heardBy b r) (Hop.eval (ora g) (asked (k r (OnBytes.Core.entries s r h)))) = y at *
  refine ⟨z', mo, mv, td', e₁, pl, ln, sto, by simp only [Mirror, OnBytes.Core.Mirror, update_self, OnBytes.Core.spend_none]; exact ⟨_, ld, e, at₁, le⟩,
    fun mm em mem => ?_⟩
  simp only [echoOf, tagAt, OnBytes.Core.tagAt, update_self] at mem ⊢
  rcases v : y.2.log.head? with _ | s'
  · rw [v] at mem; cases mem
  · rw [v] at mem; rw [← bs]; exact tg mm em s' v (bs ▸ mem)
/-- The last reply of the load. -/
theorem game_ready {c r v} (bt : isBatch o.t) (ld : p.load = some c) (mi : Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o H) (_ : ready (runAt W g K o ((r, 0, v) :: H)).2) (q : r.request.1 = [])
    (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r 0) : ∃ y z',
    rights g (deed (.next c r 0)) (d, z, u, used) = .pure (y, d, z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d z' ∧ z'.1 = z.1 ∧ Plain z z' ∧
    z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = z.2.stored ∧ Mirror z' (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o ((r, 0, v) :: H)).2 :=
  let ⟨z', a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, _⟩ := feed_late (v := v) td st bt ld mi s q hd; ⟨_, z', a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩
omit hG in
/-- A reply after the commit point of a key run. -/
theorem key_late {c r h v} (bt : ¬ isBatch o.t) (ld : p.load = some c) (mi : Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o H) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h) :
    let y := runAt W g K o ((r, h, v) :: H); let n := wrote g K o ((r, h, v) :: H)
    ∃ d' z', rights g (deed (.next c r h)) (d, z, u, used) = .pure (y.1.1, d', z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d' z' ∧ d'.sids = d.sids ∧
      (n = none → d' = d) ∧ z'.1 = z.1 ∧ Plain z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = (n.map fun x => (o.x.i, x)).toList ++ z.2.stored ∧
      Mirror z' (firstOf root o.x.rid) (fun _ => False) p y.2 ∧ ∀ b, y.1.1 = .sent b → o.x.i ∈ echoOf y.2 → tagAt z' (firstOf root o.x.rid) y.2 o.x.i b := by
  rw [Sent, (at_key bt).1] at s
  rw [(at_key bt).1] at mi hd
  rw [(at_key bt).1, (at_key (W := W) bt).2, key_cons s]
  have kf := key_fine bt st.ok s
  dsimp only at mi hd
  generalize (keyRun g o (streams g K o) H).2.1 = m at *
  rcases kf with ⟨h0, a, _, _, hb, -⟩ | ⟨b, s, k, h0, bs, task, rt, w, hh, -⟩
  · simp only [Mirror, OnBytes.Core.Mirror, h0, hb, ld] at mi; cases mi.1
  simp only [Mirror, OnBytes.Core.Mirror, h0, ld, OnBytes.Core.spend_none] at mi
  obtain ⟨_, ⟨⟩, a', at', lt⟩ := mi
  obtain ⟨own, auth⟩ := hd (s.echo, s.lists, s.spread, s.body b.own) (by simp [lastOf, h0, hh])
  obtain ⟨d', z', e, mo, mv, td', sd, dd, e₁, pl, ln, at₁, le, sto, tg⟩ := late_next (g := g) (u := u) (used := used) (τ := fun _ _ => 0) td at' lt rt w hh
    (fun ⟨_, _, _, e⟩ => (bt (by rw [← task, e]; rfl)).elim)
    (by rw [bs]; exact own) (by rw [bs]; intro j mj c; obtain ⟨f, hf, v⟩ := auth j mj c; simp only [OnBytes.Core.tagAt, h0] at hf; exact ⟨_, hf, v⟩)
  rw [eval_replied_late h0]
  erw [took_pass w hh (by rw [bs]; exact own)]
  dsimp only
  rw [onward_at, ← task]
  dsimp only
  generalize Hop.eval (ora g) (asking b.own (k r (OnBytes.Core.entries s r h))) = y at *
  refine ⟨d', z', mo, mv, td', sd, dd, e₁, pl, ln, bs ▸ sto, by simp only [Mirror, OnBytes.Core.Mirror, update_self, OnBytes.Core.spend_none]; exact ⟨_, ld, e, at₁, le⟩,
    fun mm em mem => ?_⟩
  simp only [echoOf, tagAt, OnBytes.Core.tagAt, update_self] at mem ⊢
  rcases v : (sendP (fun _ _ => 0) (heardBy b r) y.1).2.log.head? with _ | s'
  · erw [v] at mem; cases mem
  · erw [v] at mem; rw [← bs]; exact tg mm em s' v (bs ▸ mem)
/-- The reply before the write. -/
theorem game_write {c r v key share} (ld : p.load = some c) (mi : Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o H) (wr : wrote g K o ((r, 0, v) :: H) = some (key, share)) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r 0) : ∃ y d' z',
    rights g (deed (.next c r 0)) (d, z, u, used) = .pure (y, d', z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d' z' ∧ d'.sids = d.sids ∧ z'.1 = z.1 ∧
    Plain z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = (o.x.i, key, share) :: z.2.stored ∧
    Mirror z' (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o ((r, 0, v) :: H)).2 := by
  have bt : ¬ isBatch o.t := fun b => by obtain ⟨t, _⟩ := o; cases t <;> first | cases wr | cases b
  obtain ⟨d', z', a₁, a₂, a₃, a₄, -, a₅, a₆, a₇, a₈, a₉, -⟩ := key_late (u := u) (used := used) (v := v) td st bt ld mi s hd
  exact ⟨_, d', z', a₁, a₂, a₃, a₄, a₅, a₆, a₇, by rw [a₈, wr]; rfl, a₉⟩
omit st
/-- A reply in an online phase that leads to a message. -/
theorem game_next {t : Task G} {a : Phase G} {a' c ts msg r₁ X e s} (ld : Loaded t i a) (rooted' : Sessions.Rooted a.transcript.past) (at' : z.2.runs[c]? = some a')
    (lt : OnBytes.Core.Late r₁ (phaseAt (formOf W) (ora g) t a ts msg X).2 a') (hd : (phaseAt (formOf W) (ora g) t a ts msg X).2.log.head? = some s)
    (sd' : OnBytes.Core.Said (phaseAt (formOf W) (ora g) t a ts msg (e :: X)))
    (heard : let l := if s.1.spread then (OnBytes.Core.shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).2 false else (OnBytes.Core.shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).1.list
      (s.1.lists → l i = s.2.entry i) ∧ ∀ j ∈ s.1.echo.erase i, j ∉ G.corrupt →
        ∃ f, (j, rooted r₁ (phaseAt (formOf W) (ora g) t a ts msg X).2.transcript, f) ∈ z.2.tags ∧ f i = l j) :
    let y := phaseAt (formOf W) (ora g) t a ts msg (e :: X)
    ∃ z' b, rights g (deed (.next c (OnBytes.Core.shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).1 (OnBytes.Core.shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).2)) (d, z, u, used) = .pure (y.1.1, d, z', u, used) ∧
      Moved none (some c) z z' ∧ Tidy d z' ∧ z'.1 = z.1 ∧ z'.2.stored = z.2.stored ∧ Plain z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.runs[c]? = some b ∧
      OnBytes.Core.Late r₁ y.2 b ∧ ∀ s' ∈ y.2.log.head?, i ∈ s'.1.echo → (i, rooted r₁ y.2.transcript, (bodyOf y.1.1).entry) ∈ z'.2.tags := by
  intro y
  obtain ⟨w, seat, -, tr, -⟩ := OnBytes.Core.phase_stage ld (sd'.tail ld)
  obtain ⟨k, w⟩ := Option.isSome_iff_exists.1 w
  obtain ⟨own, eq⟩ := OnBytes.Core.phase_goes w (s := s.1) (bd := s.2) hd sd'
  obtain ⟨d', z', b, m, mv, td', -, dd, e₁, pl, ln, at₁, le, sto, tg⟩ := late_next (g := g) (u := u) (used := used) (τ := fun _ _ => 0) td at' lt
    (by obtain ⟨p, v⟩ := rooted'; exact ⟨_, by rw [tr, v, ← List.cons_append, ← List.append_assoc]⟩) w hd (fun _ => OnBytes.Core.formed_quiet ..) own
    (by rw [seat]; exact heard.2)
  have dry := (dry_of (OnBytes.Core.phase_flows ld (sd'.tail ld) k w (OnBytes.Core.shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).1 (OnBytes.Core.entries s.1 (OnBytes.Core.shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).1 (OnBytes.Core.shape (formOf W) (phaseAt (formOf W) (ora g) t a ts msg X).2 s.1 e).2))).none
    (or := ora g) (own := (phaseAt (formOf W) (ora g) t a ts msg X).2.own)
  cases dd dry
  rw [dry] at sto; rw [asking_fst] at m le tg
  rw [eval_proceed] at eq
  erw [← eq] at m le tg
  obtain ⟨mm, em⟩ := sd'
  exact ⟨z', b, m, mv, td', e₁, sto, pl, ln, at₁, le, fun s' hs mem => by rw [show y.1.1 = _ from em, ← seat]; exact tg mm em s' hs (seat ▸ mem)⟩
/-- An online phase begins. -/
theorem game_sign {t : Task G} {a : Phase G} {a' c spent ts msg r₁} (ld : Loaded t i a) (rooted' : Sessions.Rooted a.transcript.past) (at' : z.2.runs[c]? = some a')
    (lt : OnBytes.Core.Late r₁ (spend spent a) a') (_ : a.wait = none) (ne : ts ≠ []) (up : ts.Pairwise (· < ·))
    (free : ∀ n ∈ ts, ¬ spent n ∧ ∀ pool ∈ a.result.join, pool.image n ≠ none)
    (bare : ∀ r ∈ (rooted r₁ a.transcript).past, r.request.1 = []) : ∃ L z' b b',
    rights g (deed (.sign c ts msg)) (d, z, u, used) = .pure (z.2.runs.length, { d with later := L }, z', u, used) ∧ Moved none (some c) z z' ∧
    Tidy { d with later := L } z' ∧ z'.1 = z.1 ∧
    z'.2.stored = z.2.stored ∧ z'.2.runs.length = z.2.runs.length + 1 ∧ z'.2.runs[c]? = some b ∧ OnBytes.Core.Late r₁ (spend (fun n => spent n ∨ n ∈ ts) a) b ∧
    z'.2.runs[z.2.runs.length]? = some b' ∧ OnBytes.Core.Late r₁ (phaseAt (formOf W) (ora g) t a ts msg []).2 b' ∧
    z'.2.tags = (i, rooted r₁ (phaseAt (formOf W) (ora g) t a ts msg []).2.transcript, 0) :: z.2.tags ∧
    ∀ F, OnBytes.Core.spentBy F z'.2 ≤ OnBytes.Core.spentBy F z.2 + if @Task.IsLeader (Bad.of F) G a.transcript.task i then ts.length else 0 := by
  obtain ⟨pool, hp⟩ := ld.2.2.2.2.2
  have lt' := (List.getElem?_eq_some_iff.1 at').1
  let pool' : ReadyBatch := { pool with image := fun n => if spent n then none else pool.image n }
  have hk : a'.result = some (some pool') := by
    have := lt.kept
    simp only [spend, hp, Option.map_some, Option.join_some] at this
    rcases v : a'.result with _ | _ | _ <;> rw [v] at this <;> cases this; rfl
  have seat : a'.party = i := lt.seat.trans ld.1
  have task : a'.transcript.task = a.transcript.task := by rw [lt.dg]; rfl
  let left : ReadyBatch := { pool' with image := fun n => if n ∈ ts then none else pool'.image n }
  let y₀ : Phase G := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
  let y₀' : OnlineRun G := ⟨a'.party, ⟨a'.transcript.task, { request := (ts, msg) } :: a'.transcript.past⟩, a'.own, [], none, none⟩
  let l₀ := z.2.runs.set c { a' with result := some (some left) }
  have len : l₀.length = z.2.runs.length := List.length_set
  obtain ⟨s', e, m, runs, le, fl, sto, mt, tg, yw, yn⟩ := OnBytes.Core.late_go (o := ora g) (κ := 0) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (t := t) (r₁ := r₁)
    (c := z.2.runs.length) (a := y₀) (a' := y₀') (s := { z.2 with runs := l₀ ++ [y₀'] })
    (p := (fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (by rw [← len]; simp)
    ⟨lt.seat, by have := lt.dg; simp only [spend] at this; rw [rooted_cons rooted', ← this], lt.own, rfl, rfl, rfl⟩ rfl (Lineage.names_map Lineage.names_signing)
  have ph : phaseAt (formOf W) (ora g) t a ts msg [] = Hop.eval (answers (ora g) 0 (fun _ _ => 0) fun _ _ _ => true)
      (proceed t y₀ ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)) := by simp only [phaseAt, hp]; rfl
  rw [← ph] at m le yw yn
  have m' : fixed (ora g) (State.open realHooks c ts msg z.2) = .pure (((phaseAt (formOf W) (ora g) t a ts msg []).1.1, [(a'.party, a'.transcript.task, ts.length)]), s') := by
    simp only [State.open, at', hk]
    rw [← OnBytes.Core.signing_pool _ pool fun n mn => (free n mn).1, ← task, ld.1, ← seat] at m
    rw [if_pos ⟨ne, up, fun n mn => by simpa [pool', (free n mn).1] using (free n mn).2 pool (by simp [hp])⟩, fixed_map, m, PMF.pure_map]
  have runs' : s'.runs = l₀ ++ [e] := by rw [runs, ← len]; simp
  obtain ⟨snt, s, hs, echo, -, -, body⟩ := OnBytes.Core.phase_nil (o := ora g) (ts := ts) (msg := msg) ld
  obtain ⟨j, S, key, n, past, mu, vw, -, -, en, ss, -⟩ := (held_at (at_wave (ora g) td.ok c ts msg) m').resolve_left fun v => by cases v.1
  have et : a'.transcript = ⟨.batch S key n, past⟩ := by simp only [view, List.getElem?_map, at', Option.map_some, Option.some.injEq, Prod.mk.injEq] at vw; exact vw.2
  have ep : e.party = a'.party ∧ e.transcript = y₀'.transcript := by
    obtain ⟨n₁, n₂, -⟩ := OnBytes.Core.next_keeps y₀ y₀.own (Hop.eval (ora g) (Sessions.asked ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg : PostCommit G (Option ReadyBatch))))
    rw [le.seat, le.dg, yn, n₁, n₂]
    exact ⟨lt.seat.symm, by have := lt.dg; simp only [spend] at this; rw [rooted_cons rooted', ← this]⟩
  have same : l₀.map (fun a => (a.party, a.transcript)) = z.2.runs.map fun a => (a.party, a.transcript) := Approvals.Core.view_set at' rfl
  have tidy : Tidy { d with later := d.later ++ [a'.party] } (z.1, s') := by
    refine ⟨td.unnamed, td.rids, td.tables, td.passed, td.tasks, by rw [show (z.1, s').2.stored = _ from sto]; exact td.stored,
      td.early, ?_, td.idle, fun y my => ?_, td.beyond, en.runs, fun x mx => ?_, fun c' => ?_⟩
    · have := congrArg (List.map Prod.fst) same
      rw [List.map_map, List.map_map] at this
      dsimp only; rw [runs', List.map_append, td.later, List.map_singleton, ep.1]; exact congrArg (· ++ _) this.symm
    rotate_left
    · rcases List.mem_append.1 (runs' ▸ mx) with mx | mx
      · rcases List.mem_or_eq_of_mem_set mx with mx | rfl
        exacts [td.thrift x mx, td.thrift a' (List.mem_of_getElem? at')]
      · cases List.mem_singleton.1 mx
        exact fun k hk r l => thrift_of (fl k (ph ▸ le.wait.symm.trans hk) r l)
    rotate_right
    · rw [show (z.1, s').2.sessions = _ from ss] at my
      rcases List.mem_cons.1 my with rfl | my
      · exact ⟨S, key, n, ts, past, rfl, ne, rfl, by have := ld.2.2.1.after hG; rwa [← ld.2.1, ← task, et] at this⟩
      · exact td.waves y my
    rw [show (z.1, s').2.runs = _ from runs']
    refine ⟨fun v => (td.late c').1 (by simp [len] at v; omega), fun x hx => ?_⟩
    by_cases v : c' < z.2.runs.length
    · rw [List.getElem?_append_left (len ▸ v)] at hx
      by_cases v' : c = c'
      · subst v'
        rw [List.getElem?_set_self lt'] at hx; cases hx; exact (td.late c).2 a' at'
      · rw [List.getElem?_set_ne v'] at hx; exact (td.late c').2 x hx
    · rw [List.getElem?_append_right (by omega)] at hx
      cases List.mem_singleton.1 (List.mem_of_getElem? hx)
      rw [(td.late c').1 (by omega)]
      refine ⟨fun nb => (nb ?_).elim, nofun⟩
      rw [le.dg, yn]
      exact (congrArg (isBatch ·.task) (OnBytes.Core.next_keeps y₀ _ _).2.1).trans (by show isBatch a.transcript.task = true; rw [← task, et]; rfl)
  refine ⟨_, (z.1, s'), { a' with result := some (some left) }, e, rights_deed ((calls_then _ calls_lateRuns).trans ((calls_then _ (calls_open m')).trans
      ((calls_then _ calls_lateRuns).trans (by rw [if_pos (by simp [runs', len]), td.later, List.getElem?_map, at', ← td.later]; rfl)))),
    ⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun e' l n => ?_, by simp [runs', len], List.Subset.refl _, tg ▸ logged_sub _, fun _ _ => id⟩, tidy, rfl, sto,
    by simp [runs', len], by rw [runs', List.getElem?_append_left (len ▸ lt')]; simp [l₀, lt'], ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, ?_⟩,
    by rw [runs', ← len]; simp, le, ?_, fun F => ?_⟩
  · rw [runs', List.getElem?_append_left (len ▸ l), List.getElem?_set_ne fun v => n (by rw [v])]
  · simp only [spend, hp, Option.map_some, Option.join_some, left, pool']
    congr 2; funext n
    by_cases c₁ : spent n <;> by_cases c₂ : n ∈ ts <;> simp [c₁, c₂]
  · show s'.tags = _
    rw [tg, yn]; rw [yw] at snt; rw [yn] at hs
    generalize Hop.eval (ora g) (Sessions.asked _) = q at *
    rcases q with _ | _ | ⟨m₁, k₁⟩ | _
    iterate 2 cases snt
    swap; · cases snt
    cases hs
    simp only [Sessions.logged]
    rw [if_pos (by rw [echo]; exact ld.1 ▸ ld.2.2.2.2.1), show m₁.body y₀.own = ({} : Message G) from body, ← ld.1]; rfl
  · rw [OnBytes.Core.spentBy_eq, OnBytes.Core.spentBy_eq, show (z.1, s').2.runs = _ from runs', List.map_append, same, List.map_append, List.sum_append,
      List.map_singleton, List.map_singleton, List.sum_singleton, ep.1, ep.2, OnBytes.Core.cost_cons,
      OnBytes.Core.cost_quiet fun _ => by rw [lt.dg]; exact bare, Nat.zero_add, seat, task]
    refine Nat.add_le_add_left ?_ _
    split_ifs with c₁ c₂
    exacts [le_rfl, (c₂ c₁.2).elim, Nat.zero_le _, le_rfl]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
