import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreGameLate
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreKeyFine
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals.Core (μ₀)
open MoulinHelped.Sealed.OnBytes.Core (Plain Heard' Loaded Flows entries)
variable {g : Fix G} {K : Keys G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinHelped.Approvals (Flew)
open MoulinHelped.Approvals.Core (RunOk isStore view at_next at_wave)
open MoulinHelped.Sealed.OnBytes.Core (heardBy sendP take_pass took_pass rooted_cons logged_sub eval_proceed eval_send eval_hear)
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
theorem deed_same {c h y s} (e : fixed (ora g) (State.answer realHooks (.next c r ⟨fun _ => none, h, ∅⟩) z.2) = .pure (y, s)) (st : s.stored = z.2.stored) :
    rights g (deed (.next c r h)) (d, z, u, used) = .pure (y, d, (z.1, s), u, used) := by
  rw [deed_next e, st]; split <;> simp
theorem next_tidy (td : Tidy d z) {c a' e s' y h} (at' : z.2.runs[c]? = some a')
    (m' : fixed (ora g) (State.answer realHooks (.next c r ⟨fun _ => none, h, ∅⟩) z.2) = .pure (y, s')) (runs' : s'.runs = z.2.runs.set c e)
    (task : e.transcript.task = a'.transcript.task)
    (nm : ∀ x ∈ d.late.lookup c, ∀ k ∈ e.wait, ∀ r l, Lineage.Names (fun y => y.runNo = x.1 ∧ y.keyNo = x.2) (k r l)) (hon : ∀ v ∈ s'.stored, v.1 ∉ G.corrupt)
    (e₁ : d'.tasks = d.tasks) (e₂ : d'.rids = d.rids) (e₃ : d'.late = d.late) (e₄ : d'.stored = s'.stored.map (·.2.1)) : Tidy d' (z.1, s') := by
  have lt' := (List.getElem?_eq_some_iff.1 at').1
  have nx : (∀ a ∈ s'.runs, RunOk a) ∧ s'.sessions = z.2.sessions ∧ Approvals.Core.WaitsOk s' := by
    rcases held_at (at_next (ora g) td.ok c r _) m' with v | ⟨_, _, -, -, v, v', -, -, v'', -⟩
    exacts [by rw [show s' = z.2 from v.2]; exact ⟨td.ok, rfl, td.briefs⟩, ⟨v, v', v'' td.briefs⟩]
  refine ⟨td.unnamed, td.rids, td.tables, td.passed, by rw [e₁, e₂]; exact td.tasks, e₄, hon, by rw [show (z.1, s').2.sessions = _ from nx.2.1]; exact td.waves,
    by rw [e₂]; exact td.beyond, nx.1, fun c' => ?_, nx.2.2⟩
  dsimp only
  rw [e₃, runs', List.length_set]
  refine ⟨(td.late c').1, fun a ha => ?_⟩
  by_cases v : c = c'
  swap; · rw [List.getElem?_set_ne v] at ha; exact (td.late c').2 a ha
  subst v
  rw [List.getElem?_set_self lt'] at ha; cases ha
  exact ⟨task ▸ ((td.late c).2 a' at').1, nm⟩
theorem moved_set {c e} {s' : State G} (runs' : s'.runs = z.2.runs.set c e) (tg : z.2.tags ⊆ s'.tags) (fa : s'.fast = z.2.fast) : Moved none (some c) z (z.1, s') :=
  ⟨⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun e' _ n => by dsimp only; rw [runs', List.getElem?_set_ne fun v => n (by rw [v])], by simp [runs'],
    List.Subset.refl _, tg, fun _ _ => id⟩, fa⟩
/-- A reply after the commit point of a batch that passes its tests. The last reply of the load gives the term of the deposit. -/
theorem late_next (td : Tidy d z) {κ τ ok} {t : Task G} {b : Phase G} {a' c k s bd h} (at' : z.2.runs[c]? = some a') (lt : OnBytes.Core.Late r₁ b a')
    (rt : Sessions.Rooted b.transcript.past) (fl : Flows b) (w : b.wait = some k) (hd : b.log.head? = some (s, bd)) (q : r.request.1 = [])
    (own : s.lists → OnBytes.Core.entries s r h b.party = bd.entry b.party) (auth : ∀ j ∈ s.echo.erase b.party, j ∉ G.corrupt →
      ∃ f, (j, rooted r₁ b.transcript, f) ∈ z.2.tags ∧ f b.party = OnBytes.Core.entries s r h j) :
    let y := Hop.eval (answers (ora g) κ τ ok) (proceed t (heardBy b r) (k r (OnBytes.Core.entries s r h)))
    ∃ y' z' e, rights g (deed (.next c r h)) (d, z, u, used) = .pure (y', d, z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d z' ∧ z'.1 = z.1 ∧ Plain z z' ∧
      z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = z.2.stored ∧ z'.2.runs[c]? = some e ∧ OnBytes.Core.Late r₁ y.2 e ∧
      (∀ m, y.1.1 = .sent m → ∀ s' ∈ y.2.log.head?, b.party ∈ s'.1.echo → (b.party, rooted r₁ y.2.transcript, m.entry) ∈ z'.2.tags) ∧
      (y' = y.1.1 ∧ e.own = a'.own ∧ (∀ pool ∈ y.2.result.join, pool ∈ b.result.join) ∨ ∃ pool, y.2.result = some (some pool) ∧ y.1.1 = .quiet ∧
        e.own = (a'.own.1, update a'.own.2 .part (depositShare b.transcript.task b.party pool a'.own.2)) ∧
        y' = if b.party ∈ b.transcript.task.signers then .quiet else .sent { sum := e.own.2 .part }) := by
  intro y
  have lt' := (List.getElem?_eq_some_iff.1 at').1
  let a₀ : OnlineRun G := { a' with wait := none, transcript := ⟨a'.transcript.task, r :: a'.transcript.past⟩ }
  obtain ⟨s', m, runs, le, fl', st, sp, fa, tg, yw, yn, pu⟩ := OnBytes.Core.late_go (o := ora g) (κ := κ) (τ := τ) (ok := ok) (t := t) (r₁ := r₁) (c := c)
    (a := heardBy b r) (a' := a₀) (s := { z.2 with runs := z.2.runs.set c a₀ }) (p := k r (OnBytes.Core.entries s r h)) (by simp [lt'])
    ⟨lt.seat, by rw [rooted_cons rt, ← lt.dg], lt.own, lt.head, rfl, lt.kept⟩ rfl (fl k w _ _)
  have tk := take_pass (a := a') (tags := z.2.tags) (apart := fun _ => False) (named := fun _ => none) (r := r) (h := h) (lt.wait.trans w) (lt.head.trans hd)
    (by rw [lt.seat]; exact own) (by rw [lt.seat, lt.dg]; exact fun j mj c => ⟨id, auth j mj c⟩)
  have m' : fixed (ora g) (State.answer realHooks (.next c r ⟨fun _ => none, h, ∅⟩) z.2) =
      .pure ((settled a₀ (Hop.eval (ora g) (Sessions.asked (k r (OnBytes.Core.entries s r h))))).1, s') := by
    simp only [State.answer, at', tk]; exact m
  have runs' : s'.runs = z.2.runs.set c _ := runs.trans (List.set_set ..)
  have st' : s'.stored = z.2.stored := st
  refine ⟨_, (z.1, s'), _, deed_same m' st', moved_set runs' (tg ▸ logged_sub _) fa,
    next_tidy td at' m' runs' (by rw [le.dg, lt.dg]; exact (congrArg Transcript.task (OnBytes.Core.proceed_keeps ..).2 :))
      (fun x _ k' hk r l => ((fl' k' (le.wait ▸ hk) r l).1).mono fun _ v => v.elim) (st' ▸ td.honest) rfl rfl rfl (st' ▸ td.stored), rfl,
    plain_of (dd := rooted r₁ (heardBy b r).transcript) sp fa (fun τ mτ => logged_new _ τ (tg ▸ mτ)) (fun _ r' hr => by rw [rooted_cons rt] at hr; cases hr; exact q),
    by simp [runs'], st', by simp [runs', lt'], le, fun mm em s₁ hs mem => ?_, ?_⟩
  swap
  · rw [show y.1.1 = _ from yw, show y.2 = _ from yn] at *
    generalize Hop.eval (ora g) (Sessions.asked (k r (OnBytes.Core.entries s r h))) = p at *
    by_cases dn : ∃ pool, p = .done (some pool)
    · obtain ⟨pool, rfl⟩ := dn
      have tk : a'.transcript.task = b.transcript.task := by rw [lt.dg]; rfl
      refine .inr ⟨pool, rfl, rfl, by simp only [settled, OnlineRun.ready, a₀, Option.elim_some, tk, lt.seat], ?_⟩
      simp only [settled, OnlineRun.deposit, a₀, tk, lt.seat, Option.isSome_some, true_and, ite_not]
    · obtain ⟨p₁, p₂⟩ := pu fun b e => dn ⟨b, e⟩
      refine .inl ⟨p₁, p₂, ?_⟩
      rcases p with (_ | b) | _ | _ | _
      exacts [nofun, (dn ⟨b, rfl⟩).elim, fun _ => id, fun _ => id, fun _ => id]
  show _ ∈ s'.tags
  rw [tg]; rw [show y.1.1 = _ from yw] at em; rw [show y.2 = _ from yn] at hs ⊢
  generalize Hop.eval (ora g) (Sessions.asked (k r (OnBytes.Core.entries s r h))) = p at *
  cases p <;> cases em
  cases hs
  simp only [Sessions.logged]; rw [if_pos mem]; exact .head _
/-- A reply after the commit point of a key run that passes its tests. -/
theorem key_next (td : Tidy d z) {τ} {b : Phase G} {a' c k s bd h} (at' : z.2.runs[c]? = some a') (lt : OnBytes.Core.Late r₁ b a') (ow : a'.own.2 = b.own)
    (rt : Sessions.Rooted b.transcript.past) (w : b.wait = some k) (hd : b.log.head? = some (s, bd)) (nb : ¬ isBatch b.transcript.task)
    (own : s.lists → OnBytes.Core.entries s r h b.party = bd.entry b.party) (auth : ∀ j ∈ s.echo.erase b.party, j ∉ G.corrupt →
      ∃ f, (j, rooted r₁ b.transcript, f) ∈ z.2.tags ∧ f b.party = OnBytes.Core.entries s r h j) (hb : b.party ∉ G.corrupt) :
    let y := Hop.eval (ora g) (asking b.own (k r (OnBytes.Core.entries s r h))); let x := sendP τ (heardBy b r) y.1
    ∃ d' z' e, rights g (deed (.next c r h)) (d, z, u, used) = .pure (x.1.1, d', z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d' z' ∧ d'.sids = d.sids ∧
      (y.2 = none → d' = d) ∧ z'.1 = z.1 ∧ Plain z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.runs[c]? = some e ∧ OnBytes.Core.Late r₁ x.2 e ∧ e.own.2 = x.2.own ∧
      z'.2.stored = (y.2.map fun v => (b.party, v)).toList ++ z.2.stored ∧
      (∀ m, x.1.1 = .sent m → ∀ s' ∈ x.2.log.head?, b.party ∈ s'.1.echo → (b.party, rooted r₁ x.2.transcript, m.entry) ∈ z'.2.tags) := by
  intro y x
  have lt' := (List.getElem?_eq_some_iff.1 at').1
  have wk := lt.wait.trans w
  have ta : a'.transcript.task = b.transcript.task := by rw [lt.dg]; rfl
  obtain ⟨m', b', hm, gd⟩ := (td.ok a' (List.mem_of_getElem? at')).wait k wk
  cases (lt.head.trans hd).symm.trans hm
  replace gd := gd r (OnBytes.Core.entries s r h) fun c => by simp [OnBytes.Core.entries, c]
  obtain ⟨one, kb⟩ := good_once (or := ora g) (own := b.own) gd
  let a₀ : OnlineRun G := { a' with wait := none, transcript := ⟨a'.transcript.task, r :: a'.transcript.past⟩ }
  have l₀ : OnBytes.Core.Late r₁ (heardBy b r) a₀ := ⟨lt.seat, by rw [rooted_cons rt, ← lt.dg], lt.own, lt.head, rfl, lt.kept⟩
  obtain ⟨s', e, m, runs, le, eo, st, sp, fa, tg⟩ := key_go (or := ora g) (τ := τ) (c := c) (s := { z.2 with runs := z.2.runs.set c a₀ }) (by simp [lt']) l₀ ow one
    (good_done' gd (ta ▸ nb))
  have tk := take_pass (a := a') (tags := z.2.tags) (apart := fun _ => False) (named := fun _ => none) (r := r) (h := h) wk (lt.head.trans hd)
    (by rw [lt.seat]; exact own) (by rw [lt.seat, lt.dg]; exact fun j mj c => ⟨id, auth j mj c⟩)
  have m' : fixed (ora g) (State.answer realHooks (.next c r ⟨fun _ => none, h, ∅⟩) z.2) = .pure (x.1.1, s') := by
    simp only [State.answer, at', tk]; exact m
  have runs' : s'.runs = z.2.runs.set c e := runs.trans (List.set_set ..)
  have tidy (d' : Dict G) (e₁ : d'.tasks = d.tasks) (e₂ : d'.rids = d.rids) (e₃ : d'.late = d.late) (e₄ : d'.stored = s'.stored.map (·.2.1)) : Tidy d' (z.1, s') := by
    refine next_tidy td at' m' runs' (by rw [le.dg, lt.dg]; exact (congrArg Transcript.task (OnBytes.Core.next_keeps (heardBy b r) b.own y.1).2.1 :))
      (fun n hn k' hk => ?_) (fun v mv => ?_) e₁ e₂ e₃ e₄
    · have nm := (names_asking (or := ora g) (own := b.own) (((td.late c).2 a' at').2 n hn k wk r (OnBytes.Core.entries s r h))).1
      have : x.2.wait = some k' := le.wait.symm.trans hk
      simp only [x, y, sendP] at this
      generalize (Hop.eval (ora g) (asking b.own (k r (OnBytes.Core.entries s r h)))).1 = p at *
      cases p <;> cases this
      exact nm
    · rw [st] at mv
      rcases List.mem_append.1 mv with mv | mv
      · obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 mv); exact hb
      · exact td.honest v mv
  have rest : Moved none (some c) z (z.1, s') ∧ Plain z (z.1, s') ∧
      ∀ m, x.1.1 = .sent m → ∀ s₁ ∈ x.2.log.head?, b.party ∈ s₁.1.echo → (b.party, rooted r₁ x.2.transcript, m.entry) ∈ s'.tags := by
    refine ⟨moved_set runs' (tg ▸ logged_sub _) fa, plain_of (dd := rooted r₁ (heardBy b r).transcript) sp fa (fun τ mτ => logged_new _ τ (tg ▸ mτ))
      (fun ⟨_, _, _, e⟩ => (nb (by rw [show b.transcript.task = _ from e]; rfl)).elim), fun mm em s₁ hs mem => ?_⟩
    simp only [x, y, sendP] at *
    rw [tg] at *
    generalize (Hop.eval (ora g) (asking b.own (k r (OnBytes.Core.entries s r h)))).1 = p at *
    cases p <;> cases em
    cases hs
    simp only [Sessions.logged]; rw [if_pos mem]; exact .head _
  have dn := deed_next (d := d) (u := u) (used := used) m'
  rcases hy : y.2 with _ | v
  · have st' : s'.stored = z.2.stored := by rw [st]; exact congrArg (fun n => (Option.map _ n).toList ++ _) hy
    refine ⟨d, (z.1, s'), e, dn.trans ?_, rest.1, tidy d rfl rfl rfl (st' ▸ td.stored), rfl, fun _ => rfl, rfl, rest.2.1, by simp [runs'], by simp [runs', lt'], le, eo,
      st', rest.2.2⟩
    rw [st']; split <;> simp
  · have st' : s'.stored = (b.party, v) :: z.2.stored := by rw [st]; exact congrArg (fun n => (Option.map _ n).toList ++ _) hy
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (((td.late c).2 a' at').1 (ta ▸ nb))
    obtain ⟨n₁, n₂⟩ := (names_asking (or := ora g) (own := b.own) (((td.late c).2 a' at').2 n hn k wk r (OnBytes.Core.entries s r h))).2 v hy
    rw [st', hn] at dn
    simp only [List.map_cons, List.head?_cons, List.length_cons, Nat.lt_succ_self, if_true] at dn
    exact ⟨_, (z.1, s'), e, dn, rest.1, tidy _ rfl rfl rfl (by rw [st', ← n₁, ← n₂, td.stored]; rfl), rfl, nofun, rfl, rest.2.1, by simp [runs'],
      by simp [runs', lt'], le, eo, st', rest.2.2⟩

/-! ## The loads of batches, and key runs -/
theorem at_batch (bt : isBatch o.t) : runAt W g K o H =
    batchAt (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H) := by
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
theorem feed_late {c r h v} (bt : isBatch o.t) (ld : p.load = some c)
    (mi : Mirror z (firstOf root o.x.rid) o.t (lined g K o) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o H) (q : r.request.1 = []) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h) :
    let y := runAt W g K o ((r, h, v) :: H)
    ∃ y' z', rights g (deed (.next c r h)) (d, z, u, used) = .pure (y', d, z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d z' ∧ z'.1 = z.1 ∧ Plain z z' ∧
      z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = z.2.stored ∧
      ((∃ b, y.1.1 = .sent b) → y' = y.1.1 ∧ Mirror z' (firstOf root o.x.rid) o.t (lined g K o) (fun _ => False) p y.2) ∧
      (ready y.2 → Mirror z' (firstOf root o.x.rid) o.t (lined g K o) (fun _ => False) { p with ready := true, term := (bodyOf y').sum } y.2) ∧
      ∀ b, y.1.1 = .sent b → o.x.i ∈ echoOf y.2 → tagAt z' (firstOf root o.x.rid) y.2 o.x.i b := by
  have ad := st.admits bt
  rw [Sent, at_batch bt] at s
  rw [at_batch bt] at mi hd ⊢
  obtain ⟨a, hb, seat, task, -, late⟩ := OnBytes.Core.Sent.fine ad s
  have w₁ := (OnBytes.Core.Sent.waits ad s).1
  have both {b} (e : (batchAt (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H)).2.phases 0 = some b) :
      b.result.join = none ∧ b.transcript.task = o.t.afterCommit := by
    rcases OnBytes.Core.Sent.cases ad s with v | ⟨l, -, -, c, _, _, v, tr, rs, -⟩
    · cases v.2.1.symm.trans e
    · cases v.symm.trans e
      exact ⟨by rw [rs]; rfl, by rw [tr]; exact (OnBytes.Core.script_late (by simpa using l)).1⟩
  rw [show flat ((r, h, v) :: H) = (r, h) :: flat H from rfl, OnBytes.Core.batch_cons (e := (r, h)) q]
  generalize (batchAt (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H)).2 = m at *
  rcases h0 : m.phases 0 with _ | b
  · simp only [Mirror, OnBytes.Core.Mirror, h0, hb, ld] at mi; cases mi.1
  simp only [Mirror, OnBytes.Core.Mirror, h0, ld, OnBytes.Core.spend_none] at mi
  obtain ⟨_, ⟨⟩, a', at', lt, pd, pt⟩ := mi
  obtain ⟨k, ⟨s, bd⟩, w, hh⟩ := w₁ b h0
  obtain ⟨bs, rt, fl⟩ := late b h0
  obtain ⟨own, auth⟩ := hd (s.echo, s.lists, s.spread, bd) (by simp [lastOf, h0, hh])
  let κ := OnBytes.Core.streams (narrow g) (keysOf g K o.x.i o.ring) o.x.i o.x.rid
  obtain ⟨y', z', e, mo, mv, td', e₁, pl, ln, sto, at₁, le, tg, pu⟩ := late_next (g := g) (u := u) (used := used) (κ := κ) (τ := fun _ _ => 0) (ok := fun _ _ _ => true)
    (t := a.transcript.task) td at' lt rt fl w hh q (by rw [bs]; exact own) (by
      rw [bs]; intro j mj c; obtain ⟨f, hf, v⟩ := auth j mj c; simp only [OnBytes.Core.tagAt, h0] at hf; exact ⟨_, hf, v⟩)
  rw [OnBytes.Core.later_step hb h0 q, OnBytes.Core.calm, OnBytes.Core.after_eval (ok := fun _ _ _ => true) (tags := 0) (took_pass w hh (by rw [bs]; exact own))]
  erw [show OnBytes.Core.ora (narrow g) = ora g from rfl]
  obtain ⟨kp, kt⟩ := OnBytes.Core.proceed_keeps (o := ora g) (κ := κ) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (t := a.transcript.task) (heardBy b r)
    (k r (OnBytes.Core.entries s r h))
  simp only [κ] at *
  generalize Hop.eval (answers (ora g) (OnBytes.Core.streams (narrow g) (keysOf g K o.x.i o.ring) o.x.i o.x.rid) (fun _ _ => 0) fun _ _ _ => true)
    (proceed a.transcript.task (heardBy b r) (k r (OnBytes.Core.entries s r h))) = y at *
  have nr := (both h0).1
  refine ⟨_, z', mo, mv, td', e₁, pl, ln, sto, fun hm => ?_, fun rd => ?_, fun mm em mem => ?_⟩
  · obtain ⟨mm, hm⟩ := hm
    obtain ⟨p₁, p₂, p₃⟩ := pu.resolve_right fun ⟨_, _, e, _⟩ => by cases hm.symm.trans e
    refine ⟨p₁, ?_⟩
    simp only [Mirror, OnBytes.Core.Mirror, update_self, OnBytes.Core.spend_none]
    exact ⟨_, ld, e, at₁, le, by rw [p₂, kp]; exact pd, fun pool mp => by have := p₃ pool mp; rw [nr] at this; cases this⟩
  · simp only [ready, update_self, Option.any_some] at rd
    obtain ⟨pool, hp, -, p₂, p₃⟩ := pu.resolve_left fun ⟨_, _, p₃⟩ => by
      obtain ⟨pool, mp⟩ := Option.isSome_iff_exists.1 rd
      have := p₃ pool mp; rw [nr] at this; cases this
    simp only [Mirror, OnBytes.Core.Mirror, update_self, OnBytes.Core.spend_none]
    refine ⟨_, ld, e, at₁, le, by rw [p₂, kp]; exact (update_of_ne (by nofun) ..).trans pd, fun pool' mp => ?_⟩
    rw [hp] at mp; cases mp
    rw [kp, kt]
    refine ⟨?_, ?_⟩
    · rw [p₂]; dsimp only; rw [update_self]
      exact (OnBytes.Core.deposit_same _ _ _ (o := a'.own.2) (fun _ _ h => update_of_ne h ..) (update_of_ne (by nofun) ..)).symm
    rw [p₃, (both h0).2, after_signers]; split_ifs <;> rfl
  simp only [echoOf, tagAt, OnBytes.Core.tagAt, update_self] at mem ⊢
  rcases v : y.2.log.head? with _ | s'
  · rw [v] at mem; cases mem
  · rw [v] at mem; rw [← bs]; exact tg mm em s' v (bs ▸ mem)
/-- The last reply of the load. -/
theorem game_ready {c r v} (bt : isBatch o.t) (ld : p.load = some c)
    (mi : Mirror z (firstOf root o.x.rid) o.t (lined g K o) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o H) (rd : ready (runAt W g K o ((r, 0, v) :: H)).2) (q : r.request.1 = [])
    (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r 0) : ∃ y z',
    rights g (deed (.next c r 0)) (d, z, u, used) = .pure (y, d, z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d z' ∧ z'.1 = z.1 ∧ Plain z z' ∧
    z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = z.2.stored ∧ Mirror z' (firstOf root o.x.rid) o.t (lined g K o) (fun _ => False)
      { p with ready := true, term := (bodyOf y).sum } (runAt W g K o ((r, 0, v) :: H)).2 :=
  let ⟨_, z', a₁, a₂, a₃, a₄, a₅, a₆, a₇, _, a₈, _⟩ := feed_late (v := v) td st bt ld mi s q hd; ⟨_, z', a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈ rd⟩
omit hG in
/-- A reply after the commit point of a key run. -/
theorem key_late {c r h v} (bt : ¬ isBatch o.t) (stay : ¬ Departs o.x.i o.t) (ld : p.load = some c) (mi : Copy z (firstOf root o.x.rid) p (runAt W g K o H).2)
    (s : Sent W g K o H) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h) :
    let y := runAt W g K o ((r, h, v) :: H); let n := wrote g K o ((r, h, v) :: H)
    ∃ d' z', rights g (deed (.next c r h)) (d, z, u, used) = .pure (y.1.1, d', z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d' z' ∧ d'.sids = d.sids ∧
      (n = none → d' = d) ∧ z'.1 = z.1 ∧ Plain z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = (n.map fun x => (o.x.i, x)).toList ++ z.2.stored ∧
      Copy z' (firstOf root o.x.rid) p y.2 ∧ ∀ b, y.1.1 = .sent b → o.x.i ∈ echoOf y.2 → tagAt z' (firstOf root o.x.rid) y.2 o.x.i b := by
  rw [Sent, (at_key bt).1] at s
  rw [(at_key bt).1] at mi hd
  rw [(at_key bt).1, (at_key (W := W) bt).2, key_cons s]
  have kf := key_fine bt st.ok s
  dsimp only at mi hd
  generalize (keyRun g o (streams g K o) H).2.1 = m at *
  rcases kf with ⟨h0, a, _, _, hb, -⟩ | ⟨b, s, k, h0, bs, task, rt, w, hh, -⟩
  · simp only [Copy, h0, hb, ld] at mi; cases mi.1
  simp only [Copy, h0, ld] at mi
  obtain ⟨_, ⟨⟩, a', at', lt, ow⟩ := mi
  obtain ⟨own, auth⟩ := hd (s.echo, s.lists, s.spread, s.body b.own) (by simp [lastOf, h0, hh])
  obtain ⟨d', z', e, mo, mv, td', sd, dd, e₁, pl, ln, at₁, le, eo, sto, tg⟩ := key_next (g := g) (u := u) (used := used) (τ := fun _ _ => 0) td at' lt ow rt w hh
    (task ▸ bt)
    (by rw [bs]; exact own) (by rw [bs]; intro j mj c; obtain ⟨f, hf, v⟩ := auth j mj c; simp only [OnBytes.Core.tagAt, h0] at hf; exact ⟨_, hf, v⟩)
    (bs ▸ st.honest)
  rw [eval_replied_late h0]
  erw [took_pass w hh (by rw [bs]; exact own)]
  dsimp only
  rw [if_neg stay, onward_at, ← task]
  dsimp only
  generalize Hop.eval (ora g) (asking b.own (k r (OnBytes.Core.entries s r h))) = y at *
  refine ⟨d', z', mo, mv, td', sd, dd, e₁, pl, ln, bs ▸ sto, by simp only [Copy, update_self]; exact ⟨_, ld, e, at₁, le, eo⟩,
    fun mm em mem => ?_⟩
  simp only [echoOf, tagAt, OnBytes.Core.tagAt, update_self] at mem ⊢
  rcases v : (sendP (fun _ _ => 0) (heardBy b r) y.1).2.log.head? with _ | s'
  · erw [v] at mem; cases mem
  · erw [v] at mem; rw [← bs]; exact tg mm em s' v (bs ▸ mem)
/-- The reply before the write. -/
theorem game_write {c r v key share} (stay : ¬ Departs o.x.i o.t) (ld : p.load = some c) (mi : Copy z (firstOf root o.x.rid) p (runAt W g K o H).2)
    (s : Sent W g K o H) (wr : wrote g K o ((r, 0, v) :: H) = some (key, share)) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r 0) : ∃ y d' z',
    rights g (deed (.next c r 0)) (d, z, u, used) = .pure (y, d', z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d' z' ∧ d'.sids = d.sids ∧ z'.1 = z.1 ∧
    Plain z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.stored = (o.x.i, key, share) :: z.2.stored ∧
    Copy z' (firstOf root o.x.rid) p (runAt W g K o ((r, 0, v) :: H)).2 := by
  have bt : ¬ isBatch o.t := fun b => by obtain ⟨t, _⟩ := o; cases t <;> first | cases wr | cases b
  obtain ⟨d', z', a₁, a₂, a₃, a₄, -, a₅, a₆, a₇, a₈, a₉, -⟩ := key_late (u := u) (used := used) (v := v) td st bt stay ld mi s hd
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
  obtain ⟨y', z', b, m, mv, td', e₁, pl, ln, sto, at₁, le, tg, pu⟩ := late_next (g := g) (u := u) (used := used) (κ := 0) (τ := fun _ _ => 0) (ok := fun _ _ _ => true)
    (t := t) td at' lt (by obtain ⟨p, v⟩ := rooted'; exact ⟨_, by rw [tr, v, ← List.cons_append, ← List.append_assoc]⟩) (OnBytes.Core.phase_flows ld (sd'.tail ld)) w hd
    (OnBytes.Core.formed_quiet ..) own (by rw [seat]; exact heard.2)
  rw [← eq] at le tg pu
  obtain ⟨mm, em⟩ := sd'
  obtain ⟨rfl, -⟩ := pu.resolve_right fun ⟨_, _, e, _⟩ => by cases em.symm.trans e
  exact ⟨z', b, m, mv, td', e₁, sto, pl, ln, at₁, le, fun s' hs mem => by rw [show y.1.1 = _ from em, ← seat]; exact tg mm em s' hs (seat ▸ mem)⟩
/-- An online phase begins. -/
theorem game_sign {t : Task G} {a : Phase G} {a' c spent ts msg r₁} (ld : Loaded t i a) (rooted' : Sessions.Rooted a.transcript.past) (at' : z.2.runs[c]? = some a')
    (lt : OnBytes.Core.Late r₁ (spend spent a) a') (_ : a.wait = none) (ne : ts ≠ []) (up : ts.Pairwise (· < ·))
    (free : ∀ n ∈ ts, ¬ spent n ∧ ∀ pool ∈ a.result.join, pool.image n ≠ none)
    (room : z.2.attemptsSpent + (if a.transcript.task.IsSpender i then ts.length else 0) ≤ G.maxAttempts) : ∃ z' b b',
    rights g (deed (.sign c ts msg)) (d, z, u, used) = .pure (z.2.runs.length, d, z', u, used) ∧ Moved none (some c) z z' ∧ Tidy d z' ∧ z'.1 = z.1 ∧
    z'.2.stored = z.2.stored ∧ z'.2.runs.length = z.2.runs.length + 1 ∧ z'.2.runs[c]? = some b ∧ OnBytes.Core.Late r₁ (spend (fun n => spent n ∨ n ∈ ts) a) b ∧
    b.own = a'.own ∧     z'.2.runs[z.2.runs.length]? = some b' ∧ OnBytes.Core.Late r₁ (phaseAt (formOf W) (ora g) t a ts msg []).2 b' ∧
    z'.2.tags = (i, rooted r₁ (phaseAt (formOf W) (ora g) t a ts msg []).2.transcript, 0) :: z.2.tags ∧
    z'.2.attemptsSpent = z.2.attemptsSpent + if a.transcript.task.IsSpender i then ts.length else 0 := by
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
  let met := z.2.attemptsSpent + if a'.transcript.task.IsSpender a'.party then ts.length else 0
  have hm : met = z.2.attemptsSpent + if a.transcript.task.IsSpender i then ts.length else 0 := by simp only [met, task, seat]
  let y₀ : Phase G := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
  let y₀' : OnlineRun G := ⟨a'.party, ⟨a'.transcript.task, { request := (ts, msg) } :: a'.transcript.past⟩, a'.own, [], none, none⟩
  let l₀ := z.2.runs.set c { a' with result := some (some left) }
  have len : l₀.length = z.2.runs.length := List.length_set
  obtain ⟨s', m, runs, le, fl, sto, mt, fa, tg, yw, yn, pu⟩ := OnBytes.Core.late_go (o := ora g) (κ := 0) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (t := t) (r₁ := r₁)
    (c := z.2.runs.length) (a := y₀) (a' := y₀') (s := { z.2 with attemptsSpent := met, runs := l₀ ++ [y₀'] })
    (p := (fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (by rw [← len]; simp)
    ⟨lt.seat, by have := lt.dg; simp only [spend] at this; rw [rooted_cons rooted', ← this], lt.own, rfl, rfl, rfl⟩ rfl
    ⟨Lineage.names_map Lineage.names_signing, OnBytes.Core.numb_signing _ _ _ _ _⟩
  have ph : phaseAt (formOf W) (ora g) t a ts msg [] = Hop.eval (answers (ora g) 0 (fun _ _ => 0) fun _ _ _ => true)
      (proceed t y₀ ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)) := by simp only [phaseAt, hp]; rfl
  rw [← ph] at le yw yn pu
  obtain ⟨snt, s, hs, echo, -, -, body⟩ := OnBytes.Core.phase_nil (o := ora g) (ts := ts) (msg := msg) ld
  rw [(pu fun b e => by rw [yw, e] at snt; cases snt).1] at m
  generalize (settled y₀' _).2 = e at runs le
  have m' : fixed (ora g) (State.answer realHooks (.sign c ts msg) z.2) = .pure ((phaseAt (formOf W) (ora g) t a ts msg []).1.1, s') := by
    simp only [State.answer, at', hk]
    rw [if_pos ⟨ne, up, fun n mn => by simpa [pool', (free n mn).1] using (free n mn).2 pool (by simp [hp]), hm.trans_le room⟩, ← m,
      ← OnBytes.Core.signing_pool _ pool fun n mn => (free n mn).1, ← task, ld.1, ← seat]
  have runs' : s'.runs = l₀ ++ [e] := by rw [runs, ← len]; simp
  obtain ⟨-, j, S, key, n, past, mu, vw, -, en, ss⟩ := (held_at (at_wave (ora g) td.ok c ts msg) m').resolve_left fun v => v.1 ⟨_, snt⟩
  have et : a'.transcript = ⟨.batch S key n, past⟩ := by simp only [view, List.getElem?_map, at', Option.map_some, Option.some.injEq, Prod.mk.injEq] at vw; exact vw.2
  have tidy : Tidy d (z.1, s') := by
    refine ⟨td.unnamed, td.rids, td.tables, td.passed, td.tasks, by rw [show (z.1, s').2.stored = _ from sto]; exact td.stored,
      by rw [show (z.1, s').2.stored = _ from sto]; exact td.honest, fun y my => ?_, td.beyond, en.runs, fun c' => ?_, en.waits td.briefs⟩
    · rw [show (z.1, s').2.sessions = _ from ss] at my
      rcases List.mem_cons.1 my with rfl | my
      · exact ⟨S, key, n, ts, false, past, rfl, ne, rfl, by have := ld.2.2.1.after hG; rwa [← ld.2.1, ← task, et] at this⟩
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
  refine ⟨(z.1, s'), { a' with result := some (some left) }, e, rights_deed ((calls_then _ calls_lateRuns).trans (calls_then _ (calls_online m'))),
    ⟨⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun e' l n => ?_, by simp [runs', len], List.Subset.refl _, tg ▸ logged_sub _, fun _ _ => id⟩, fa⟩, tidy, rfl, sto,
    by simp [runs', len], by rw [runs', List.getElem?_append_left (len ▸ lt')]; simp [l₀, lt'], ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, ?_⟩, rfl,
    by rw [runs', ← len]; simp, le, ?_, mt.trans hm⟩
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
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
