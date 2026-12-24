import Refine.MoulinHelpedSealed.Proof.ValuesSteps
import Refine.MoulinHelpedSealed.Proof.RepliesRead
import Refine.MoulinHelpedSealed.Proof.FormatsTags
/-! # The first reply of a batch -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Moulin.Engine (nth)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
open Refine.Helped (Sound RoundOk Flies isTagged partyList afterFirst)
/-- The message of round 2 has no tags and no list. -/
theorem second_plain (t : MoulinHelped.Task G) (i : Party G) : ∃ s p, afterFirst t i = .send s (fun _ _ => p) ∧ s.step = .other ∧ s.echo = ∅ ∧ s.lists = false ∧ s.spread = false := by
  by_cases h : t.slots ≠ 0
  · exact ⟨_, _, by unfold afterFirst Plan.party; simp only [exchange]; rw [if_pos h]; rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, _, by unfold afterFirst Plan.party; simp only [exchange]; rw [if_neg h]; rfl, rfl, rfl, rfl, rfl⟩
theorem first_rounds (S : Finset (Party G)) (key K) : let t : MoulinHelped.Task G := .batch S key K
    t.rounds.getD 0 [] = [.nonces, .octets (t.rounders.sort (· ≤ ·))] ∧
    (t.rounds.getD 1 [] = [.deal false, .deal true, .octets t.partyList, .word 64] ∨ t.rounds.getD 1 [] = [.packed 2, .octets t.partyList, .word 64]) := by
  obtain ⟨K, _ | k, w⟩ := K
  exacts [⟨rfl, .inl rfl⟩, ⟨rfl, .inr rfl⟩]
namespace Fixed
variable {F : Fixed G V} {a : Proc G} {H : Here G}
theorem runs_begin (F : Fixed G V) (a : Proc G) (l : Shares G) (u : Party G → Dig) (list : Listing G)
    (h : list F.i = F.point (.hash (.part []))) (hn : u F.i = a.nonce) : F.runs (a.begin F.i F.D l u list) =
    let rid := F.point (.hash (.rid a.parts ((a.t.parties.sort (· ≤ ·)).map u))); let th := F.point (.hash (.view rid list.common list.row))
    let y := Hop.eval (F.answers rid th (faceOf a.memory 0)) (Sessions.begin a.t F.i l a.memory)
    some (match y.1.1 with
      | .sent b => .deal b ((places a.t F.i).map fun c => F.point (.bindSeed (F.asks (.seeds a.source th) c) a.nonce F.i c))
          ((partners a.t F.i).map fun j => F.point (.bindKey (F.runKey j rid) rid (Sessions.pairOf F.i j)))
      | _ => .nothing, { a with rid := rid, first := th, th := th, memory := y.2 }) := by
  have e₁ (s : Fin 64 → Dig) : F.runs ((places a.t F.i).mapM fun c => want (.pub (.bindSeed (s c) a.nonce F.i c))) =
    (places a.t F.i).map fun c => F.point (.bindSeed (s c) a.nonce F.i c) := F.runs_mapM ..
  have e₂ (rid) : F.runs ((partners a.t F.i).mapM fun j => do want (.pub (.bindKey (← want (.runKey j rid)) rid (Sessions.pairOf F.i j)))) =
    (partners a.t F.i).map fun j => F.point (.bindKey (F.runKey j rid) rid (Sessions.pairOf F.i j)) := F.runs_mapM ..
  unfold Proc.begin
  rw [runs_bind, runs_want, asks_hash, runs_ite, if_neg fun c => c.elim (· h) (· hn)]
  simp only [runs_bind, runs_want, asks_hash, runs_inner, runs_pure]
  rw [e₁, e₂]; rfl
/-- The state after the first reply. -/
theorem shut_first (n0 : H.l.n = 0) {x : Cut G} (ps : x.ps = []) (h0 : H.handed = 0) (secret c tail : Bytes) : let H' := shutAfter F.X H secret x c tail
    H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.l.n = 1 ∧ H'.l.attempts = H.l.attempts ∧ H'.l.nonce = H.l.nonce ∧ H'.l.sid = H.ridAt F.X x ∧
    H'.l.digest = shutView F.X H x c tail ∧ H'.keys = H.keys ∧ H'.seeds = Helped.Shut.shutSeeds F.X H secret (shutView F.X H x c tail) ∧ H'.handed = 0 ∧
    H'.dith = H.dith ∧ H'.past.length = H.past.length + 1 ∧ ∀ j ∈ H.l.task.partners H.l.party, H'.runs j = H'.runKeyAt F.X (H.keys j) j := by
  intro H'
  have T := Helped.took_afterAt F.X H Helped.Shut.idle x c
  refine ⟨T.t, T.party, T.n.trans (by rw [n0]), by show (H.afterAt F.X _ x c).l.attempts = _; rw [T.link]; rfl,
    by show (H.afterAt F.X _ x c).l.nonce = _; rw [T.link]; rfl, by show (H.afterAt F.X _ x c).l.sid = _; rw [T.link]; rfl, rfl, ?_, if_pos n0, ?_,
    T.dith (by omega), congrArg List.length T.past, fun j m => ?_⟩
  · simp only [H', shutAfter, Here.afterAt, Here.tailAt, Here.landingAt, n0, if_true, Here.keyedAt, ps]; rfl
  · refine T.handed.trans ?_
    rw [h0, n0, Task.receives]
    split
    · rfl
    · next k => funext b j n; simp only [Link.received, show (H.linkAt F.X x c).task = H.l.task from rfl, ps]; simp
  · simp only [H', shutAfter, Here.afterAt, Here.tailAt, Here.landingAt, n0, if_true, Here.keyedAt, ps]
    exact if_pos m
theorem Beside.home' {key v pl} (h : F.Beside key v a H pl) : ∀ j ∈ a.t.parties, F.In j := fun j m => by
  obtain ⟨S, K, e⟩ := h.task
  have := h.ok.1.1 m
  rwa [show a.t.committee = F.N.home by rw [e]; exact h.home] at this
theorem replies_first (hF : F.Good) {key v secret s y inner row} (armed) (h : F.Beside key v a H (.first secret)) (sh : Shown F.X key s H (.first secret))
    (hy : y.length < 2 ^ 60) (hp : F.Passes a y inner row) : let c := unframe inner; let o := F.takes armed a (.reply y)
    match H.testAt F.X c.1 c.2 with
    | .error (_, w) => ∃ u, Drops a u o ∧ match w with
      | none => u = .nothing | some w => ∃ j ∈ a.t.parties, u = .complaint j ∧ w = le 1 (G.point j)
    | .ok x => F.Goes key v a H x c.1 (row.flatMap List.ofFn) o (.first secret) := by
  intro c o
  have hG := hF.suits.laid.ok
  obtain ⟨hb, ph, pa, eH, -, short, sealed, few, es⟩ := h.placed
  obtain ⟨S, K, et⟩ := h.task
  have d0 : a.depth = 0 := by rw [Proc.depth, hb]; rfl
  have un : ready a.memory = false := by rw [ready, ph]; rfl
  have du : F.dueAt a = none := if_pos (by omega)
  have tk : H.l.task = a.t := by rw [eH]; rfl
  have n0 : H.l.n = 0 := by rw [eH]; rfl
  have new : a.t.receivers = ∅ := by rw [et]; rfl
  have ok := sh.flies.ok
  have so : Sound a.t := tk ▸ ok.sound
  have fs : H.l.fields = [.nonces, .octets (a.t.rounders.sort (· ≤ ·))] := by
    rw [Link.fields, if_pos sh.attempts, n0, tk, et]; exact (first_rounds S key K).1
  have mem := h.ok.2.2.1; have hi := h.home' _ mem
  have take (z) : F.runs (a.take F.i F.D F.store.1 armed z) = match z with
      | .first u list => F.runs (a.begin F.i F.D F.store.1 u list) | .drop => some (.nothing, { a with live := false }) | z => F.runs (a.take F.i F.D F.store.1 armed z) := by
    cases z <;> first | rfl | simp only [Proc.take, h.live, d0, not_true_eq_false, if_false, if_true, true_or, runs_drop]
  have eo : o = F.runs (a.take F.i F.D F.store.1 armed
      (match F.N.wire.nonces a.t c.1, c.2 with | some u, [] => .first u (listing a inner row) | _, _ => .drop)) := by
    simp only [o, takes, reads_passes hp un, if_pos d0]; rfl
  rcases hx : H.l.cut c.1 c.2 with _ | x
  · rw [test_none hx]
    refine ⟨.nothing, ?_, rfl⟩
    have : (match F.N.wire.nonces a.t c.1, c.2 with | some u, [] => .first u (listing a inner row) | _, _ => .drop : Input G V) = .drop := by
      rcases nonces_none (N := F.N) fs hx with u | u
      · rw [← tk, u]
      · split
        · next e => exact absurd e u
        · rfl
    rw [eo, this, take]; exact ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
  obtain ⟨e₁, e₂, e₃, e₄, ps⟩ := nonces_at (N := F.N) ok fs (tk ▸ new) hx
  rw [tk] at e₁ e₃ e₄
  rw [e₁, e₂, take] at eo
  have own : (listing a inner row) F.i = F.point (.hash (.part [])) := by have := hp.own; rw [du, show (unframe inner).2 = [] from e₂] at this; exact this
  have nc : H.l.nonce = List.ofFn a.nonce := by rw [eH]; rfl
  have te : H.testAt F.X c.1 c.2 = if x.bytes F.i ≠ List.ofFn a.nonce then .error (.changed, none) else .ok x := by
    unfold Here.testAt
    rw [hx]; dsimp only
    rw [h.party, (e₄ _ mem).2, show H.echo = ∅ by rw [eH]; rfl]
    refine if_congr ⟨fun ⟨z, m, u⟩ => ?_, fun u => ⟨_, rfl, fun e => u (e.trans nc)⟩⟩ rfl (by simp)
    cases m; exact fun e => u (e.trans nc.symm)
  rw [te]
  by_cases hn : x.bytes F.i = List.ofFn a.nonce
  swap
  · rw [if_pos hn]
    refine ⟨.nothing, ?_, rfl⟩
    rw [eo]
    dsimp only
    unfold Proc.begin
    rw [runs_bind, runs_ite, if_pos (.inr fun u => hn ((e₄ _ mem).1.symm.trans (congrArg List.ofFn u)))]
    exact ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
  rw [if_neg (not_not.2 hn)]
  dsimp only at eo
  rw [runs_begin F a _ _ _ own (List.ofFn_injective ((e₄ _ mem).1.trans hn))] at eo
  obtain ⟨m, p, em, st, ec, li, sp⟩ := second_plain a.t F.i
  dsimp only at eo
  obtain ⟨rid, hr⟩ : ∃ rid : Dig, F.point (.hash (.rid a.parts ((a.t.parties.sort (· ≤ ·)).map fun j => block 64 (x.bytes j) 0))) = rid := ⟨_, rfl⟩
  rw [hr] at eo
  obtain ⟨th, ht⟩ : ∃ th : Dig, F.point (.hash (.view rid (listing a inner row).common (listing a inner row).row)) = th := ⟨_, rfl⟩
  rw [ht] at eo
  rw [Ev.eval_begin, if_pos ⟨hb, h.ok.1, ⟨S, key, K, et⟩, mem, h.ok.2.2.2⟩, second_eq, em] at eo
  have er : H.ridAt F.X x = List.ofFn rid := by
    rw [← hr, point_rid short sealed (by have := so.olds_le; rw [List.length_map]; rw [Task.partyList] at this; omega), Here.ridAt, if_pos n0, tk, list_plain new, List.append_nil, show H.l.parts = a.parts by rw [eH]; rfl, List.map_map]
    exact congrArg (fun l => Helped.hashed F.X "rid" (a.parts ++ l)) (List.map_congr_left fun j u => (e₄ j ((Finset.mem_sort _).1 u)).1.symm)
  have ev : shutView F.X H x c.1 (row.flatMap List.ofFn) = List.ofFn th := by
    have : (unframe inner).1.length < 2 ^ 60 := by
      have := congrArg List.length hp.whole
      simp only [List.length_append] at this
      simp only [unframe, List.length_take, List.length_drop]; omega
    have rl : row.length < 2 ^ 32 := by
      have := so.olds_le
      rw [Task.partyList, Finset.length_sort] at this
      rw [hp.count, d0, taggers, if_neg (by omega)]; omega
    rw [← ht, point_view (c := (listing a inner row).common) (row := (listing a inner row).row) (by show (unframe inner).1.length < _; omega) rl,
      shutView, if_pos n0, er]; rfl
  obtain ⟨t', pt, n1, at', nc', sid, dg, ks, sd, hd, dt, pl, rn⟩ :=
    shut_first (F := F) n0 ps (by rw [eH]; rfl) secret c.1 (row.flatMap List.ofFn)
  have nm : (shutAfter F.X H secret x c.1 (row.flatMap List.ofFn)).Named F.X := Helped.named_first (X := F.X) (x := x) (common := c.1) ok.sound n0 _
  show F.EarlyGoes key v a _ (afterFirst H.l.task H.l.party) o
  generalize shutAfter F.X H secret x c.1 (row.flatMap List.ofFn) = H' at *
  rw [tk] at t' rn; rw [h.party] at pt rn; rw [er] at sid; rw [ev] at dg sd; rw [nc] at nc'; rw [sh.attempts] at at'
  have sd' : H'.seeds = (places a.t F.i).map fun c => List.ofFn (F.asks (.seeds a.source th) c) := by
    rw [sd, es, ← tk]; exact shut_seeds (tk ▸ new) h.party hi (candidates_le ok.sound) a.source th
  have sub (j) (u : j ∈ a.t.partners F.i) : j ∈ a.t.parties ∧ j ≠ F.i :=
    ⟨by have := Helped.mem_partiesOf.1 (Helped.partners_sub u); rw [new] at this; simpa using this, fun e => so.partners_nodup.2 (e ▸ u)⟩
  have rn' (j) (u : j ∈ a.t.partners F.i) : H'.runs j = List.ofFn (F.runKey j rid) := by
    rw [rn j u, h.keys j (sub j u).1 (sub j u).2]; exact runKey_bytes hG (t' ▸ new) pt hi (h.home' j (sub j u).1) sid
  have al : Alike a.t F.i ⟨F.streamsOf rid, 0, 0⟩ H'.own :=
    ⟨t' ▸ alike_keys (t' ▸ new) pt (t' ▸ h.home') hi nm (t' ▸ rn'), hd.symm, fun c _ => by show _ = H'.dith c; rw [dt, eH]; rfl⟩
  have eb : m.body ⟨F.streamsOf rid, 0, 0⟩ = m.body H'.own := by have := reads_second (i := F.i) hG h.ok.1; rw [em] at this; exact this.1 _ _ al
  have f1 : (H'.sent' m).l.fields = a.t.rounds.getD 1 [] := by
    show (if H'.l.attempts = 0 then H'.l.task.rounds.getD H'.l.n [] else _) = _
    rw [if_pos at', t', n1]
  have pk : (H'.sent' m).l.picks = [] := by simp only [Here.sent', Here.sending, Here.staged, st]
  have rs := (first_rounds S key K).2
  rw [← et] at rs
  rw [tk, h.party, em]
  let run : Sessions.Batch G := ⟨F.i, ⟨a.t, [{}]⟩, ⟨F.streamsOf rid, 0, 0⟩, [(m, m.body ⟨F.streamsOf rid, 0, 0⟩)], some fun _ _ => p, none⟩
  let b : Proc G := { a with rid := rid, first := th, th := th, memory := { a.memory with batch := some run } }
  have bg : F.Begun b H' := ⟨sid, dg, nc', sd'⟩
  refine fun _ => ⟨b, bg, ⟨rfl, by rw [d0]; show a.past.length + 1 = _; rw [pa]; rfl, fun u => absurd d0 u, fun u => absurd d0 u,
    .deal (m.body ⟨F.streamsOf rid, 0, 0⟩) ((places a.t F.i).map fun c => F.point (.bindSeed (F.asks (.seeds a.source th) c) a.nonce F.i c))
      ((partners a.t F.i).map fun j => F.point (.bindKey (F.runKey j rid) rid (Sessions.pairOf F.i j))), eo.trans ?_, ?_⟩, ?_⟩
  · simp only [st, Bool.false_eq_true, false_and, decide_false, Bool.not_false, h.live]; rfl
  · rw [if_pos d0]
    have fa : faceOf b.memory 0 = ⟨a.t, [{}], m.step, m.echo, m.lists, m.spread⟩ := by simp only [faceOf, b, ph]; rfl
    have lf := (linkOf_batch (f := ⟨a.t, [{}], m.step, m.echo, m.lists, m.spread⟩) (by simp) F.i).1
    have o₁ := seed_hashes (H := H'.sent' m) (F := F) (t' ▸ new) pt hi (t' ▸ candidates_le so) (t' ▸ sd') nc'
    have o₂ : (H'.sent' m).entryAt F.X (m.body H'.own) (.octets a.t.partyList) =
        ((partners a.t F.i).map fun j => F.point (.bindKey (F.runKey j rid) rid (Sessions.pairOf F.i j))).flatMap List.ofFn := by
      rw [Here.entryAt]
      dsimp only
      rw [if_neg (by show H'.l.n ≠ 0; omega), if_pos (show (H'.sent' m).l.n = 1 from n1), partners_eq et, List.flatMap_map,
        show (H'.sent' m).l.task.partners (H'.sent' m).l.party = a.t.partners F.i by rw [← t', ← pt]; rfl]
      refine List.flatMap_congr fun j u => ?_
      rw [show (H'.sent' m).runs j = _ from rn' j u]
      exact (bindKey_bytes (H := H'.sent' m) hG (t' ▸ new) pt hi (h.home' j (sub j u).1) sid _).symm
    have mi : F.i ∈ a.t.partyList := (Finset.mem_sort _).2 mem
    show Word.octets (body (linkOf (faceOf b.memory 0) F.i) (m.body ⟨F.streamsOf rid, 0, 0⟩) _ 0) = _
    rw [fa, eb, shutMessage, if_neg (by show H'.l.n ≠ 0; omega), if_pos (show (H'.sent' m).l.n = 1 from n1), Helped.programFields,
      if_pos (show (H'.sent' m).l.n = 1 from n1), f1, o₁, show (H'.sent' m).l.task = a.t from t', show (H'.sent' m).l.party = F.i from pt, o₂,
      List.flatMap_append, body, lf, linkOf_task, linkOf_party]
    have en (f) : (H'.sent' m).entryAt F.X (m.body H'.own) (.deal f) =
        ((MoulinHelped.Field.deal f).targets a.t F.i).flatMap fun j => MoulinHelped.pack (dealForm a.t f) ((m.body H'.own).deal f j) := by rw [← t', ← pt]; rfl
    have ek : (H'.sent' m).entryAt F.X (m.body H'.own) (.packed 2) = (packing a.t F.i 2 (m.body H'.own)).flatMap fun x => MoulinHelped.pack [x.1] x.2 := by
      rw [← t', ← pt]; rfl
    congr 1
    rcases rs with u | u <;> simp only [List.length_singleton, u]
    · by_cases dl : F.i ∈ a.t.dealers <;> simp [Field.senders, dl, mi, en]
    · simp [Field.senders, mi, ek]
  · rw [if_neg (by simp [st])]
    refine ⟨⟨S, K, et⟩, h.ok, h.home, h.share, h.live, pt, fun j u ne => (congrFun ks j).trans (h.keys j u ne), (congrFun ks _).trans h.mine, h.requests, h.quick, run,
      ⟨⟨sid, dg, nc', sd'⟩, rfl, ph, t', by show _ = (⟨a.t, a.past ++ _⟩ : Transcript G); rw [pa]; rfl, by show H'.l.n = a.past.length + 1; rw [pa]; exact n1,
        ⟨rfl, m, [], by show [(m, _)] = _; rw [eb]; rfl, rfl, rfl, rfl, by rw [st], pk, ?_⟩, al, fun n hn => ?_, fun u => absurd u (by show ¬ 3 ≤ H'.l.n; omega), rn'⟩,
      rfl, m, (PartySteps.after_nil (afterFirst a.t F.i)).trans em⟩
    · refine ⟨fun j u => ?_, fun g u tg => ?_, fun g u tg => ?_, fun g u tg => ?_⟩
      · rw [show (H'.sent' m).echo = ∅ from ec] at u; simp at u
      all_goals
        rw [f1] at u
        rcases rs with w | w <;> rw [w] at u <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at u <;>
          rcases u with rfl | rfl | rfl | rfl <;> cases tg
    · have l1 : H'.past.length = 1 := by rw [pl, sh.count.2.1]; rfl
      show H'.past.reverse.getD (n - 1) {} = [({} : Broadcast G)].reverse.getD (n - 1) {}
      rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
end Fixed
end Refine.MoulinHelpedSealed
