-- Counterpart under static corruption: `MoulinHelped.Proof.LinkActWave`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPut
import MoulinHelped.Adaptive.OnBytes.Proof.FastLinkPure
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Keep.Act
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l : Link G}

namespace Act
theorem shaped_entry {O : Type} {t : Task G} {i tidy F} {m : Outgoing G O} {o f} (h : Shaped t i tidy F m) (u : tidy o)
    (e : F.find? Field.Tags = some f) (v : i ∈ f.senders t) (j) : (m.body o).entry j =
      if f matches .batched .. then cut (Form.span (f.piece t).1) ((m.body o).entry j) else cut (Form.span (f.entry t i)) ((m.body o).entry i) := by
  unfold Shaped at h; rw [e] at h
  have := h.2.2 o j u v; rw [h.2.1] at this
  cases f <;> exact this
theorem inv_waved (i : Inv k g s σ) {e} {a : OnlineRun G} (d1 : σ'.1.2 = σ.1.2) (ma : (lt σ).runs[e]? = some a)
    (d3 : σ'.2 = { σ.2 with pads := σ'.2.pads }) (pads : ∀ y ∈ σ'.2.pads, y ∈ σ.2.pads ∨
      Snap σ y.1 ∧ Digests g s σ y.1 y.2 ∧ Agreed σ y.1 ∧ y.1.attempts ≠ 0 ∧ y.1.task.slots = 0)
    (long : ∀ l ∈ s.links, l.runBelow = .inr e → l.fast = false) (waits : ∀ e' < (lt σ).runs.length, (lt σ').fast.waits.lookup e' = (lt σ).fast.waits.lookup e') (fs : σ'.1.1.falls = σ.1.1.falls) (z : wd σ' = wd σ) (tags : (lt σ).tags ⊆ (lt σ').tags) (rest : ∀ e' < (lt σ).runs.length, e' ≠ e → (lt σ').runs[e']? = (lt σ).runs[e']?)
    (here : ∃ a' ∈ (lt σ').runs[e]?, a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧ a'.wait = a.wait ∧ a'.log = a.log ∧
      ((∃ p, a'.result = some (some p)) → ∃ p, a.result = some (some p))) : Inv k g s σ' ∧ Grows s σ s σ' := by
  rcases σ' with ⟨⟨⟨fs', w, st, op, lk'⟩, u⟩, μ⟩; obtain rfl : u = σ.1.2 := d1; obtain rfl : w = wd σ := z
  obtain rfl : fs' = σ.1.1.falls := fs
  generalize μ.pads = pd at d3 pads; obtain rfl : μ = _ := d3
  have h : Grows s σ s ((⟨σ.1.1.falls, wd σ, st, op, lk'⟩, σ.1.2), { σ.2 with pads := pd }) := { Grows.refl s σ with late := tags }
  refine ⟨⟨i.1.grow h i.1.calm (pads := fun y m => (pads y m).imp_right fun u =>
    ⟨u.1.mono h, u.2.1.mono h, u.2.2.1.mono i.1 h u.1, u.2.2.2⟩), fun l m => ?_⟩, h⟩
  have R := i.2 l m
  by_cases c : l.runBelow = .inr e
  · refine ⟨R.1, ?_⟩; replace R := R.2
    simp only [c, Sum.elim_inr] at R ⊢
    obtain ⟨b, mb, b1, b2, b3, b4, b5, b6, b7, b8⟩ := R
    obtain rfl := Option.some.inj (ma.symm.trans mb)
    obtain ⟨a', ma', e1, e2, e3, e4, e5, e6⟩ := here
    obtain ⟨b9, b8⟩ := b8
    refine ⟨a', ma', e1.trans b1, b2.mono h, e2 ▸ b3.mono h, b4.mono i.1 h b2, b5, e3 ▸ b6, fun p => b7 (e6 p), e2 ▸ b9, fun o => ?_⟩
    have := b8 o; rw [if_neg (by simp [long l m c])] at this ⊢
    unfold WaitsLate at this ⊢; rw [e2, e3, e4, e5]; exact this
  · have lt' (e') (he : l.runBelow = .inr e') : e' < (lt σ).runs.length := by
      have := R.2; simp only [he, Sum.elim_inr] at this
      obtain ⟨b, mb, -⟩ := this; exact (List.getElem?_eq_some_iff.1 mb).1
    exact R.mono i.1 h (fun _ _ _ => ⟨rfl, rfl⟩) (late := fun e' he => rest e' (lt' e' he) fun v => c (v ▸ he)) (waits := fun e' he => waits e' (lt' e' he))
theorem grows_twin (σ : Mach G) {l' : Link G} (R : List (Link G)) (m : l ∈ s.links) (e : stat l' = stat l) (n : l'.n ≠ 0) :
    Grows s σ { s with links := s.links ++ [l'], rounds := R } σ ∧ origins { s with links := s.links ++ [l'], rounds := R } ⊆ origins s := by
  have o (x) : x ∈ origins { s with links := s.links ++ [l'], rounds := R } ↔ x ∈ origins s := by
    simp only [origins, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton, or_iff_left_iff_imp]
    rintro rfl; rw [back_congr e]; exact List.mem_map_of_mem (f := fun l => stat (back l)) m
  exact ⟨grows_wire σ (fun _ m => m) (fun _ m => m) rfl o fun e' r x m' u v => (List.mem_append.1 m').elim (fun m' => r x m' u v)
    fun m' => absurd (List.mem_singleton.1 m' ▸ v) n, fun x m => (o x).1 m⟩
theorem ok_wavePut (i : Inv k g s σ) (m : l ∈ s.links) {l' : Link G} {b : Message G} {a' : OnlineRun G} {e : ℕ} (st : stat l' = stat l)
    (at' : l'.runBelow = .inr e) (new : ∀ x ∈ s.links, x.runBelow ≠ .inr e) (tr : l'.attempts ≠ 0) (n : passAt l'.task ≤ l'.n ∧ l'.task.slots = 0) (sn : Snap σ l')
    (ag : Agreed σ l') (dig : Digests g s σ l' a'.transcript) (ma : (lt σ).runs[e]? = some a') (seat : a'.party = l'.party) (td : Tidy a'.own.2)
    (kp : a'.result = none) (ps : l'.past = a'.transcript.past) (up : l'.party ∉ fl σ) (wl : if l'.fast then Waiting (lt σ) e ∧ l'.party ∈ l'.task.signers
      else WaitsLate (wd σ) (putLink l' b) a' ∧ (l'.party, a'.transcript, b.entry) ∈ (lt σ).tags) (hp : Brief l') (R : List (Link G)) :
    Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'], rounds := R } σ fun _ => Inv k g := by
  have n3 : 3 ≤ passAt l'.task := by unfold passAt; split <;> first | omega | (split_ifs <;> omega)
  obtain ⟨gr, o⟩ := grows_twin σ (l' := putLink l' b) R m st (show l'.n ≠ 0 by omega)
  have len : a'.transcript.past.length = l'.n + 1 := by obtain ⟨-, -, nb, ch⟩ := dig; rw [(chain_len ch).1, if_neg tr]
  refine ok_put_sent ?_ ?_ hp <;> simp only [set_last]
  · refine ⟨i.1.grow gr i.1.calm (made := fun x m => .inl (o m)) (places := .inr (places_append i.1 fun x m u => new x m (u.trans at')))
      (brief := .inr (i.1.brief_append hp)) (fell := .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ m => o m⟩),
      fun x m' => (List.mem_append.1 m').elim (rides_same i gr) fun m' => ?_⟩
    obtain rfl := List.mem_singleton.1 m'
    refine ⟨fun o => ⟨(putLink_hears o).1, (putLink_hears o).2, up⟩, ?_⟩
    rw [show (putLink l' b).runBelow = .inr e from at']
    refine ⟨a', ma, seat, sn, dig.mono gr, ag, n, td, by simp [kp], by rw [if_neg (show ¬ (putLink l' b).attempts = 0 from tr)]; exact ps, fun _ => ?_⟩
    show if l'.fast then _ else _
    split_ifs at wl ⊢
    exacts [⟨⟨wl.1, kp⟩, wl.2⟩, wl.1]
  · refine .inr ⟨sn, ⟨_, dig.mono gr, fun f hf u => ?_⟩, fun R mR n u => absurd (octets_at mR n u).1 tr⟩
    split_ifs at wl with sh
    · obtain ⟨x, y, q⟩ := short_fields sh tr f (List.mem_of_find?_eq_some hf)
      have := List.find?_some hf; rw [q] at this; cases this
    obtain ⟨wl, tg⟩ := wl
    refine ⟨?_, ?_⟩
    · unfold tagsAt; rw [if_neg (by rw [len, dig.1]; omega)]; exact tg
    · obtain ⟨m', f', live, -, -, p3, p4, p5⟩ := wl
      have := p5.1 l'.taken
      rw [p4, if_neg (show ¬ (putLink l' b).attempts = 0 from tr), len] at this
      intro j; rw [show b = m'.body a'.own.2 from p3]
      have := shaped_entry this td hf u j
      cases f <;> exact this
abbrev waveLink (l : Link G) (n : ℕ) (dg ts msg : Bytes) (short : Bool) (F : Finset (Party G)) : Link G :=
  { l with runBelow := .inr n, digest := dg, start := l.n, attempts := ts.tail.length, live := 0, picks := if short then ts.tail else [], fast := short
           past := { request := (ts.tail.map (·.val), msg), fast := short } :: l.script, fallen := F }
theorem opened_facts (i : Inv k g s σ) (m : l ∈ s.links) {e} (ha : l.runBelow = .inr e) (t0 : l.attempts = 0) {ts msg dg : Bytes} {n} {short : Bool} {F}
    (len : ts.tail.length ∈ Icc 1 32) (ct : ts = counted (ts.tail.map (·.val))) (hd : Hashed σ "sign" [l.digest, ts, msg, [if short then 1 else 2]] dg) :
    ∃ a ∈ (lt σ).runs[e]?, a.party = l.party ∧ a.transcript.task = l.task ∧ Tidy a.own.2 ∧ (passAt l.task ≤ l.n ∧ l.task.slots = 0) ∧ a.transcript.past.length = l.n ∧
      ((∃ p, a.result = some (some p)) → l.task.receivers = ∅ ∧ l.party ∉ fl σ) ∧ l.script = a.transcript.past ∧ Snap σ (waveLink l n dg ts msg short F) ∧ Agreed σ (waveLink l n dg ts msg short F) ∧
      (l.task.receivers = ∅ → Digests g s σ (waveLink l n dg ts msg short F) ⟨l.task, { request := (ts.tail.map (·.val), msg), fast := short } :: a.transcript.past⟩) ∧
      (∀ x ∈ s.links, x.runBelow = .inr e → x.fast = false) ∧ ∀ x ∈ s.links, x.runBelow ≠ .inr (lt σ).runs.length := by
  have R := (i.2 l m).2; simp only [ha, Sum.elim_inr] at R
  obtain ⟨a, ma, b1, b2, ⟨c1, c2, nb, ch⟩, b4, b5, b6, b7, b9, -⟩ := R
  have ne : ts.tail ≠ [] := fun u => by simp [u] at len
  refine ⟨a, ma, b1, c1, b6, b5, by rw [(chain_len ch).1, if_pos t0], fun p => ⟨(b7 p).2.1, (b7 p).2.2.2⟩, by rw [if_pos t0] at b9; obtain ⟨I, hI, hp⟩ := b9; simp only [Link.script, hI, Option.elim]; exact congrArg Transcript.past hp,
    b2.imp fun _ ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ => ⟨u1, u2, u3, u4, u5, u6, u7, u8.imp_right fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, rfl⟩⟩,
    b4, fun nw => ⟨rfl, ⟨c2.1, by
      unfold kindOf; simp only [Nat.sub_self, List.getD_cons_zero, ne_eq, List.length_eq_zero_iff, ne, not_false_eq_true, true_and,
        Bool.decide_eq_true]⟩, nb, .wave ts msg ?_ b5.1 nw ne ⟨?_, ct⟩ hd b5.2⟩, fun x mx u => ?_, fun x mx u => ?_⟩
  · rwa [(chain_len ch).2.1 t0, t0] at ch
  · have := (mem_Icc.1 len).2; rw [List.length_tail] at this
    exact lt_of_le_of_lt (show ts.length ≤ 33 by omega) (by norm_num)
  · obtain ⟨c, mc⟩ := List.mem_iff_getElem?.1 m; obtain ⟨c', mc'⟩ := List.mem_iff_getElem?.1 mx
    obtain rfl := i.1.places _ _ _ _ mc mc' (ha.trans u.symm); cases mc.symm.trans mc'
    simpa [kindOf, t0] using c2.2
  · have := (i.2 x mx).2; simp only [u, Sum.elim_inr] at this
    obtain ⟨_, mb, -⟩ := this; exact lt_irrefl _ (List.getElem?_eq_some_iff.1 mb).1
theorem note_wave {x : Vault G} {y} (d : Does k g x σ y σ') (p : σ.2.Places σ.1.1 σ.1.2.1 x y) (q : σ.2.Steps σ.1.1 x)
    (h : (∃ e ts m, x = .sign e ts m) ∨ ∃ l e ts m, x = .fastSign l e ts m) : σ'.2 = { σ.2 with pads := σ'.2.pads } := by
  rw [d.2]
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp only [Watch.note, p, q, not_true, decide_false, Bool.or_false]
theorem long_after (fa : Facts) (ok : k.Ok) {σ₂ : Mach G} (i : Inv k g s σ) (m : l ∈ s.links) {e} (ha : l.runBelow = .inr e) (t0 : l.attempts = 0)
    {ts msg dg : Bytes} (len : ts.tail.length ∈ Icc 1 32) (ct : ts = counted (ts.tail.map (·.val)))
    (hd : Hashed σ "sign" [l.digest, ts, msg, [2]] dg) {y : Response G} (d : Does k g (.sign e (ts.tail.map (·.val)) msg) σ y σ₂) :
    Inv k g s σ₂ ∧ ∀ b, y = .sent b → let l' := waveLink l (lt σ).runs.length dg ts msg false s.fallen
      ∀ R, Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'], rounds := R } σ₂ fun _ => Inv k g := by
  obtain ⟨a, ma, b1, c1, b6, b5, pl, nw, sc, sn, ag, dig, long, new⟩ := opened_facts (n := (lt σ).runs.length) (short := false) (F := s.fallen) i m ha t0 len ct hd
  have M := sn.here i.1
  have mv : Moves g (.move (.online (.sign e (ts.tail.map (·.val)) msg))) σ.1.1 y σ₂.1.1 := d.1.2
  have tok : l.task.Ok ∧ l.task.slots = 0 := ⟨M.1, b5.2⟩
  have seat : l.party ∈ l.task.parties ∪ l.task.receivers := M.2
  have ready : (∃ p, a.result = some (some p)) → l.task.receivers = ∅ ∧ a.transcript.past.length = l.n ∧ passAt l.task ≤ l.n := fun p => ⟨(nw p).1, pl, b5.1⟩
  have lm : ts.tail.length = (ts.tail.map (·.val)).length := (List.length_map _).symm
  have W := fa.wave G g (waveLink l (lt σ).runs.length dg ts msg false s.fallen) e a (ts.tail.map (·.val)) msg σ.1.1 y σ₂.1.1 ok.1 tok seat ma b1 c1 b6
    ready rfl lm rfl ⟨rfl, rfl⟩
  obtain ⟨w0, ⟨w1, -, w2⟩, w3, w4, w5, w6⟩ := W mv
  obtain ⟨i₂, h₂⟩ := inv_waved (σ' := σ₂) i d.1.1 ma (note_wave d trivial trivial (.inl ⟨_, _, _, rfl⟩))
    (fun y m => .inl (note_pads d rfl ▸ m)) long (fun _ _ => by unfold lt; rw [w2]) w0 w1 w3 w4 w5
  refine ⟨i₂, ?_⟩
  rintro b rfl l' R
  obtain ⟨ne, kp, tg, a', ma', e1, e2, e3, e4, e5⟩ := w6 b rfl
  have tr : l'.attempts ≠ 0 := by have := (mem_Icc.1 len).1; show ts.tail.length ≠ 0; omega
  have f₂ : fl σ₂ = fl σ := congrArg List.toFinset w0
  exact ok_wavePut (l' := l') (a' := a') i₂ m rfl rfl new tr b5 (sn.mono h₂) (ag.mono i.1 h₂ sn)
    (by rw [e2]; exact (dig (nw kp).1).mono h₂) ma' e1 e3 e4 (by rw [e2]; show _ :: l.script = _ :: _; rw [sc]) (f₂ ▸ (nw kp).2) (by show WaitsLate _ _ _ ∧ _; rw [e2]; exact ⟨e5, tg⟩) (Nat.zero_le _) R
theorem pads_key {d : Transcript G} (F : Firm k g s σ) (ne : ¬ Excused σ) (D : Digests g s σ l d) (w : l.attempts ≠ 0) (k0 : l.task.slots = 0) :
    ∀ y ∈ σ.2.pads, (padKey y.1 = padKey l ↔ y.2 = d) := by
  have len {l d} (D : Digests g s σ l d) : l.digest.length = 64 := let ⟨_, c⟩ := D.2.2; Pure.chain_length F c
  intro y m
  obtain ⟨-, D', -, w', k0'⟩ := F.pads y m
  refine ⟨fun e => ?_, fun e => ?_⟩
  · refine (Pure.digests_inj F ne (absurd k0') (absurd k0) D' D (List.ext_getElem ((len D').trans (len D).symm) fun j u u' => ?_)).1
    simpa [padKey, u, u'] using congrFun (congrArg (·.2.2) e) ⟨j, len D' ▸ u⟩
  · subst e
    unfold padKey; rw [Fast.Link.digests_fun F ne D' D w', ← D'.1, D.1]
theorem short_after (fa : Facts) (ok : k.Ok) (x : ¬ Excused σ) {σ₂ : Mach G} (i : Inv k g s σ) (m : l ∈ s.links) {e} (ha : l.runBelow = .inr e)
    (t0 : l.attempts = 0) {ts msg dg : Bytes} (len : ts.tail.length ∈ Icc 1 32) (ct : ts = counted (ts.tail.map (·.val)))
    (hd : Hashed σ "sign" [l.digest, ts, msg, [1]] dg) {y : Response G}
    (d : Does k g (.fastSign (waveLink l (lt σ).runs.length dg ts msg true s.fallen) e (ts.tail.map (·.val)) msg) σ y σ₂) :
    Inv k g s σ₂ ∧ ∀ b, y = .sent b → let l' := waveLink l (lt σ).runs.length dg ts msg true s.fallen
      ∀ R, Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'], rounds := R } σ₂ fun _ => Inv k g := by
  obtain ⟨a, ma, b1, c1, b6, b5, pl, nw, sc, sn, ag, dig, long, new⟩ := opened_facts (n := (lt σ).runs.length) (short := true) (F := s.fallen) i m ha t0 len ct hd
  have tr : (waveLink l (lt σ).runs.length dg ts msg true s.fallen).attempts ≠ 0 := by have := (mem_Icc.1 len).1; show ts.tail.length ≠ 0; omega
  have kn (u : l.party ∈ l.task.signers) : l.task.receivers = ∅ := by revert u; cases l.task <;> simp [Task.signers, Task.receivers]
  obtain ⟨v, mv⟩ := d.1.2
  obtain ⟨w0, w1, -, w3, w4, w5, w2, w6⟩ := fa.brief G g e a _ msg v σ.1.1 y σ₂.1.1 ma mv
  have M := sn.here i.1
  have opn : ∀ j ∈ ((waveLink l (lt σ).runs.length dg ts msg true s.fallen).task.signers ∩ (waveLink l (lt σ).runs.length dg ts msg true s.fallen).fallen).erase
      (waveLink l (lt σ).runs.length dg ts msg true s.fallen).party, Open (sh σ) (waveLink l (lt σ).runs.length dg ts msg true s.fallen) j := fun j mj => by
    obtain ⟨nj, mj⟩ := Finset.mem_erase.1 mj
    obtain ⟨ms, mf⟩ := Finset.mem_inter.1 mj
    exact Fast.Link.open_of i.1 sn ((Pure.mem_others M.1).2 ⟨mem_union_left _ (Fast.Link.keeper_old ms), nj⟩) (i.1.fell.wire ▸ mf)
  have pl' : (waveLink l (lt σ).runs.length dg ts msg true s.fallen).past = { request := (ts.tail.map (·.val), msg), fast := true } :: a.transcript.past := by
    show _ :: l.script = _; rw [sc]
  have n := note_wave d (p := ⟨fun hy => by
      rcases y with _ | b | _ | _ <;> simp only [reduceCtorEq, Bool.false_eq_true] at hy
      exact (fa.padsCalm G k g s σ ok i.1 x _ _ sn (dig (nw (w6 b rfl).1.1).1) ag tr b5.2 (nw (w6 b rfl).1.1).2 i.1.fell.wire).1,
      opn⟩) ⟨a, ma, b1, c1, pl', i.1.fell.wire, fun u => pads_key i.1 x (dig (kn u)) tr b5.2⟩ (.inr ⟨_, _, _, _, rfl⟩)
  obtain ⟨i₂, h₂⟩ := inv_waved (σ' := σ₂) i d.1.1 ma n (fun y m => by
      rw [d.2] at m
      simp only [Watch.note, shortOf, List.mem_append, Option.mem_toList, Option.bind_eq_some_iff, Option.filter_eq_some_iff,
        Option.some.injEq, Option.map_eq_some_iff, nextDg, decide_eq_true_eq] at m
      refine m.symm.imp_right ?_
      rintro ⟨_, ⟨rfl, u⟩, _, ⟨a', ma', rfl⟩, rfl⟩
      cases ma.symm.trans ma'
      exact ⟨sn, c1 ▸ dig (kn u.2), ag, tr, b5.2⟩) long w2 w0 w1 w3 w4 w5
  refine ⟨i₂, ?_⟩
  rintro b rfl l' R
  obtain ⟨⟨kp, ke⟩, a', ma', e1, e2, e3, e4, e5⟩ := w6 b rfl
  have f₂ : fl σ₂ = fl σ := congrArg List.toFinset w0
  exact ok_wavePut (l' := l') (a' := a') i₂ m rfl rfl new tr b5 (sn.mono h₂) (ag.mono i.1 h₂ sn)
    (by rw [e2, c1]; exact (dig (nw kp).1).mono h₂) ma' (e1.trans b1) (e3 ▸ b6) e4 (by rw [e2]; show _ :: l.script = _ :: _; rw [sc]) (f₂ ▸ (nw kp).2) ((if_pos rfl).mpr ⟨e5, b1 ▸ c1 ▸ ke⟩)
    ((mem_Icc.1 len).2.trans (by norm_num)) R
end Act
theorem ok_wave (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (c data) : Ok k g (act k (.sign c data)) s σ fun _ => Inv k g := by
  refine ok_get ?_
  rcases hc : s.links[c]? with _ | l
  · exact ok_fail fun _ => i
  have m := List.mem_of_getElem? hc
  dsimp only
  split
  swap; · exact ok_fail fun _ => i
  rename_i rid ts msg kind e h
  have ha : l.runBelow = .inr e := (Prod.mk.inj h).2
  refine ok_need i fun ⟨_, ct, kd, t0, len⟩ => ok_then (ok_idle (x := .look) i trivial) ?_
  rintro seen s' σ₁ - ⟨e₀, r₁, -, -, hs⟩; subst s'
  refine ok_then (ok_hash _ _ r₁.inv) ?_
  rintro dg s' σ₂ x ⟨e₀, r₂, -, hd, -⟩; subst s'
  rw [show seen.1.length = (lt σ₂).runs.length by rw [hs, List.length_map, lt, r₂.z, r₁.z]]
  have fin {short : Bool} {q : W G (Response G)} {f : Response G → W G Bytes} {R : List (Link G)}
      (A : Ok k g q s σ₂ fun y s' σ₃ => s' = s ∧ Inv k g s σ₃ ∧ ∀ b, y = .sent b → let l' := waveLink l (lt σ₂).runs.length dg ts msg short s.fallen
        ∀ R, Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'], rounds := R } σ₃ fun _ => Inv k g)
      (hf : ∀ y, f y = match y with
        | .sent b => set { s with links := s.links ++ [waveLink l (lt σ₂).runs.length dg ts msg short s.fallen], rounds := R } >>= fun _ =>
          (waveLink l (lt σ₂).runs.length dg ts msg short s.fallen).put s.links.length (.sent b)
        | _ => failure) : Ok k g (q >>= f) s σ₂ fun _ => Inv k g := by
    refine ok_then A ?_
    rintro y s' σ₃ - ⟨rfl, i₃, next⟩; rw [hf]
    rcases y with _ | b | _ | _
    exacts [ok_fail fun _ => i₃, ok_set (next b rfl R), ok_fail fun _ => i₃, ok_fail fun _ => i₃]
  rcases kd with rfl | rfl
  · exact fin (short := true) (ok_mono (ok_does _ (by rintro ⟨_, _, ⟨⟩⟩)) fun y _ _ _ ⟨e₀, d⟩ =>
      ⟨e₀, short_after fa ok x r₂.inv m ha t0 len ct hd d⟩) fun y => by cases y <;> rfl
  · exact fin (short := false) (ok_mono (ok_does _ (by rintro ⟨_, _, ⟨⟩⟩)) fun y _ _ _ ⟨e₀, d⟩ =>
      ⟨e₀, long_after fa ok r₂.inv m ha t0 len ct hd d⟩) fun y => by cases y <;> rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Keep

