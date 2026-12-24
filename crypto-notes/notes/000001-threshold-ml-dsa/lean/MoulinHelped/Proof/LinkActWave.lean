import MoulinHelped.Proof.LinkActBase
import MoulinHelped.Proof.LinkKeepPut
open MoulinMajority
noncomputable section
namespace MoulinHelped.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Keep.Act
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l : Link G}

namespace Act
theorem shaped_entry {O : Type} {t : Task G} {i tidy F} {m : Outgoing G O} {o f} (h : Shaped t i tidy F m) (u : tidy o)
    (e : F.find? Field.Tags = some f) (v : i ∈ f.senders t) (j) : (m.body o).entry j =
      if f matches .batched .. then cut (Form.span (f.piece t).1) ((m.body o).entry j) else cut (Form.span (f.entry t i)) ((m.body o).entry i) := by
  unfold Shaped at h; rw [e] at h
  have := h.2.2 o j u v; rw [h.2.1] at this
  cases f <;> exact this
theorem ok_does (x : Vault G) (n : ¬ IsEnc x := by rintro ⟨_, _, ⟨⟩⟩) : Ok k g (down x) s σ fun y s' σ' => s' = s ∧ Does k g x σ y σ' :=
  ok_down (fun _ _ d _ => ⟨rfl, d⟩) fun e => (n e).elim
theorem set_last {α : Type} (L : List α) (a b : α) : (L ++ [a]).set L.length b = L ++ [b] := by simp
theorem places_append (F : Firm k g s σ) (new : ∀ l' ∈ s.links, l'.runBelow ≠ l.runBelow) (c c' : ℕ) (a b : Link G)
    (u : (s.links ++ [l])[c]? = some a) (v : (s.links ++ [l])[c']? = some b) (w : a.runBelow = b.runBelow) : c = c' := by
  have get {n x} (u : (s.links ++ [l])[n]? = some x) : s.links[n]? = some x ∨ n = s.links.length ∧ x = l := by
    rcases lt_or_ge n s.links.length with h | h
    · exact .inl (by rwa [List.getElem?_append_left h] at u)
    · rw [List.getElem?_append_right h, List.getElem?_singleton] at u; split_ifs at u with w
      exact .inr ⟨by omega, (Option.some.inj u).symm⟩
  rcases get u with u' | ⟨e, rfl⟩ <;> rcases get v with v' | ⟨e', rfl⟩
  exacts [F.places _ _ _ _ u' v' w, (new _ (List.mem_of_getElem? u') w).elim, (new _ (List.mem_of_getElem? v') w.symm).elim, e.trans e'.symm]
theorem inv_waved (i : Inv k g s σ) {e} {a : OnlineRun G} (d1 : σ'.1.2 = σ.1.2) (ma : (lt σ).runs[e]? = some a)
    (d3 : σ'.2 = { σ.2 with pads := σ'.2.pads }) (pads : ∀ y ∈ σ'.2.pads, y ∈ σ.2.pads ∨
      Snap σ y.1 ∧ Digests g s σ y.1 y.2 ∧ Agreed σ y.1 ∧ y.1.attempts ≠ 0 ∧ y.1.task.slots = 0)
    (long : ∀ l ∈ s.links, l.runBelow = .inr e → l.fast = false) (waits : ∀ e' < (lt σ).runs.length, (lt σ').fast.waits.lookup e' = (lt σ).fast.waits.lookup e') (z : wd σ' = wd σ) (tags : (lt σ).tags ⊆ (lt σ').tags) (rest : ∀ e' < (lt σ).runs.length, e' ≠ e → (lt σ').runs[e']? = (lt σ).runs[e']?)
    (here : ∃ a' ∈ (lt σ').runs[e]?, a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧ a'.wait = a.wait ∧ a'.log = a.log ∧
      ((∃ p, a'.result = some (some p)) → ∃ p, a.result = some (some p))) : Inv k g s σ' ∧ Grows s σ s σ' := by
  rcases σ' with ⟨⟨⟨w, st⟩, u⟩, μ⟩; obtain rfl : u = σ.1.2 := d1; obtain rfl : w = wd σ := z
  generalize μ.pads = pd at d3 pads; obtain rfl : μ = _ := d3
  have h : Grows s σ s (((wd σ, st), σ.1.2), { σ.2 with pads := pd }) := { Grows.refl s σ with late := tags }
  refine ⟨⟨i.1.grow h i.1.calm (pads := fun y m => (pads y m).imp_right fun u =>
    ⟨u.1.mono h, u.2.1.mono h, u.2.2.1.mono i.1 h u.1, u.2.2.2⟩), fun l m => ?_⟩, h⟩
  have R := i.2 l m
  by_cases c : l.runBelow = .inr e
  · refine ⟨R.1, ?_⟩; replace R := R.2
    simp only [c, Sum.elim_inr] at R ⊢
    obtain ⟨b, mb, b1, b2, b3, b4, b5, b6, b7, b8⟩ := R
    obtain rfl := Option.some.inj (ma.symm.trans mb)
    obtain ⟨a', ma', e1, e2, e3, e4, e5, e6⟩ := here
    refine ⟨a', ma', e1.trans b1, b2.mono h, e2 ▸ b3.mono h, b4.mono i.1 h b2, b5, e3 ▸ b6, fun p => b7 (e6 p), fun o => ?_⟩
    have := b8 o; rw [if_neg (by simp [long l m c])] at this ⊢
    unfold WaitsLate at this ⊢; rw [e2, e3, e4, e5]; exact this
  · have lt' (e') (he : l.runBelow = .inr e') : e' < (lt σ).runs.length := by
      have := R.2; simp only [he, Sum.elim_inr] at this
      obtain ⟨b, mb, -⟩ := this; exact (List.getElem?_eq_some_iff.1 mb).1
    exact R.mono i.1 h (fun _ _ _ => ⟨rfl, rfl⟩) (fun e' he => rest e' (lt' e' he) fun v => c (v ▸ he)) fun e' he => waits e' (lt' e' he)
theorem grows_twin (σ : Mach G) {l' : Link G} (m : l ∈ s.links) (e : stat l' = stat l) (n : l'.n ≠ 0) :
    Grows s σ { s with links := s.links ++ [l'] } σ ∧ origins { s with links := s.links ++ [l'] } ⊆ origins s := by
  have o (x) : x ∈ origins { s with links := s.links ++ [l'] } ↔ x ∈ origins s := by
    simp only [origins, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton, or_iff_left_iff_imp]
    rintro rfl; rw [back_congr e]; exact List.mem_map_of_mem (f := fun l => stat (back l)) m
  exact ⟨grows_wire σ (fun _ m => m) (fun _ m => m) rfl o fun e' r x m' u v => (List.mem_append.1 m').elim (fun m' => r x m' u v)
    fun m' => absurd (List.mem_singleton.1 m' ▸ v) n, fun x m => (o x).1 m⟩
theorem ok_wavePut (i : Inv k g s σ) (m : l ∈ s.links) {l' : Link G} {b : Message G} {a' : OnlineRun G} {e : ℕ} (st : stat l' = stat l)
    (at' : l'.runBelow = .inr e) (new : ∀ x ∈ s.links, x.runBelow ≠ .inr e) (tr : l'.attempts ≠ 0) (n : passAt l'.task ≤ l'.n ∧ l'.task.slots = 0) (sn : Snap σ l')
    (ag : Agreed σ l') (dig : Digests g s σ l' a'.transcript) (ma : (lt σ).runs[e]? = some a') (seat : a'.party = l'.party) (td : Tidy a'.own.2)
    (kp : a'.result = none) (wl : if l'.fast then Waiting (lt σ) e ∧ l'.party ∈ l'.task.signers
      else WaitsLate (wd σ) (putLink l' b) a' ∧ (l'.party, a'.transcript, b.entry) ∈ (lt σ).tags) (hp : Brief l') :
    Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'] } σ fun _ => Inv k g := by
  have n3 : 3 ≤ passAt l'.task := by unfold passAt; split <;> first | omega | (split_ifs <;> omega)
  obtain ⟨gr, o⟩ := grows_twin σ (l' := putLink l' b) m st (show l'.n ≠ 0 by omega)
  have len : a'.transcript.past.length = l'.n + 1 := by obtain ⟨-, -, nb, ch⟩ := dig; rw [(chain_len ch).1, if_neg tr]
  refine ok_put_sent ?_ ?_ hp <;> simp only [set_last]
  · refine ⟨i.1.grow gr i.1.calm (made := fun x m => .inl (o m)) (places := .inr (places_append i.1 fun x m u => new x m (u.trans at')))
      (brief := .inr (i.1.brief_append hp)),
      fun x m' => (List.mem_append.1 m').elim (rides_same i gr) fun m' => ?_⟩
    obtain rfl := List.mem_singleton.1 m'
    refine ⟨putLink_hears, ?_⟩
    rw [show (putLink l' b).runBelow = .inr e from at']
    refine ⟨a', ma, seat, sn, dig.mono gr, ag, n, td, by simp [kp], fun _ => ?_⟩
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
abbrev waveLink (l : Link G) (n : ℕ) (dg ts : Bytes) (short : Bool) : Link G :=
  { l with runBelow := .inr n, digest := dg, start := l.n, attempts := ts.tail.length, live := 0, picks := if short then ts.tail else [], fast := short }
theorem opened_facts (i : Inv k g s σ) (m : l ∈ s.links) {e} (ha : l.runBelow = .inr e) (t0 : l.attempts = 0) {ts msg dg : Bytes} {n} {short : Bool}
    (len : ts.tail.length ∈ Icc 1 32) (ct : ts = counted (ts.tail.map (·.val))) (hd : Hashed σ "sign" [l.digest, ts, msg, [if short then 1 else 2]] dg) :
    ∃ a ∈ (lt σ).runs[e]?, a.party = l.party ∧ a.transcript.task = l.task ∧ Tidy a.own.2 ∧ (passAt l.task ≤ l.n ∧ l.task.slots = 0) ∧ a.transcript.past.length = l.n ∧
      ((∃ p, a.result = some (some p)) → l.task.receivers = ∅) ∧ Snap σ (waveLink l n dg ts short) ∧ Agreed σ (waveLink l n dg ts short) ∧
      (l.task.receivers = ∅ → Digests g s σ (waveLink l n dg ts short) ⟨l.task, { request := (ts.tail.map (·.val), msg), fast := short } :: a.transcript.past⟩) ∧
      (∀ x ∈ s.links, x.runBelow = .inr e → x.fast = false) ∧ ∀ x ∈ s.links, x.runBelow ≠ .inr (lt σ).runs.length := by
  have R := (i.2 l m).2; simp only [ha, Sum.elim_inr] at R
  obtain ⟨a, ma, b1, b2, ⟨c1, c2, nb, ch⟩, b4, b5, b6, b7, -⟩ := R
  have ne : ts.tail ≠ [] := fun u => by simp [u] at len
  refine ⟨a, ma, b1, c1, b6, b5, by rw [(chain_len ch).1, if_pos t0], fun p => (b7 p).2.1,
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
    Inv k g s σ₂ ∧ ∀ b, y = .sent b → let l' := waveLink l (lt σ).runs.length dg ts false
      Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'] } σ₂ fun _ => Inv k g := by
  obtain ⟨a, ma, b1, c1, b6, b5, pl, nw, sn, ag, dig, long, new⟩ := opened_facts (n := (lt σ).runs.length) (short := false) i m ha t0 len ct hd
  have M := sn.here i.1
  have mv : Moves g (.move (.online (.sign e (ts.tail.map (·.val)) msg))) σ.1.1 y σ₂.1.1 := d.1.2
  have tok : l.task.Ok ∧ l.task.slots = 0 := ⟨M.1, b5.2⟩
  have seat : l.party ∈ l.task.parties ∪ l.task.receivers := (mem_sdiff.1 M.2).1
  have ready : (∃ p, a.result = some (some p)) → l.task.receivers = ∅ ∧ a.transcript.past.length = l.n ∧ passAt l.task ≤ l.n := fun p => ⟨nw p, pl, b5.1⟩
  have lm : ts.tail.length = (ts.tail.map (·.val)).length := (List.length_map _).symm
  have W := fa.wave G g (waveLink l (lt σ).runs.length dg ts false) e a (ts.tail.map (·.val)) msg σ.1.1 y σ₂.1.1 ok.1 tok seat ma b1 c1 b6
    ready rfl lm rfl ⟨rfl, rfl⟩
  obtain ⟨w1, ⟨-, w2⟩, w3, w4, w5, w6⟩ := W mv
  obtain ⟨i₂, h₂⟩ := inv_waved (σ' := σ₂) i d.1.1 ma (note_wave d trivial trivial (.inl ⟨_, _, _, rfl⟩))
    (fun y m => .inl (note_pads d rfl ▸ m)) long (fun _ _ => by unfold lt; rw [w2]) w1 w3 w4 w5
  refine ⟨i₂, ?_⟩
  rintro b rfl l'
  obtain ⟨ne, kp, tg, a', ma', e1, e2, e3, e4, e5⟩ := w6 b rfl
  have tr : l'.attempts ≠ 0 := by have := (mem_Icc.1 len).1; show ts.tail.length ≠ 0; omega
  exact ok_wavePut (l' := l') (a' := a') i₂ m rfl rfl new tr b5 (sn.mono h₂) (ag.mono i.1 h₂ sn)
    (by rw [e2]; exact (dig (nw kp)).mono h₂) ma' e1 e3 e4 (by show WaitsLate _ _ _ ∧ _; rw [e2]; exact ⟨e5, tg⟩) (Nat.zero_le _)
theorem short_after (fa : Facts) (ok : k.Ok) (x : ¬ Excused σ) {σ₂ : Mach G} (i : Inv k g s σ) (m : l ∈ s.links) {e} (ha : l.runBelow = .inr e)
    (t0 : l.attempts = 0) {ts msg dg : Bytes} (len : ts.tail.length ∈ Icc 1 32) (ct : ts = counted (ts.tail.map (·.val)))
    (hd : Hashed σ "sign" [l.digest, ts, msg, [1]] dg) {y : Response G}
    (d : Does k g (.fastSign (waveLink l (lt σ).runs.length dg ts true) e (ts.tail.map (·.val)) msg) σ y σ₂) :
    Inv k g s σ₂ ∧ ∀ b, y = .sent b → let l' := waveLink l (lt σ).runs.length dg ts true
      Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'] } σ₂ fun _ => Inv k g := by
  obtain ⟨a, ma, b1, c1, b6, b5, pl, nw, sn, ag, dig, long, new⟩ := opened_facts (n := (lt σ).runs.length) (short := true) i m ha t0 len ct hd
  have tr : (waveLink l (lt σ).runs.length dg ts true).attempts ≠ 0 := by have := (mem_Icc.1 len).1; show ts.tail.length ≠ 0; omega
  have kn (u : l.party ∈ l.task.signers) : l.task.receivers = ∅ := by revert u; cases l.task <;> simp [Task.signers, Task.receivers]
  have pc (u : l.party ∈ l.task.signers) := fa.padsCalm G k g s σ ok i.1 x _ _ sn (dig (kn u)) ag tr b5.2
  have n := note_wave d (fun u => (pc u).1 u) ⟨a, ma, b1, c1, fun u => (pc u).2⟩ (.inr ⟨_, _, _, _, rfl⟩)
  obtain ⟨v, mv⟩ := d.1.2
  obtain ⟨w1, -, w3, w4, w5, w2, w6⟩ := fa.brief G g e a _ msg v σ.1.1 y σ₂.1.1 ma mv
  obtain ⟨i₂, h₂⟩ := inv_waved (σ' := σ₂) i d.1.1 ma n (fun y m => by
      rw [d.2] at m
      simp only [Watch.note, shortOf, List.mem_append, Option.mem_toList, Option.bind_eq_some_iff, Option.filter_eq_some_iff,
        Option.some.injEq, Option.map_eq_some_iff, nextDg, decide_eq_true_eq] at m
      refine m.symm.imp_right ?_
      rintro ⟨_, ⟨rfl, u⟩, _, ⟨a', ma', rfl⟩, rfl⟩
      cases ma.symm.trans ma'
      exact ⟨sn, c1 ▸ dig (kn u), ag, tr, b5.2⟩) long w2 w1 w3 w4 w5
  refine ⟨i₂, ?_⟩
  rintro b rfl l'
  obtain ⟨⟨kp, ke⟩, a', ma', e1, e2, e3, e4, e5⟩ := w6 b rfl
  exact ok_wavePut (l' := l') (a' := a') i₂ m rfl rfl new tr b5 (sn.mono h₂) (ag.mono i.1 h₂ sn)
    (by rw [e2, c1]; exact (dig (nw kp)).mono h₂) ma' (e1.trans b1) (e3 ▸ b6) e4 ((if_pos rfl).mpr ⟨e5, b1 ▸ c1 ▸ ke⟩)
    ((mem_Icc.1 len).2.trans (by norm_num))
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
  have fin {short : Bool} {q : W G (Response G)} {f : Response G → W G Bytes}
      (A : Ok k g q s σ₂ fun y s' σ₃ => s' = s ∧ Inv k g s σ₃ ∧ ∀ b, y = .sent b → let l' := waveLink l (lt σ₂).runs.length dg ts short
        Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'] } σ₃ fun _ => Inv k g)
      (hf : ∀ y, f y = match y with
        | .sent b => set { s with links := s.links ++ [waveLink l (lt σ₂).runs.length dg ts short] } >>= fun _ =>
          (waveLink l (lt σ₂).runs.length dg ts short).put s.links.length (.sent b)
        | _ => failure) : Ok k g (q >>= f) s σ₂ fun _ => Inv k g := by
    refine ok_then A ?_
    rintro y s' σ₃ - ⟨rfl, i₃, next⟩; rw [hf]
    rcases y with _ | b | _ | _
    exacts [ok_fail fun _ => i₃, ok_set (next b rfl), ok_fail fun _ => i₃, ok_fail fun _ => i₃]
  rcases kd with rfl | rfl
  · exact fin (short := true) (ok_mono (ok_does _ (by rintro ⟨_, _, ⟨⟩⟩)) fun y _ _ _ ⟨e₀, d⟩ =>
      ⟨e₀, short_after fa ok x r₂.inv m ha t0 len ct hd d⟩) fun y => by cases y <;> rfl
  · exact fin (short := false) (ok_mono (ok_does _ (by rintro ⟨_, _, ⟨⟩⟩)) fun y _ _ _ ⟨e₀, d⟩ =>
      ⟨e₀, long_after fa ok r₂.inv m ha t0 len ct hd d⟩) fun y => by cases y <;> rfl
end MoulinHelped.Linking.Keep
