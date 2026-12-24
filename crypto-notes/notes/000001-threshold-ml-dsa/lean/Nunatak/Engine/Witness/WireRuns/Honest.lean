import Nunatak.Engine.Witness.WireRuns.Steps
/-! # Two honest signers over bytes

If the relays over the ideal link deliver both runs, the network that carries the bytes delivers them too, with the same
states: at each step the bytes at hand wrap the body that the relay would give. -/
noncomputable section
namespace Nunatak.Engine.Wire.Carried
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery Nunatak.Engine.Wire.Witness
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} (C : Code F M L) (H : (y : Hash) → y.Reply) (Pd : Party → Sid → Pads L)
  [EarlyRule] (G : Ctx F M) (o : (x : Call F M) → Call.Reply F M x)

/-- The two runs of the batch with request `rq` and name `sd`. -/
structure Twin (rq : Request) (sd : Sid) (R : Signer → Run F M) : Prop where
  (me : ∀ i, (R i).me = i) (request : ∀ i, (R i).request = some rq) (sid : ∀ i, (R i).sid = some sd)
/-- Body `b` is due at signer `j`: the other signer sent it after all that `j` took, and took all that `j` sent. -/
structure Due (rq : Request) (gs : Fin 6 → B64) (R : Signer → Run F M) (j : Signer) (b : Body F) : Prop where
  gs : (R (1 - j)).gs = some gs
  sent : (R (1 - j)).st.mine = (R j).st.theirs ++ [b]
  heard : (R (1 - j)).st.theirs = (R j).st.mine
  law : Lawful C rq.plan (1 - j) (R j).st.theirs b
/-- The bytes of the body that is due. -/
abbrev dueBytes (rq : Request) (sd : Sid) (gs : Fin 6 → B64) (R : Signer → Run F M) (j : Signer) (b : Body F) : Bytes :=
  sealed C H (linkKey G rq.plan sd) (Pd (rq.plan.roles 0)) (linkAt sd (1 - j) rq.plan gs (R j).st.theirs (R j).st.mine) b

variable {C G} {rq : Request} {sd : Sid} {gs : Fin 6 → B64} {pre : List (Run F M)} {R : Signer → Run F M}
  (new : ∀ r ∈ pre, r.sid ≠ some sd) (honest : ∀ j, ¬ G.c.At rq.plan.roles (roleOf j))
omit [EarlyRule] in
theorem Twin.update (p : Twin rq sd R) (j : Signer) {r : Run F M} (h1 : r.me = (R j).me) (h2 : r.request = (R j).request)
    (h3 : r.sid = (R j).sid) : Twin rq sd (update R j r) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> rcases eq_or_ne i j with rfl | e <;>
    simp only [update_self, update_of_ne, ne_eq, not_false_eq_true, h1, h2, h3, p.me, p.request, p.sid, *]
include new honest
theorem relay_eq (p : Twin rq sd R) {z : RState F M} (hz : z.runs = pair pre R) (j : Signer) (st) :
    G.eng W (.inr (.relay (pre.length + j.val))) (z, st) = match (R (1 - j)).st.mine[(R j).st.theirs.length]? with
      | some b => if (R (1 - j)).gs = (R j).gs then z.takeBody (G.hk W) G.a.2 G.c G.piece (pre.length + j.val) (R j) b st
        else pure (none, (z.failRun (pre.length + j.val) (R j), st))
      | none => pure (none, (z, st)) := by
  refine G.eng_relay W st (hz ▸ pair_get pre R j) (p.request j) (p.sid j) (honest _) ?_
  rw [hz]
  refine pair_find _ _ (fun r hr => by simp [new r hr]) (by simp [p.me, p.sid]) ?_
  simp only [p.me, other_other, decide_eq_true_eq, not_and]
  exact fun e => absurd e.symm (other_ne j)
/-- A relay that is not refused finds equal digests and a run that still takes bodies. -/
theorem relay_ready (p : Twin rq sd R) {j b} (d : Due C rq gs R j b) {z : RState F M} (hz : z.runs = pair pre R) {st n i other}
    {Φ : RState F M × Protocol.State M → Prop}
    (h : On o (fun r => r.1 = true ∧ Φ r.2) ((relays (W := W) n (pre.length + j.val) i other).serve (G.eng W) (z, st))) :
    (R j).gs = some gs ∧ (R j).st.failed = false ∧ (R j).done = false ∧ ∃ m, n = m + 1 ∧
      On o (fun x => ∃ y ∈ x.1, if y.2 ∧ other then Φ x.2 else On o (fun r => r.1 = true ∧ Φ r.2)
        ((relays (W := W) m i (pre.length + j.val) y.2).serve (G.eng W) x.2))
        (z.takeBody (G.hk W) G.a.2 G.c G.piece (pre.length + j.val) (R j) b st) := by
  rcases n with _ | m
  · exact nomatch h.1
  rw [relays, serve_seq, Net.ask, serve_call, relay_eq new honest p hz, d.sent, List.getElem?_concat_length] at h
  dsimp only at h
  split at h
  swap; · exact nomatch h.1
  next e =>
  by_cases live : (R j).st.part.isSome ∧ (R j).st.failed = false ∧ (R j).done = false
  swap; · rw [takeBody_dead G live] at h; exact nomatch h.1
  refine ⟨e ▸ d.gs, live.2.1, live.2.2, m, rfl, on_mono o ((on_bind o).1 h) ?_⟩
  rintro ⟨_ | ⟨out, done⟩, u⟩ hx
  · exact nomatch hx.1
  refine ⟨_, rfl, ?_⟩
  dsimp only at hx ⊢
  split <;> rename_i q
  · rw [if_pos q] at hx; exact hx.2
  · rwa [if_neg q] at hx
omit new honest [EarlyRule] in
theorem Due.ends {j b} (_ : Due C rq gs R j b) (short : (R j).st.theirs.length < 1024) :
    Ends (linkAt sd (1 - j) rq.plan gs (R j).st.theirs (R j).st.mine) (linkAt sd j rq.plan gs (R j).st.mine (R j).st.theirs) :=
  ⟨rfl, rfl, (other_other j).symm, rfl, rfl, rfl, short⟩
/-- **The bytes follow the relays.** -/
theorem on_carries (ok : rq.plan.Ok) {Φ : RState F M × Protocol.State M → Prop} (n : ℕ) :
    ∀ {R : Signer → Run F M} {j b z st other} {f : Prop}, Twin rq sd R → Due C rq gs R j b → z.runs = pair pre R →
    (R j).st.theirs.length + (R j).st.mine.length + 2 * n ≤ 1000 →
    On o (fun r => r.1 = true ∧ Φ r.2)
      ((relays (W := W) n (pre.length + j.val) (pre.length + (1 - j).val) other).serve (G.eng W) (z, st)) →
    On o (fun r => r.1 = true ∧ Φ r.2.1 ∧ (r.2.2 → f))
      ((carries n (pre.length + j.val) (pre.length + (1 - j).val) other (some (dueBytes C H Pd G rq sd gs R j b))).serve
        (realHost W C H Pd G) ((z, st), f)) := by
  induction n with
  | zero => exact fun _ _ _ _ h => nomatch h.1
  | succ n ih =>
    intro R j b z st other f p d hz len h
    obtain ⟨hgs, hf, hd, m, e, h⟩ := relay_ready o new honest p d hz h
    obtain rfl : n = m := by omega
    have pl (i) : (R i).plan = rq.plan := (request_plan (p.request i)).symm
    have was : Sent z (linkAt sd j rq.plan gs (R j).st.mine (R j).st.theirs) b :=
      ⟨R (1 - j), by rw [hz, pair_mem]; exact .inr ⟨_, rfl⟩, _, view_of (p.sid _) d.gs, rfl, p.me _, rfl, by simp [d.sent]⟩
    rw [carries, serve_seq, ask, serve_call, host_bytes C H Pd G (hz ▸ pair_get pre R j) (p.sid j) hgs hf hd]
    simp only [pl, p.me, opened_sealed (d.ends (by omega)) d.law, bind_assoc, bind_map_left]
    refine on_seq o (on_and o h (on_took G o C b st (p.request j) (p.sid j) ok)) ?_
    rintro ⟨_, z', st'⟩ ⟨⟨⟨seen, done⟩, rfl, go⟩, t⟩
    obtain ⟨r', out, e₁, t, e₂⟩ := t _ rfl
    rw [hz, pair_set] at e₁
    have p' := p.update j t.me t.request t.sid
    dsimp only at go e₁ e₂ ⊢
    rw [answer_eq C H Pd G (r := r') (by rw [e₁, pair_get, update_self]) (t.sid.trans (p.sid j)) (t.gs.trans hgs) t.mine
      (by rw [e₂, Option.isSome_map]), pure_bind]
    dsimp only
    split at go <;> rename_i q
    · rw [if_pos q]; exact ⟨rfl, go, fun x => x.elim id fun x => absurd was x.2⟩
    rw [if_neg q]
    have u₁ : update R j r' (1 - (1 - j)) = r' := by rw [other_other, update_self]
    have u₂ : update R j r' (1 - j) = R (1 - j) := update_of_ne (other_ne j) ..
    rcases out with _ | b'
    · rcases n with _ | n
      · exact nomatch go.1
      rw [relays, serve_seq, Net.ask, serve_call, relay_eq new honest p' e₁, u₁, u₂, t.mine, d.heard] at go
      simp only [Option.toList_none, List.append_nil, List.getElem?_eq_none le_rfl] at go
      exact nomatch go.1
    have d' : Due C rq gs (update R j r') (1 - j) b' :=
      ⟨by rw [u₁, t.gs, hgs], by rw [u₁, u₂, t.mine, d.heard]; rfl, by rw [u₁, u₂, t.theirs, d.sent],
        by rw [u₂, other_other, d.heard]; have := t.law b' rfl; rwa [pl, p.me] at this⟩
    have := ih (f := f ∨ (¬ G.c.At rq.plan.roles (roleOf (1 - j)) ∧ ¬ Sent z (linkAt sd j rq.plan gs (R j).st.mine (R j).st.theirs) b))
      p' d' e₁ (by rw [u₂, d.sent, d.heard, List.length_append, List.length_singleton]; omega) (by rwa [other_other])
    rw [dueBytes, other_other, u₂, d.sent, d.heard] at this
    rw [Option.map_some, t.plan, t.me, t.theirs, pl, p.me]
    exact on_mono o this fun r hr => ⟨hr.1, hr.2.1, fun x => (hr.2.2 x).elim id fun x => absurd was x.2⟩

/-! ## A change at any count -/
omit new honest [EarlyRule] in
theorem take_flag (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) : ∀ y ∈ (ev o (I.take P st b)).1,
    (y.2 = true ↔ (ev o (I.take P st b)).2.delivered) ∧ (ev o (I.take P st b)).2.failed = st.failed := by
  unfold Inputs.take
  simp only [ev_bind, ev_ite, ev_pure, ev_send]
  split_ifs
  exacts [fun _ e => Option.some.inj e ▸ ⟨decide_eq_true_iff, rfl⟩, fun _ e => (nomatch e),
    fun _ e => Option.some.inj e ▸ ⟨decide_eq_true_iff, rfl⟩, fun _ e => nomatch e]
omit new honest in
/-- A run that answers that it is delivered is marked so, and nothing joins signing at any other answer. -/
theorem on_flag {z : RState F M} {i r} (b st) (hi : i < z.runs.length) (hrq : r.request = some rq) (hsd : r.sid = some sd) :
    On o (fun x => ∀ y ∈ x.1, (y.2 = true → ∀ r' ∈ x.2.1.runs[i]?, r'.done = true) ∧
      (y.2 = false → x.2.1.settled = z.settled ∧ x.2.2 = st)) (z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st) := by
  by_cases live : r.st.part.isSome ∧ r.st.failed = false ∧ r.done = false
  swap
  · rw [takeBody_dead G live]; exact fun _ e => nomatch e
  obtain ⟨hP, hf, hd⟩ := live
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hP
  refine on_mono o (G.on_takeBody W o b st hrq hsd hP hf hd) fun x e y hy => ?_
  have t := take_flag o (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)) P r.st b
  generalize ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).take P r.st b) = res at e t
  have e₁ : x.1.map (·.2) = _ := (congrArg (·.1) e).trans (Ctx.after_fst ..)
  rw [show x.1 = some y from hy] at e₁
  obtain ⟨out, e₂, e₃⟩ := Option.map_eq_some_iff.1 e₁.symm
  obtain ⟨t₁, t₂⟩ := t out e₂
  refine ⟨fun q r' hr => ?_, fun q => ?_⟩
  · rw [show x.2.1.runs = _ from (congrArg (·.2.1.runs) e).trans (G.after_runs ..), List.getElem?_set_self hi] at hr
    rw [← Option.some.inj hr]
    exact decide_eq_true ⟨t₁.1 (e₃.trans q), by simp [t₂, hf]⟩
  · rw [G.after_go z i r rq sd P b res st e₂ fun g => Bool.noConfusion ((t₁.2 g).symm.trans (e₃.trans q))] at e
    rw [show x.2 = _ from congrArg (·.2) e]
    exact ⟨(G.marked_keeps ..).settled, rfl⟩
omit new honest in
theorem takeBody_path {z : RState F M} {i r b st P} (hrq : r.request = some rq) (hsd : r.sid = some sd)
    (h : On o P (z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st)) : ∃ x, P x := by
  by_cases live : r.st.part.isSome ∧ r.st.failed = false ∧ r.done = false
  swap
  · rw [takeBody_dead G live] at h; exact ⟨_, h⟩
  obtain ⟨hP, hf, hd⟩ := live
  obtain ⟨x, hP⟩ := Option.isSome_iff_exists.1 hP
  unfold RState.takeBody at h
  simp only [hrq, hsd, hP, hf, hd, Bool.false_eq_true, not_false_eq_true, and_self, if_true, Ctx.seedsZ_eq, pure_bind] at h
  replace h := (G.on_run W o (noDraw_take _ _ _ _) st _).1 h
  generalize ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).take x r.st b) = res at h
  obtain ⟨_ | out, st'⟩ := res
  · exact ⟨_, h⟩
  · dsimp only at h
    split_ifs at h <;> exact ⟨_, h⟩
variable {Φ : RState F M × Protocol.State M → Prop} {N : ℕ} in
theorem relay_done (p : Twin rq sd R) {z : RState F M} (hz : z.runs = pair pre R) {j : Signer} (hd : (R j).done = true) {st n i other}
    (h : On o (fun r => r.1 = true ∧ Φ r.2) ((relays (W := W) n (pre.length + j.val) i other).serve (G.eng W) (z, st))) : False := by
  rcases n with _ | m
  · exact nomatch h.1
  rw [relays, serve_seq, Net.ask, serve_call, relay_eq new honest p hz] at h
  split at h
  · split at h
    · rw [takeBody_dead G (by simp [hd])] at h; exact nomatch h.1
    · exact nomatch h.1
  · exact nomatch h.1
section Changed
variable (ok : rq.plan.Ok) {Φ : RState F M × Protocol.State M → Prop} {N : ℕ}
  (count : ∀ u, Φ u → ∀ (R : Signer → Run F M) j, u.1.runs = pair pre R → (R j).st.theirs.length + (R (1 - j)).st.theirs.length = N)
include ok count
/-- Once one run is delivered, the next delivery is the last. -/
theorem last_of_done (p : Twin rq sd R) {j b} (d : Due C rq gs R j b) {z : RState F M} (hz : z.runs = pair pre R)
    (hd : (R (1 - j)).done = true) {st n} (h : On o (fun r => r.1 = true ∧ Φ r.2)
      ((relays (W := W) n (pre.length + j.val) (pre.length + (1 - j).val) true).serve (G.eng W) (z, st))) :
    (R j).st.theirs.length + (R (1 - j)).st.theirs.length + 1 = N := by
  obtain ⟨-, -, -, m, -, h⟩ := relay_ready o new honest p d hz h
  obtain ⟨⟨_, z', st'⟩, ⟨y, rfl, go⟩, t⟩ := takeBody_path o (p.request j) (p.sid j)
    (on_and o h (on_took G o C b st (p.request j) (p.sid j) ok))
  obtain ⟨r', out, e₁, t, -⟩ := t _ rfl
  rw [hz, pair_set] at e₁
  split at go
  · have := count _ go _ j e₁
    rw [update_self, update_of_ne (other_ne j), t.theirs, List.length_append, List.length_singleton] at this
    omega
  · exact (relay_done o new honest (p.update j t.me t.request t.sid) e₁ (by rwa [update_of_ne (other_ne j)]) go).elim
/-- **A changed MAC is refused at any count.** -/
theorem on_changed (small : N ≤ 1000) {d : Tag} (hd' : d ≠ 0) (k : ℕ) :
    ∀ {R : Signer → Run F M} {j b z st other n m} {f : Prop}, Twin rq sd R → Due C rq gs R j b → z.runs = pair pre R →
    (R j).st.theirs.length + (R (1 - j)).st.theirs.length = m → (R (1 - j)).st.theirs.length + j.val = (R j).st.theirs.length + 1 →
    m + k < N → On o (fun r => r.1 = true ∧ Φ r.2)
      ((relays (W := W) n (pre.length + j.val) (pre.length + (1 - j).val) other).serve (G.eng W) (z, st)) →
    On o (fun r => r.1 = false ∧ (∃ R' : Signer → Run F M, r.2.1.1.runs = pair pre R' ∧ ∀ i : Signer, (m + k + i.val) % 2 = 1 →
        (R' i).st.failed = true ∧ (R' i).done = false ∧ (R' i).st.theirs.length = (m + k) / 2) ∧
        (m + k + 1 < N → r.2.1.1.settled = z.settled ∧ r.2.1.2 = st))
      ((changedAt (shiftMac d) k (pre.length + j.val) (pre.length + (1 - j).val) (some (dueBytes C H Pd G rq sd gs R j b))).serve
        (realHost W C H Pd G) ((z, st), f)) := by
  induction k with
  | zero =>
    intro R j b z st other n m f p d hz e₁ e₂ lt h
    obtain ⟨hgs, hf, hd, -⟩ := relay_ready o new honest p d hz h
    have := j.isLt
    rw [changedAt, serve_map, ask, serve_call, host_bytes C H Pd G (hz ▸ pair_get pre R j) (p.sid j) hgs hf hd]
    simp only [← request_plan (p.request j), p.me, opened_shifted (d.ends (by omega)) d.law hd', map_pure]
    have k : (z.failRun (pre.length + j.val) (R j)).runs = pair pre (update R j { R j with st := { (R j).st with failed := true } }) ∧
        (z.failRun (pre.length + j.val) (R j)).settled = z.settled := by
      rw [← pair_set, ← hz, RState.failRun]
      split <;> exact ⟨rfl, rfl⟩
    refine ⟨rfl, ⟨_, k.1, fun i hi => ?_⟩, fun _ => ⟨k.2, rfl⟩⟩
    obtain rfl : i = j := Fin.ext (by have := i.isLt; omega)
    rw [update_self]
    exact ⟨rfl, hd, show (R i).st.theirs.length = _ by omega⟩
  | succ k ih =>
    intro R j b z st other n m f p d hz c₁ c₂ lt h
    replace h := relay_ready o new honest p d hz h
    obtain ⟨hgs, hf, hd, n, -, h⟩ := h
    have pl (i) : (R i).plan = rq.plan := (request_plan (p.request i)).symm
    have hi : z.runs[pre.length + j.val]? = some (R j) := hz ▸ pair_get pre R j
    rw [changedAt, serve_seq, ask, serve_call, host_bytes C H Pd G hi (p.sid j) hgs hf hd]
    simp only [pl, p.me, opened_sealed (d.ends (by omega)) d.law, bind_assoc, bind_map_left]
    refine on_seq o (on_and o (on_and o h (on_took G o C b st (p.request j) (p.sid j) ok))
      (on_flag o b st (List.getElem?_eq_some_iff.1 hi).1 (p.request j) (p.sid j))) ?_
    rintro ⟨_, z', st'⟩ ⟨⟨⟨⟨seen, done⟩, rfl, go⟩, t⟩, flag⟩
    obtain ⟨r', out, e₁, t, e₂⟩ := t _ rfl
    obtain ⟨f₁, f₂⟩ := flag _ rfl
    rw [hz, pair_set] at e₁
    have p' := p.update j t.me t.request t.sid
    dsimp only at go e₁ e₂ f₁ f₂ ⊢
    rw [answer_eq C H Pd G (r := r') (by rw [e₁, pair_get, update_self]) (t.sid.trans (p.sid j)) (t.gs.trans hgs) t.mine
      (by rw [e₂, Option.isSome_map]), pure_bind]
    have u₁ : update R j r' (1 - (1 - j)) = r' := by rw [other_other, update_self]
    have u₂ : update R j r' (1 - j) = R (1 - j) := update_of_ne (other_ne j) ..
    have len : r'.st.theirs.length = (R j).st.theirs.length + 1 := by rw [t.theirs, List.length_append, List.length_singleton]
    split at go
    · have := count _ go _ j e₁
      rw [update_self, u₂] at this
      omega
    rcases out with _ | b'
    · rcases n with _ | n
      · exact nomatch go.1
      rw [relays, serve_seq, Net.ask, serve_call, relay_eq new honest p' e₁, u₁, u₂, t.mine, d.heard] at go
      simp only [Option.toList_none, List.append_nil, List.getElem?_eq_none le_rfl] at go
      exact nomatch go.1
    have d' : Due C rq gs (update R j r') (1 - j) b' :=
      ⟨by rw [u₁, t.gs, hgs], by rw [u₁, u₂, t.mine, d.heard]; rfl, by rw [u₁, u₂, t.theirs, d.sent],
        by rw [u₂, other_other, d.heard]; have := t.law b' rfl; rwa [pl, p.me] at this⟩
    have side : (1 - j).val + j.val = 1 := by rcases signer_cases j with rfl | rfl <;> rfl
    have go' : On o (fun r => r.1 = true ∧ Φ r.2) ((relays (W := W) n (pre.length + (1 - j).val) (pre.length + (1 - (1 - j)).val)
        done).serve (G.eng W) (z', st')) := by rwa [other_other]
    have := ih (m := m + 1)
      (f := f ∨ (¬ G.c.At rq.plan.roles (roleOf (1 - j)) ∧ ¬ Sent z (linkAt sd j rq.plan gs (R j).st.mine (R j).st.theirs) b))
      p' d' e₁ (by rw [u₁, u₂]; omega) (by rw [u₁, u₂]; omega) (by omega) go'
    rw [dueBytes, other_other, u₂, d.sent, d.heard, show m + 1 + k = m + (k + 1) by omega] at this
    rw [Option.map_some, t.plan, t.me, t.theirs, pl, p.me]
    refine on_mono o this fun r hr => ⟨hr.1, hr.2.1, fun q => ?_⟩
    cases done
    · exact ⟨(hr.2.2 q).1.trans (f₂ rfl).1, (hr.2.2 q).2.trans (f₂ rfl).2⟩
    · have := last_of_done o new honest ok count p' d' e₁ (by rw [u₁]; exact f₁ rfl r' (by rw [e₁, pair_get, update_self]; rfl)) go'
      rw [u₁, u₂] at this
      omega
end Changed
omit new honest

/-! ## The first steps and the parts -/
omit [EarlyRule] in
theorem schedule_eq (deal : Dealing W F M) (plan : Plan) (base : ℕ) : Delivery.schedule deal plan base =
    head deal plan base >>= fun x => x.elim (pure none) fun y => afterDeal base y.1 y.2.1 y.2.2 := by
  unfold Delivery.schedule head
  rw [bind_assoc]
  refine bind_congr' _ ?_
  rintro (_ | n₁); · rfl
  dsimp only; rw [bind_assoc]
  refine bind_congr' _ ?_
  rintro (_ | ⟨n₂, t₂⟩); · rfl
  dsimp only; rw [bind_assoc]
  refine bind_congr' _ ?_
  rintro (_ | t₁); · rfl
  dsimp only; rw [bind_assoc]
  refine bind_congr' _ fun sd => ?_
  rw [bind_map_left]
  refine bind_congr' _ ?_
  rintro (_ | ⟨one, two⟩) <;> rfl
omit [EarlyRule] in
theorem aloof_head {deal : Dealing W F M} (h : ∀ rq sd t t', Aloof (deal rq sd t t')) (plan : Plan) (base : ℕ) :
    Aloof (head deal plan base) := by
  refine aloof_bind (aloof_ask rfl) ?_
  rintro (_ | n₁); · trivial
  refine aloof_bind (aloof_ask rfl) ?_
  rintro (_ | ⟨n₂, t₂⟩); · trivial
  refine aloof_bind (aloof_ask rfl) ?_
  rintro (_ | t₁); · trivial
  exact aloof_bind (aloof_hash _) fun _ => aloof_map _ (h ..)
/-- The way to the dealer's message touches no link, and leaves the runs and signing as they were. -/
def Leaving (G : Ctx F M) (W : World) (deal : Dealing W F M) : Prop := ∀ rq sd t t', Aloof (deal rq sd t t') ∧ ∀ z st,
  On o (fun r => r.2.2 = st ∧ r.2.1.runs = z.runs ∧ r.2.1.settled = z.settled) ((deal rq sd t t').serve (G.eng W) (z, st))
theorem leaving_dealing (c A piece Fpr key roles) : Leaving o G W (dealing c A piece Fpr key roles) := by
  intro rq sd t t'
  unfold dealing
  split
  · exact ⟨aloof_map _ (aloof_hash _), fun z st => by
      rw [ownDealer, serve_map, on_map]
      exact on_mono o (Ctx.on_hash_any o W _ z st) fun r h => ⟨h.1, h.2.1, h.2.2.settled⟩⟩
  refine ⟨aloof_ask rfl, fun z st => ?_⟩
  have k (sd) : (G.kn rq sd (z.named rq sd)).runs = z.runs ∧ (G.kn rq sd (z.named rq sd)).settled = z.settled :=
    ⟨named_runs .., named_settled ..⟩
  rw [askDealer, Net.ask, serve_call]
  simp only [engine, Ctx.seedsZ_eq, pure_bind]
  refine on_ite o (fun _ => (on_bind o).2 ((on_map o).2 ((on_call o).2 (on_ite o (fun _ => ?_) fun _ => ⟨rfl, k _⟩))))
    fun _ => ⟨rfl, rfl, rfl⟩
  rw [Ctx.run_eq, bind_map_left]
  exact on_seq o (on_true o _) fun _ _ => ⟨rfl, k _⟩
theorem on_head {deal : Dealing W F M} (hd : Leaving o G W deal) {plan : Plan} {z : RState F M} (st : Protocol.State M)
    (hh : ∀ j, ¬ G.c.At plan.roles (roleOf j)) (t : ∀ j, z.takes (plan.roles (roleOf j)) plan) :
    On o (fun r => r.2.2 = st ∧ r.2.1.settled = z.settled ∧ ∀ y ∈ r.1, y.1.plan = plan ∧ y.2.1 = o (.sid y.1) ∧ ∃ R, r.2.1.runs = pair z.runs R ∧
      Twin y.1 y.2.1 R ∧ ∀ j, (R j).st = blank) ((head deal plan z.runs.length).serve (G.eng W) (z, st)) := by
  unfold head
  rw [serve_seq, Net.ask, serve_call, G.eng_start W st (hh 0) (t 0), bind_map_left]
  intro n₁
  have t' : (Ctx.zOne z ⟨plan, n₁, 0⟩).takes (plan.roles 2) plan := by
    have k := Ctx.zOne_keeps z ⟨plan, n₁, 0⟩
    unfold RState.takes
    rw [k.kept, k.dropped]
    exact t 1
  refine (congrArg (On o _) (serve_seq ..)).mpr ?_
  rw [Net.ask, serve_call]
  refine (congrArg (fun x => On o _ (x >>= _)) (G.eng_join W st n₁ (hh 1) t')).mpr fun n₂ => ?_
  refine (on_bind o).2 ((on_map o).2 ((on_call o).2 ?_))
  have hi : (G.zTwo z ⟨plan, n₁, n₂⟩ (o (.sid ⟨plan, n₁, n₂⟩))).runs[z.runs.length]? = some (Ctx.runOne z plan n₁) := by
    simp [Ctx.zTwo_runs]
  refine (congrArg (On o _) (serve_seq ..)).mpr ?_
  rw [Net.ask, serve_call]
  refine (congrArg (fun x => On o _ (x >>= _)) (G.eng_adopt W st n₂ hi rfl rfl)).mpr ?_
  refine (on_bind o).2 ((on_map o).2 ((on_call o).2 ?_))
  refine (congrArg (On o _) (serve_seq ..)).mpr ?_
  rw [Net.hash, ask', via_call, serve_call, Ctx.eng_call, on_bind, on_map, on_call, serve_map, on_map]
  refine on_mono o ((hd _ _ _ _).2 (G.zHead z ⟨plan, n₁, n₂⟩ (o (.sid ⟨plan, n₁, n₂⟩)) _ _) st) fun r ⟨e₁, e₂, e₃⟩ =>
    ⟨e₁, e₃.trans (G.zHead_keeps ..).settled, fun y hy => ?_⟩
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 hy
  let e : Ex F M := ⟨G.a.2, ⟨plan, n₁, n₂⟩, o (.sid ⟨plan, n₁, n₂⟩), G.seeds ⟨plan, n₁, n₂⟩ 0, keptOf z plan, fun _ => .inl 0⟩
  exact ⟨rfl, rfl, _, e₂.trans (G.zHead_runs z e rfl), ⟨fun _ => rfl, fun _ => e.run_request .., fun _ => rfl⟩, fun _ => rfl⟩

/-- The schedule over bytes from the dealer's message on. -/
def afterBytes (tail : Option Bytes → ByteNet W F M Bool) (base : ℕ) (rq : Request) (sd : Sid) (m : Message F M) :
    ByteNet W F M (Option (Request × Sid × Bool)) := do
  let first ← ask (.part base (.inl m.1.1) m.1.2)
  let _ ← ask (.part (base + 1) (.inr m.2.1) m.2.2)
  let ok ← tail (first.bind (·.1))
  pure (some (rq, sd, ok))
omit [EarlyRule] in
theorem bytes_eq (tail) (deal : Dealing W F M) (plan : Plan) (base : ℕ) : scheduleWith tail deal plan base =
    pass (head deal plan base) >>= fun x => x.elim (pure none) fun y => afterBytes tail base y.1 y.2.1 y.2.2 := by
  refine bind_congr' _ ?_
  rintro (_ | ⟨rq, sd, one, two⟩) <;> rfl
theorem host_part (i x mac) (u : RState F M × Protocol.State M) (f : Prop) :
    realHost W C H Pd G (.inr (.part i x mac)) (u, f) = G.eng W (.inr (.part i x mac)) u >>= fun y => (fun u => (u.1, (u.2, f))) <$>
      answer C (G.hk W) (fun y => pure (H y)) (fun p nm i j => pure (Pd p nm i j)) i y.1 y.2 := rfl
omit [EarlyRule] in
theorem answer_quiet {Q σ : Type} {R : Q → Type} {h : Hook F M W Q R σ} {hash pad i} {y : Option (Option (Body F) × Bool)}
    (e : y.bind (·.1) = none) (u) : answer C h hash pad i y u = pure (y.map fun o => (none, o.2), u) := by
  rcases y with _ | ⟨_ | _, _⟩
  exacts [rfl, rfl, nomatch e]
/-- Run `r'` is the blank run `r` after its part came, with the answer `y`. -/
structure Parted (C : Code F M L) (see : Body F → Body F) (r r' : Run F M) (y : Option (Option (Body F) × Bool)) : Prop where
  (me : r'.me = r.me) (plan : r'.plan = r.plan) (request : r'.request = r.request) (sid : r'.sid = r.sid)
  theirs : r'.st.theirs = []
  mine : y = none ∧ r'.st.mine = [] ∨ ∃ (gs : Fin 6 → B64) (out : Option (Body F)), r'.gs = some gs ∧ y = some (out.map see, false) ∧ r'.st.mine = [] ++ out.toList ∧
    (out.isSome ↔ r.me = 0) ∧ ∀ b ∈ out, Lawful C r.plan r.me [] b
theorem on_part (C : Code F M L) {z : RState F M} (st) {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r)
    (hrq : r.request = some rq) (hsd : r.sid = some sd) (bl : r.st = blank) (ok : rq.plan.Ok) (x mac) :
    On o (fun y => y.2.2 = st ∧ y.2.1.settled = z.settled ∧ ∃ r', y.2.1.runs = z.runs.set i r' ∧
      Parted C (fun b => if G.c.At rq.plan.roles (roleOf (1 - r.me)) then b else b.shape) r r' y.1)
      (G.eng W (.inr (.part i x mac)) (z, st)) := by
  obtain ⟨hl, hr⟩ := List.getElem?_eq_some_iff.1 hi
  have k (b : Prop) : ((G.kn rq sd z).slip .part b).settled = z.settled ∧ ((G.kn rq sd z).slip .part b).runs = z.runs :=
    ⟨slip_settled .., slip_runs ..⟩
  have t : r.st.theirs = [] ∧ r.st.mine = [] := by rw [bl]; exact ⟨rfl, rfl⟩
  have law (P st') (e : st'.mine = []) : Lawful C r.plan r.me [] (next o (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)) P st') := by
    have := Layout.leaves_ev o (C.sends (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)) P st' ok)
    rwa [ev_nextBody, show (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).rq.plan = r.plan from request_plan hrq, e] at this
  rcases x with x | x <;> simp only [engine, hi, hrq, hsd, Ctx.seedsZ_eq, pure_bind]
  all_goals
    refine on_ite o (fun _ => (G.on_run W o (noDraw_ask' _) st _).2 (on_ite o (fun _ => ?_) fun _ => ?_)) fun _ =>
      ⟨rfl, rfl, r, by rw [← hr, List.set_getElem_self], rfl, rfl, rfl, rfl, t.1, .inl ⟨rfl, t.2⟩⟩
    swap
    · exact ⟨rfl, (k _).1, _, congrArg (List.set · i _) (k _).2, rfl, rfl, rfl, hsd.symm, t.1, .inl ⟨rfl, t.2⟩⟩
    refine (G.on_run W o (noDraw_digests _ _) st _).2 (on_ite o (fun e => ?_) fun e => ?_)
    · refine (G.on_run W o (noDraw_send _ _ _) st _).2 ?_
      rw [ev_send]
      exact ⟨rfl, (k _).1, _, congrArg (List.set · i _) (k _).2, rfl, rfl, rfl, hsd.symm, t.1, .inr ⟨_, some _, rfl, rfl,
        congrArg (· ++ _) t.2, iff_of_true rfl (Fin.ext e), fun _ q => Option.some.inj q ▸ law _ _ t.2⟩⟩
    · exact ⟨rfl, (k _).1, _, congrArg (List.set · i _) (k _).2, rfl, rfl, rfl, hsd.symm, t.1, .inr ⟨_, none, rfl, rfl,
        t.2, iff_of_false Bool.false_ne_true fun q => e (congrArg Fin.val q), fun _ q => nomatch q⟩⟩
include new honest in
/-- After the parts, `E₁`'s first body is due at `E₂` and its bytes are at hand, if the relays deliver. -/
theorem on_parts (ok : rq.plan.Ok) (p : Twin rq sd R) (bl : ∀ j, (R j).st = blank) {z : RState F M} (hz : z.runs = pair pre R)
    {st f tail m} {Φ : RState F M × Protocol.State M → Prop} {Ψ}
    (h : On o (fun r => r.1 = some (rq, sd, true) ∧ Φ r.2) ((afterDeal (W := W) pre.length rq sd m).serve (G.eng W) (z, st)))
    (go : ∀ R gs b (z' : RState F M), Twin rq sd R → Due C rq gs R 1 b → z'.runs = pair pre R → (R 1).st.theirs = [] →
      (R 1).st.mine = [] → z'.settled = z.settled →
      On o (fun r => r.1 = true ∧ Φ r.2) ((relays (W := W) 43 (pre.length + 1) pre.length false).serve (G.eng W) (z', st)) →
      On o (fun r => Ψ (some (rq, sd, r.1), r.2))
        ((tail (some (dueBytes C H Pd G rq sd gs R 1 b))).serve (realHost W C H Pd G) ((z', st), f))) :
    On o Ψ ((afterBytes tail pre.length rq sd m).serve (realHost W C H Pd G) ((z, st), f)) := by
  have hi : z.runs[pre.length]? = some (R 0) := hz ▸ pair_get pre R 0
  rw [afterDeal, serve_seq, Net.ask, serve_call, on_bind] at h
  rw [afterBytes, serve_seq, ask, serve_call, host_part, bind_assoc]
  refine on_seq o (on_and o h (on_part o C st hi (p.request 0) (p.sid 0) (bl 0) ok _ _)) ?_
  clear h
  rintro ⟨y, z₁, st₁⟩ ⟨h, e, k₁, r₀, r₁, t₀⟩
  obtain rfl : st = st₁ := e.symm
  clear e
  dsimp only at h k₁ r₁ t₀ ⊢
  rw [hz, show pre.length = pre.length + (0 : Signer).val from rfl, pair_set] at r₁
  have hj : z₁.runs[pre.length + 1]? = some (R 1) := by
    rw [r₁]; exact (pair_get pre _ 1).trans (congrArg some (update_of_ne one_ne_zero ..))
  rw [serve_seq, Net.ask, serve_call, on_bind] at h
  have rest (x : Option Bytes) (hx : r₀.st.mine = [] ∨ ∃ gs b, r₀.gs = some gs ∧ r₀.st.mine = [b] ∧ Lawful C rq.plan 0 [] b ∧
      x = some (sealed C H (linkKey G rq.plan sd) (Pd (rq.plan.roles 0)) (linkAt sd 0 rq.plan gs [] []) b)) :
      On o Ψ ((do
        let _ ← ask (.part (pre.length + 1) (.inr m.2.1) m.2.2)
        let ok ← tail x
        pure (some (rq, sd, ok)) : ByteNet W F M _).serve (realHost W C H Pd G) ((z₁, st), f)) := by
    rw [serve_seq, ask, serve_call, host_part, bind_assoc]
    refine on_seq o (on_and o h (on_part o C st hj (p.request 1) (p.sid 1) (bl 1) ok _ _)) ?_
    clear h
    rintro ⟨y, z₂, st₂⟩ ⟨h, e, k₂, r₁', r₂, t₁⟩
    obtain rfl : st = st₂ := e.symm
    clear e
    dsimp only at h k₂ r₂ t₁ ⊢
    rw [r₁, show pre.length + 1 = pre.length + (1 : Signer).val from rfl, pair_set] at r₂
    have p₂ := (p.update 0 t₀.me t₀.request t₀.sid).update 1 (r := r₁') (by rw [update_of_ne one_ne_zero, t₁.me])
      (by rw [update_of_ne one_ne_zero, t₁.request]) (by rw [update_of_ne one_ne_zero, t₁.sid])
    have u₀ : update (update R 0 r₀) 1 r₁' (1 - 1) = r₀ := by rw [sub_self, update_of_ne zero_ne_one, update_self]
    have q : y.bind (·.1) = none ∧ r₁'.st.mine = [] := by
      rcases t₁.mine with ⟨rfl, e⟩ | ⟨_, _ | _, -, rfl, e, e', -⟩
      exacts [⟨rfl, e⟩, ⟨rfl, e⟩, absurd ((p.me 1).symm.trans (e'.1 rfl)) one_ne_zero]
    rw [answer_quiet q.1, map_pure, pure_bind, serve_seq, on_bind]
    rw [serve_seq, on_bind] at h
    replace h : On o (fun r => r.1 = true ∧ Φ r.2)
        ((relays (W := W) 43 (pre.length + 1) pre.length false).serve (G.eng W) (z₂, st)) :=
      on_mono o h fun r hr => ⟨by simpa using hr.1, hr.2⟩
    rcases hx with e | ⟨gs, b, e₁, e₂, law, rfl⟩
    · rw [relays, serve_seq, Net.ask, serve_call] at h
      erw [relay_eq new honest p₂ r₂ 1, u₀, e] at h
      exact nomatch h.1
    have := go _ gs b z₂ p₂ ⟨u₀ ▸ e₁, by rw [u₀, update_self, e₂, t₁.theirs]; rfl, by rw [u₀, update_self, t₀.theirs, q.2],
      by rw [update_self, t₁.theirs]; exact law⟩ r₂ (by rw [update_self, t₁.theirs]) (by rw [update_self, q.2]) (k₂.trans k₁) h
    rw [dueBytes, update_self, t₁.theirs, q.2] at this
    exact this
  have pl : (R 0).plan = rq.plan := (request_plan (p.request 0)).symm
  rcases t₀.mine with ⟨rfl, e⟩ | ⟨gs, out, e₁, rfl, e₂, e₄, law⟩
  · exact rest none (.inl e)
  rw [answer_eq C H Pd G (r := r₀) (by rw [r₁]; exact (pair_get pre _ 0).trans (congrArg some (update_self ..)))
    (t₀.sid.trans (p.sid 0)) e₁ e₂ Option.isSome_map, t₀.me, t₀.plan, t₀.theirs, pl, p.me]
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 (e₄.2 (p.me 0))
  exact rest _ (.inr ⟨gs, b, e₁, e₂, by have := law b rfl; rwa [pl, p.me] at this, rfl⟩)

/-! ## The whole schedule -/
variable (C) {deal : Dealing W F M} (hd : Leaving o G W deal) {plan : Plan} {z : RState F M} {st : Protocol.State M}
  (hh : ∀ j, ¬ G.c.At plan.roles (roleOf j)) (t : ∀ j, z.takes (plan.roles (roleOf j)) plan)
  {Φ : Request → Sid → RState F M × Protocol.State M → Prop}
  (h : On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧ (Unused z sd → ok = true ∧ Φ rq sd r.2))
    ((Delivery.schedule (W := W) deal plan z.runs.length).serve (G.eng W) (z, st)))
include hd hh t h
theorem on_bytes {tail f} {Ψ : Request → Sid → Bool × (RState F M × Protocol.State M) × Prop → Prop}
    (go : ∀ rq sd R gs b (z' : RState F M), rq.plan = plan → Unused z sd → Twin rq sd R → Due C rq gs R 1 b →
      z'.runs = pair z.runs R → (R 1).st.theirs = [] → (R 1).st.mine = [] → z'.settled = z.settled →
      On o (fun r => r.1 = true ∧ Φ rq sd r.2)
        ((relays (W := W) 43 (z.runs.length + 1) z.runs.length false).serve (G.eng W) (z', st)) →
      On o (Ψ rq sd) ((tail (some (dueBytes C H Pd G rq sd gs R 1 b))).serve (realHost W C H Pd G) ((z', st), f))) :
    On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧ sd = o (.sid rq) ∧ (Unused z sd → Ψ rq sd (ok, r.2)))
      ((scheduleWith tail deal plan z.runs.length).serve (realHost W C H Pd G) ((z, st), f)) := by
  rw [schedule_eq, serve_seq, on_bind] at h
  rw [bytes_eq, serve_seq, serve_pass C (aloof_head (fun _ _ _ _ => (hd ..).1) ..), bind_map_left]
  refine on_seq o (on_and o h (on_head o hd st hh t)) ?_
  clear h
  rintro ⟨_ | ⟨rq, sd, m⟩, z₁, st₁⟩ ⟨h, q, k, e⟩
  · obtain ⟨_, _, _, e, -⟩ := h
    cases e
  obtain rfl : st = st₁ := q.symm
  obtain ⟨q, named, R, hz, p, bl⟩ := e _ rfl
  obtain rfl : rq.plan = plan := q
  dsimp only [Option.elim_some] at h hz p k ⊢
  by_cases hu : Unused z sd
  · refine on_parts H Pd o hu.1 hh (t 0).1 p bl hz (Φ := Φ rq sd) (on_mono o (on_and o h (Ctx.on_afterDeal_some o W ..)) ?_)
      fun R gs b z' p d hz e₁ e₂ e₃ h => on_mono o (go rq sd R gs b z' rfl hu p d hz e₁ e₂ (e₃.trans k) h)
        fun r hr => ⟨rq, sd, _, rfl, rfl, named, fun _ => hr⟩
    rintro r ⟨⟨rq', sd', ok, e₁, -, h₁⟩, ok', e₂⟩
    obtain ⟨rfl, rfl, rfl⟩ : rq = rq' ∧ sd = sd' ∧ ok' = ok := by simpa using e₂.symm.trans e₁
    obtain ⟨rfl, h₂⟩ := h₁ hu
    exact ⟨e₁, h₂⟩
  · unfold afterBytes
    simp only [serve_seq]
    exact on_seq o (on_true o _) fun _ _ => on_seq o (on_true o _) fun _ _ => on_seq o (on_true o _) fun r _ =>
      ⟨rq, sd, r.1, rfl, rfl, named, fun h => absurd h hu⟩
/-- **The schedule over bytes delivers** as the schedule over the ideal link does. -/
theorem on_schedule (f : Prop) :
    On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧ sd = o (.sid rq) ∧
        (Unused z sd → ok = true ∧ Φ rq sd r.2.1 ∧ (r.2.2 → f)))
      ((schedule id deal plan z.runs.length).serve (realHost W C H Pd G) ((z, st), f)) :=
  on_bytes C H Pd o hd hh t h (Ψ := fun rq sd r => r.1 = true ∧ Φ rq sd r.2.1 ∧ (r.2.2 → f))
    fun rq _ _ _ _ _ e hu p d hz e₁ e₂ _ h =>
      on_carries H Pd o hu.1 (e ▸ hh) (e ▸ (t 0).1) 43 p d hz (by simp [e₁, e₂]) h
/-- **A changed MAC is refused.** -/
theorem on_shifted {d : Tag} (hd' : d ≠ 0) (f : Prop) :
    On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧ sd = o (.sid rq) ∧ (Unused z sd → ok = false ∧
        (∃ r₀ r₁ : Run F M, r.2.1.1.runs = z.runs ++ [r₀, r₁] ∧ r₁.st.failed = true ∧ r₁.st.theirs = []) ∧
        r.2.1.1.settled = z.settled ∧ r.2.1.2 = st))
      ((schedule (shiftMac d) deal plan z.runs.length).serve (realHost W C H Pd G) ((z, st), f)) := by
  refine on_bytes C H Pd o hd hh t h (Ψ := fun _ _ r => r.1 = false ∧
    (∃ r₀ r₁ : Run F M, r.2.1.1.runs = z.runs ++ [r₀, r₁] ∧ r₁.st.failed = true ∧ r₁.st.theirs = []) ∧
    r.2.1.1.settled = z.settled ∧ r.2.1.2 = st) fun rq sd R gs b z' e hu p due hz e₁ e₂ e₃ h => ?_
  obtain ⟨hgs, hf, hd, -⟩ := relay_ready o hu.1 (e ▸ hh) p due hz h
  rw [Option.map_some, carries, serve_seq, ask, serve_call]
  erw [host_bytes C H Pd G (hz ▸ pair_get z.runs R 1) (p.sid 1) hgs hf hd]
  simp only [← request_plan (p.request 1), p.me, opened_shifted (due.ends (by simp [e₁])) due.law hd', pure_bind]
  rw [RState.failRun, if_pos e₂]
  exact ⟨rfl, ⟨R 0, { R 1 with st := { (R 1).st with failed := true } }, by rw [RState.setRun, hz]; exact (pair_set z.runs R 1 _).trans (by simp [pair]), rfl, e₁⟩, e₃, rfl⟩
/-- **A changed MAC is refused at any count** below the count `N` of the bodies that both runs take. -/
theorem on_later {N : ℕ} (small : N ≤ 1000) (count : ∀ rq sd u, rq.plan = plan → Φ rq sd u → ∃ r₀ r₁ : Run F M,
      u.1.runs = z.runs ++ [r₀, r₁] ∧ r₀.st.theirs.length + r₁.st.theirs.length = N) {d : Tag} (hd' : d ≠ 0) {k : ℕ} (hk : k < N)
    (f : Prop) : On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧ sd = o (.sid rq) ∧ (Unused z sd → ok = false ∧
        (∃ r₀ r₁ : Run F M, r.2.1.1.runs = z.runs ++ [r₀, r₁] ∧ let last := if Even k then r₁ else r₀
          last.st.failed = true ∧ last.done = false ∧ last.st.theirs.length = k / 2) ∧
        (k + 1 < N → r.2.1.1.settled = z.settled ∧ r.2.1.2 = st)))
      ((scheduleWith (changedAt (shiftMac d) k (z.runs.length + 1) z.runs.length) deal plan z.runs.length).serve
        (realHost W C H Pd G) ((z, st), f)) := by
  refine on_bytes C H Pd o hd hh t h (Ψ := fun _ _ r => r.1 = false ∧
    (∃ r₀ r₁ : Run F M, r.2.1.1.runs = z.runs ++ [r₀, r₁] ∧ let last := if Even k then r₁ else r₀
      last.st.failed = true ∧ last.done = false ∧ last.st.theirs.length = k / 2) ∧
    (k + 1 < N → r.2.1.1.settled = z.settled ∧ r.2.1.2 = st)) fun rq sd R gs b z' e hu p due hz e₁ e₂ e₃ h => ?_
  refine on_mono o (on_changed H Pd o hu.1 (e ▸ hh) (e ▸ (t 0).1) (N := N) (fun u hu R j hR => ?_) small hd' k (m := 0) p due hz
    (by rw [due.heard, e₁, e₂]; rfl) (by rw [due.heard, e₁, e₂]; rfl) (by omega) h) ?_
  · obtain ⟨r₀, r₁, q, n⟩ := count rq sd u e hu
    obtain ⟨rfl, rfl⟩ : r₀ = R 0 ∧ r₁ = R 1 := by simpa [pair] using q.symm.trans hR
    rcases signer_cases j with rfl | rfl
    exacts [n, (add_comm ..).trans n]
  rintro r ⟨q₁, ⟨R', q₂, q₃⟩, q₄⟩
  simp only [zero_add] at q₃ q₄
  refine ⟨q₁, ⟨R' 0, R' 1, q₂, ?_⟩, fun q => e₃ ▸ q₄ q⟩
  dsimp only
  split <;> rename_i ev
  · exact q₃ 1 (by have := Nat.even_iff.1 ev; show (k + 1) % 2 = 1; omega)
  · exact q₃ 0 (Nat.not_even_iff.1 ev)
end Nunatak.Engine.Wire.Carried
