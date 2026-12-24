import Nunatak.Engine.Proof.Wire.Link
/-! # Bytes that were not sent fail the MAC

The byte game with random seeds and pads against the game whose receivers give the ideal link's verdict: they part only when a
MAC at an input that nobody has called meets the bytes, which comes with chance `2^-256` at each delivery. -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} {C : Code F M L} {c : Corruption} {keys : Party → PairKey}
  {υ α β : Type} {g : (y : W.Q ⊕ Call F M) → υ → PMF (Two W.R (Call.Reply F M) y × υ)}
  [EarlyRule] {Fw : PairKey → Sid → Record F M L} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}

section Same
omit [EarlyRule]
variable {Rel : α × PadTab L × HashTab × υ → β × PadTab L × HashTab × υ → Prop} {ε : ℝ≥0∞} {TP : PadTab L} {TH : HashTab} {e : υ}
theorem cs_hash {y : Hash} {f : y.Reply → P₂ W F M L α} {f' : y.Reply → P₂ W F M L β}
    (h : ∀ r ∈ (ro Hash.ν y TH).support,
      Coupled Rel 1 ε (lawWith (base L g) (f r.1) (TP, r.2, e)) (lawWith (base L g) (f' r.1) (TP, r.2, e))) :
    Coupled Rel 1 ε (lawWith (base L g) (hash₂ y >>= f) (TP, TH, e)) (lawWith (base L g) (hash₂ y >>= f') (TP, TH, e)) := by
  rw [law_hash, law_hash]; exact coupled_same _ h
theorem cs_pad {p nm i j} {f : (Fin L → Fin 256) → P₂ W F M L α} {f' : (Fin L → Fin 256) → P₂ W F M L β}
    (h : ∀ r ∈ (ro (fun _ => unif (Fin L → Fin 256)) (p, nm, i, j) TP).support,
      Coupled Rel 1 ε (lawWith (base L g) (f r.1) (r.2, TH, e)) (lawWith (base L g) (f' r.1) (r.2, TH, e))) :
    Coupled Rel 1 ε (lawWith (base L g) (pad₂ p nm i j >>= f) (TP, TH, e)) (lawWith (base L g) (pad₂ p nm i j >>= f') (TP, TH, e)) := by
  rw [law_pad, law_pad]; exact coupled_same _ h
end Same
omit [EarlyRule] in
theorem wrap_at {Q : Type} {R : Q → Type} (hash : (y : Hash) → Prog Q R y.Reply) (k pad) {w : View F} {b : Body F} {sd T i m}
    (h1 : w.sid = sd) (h2 : C.transcript w = T) (h3 : w.me = i) (h4 : C.enc w.plan w.me (placeAfter w.mine) b = m) :
    wrap C hash k pad w b = hash (.name sd T) >>= fun nm => hash (.mac k i (T ++ m)) >>= fun t =>
      pad nm i (toIndex w.mine.length) >>= fun P => pure (addPad (m ++ List.ofFn t) P) := by
  subst h1 h2 h3 h4; rfl
/-- The pads of the byte game: calls for the hidden keys, and the PRF's for the others. -/
def padOf (c : Corruption) (Fw : PairKey → Sid → Record F M L) (keys : Party → PairKey) (p : Party) (nm : Sid) (i : Signer)
    (j : Fin 1025) : P₂ W F M L (Fin L → Fin 256) := if hiddenKey c p then pad₂ p nm i j else pure ((Fw (keys p) nm).2 i j)
/-- The hook is the one with random seeds, on the calls below the hosts. -/
structure Lifts (c : Corruption) (Fw : PairKey → Sid → Record F M L) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (keys : Party → PairKey) (h : Hook F M W (Q₂ W F M) (R₂ W F M L) (RandState F M)) : Prop where
  engine : ∀ x u, engine h a.2 c piece x u = eng₂ c Fw a s piece keys x u
  take : ∀ (z : RState F M) i r b st, z.takeBody h a.2 c piece i r b st =
    (z.takeBody (Hook.random W c a s piece (seeds Fw) keys) a.2 c piece i r b st).via lift₂
  src : ∀ p o sd st, h.src p o sd st = ((Hook.random W c a s piece (seeds Fw) keys).src p o sd st).via lift₂
  hidden : ∀ st, h.hiddenKeys st = st.hiddenKeys
variable {h : Hook F M W (Q₂ W F M) (R₂ W F M L) (RandState F M)} {z z' : RState F M} {st st' : RandState F M}
theorem src_honest (lf : Lifts c Fw a s piece keys h) (gd : Good C c (seeds Fw) keys z st) (l : z.slips = []) {i v}
    (hv : vw z i = some v) (nf : ¬ Foe c v) : (∃ sd, h.src (v.plan.roles 0) none v.sid st = pure (sd, st) ∧ sd.exchangeMac = xk st v) ∧
      padOf (W := W) c Fw keys (v.plan.roles 0) = pad₂ (v.plan.roles 0) := by
  have hd := (gd.hidden hv).2 nf
  obtain ⟨sd, e, e'⟩ := (gd.keyAt l hv nf).2.2
  exact ⟨⟨sd, by rw [lf.src]; simp only [Hook.random, if_pos hd, e]; rfl, e'.symm⟩, by funext nm i j; exact if_pos hd⟩
theorem src_foe (lf : Lifts c Fw a s piece keys h) (gd : Good C c (seeds Fw) keys z st) (l : z.slips = []) {i v}
    (hv : vw z i = some v) (foe : Foe c v) : h.src (v.plan.roles 0) none v.sid st = pure ((Fw (keys (v.plan.roles 0)) v.sid).1, st) ∧
      padOf (W := W) c Fw keys (v.plan.roles 0) = foePad Fw keys v ∧ foeKey Fw keys v ∈ z.forgerKeys := by
  have hd : ¬ hiddenKey c (v.plan.roles 0) := fun q => (gd.hidden hv).1 q foe
  exact ⟨by rw [lf.src]; simp only [Hook.random, if_neg hd]; rfl, by funext nm i j; exact if_neg hd, (gd.keyRead l hv).1.2 hd⟩
theorem spoil_eq (gd : Good C c (seeds Fw) keys z st) {i : ℕ} {r : Run F M} {v} (hr : z.runs[i]? = some r) (e : r.view = some v)
    (lv : v.live) (S : Shown) : spoilt (W := W) c Fw a s piece keys i S (z, st) = pure (none, (S, z.failRun i r, st)) := by
  obtain ⟨-, q, -, -, -, -, q'⟩ := view_some e
  have o := (gd.run r (List.mem_of_getElem? hr)).gs
  rw [q] at o; rw [lv] at q'
  have : r.st.part.isSome ∧ ¬ r.st.failed ∧ ¬ r.done := by simp_all
  simp only [spoilt, eng₂, engine, hr, if_pos this]; rfl
omit [EarlyRule] in
theorem Good.request (gd : Good C c (seeds Fw) keys z st) {i : ℕ} {r : Run F M} {v} (hr : z.runs[i]? = some r)
    (e : r.view = some v) : ∃ rq, r.request = some rq ∧ rq.plan = v.plan := by
  obtain ⟨q, -, -, p, -⟩ := view_some e
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ((gd.run r (List.mem_of_getElem? hr)).named (by simp [q]))
  have : r.request.isSome := by simp [Run.request, ho]
  obtain ⟨rq, hq⟩ := Option.isSome_iff_exists.1 this
  exact ⟨rq, hq, (request_plan hq).trans p.symm⟩
theorem body_eq (gd : Good C c (seeds Fw) keys z st) {i : ℕ} {r : Run F M} {v} (hr : z.runs[i]? = some r) (e : r.view = some v)
    (foe : Foe c v) (b : Body F) : eng₂ (W := W) c Fw a s piece keys (.inr (.body i b)) (z, st) =
      (z.takeBody (Hook.random W c a s piece (seeds Fw) keys) a.2 c piece i r b st).via lift₂ := by
  obtain ⟨rq, q, p⟩ := gd.request hr e
  have : c.At rq.plan.roles (roleOf (1 - r.me)) := by rw [p, ← (view_some e).2.2.1]; exact foe
  simp only [eng₂, engine, hr, q, if_pos this]
theorem relay_eq (gd : Good C c (seeds Fw) keys z st) (l : z.slips = []) {i j : ℕ} {r : Run F M} {v v'} (hr : z.runs[i]? = some r)
    (e : r.view = some v) (nf : ¬ Foe c v) (h' : vw z j = some v') (sid : v'.sid = v.sid) (me : v'.me = 1 - v.me)
    (hj : v.theirs.length < v'.mine.length) : eng₂ (W := W) c Fw a s piece keys (.inr (.relay i)) (z, st) =
      if v'.gs = v.gs then (z.takeBody (Hook.random W c a s piece (seeds Fw) keys) a.2 c piece i r v'.mine[v.theirs.length] st).via lift₂
      else pure (none, (z.failRun i r, st)) := by
  obtain ⟨rq, q, p⟩ := gd.request hr e
  obtain ⟨a1, a2, a3, -, -, a6, -⟩ := view_some e
  obtain ⟨r', hr', e'⟩ := vw_some h'
  obtain ⟨b1, b2, b3, -, b5, -⟩ := view_some e'
  have n : ¬ c.At rq.plan.roles (roleOf (1 - r.me)) := by rw [p, ← a3]; exact nf
  have fd : (z.runs.find? fun x => x.me = 1 - r.me ∧ x.sid = some v.sid) = some r' := by
    rcases f : z.runs.find? fun x => x.me = 1 - r.me ∧ x.sid = some v.sid with _ | y
    · exact absurd (by simp [← b3, me, a3, b1, sid]) (List.find?_eq_none.1 f r' (List.mem_of_getElem? hr'))
    · obtain ⟨k, hk⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some f)
      have py := List.find?_some f
      simp only [decide_eq_true_eq] at py
      have := (gd.one l hk hr' py.2 (sid ▸ b1)).2 (by rw [py.1, ← b3, me, a3])
      subst this; rw [hk] at hr'; exact f.trans hr'
  have el : r'.st.mine[r.st.theirs.length]? = some v'.mine[v.theirs.length] := by rw [← b5, ← a6]; simp
  simp only [eng₂, engine, hr, q, a1, if_neg n, fd, el, a2, b2, Option.some.injEq]
  split <;> rfl

/-- The relation of the two games: one state of the engine and one set of tables. -/
def MacInv (C : Code F M L) (c : Corruption) (Fw : PairKey → Sid → Record F M L) (keys : Party → PairKey)
    (x : (U F M × Prop) × PadTab L × HashTab × υ) (x' : (Shown × U F M) × PadTab L × HashTab × υ) : Prop :=
  x.1.1 = x'.1.2 ∧ x.2 = x'.2 ∧ ¬ x.1.2 ∧ Good C c (seeds Fw) keys x.1.1.1 x.1.1.2 ∧ Link C c x.1.1.1 x.1.1.2 x'.1.1 x.2.1 x.2.2.1
def MacRel (C : Code F M L) (c : Corruption) (Fw : PairKey → Sid → Record F M L) (keys : Party → PairKey)
    (r : (α × U F M × Prop) × PadTab L × HashTab × υ) (r' : (α × Shown × U F M) × PadTab L × HashTab × υ) : Prop :=
  Slipped C c Fw keys (r'.1.2, r'.2) ∨ (r.1.1 = r'.1.1 ∧ MacInv C c Fw keys (r.1.2, r.2) (r'.1.2, r'.2))
omit [EarlyRule] in
theorem mac_pure {y : α} {f : Prop} {S : Shown} {TP : PadTab L} {TH : HashTab} {e : υ} (gd : Good C c (seeds Fw) keys z st)
    (nf : ¬ f) (k : z.slips = [] → Link C c z st S TP TH) :
    MacRel C c Fw keys ((y, (z, st), f), TP, TH, e) ((y, S, z, st), TP, TH, e) := by
  by_cases l : z.slips = []
  · exact .inr ⟨rfl, rfl, rfl, nf, gd, k l⟩
  · exact .inl ⟨gd, l⟩
omit [EarlyRule] in
theorem mac_other {y : Hash} {TH : HashTab} {r} (hr : r ∈ (ro Hash.ν y TH).support) {k j x} (e : r.2 (.mac k j x) ≠ none) :
    TH (.mac k j x) ≠ none ∨ .mac k j x = y := by
  by_cases q : Hash.mac k j x = y
  · exact .inr q
  · exact .inl ((ro_facts hr).2.2 _ q ▸ e)
theorem mac_reply (lf : Lifts c Fw a s piece keys h) {i y} {S : Shown} {f : Prop} (nf : ¬ f) (gd : Good C c (seeds Fw) keys z st)
    (stp : Stepped C c (seeds Fw) keys z st z' st' i (Sends y)) {TP : PadTab L} {TH : HashTab} {e : υ} (k : Link C c z st S TP TH) :
    Coupled (MacRel C c Fw keys) 1 0
      (lawWith (base L g) ((fun r => (r.1, (r.2, f))) <$> answer C h hash₂ (padOf c Fw keys) i y (z', st')) (TP, TH, e))
      (lawWith (base L g) (reply C c Fw keys (sendReal C) i S (y, (z', st'))) (TP, TH, e)) := by
  by_cases l : z'.slips = []
  swap
  · refine Coupled.of_forall _ fun r hr _ => .inl ?_
    have := lawWith_leaves (reply_state (sendReal C) i S (y, (z', st'))) _ r hr
    unfold Slipped; rw [this]; exact ⟨stp.good, l⟩
  have quiet : ¬ Sends y → Link C c z' st' S TP TH := fun n =>
    k.quiet gd (stp.iff ⟨n, False.elim⟩) l (.refl _) (.refl _) fun _ _ _ => .inl
  rcases y with _ | ⟨_ | b₀, d⟩
  · exact .pure (mac_pure stp.good nf fun _ => quiet (by simp [Sends]))
  · exact .pure (mac_pure stp.good nf fun _ => quiet (by simp [Sends]))
  have o : Sends (some (some b₀, d)) := ⟨_, _, rfl⟩
  obtain ⟨v', hv', -, ne, -⟩ := stp.moved.new o
  obtain ⟨⟨w, b⟩, e2⟩ : ∃ x, (vw z' i).bind View.last = some x := by
    rw [hv', Option.bind_some, View.last, List.getLast?_eq_some_getLast ne]; exact ⟨_, rfl⟩
  obtain ⟨v'', h'', hn, ln, hb, tk, sid, me, plan, tr, -⟩ := stp.moved.last (C := C) o e2
  rw [hv'] at h''; cases h''
  have e2' : (z'.runs[i]?.bind Run.view).bind View.last = some (w, b) := e2
  have fo : Foe c w ↔ Foe c v' := by unfold Foe; rw [me, plan]
  simp only [answer, reply, e2, e2']
  by_cases foe : Foe c v'
  · obtain ⟨q1, q2, q3⟩ := src_foe lf stp.good l hv' foe
    have fk : foeKey Fw keys w = foeKey Fw keys v' := by simp only [foeKey, sid, plan]
    have fp : foePad (Q := Q₂ W F M) (R := R₂ W F M L) Fw keys w = foePad Fw keys v' := by funext _ _ _; simp only [foePad, plan]
    rw [if_pos (fo.2 foe), plan, sid, q1, q2, fk, fp]
    simp only [wrap, foePad, pure_bind, map_bind, map_pure, bind_assoc]
    refine cs_hash fun r1 h1 => cs_hash fun r2 h2 => .pure (mac_pure stp.good nf fun _ => ?_)
    refine k.next gd stp l (.refl _) ((ro_facts h1).1.trans (ro_facts h2).1) (fun v n hn hv nf => ?_) (fun _ => .inl rfl)
      fun k' j x q => ?_
    · rw [hv'] at hv; cases hv; exact absurd foe nf
    · rcases mac_other h2 q with q | q
      · exact .inl ((mac_other h1 q).resolve_right (by simp))
      · cases q; exact .inr (.inl q3)
  · obtain ⟨⟨sd, q1, q3⟩, q2⟩ := src_honest lf stp.good l hv' foe
    have xw : xk st' w = xk st' v' := by simp only [xk, sid, plan]
    have pl : C.enc w.plan w.me (placeAfter w.mine) b = plainAt C v' _ hn := by rw [plainAt, ← tk, hb, plan, me]
    rw [if_neg (mt fo.1 foe), plan, sid, q1, q2]
    simp only [pure_bind]
    rw [q3, sendReal, xw, plan, wrap_at _ _ _ sid tr me pl, me]
    simp only [pure_bind, map_bind, map_pure, bind_assoc]
    refine cs_hash fun r1 h1 => cs_hash fun r2 h2 => cs_pad fun r3 h3 =>
      .pure (mac_pure stp.good nf fun _ => ?_)
    refine k.next gd stp l (ro_facts h3).1 ((ro_facts h1).1.trans (ro_facts h2).1) (fun v n hn' hv _ _ q => ?_) (fun key => ?_)
      fun k' j x q => ?_
    · rw [hv'] at hv; cases hv
      obtain rfl : n = w.mine.length := by omega
      exact ⟨r1.1, r2.1, r3.1, (ro_facts h2).1 _ _ (ro_facts h1).2.1, (ro_facts h2).2.1, (ro_facts h3).2.1, update_self ..⟩
    · by_cases q : key = (v'.sid, v'.me, w.mine.length)
      · subst q; exact .inr ⟨v', hv', foe, o, rfl, rfl, ln⟩
      · exact .inl (by simp only [Function.update, dif_neg q])
    · rcases mac_other h2 q with q | q
      · exact .inl ((mac_other h1 q).resolve_right (by simp))
      · cases q; exact .inr (.inr (.inl ⟨i, v', _, hn, hv', foe, rfl, rfl, rfl⟩))
/-- The asks that a run answers on its link. -/
def linkCost : (W.Q ⊕ Call F M) ⊕ Ask F M → ℕ | .inr (.part ..) | .inr (.bytes ..) => 1 | _ => 0
omit [EarlyRule] in
theorem Stepped.quiet (gd : Good C c (seeds Fw) keys z st) (i : ℕ) : Stepped C c (seeds Fw) keys z st z st i False :=
  .of_ext gd (.refl ..) i
/-- Bytes on a link between honest signers. -/
theorem mac_honest (lf : Lifts c Fw a s piece keys h) {i : ℕ} {r : Run F M} {v : View F} {S : Shown} {f : Prop} (nf : ¬ f)
    (gd : Good C c (seeds Fw) keys z st) (l : z.slips = []) (hr : z.runs[i]? = some r) (ev : r.view = some v) (lv : v.live)
    (foe : ¬ Foe c v) {TP : PadTab L} {TH : HashTab} {e : υ} (k : Link C c z st S TP TH) (x : Bytes) :
    Coupled (MacRel C c Fw keys) 1 (1 / 2 ^ 256)
      (lawWith (base L g) (unwrap C hash₂ (xk st v) (pad₂ (v.plan.roles 0)) v x >>= fun o => match o with
        | none => pure (none, ((z.failRun i r, st), f))
        | some b => z.takeBody h a.2 c piece i r b st >>= fun y =>
          (fun r => (r.1, (r.2, f ∨ (¬ c.At v.plan.roles (roleOf (1 - v.me)) ∧ ¬ Sent z v b)))) <$>
            answer C h hash₂ (padOf c Fw keys) i y.1 y.2) (TP, TH, e))
      (lawWith (base L g) (onBytes C c Fw a s piece keys (recvReal C) (sendReal C) i x S (z, st) v) (TP, TH, e)) := by
  have hv : vw z i = some v := by simp [vw, hr, ev]
  have fl := gd.failRun hr
  have dead : vw (z.failRun i r) i = some { v with live := false } := by
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := view_some ev
    have : vw (z.failRun i r) i = vw (z.setRun i { r with st := { r.st with failed := true } }) i :=
      vw_runs (by unfold RState.failRun; dsimp only; split <;> rfl) i
    rw [this, vw_set hr, if_pos rfl, view_of (r := { r with st := { r.st with failed := true } }) a1 a2, a3, a4, a5, a6]; rfl
  -- The bytes shown at this place, if any, are those of the other signer's run.
  have shown : S (v.sid, 1 - v.me, v.theirs.length) = some x → ∃ j v', ∃ hj : v.theirs.length < v'.mine.length,
      vw z j = some v' ∧ ¬ Foe c v' ∧ v'.sid = v.sid ∧ v'.me = 1 - v.me := fun q => by
    obtain ⟨j, v', a1, a2, a3, a4, a5⟩ := k.shown _ _ _ (by rw [q]; simp)
    exact ⟨j, v', a5, a1, a2, a3, a4⟩
  have len : ∀ {j v' n} (hn : n < v'.mine.length) (t : Tag), vw z j = some v' →
      (plainAt C v' n hn ++ List.ofFn t).length = (plainAt C v' n hn).length + 32 ∧ (plainAt C v' n hn).length + 32 ≤ L :=
    fun hn t h' => ⟨by simp, (gd.law h' _ hn).2.2⟩
  simp only [onBytes, if_neg foe, recvReal, bind_map_left, unwrap]
  split
  swap
  · rename_i n
    have : ¬ (v.theirs.length < 1024 ∧ S (v.sid, 1 - v.me, v.theirs.length) = some x) := fun ⟨q1, q2⟩ => by
      obtain ⟨j, v', hj, a1, a2, a3, a4⟩ := shown q2
      obtain ⟨nm, t, P, -, -, -, b4⟩ := k.sent j v' _ hj a1 a2
      rw [a3, a4, q2] at b4; cases b4
      obtain ⟨l1, l2⟩ := len hj t a1
      exact n ⟨q1, by rw [length_addPad (by omega)]; omega, by rw [length_addPad (by omega)]; omega⟩
    simp only [pure_bind, if_neg this, spoil_eq gd hr ev lv]
    exact (Coupled.pure (mac_pure fl.good nf fun l' => k.quiet gd fl l' (.refl _) (.refl _) fun _ _ _ => .inl)).mono
      (fun _ _ h => h) le_rfl (by simp)
  rename_i ok
  simp only [bind_assoc, pure_bind]
  refine cs_hash fun r1 h1 => cs_pad fun r2 h2 => ?_
  generalize hy : addPad x r2.1 = y
  have yl : y.length = x.length := hy ▸ length_addPad ok.2.2 _
  have k1 : Link C c z st S r2.2 r1.2 := k.quiet gd (.quiet gd i) l (ro_facts h2).1 (ro_facts h1).1
    fun _ _ _ q => .inl ((mac_other h1 q).resolve_right (by simp))
  -- What the tables hold if the other signer sent its body at this place under the same digests.
  have due : ∀ {j v'} (hj : v.theirs.length < v'.mine.length), vw z j = some v' → ¬ Foe c v' → v'.sid = v.sid →
      v'.me = 1 - v.me → v'.gs = v.gs → ∃ t, r1.2 (.mac (xk st v) (1 - v.me) (C.transcript v ++ plainAt C v' _ hj)) = some t ∧
        S (v.sid, 1 - v.me, v.theirs.length) = some (addPad (plainAt C v' _ hj ++ List.ofFn t) r2.1) := by
    intro j v' hj a1 a2 a3 a4 a5
    obtain ⟨nm, t, P, b1, b2, b3, b4⟩ := k1.sent j v' _ hj a1 a2
    have pl := (gd.vw_one l a1 hv a3).1
    have xe : xk st v' = xk st v := by simp only [xk, pl, a3]
    rw [(pair_mirror gd l hv a1 foe a2 a3 a4 a5 hj).1] at b1 b2
    rw [a3, (ro_facts h1).2.1] at b1; cases b1
    rw [pl, a4, (ro_facts h2).2.1] at b3; cases b3
    exact ⟨t, by rw [← xe, ← a4]; exact b2, by rw [← a3, ← a4]; exact b4⟩
  by_cases A : ∃ j v', ∃ hj : v.theirs.length < v'.mine.length, vw z j = some v' ∧ ¬ Foe c v' ∧ v'.sid = v.sid ∧
      v'.me = 1 - v.me ∧ v'.gs = v.gs ∧ S (v.sid, 1 - v.me, v.theirs.length) = some x
  · obtain ⟨j, v', hj, a1, a2, a3, a4, a5, a6⟩ := A
    obtain ⟨t, b1, b2⟩ := due hj a1 a2 a3 a4 a5
    obtain ⟨l1, l2⟩ := len hj t a1
    have ex : x = addPad (plainAt C v' _ hj ++ List.ofFn t) r2.1 := Option.some.inj (a6.symm.trans b2)
    have ey : y = plainAt C v' _ hj ++ List.ofFn t := by rw [← hy, ex, addPad_addPad (by omega)]
    have xl : x.length - 32 = (plainAt C v' _ hj).length := by rw [← yl, ey, l1]; omega
    have dc : C.dec v.plan (1 - v.me) (placeAfter v.theirs) (plainAt C v' _ hj) = some v'.mine[v.theirs.length] := by
      have := (gd.law a1 _ hj).1
      rw [(pair_mirror gd l hv a1 foe a2 a3 a4 a5 hj).2, (gd.vw_one l a1 hv a3).1, a4] at this
      rw [← this, plainAt, (pair_mirror gd l hv a1 foe a2 a3 a4 a5 hj).2, (gd.vw_one l a1 hv a3).1, a4]
    have snt : Sent z v v'.mine[v.theirs.length] := by
      obtain ⟨r', q1, q2⟩ := vw_some a1
      exact ⟨r', List.mem_of_getElem? q1, v', q2, a3, a4, a5, by simp⟩
    have rl := relay_eq (W := W) (a := a) (s := s) (piece := piece) gd l hr ev foe a1 a3 a4 hj
    rw [if_pos a5] at rl
    rw [xl, ey, List.take_left', List.drop_left', law_hash, law_hash, ro_some _ b1, PMF.pure_bind, PMF.pure_bind, if_pos rfl, dc,
      if_pos ⟨ok.1, a6⟩] <;> try rfl
    dsimp only
    rw [lf.take, ← rl]
    exact (cp_lift (relay_step gd i) fun y e' q => mac_reply lf (fun q' => q'.elim nf fun q' => q'.2 snt) gd q k1).mono
      (fun _ _ h => h) le_rfl (by simp)
  have right : (if v.theirs.length < 1024 ∧ S (v.sid, 1 - v.me, v.theirs.length) = some x then
      eng₂ (W := W) c Fw a s piece keys (.inr (.relay i)) (z, st) >>= reply C c Fw keys (sendReal C) i S
      else spoilt c Fw a s piece keys i S (z, st)) = pure (none, (S, z.failRun i r, st)) := by
    split
    · rename_i q
      obtain ⟨j, v', hj, a1, a2, a3, a4⟩ := shown q.2
      rw [relay_eq gd l hr ev foe a1 a3 a4 hj, if_neg fun a5 => A ⟨j, v', hj, a1, a2, a3, a4, a5, q.2⟩]; rfl
    · exact spoil_eq gd hr ev lv S
  rw [right, law_hash, law_hash]
  intro φ φ' b1 b2
  rw [one_mul, mean_bind, mean_bind]
  refine (mean_le_add_bad _ (B := fun r3 => (if y.drop (x.length - 32) = List.ofFn r3.1 then
    C.dec v.plan (1 - v.me) (placeAfter v.theirs) (y.take (x.length - 32)) else none) ≠ none)
    (fun _ => mean_le_one _ b1) fun r3 h3 q => ?_).trans (add_le_add_right ?_ _)
  · rw [not_not.1 q]
    simp only [lawWith_pure, mean_pure]
    refine b2 _ _ (mac_pure fl.good nf fun l' => k1.quiet gd fl l' (.refl _) (ro_facts h3).1 fun k' j' x' q' => ?_)
    refine (mac_other h3 q').imp_right fun q' => ?_
    cases q'
    exact .inr (.inr ⟨i, _, dead, foe, rfl, (sub_sub_cancel _ _).symm, rfl⟩)
  rcases q : r1.2 (.mac (xk st v) (1 - v.me) (C.transcript v ++ y.take (x.length - 32))) with _ | t
  · rw [ro_none _ q, mean_map, ← card_tag]
    refine le_trans (mean_ind_mono _ fun t _ b => ?_) ((mean_unif_set {t : Tag | y.drop (x.length - 32) = List.ofFn t} 1
      (Set.encard_le_one_iff.2 fun t t' p p' => List.ofFn_injective (p.symm.trans p'))).trans (by simp))
    by_contra n; exact b (if_neg n)
  rw [ro_some _ q, mean_pure, ind_neg]; · simp
  refine not_not.2 ?_
  split
  swap; · rfl
  rename_i pass
  by_cases em : y.take (x.length - 32) = []
  · rw [em, C.dec_nil]
  exfalso
  rcases k1.macs _ _ _ (by rw [q]; simp) with m | ⟨j, v', n, hn, a1, a2, a3, a4, a5⟩ | ⟨j, v', a1, a2, a3, a4, a5⟩
  · exact gd.xk_hidden l hv foe m
  · have sid := gd.xk_one l a1 a2 hv foe a3
    obtain ⟨a6, rfl, a7⟩ := pair_mac gd l hv a1 foe a2 sid a4 em a5
    obtain ⟨t', c1, c2⟩ := due hn a1 a2 sid a4 a6
    rw [← a7, q] at c1; cases c1
    refine A ⟨j, v', hn, a1, a2, sid, a4, a6, ?_⟩
    rw [c2, ← a7, ← pass, List.take_append_drop, ← hy, addPad_addPad ok.2.2]
  · have := (gd.vw_one l a1 hv (gd.xk_one l a1 a2 hv foe a3)).2 (by rw [a4, sub_sub_cancel])
    subst this; rw [hv] at a1; cases a1; rw [lv] at a5; cases a5
theorem mac_step (lf : Lifts c Fw a s piece keys h) (x) (t : (U F M × Prop) × PadTab L × HashTab × υ)
    (t' : (Shown × U F M) × PadTab L × HashTab × υ) (inv : MacInv C c Fw keys t t') (live : ¬ Slipped C c Fw keys t') :
    Coupled (fun r r' => Slipped C c Fw keys r'.2 ∨ (r.1 = r'.1 ∧ MacInv C c Fw keys r.2 r'.2)) 1 (linkCost x * (1 / 2 ^ 256))
      (under (base L g) (host C h hash₂ (padOf c Fw keys) a.2 c piece) x t)
      (under (base L g) (mid C c Fw a s piece keys (recvReal C) (sendReal C)) x t') := by
  obtain ⟨⟨⟨z, st⟩, f⟩, TP, TH, e⟩ := t
  obtain ⟨⟨S, u⟩, x'⟩ := t'
  obtain ⟨rfl, rfl, nf, gd, k⟩ := inv
  dsimp only at nf gd k
  have l : z.slips = [] := by by_contra n; exact live ⟨gd, n⟩
  refine Coupled.map ?_
  show Coupled (MacRel C c Fw keys) 1 _ _ _
  have calm : ∀ {i} {u' : U F M}, Stepped C c (seeds Fw) keys z st u'.1 u'.2 i False → u'.1.slips = [] →
      Link C c u'.1 u'.2 S TP TH := fun q l' => k.quiet gd q l' (.refl _) (.refl _) fun _ _ _ => .inl
  rcases x with y | (⟨sd, T⟩ | ⟨k', i, x⟩) | ⟨y, hy⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · simp only [host, mid, lf.engine, map_eq_pure_bind, linkCost, Nat.cast_zero, zero_mul]
    exact cp_lift (oracle_step gd y 0) fun r e' q => .pure (mac_pure q.good nf (calm q))
  · simp only [host, mid, map_eq_pure_bind, linkCost, Nat.cast_zero, zero_mul]
    exact cs_hash fun r1 h1 => .pure (mac_pure gd nf fun _ => k.quiet gd (.quiet gd 0) l (.refl _) (ro_facts h1).1
      fun _ _ _ q => .inl ((mac_other h1 q).resolve_right (by simp)))
  · simp only [host, mid, map_eq_pure_bind, linkCost, Nat.cast_zero, zero_mul, lf.hidden]
    refine cs_hash fun r1 h1 => .pure (mac_pure (gd.ext (ext_noteKey z st k')) nf fun l' =>
      k.quiet gd (.of_ext gd (ext_noteKey z st k') 0) l' (.refl _) (ro_facts h1).1 fun _ _ _ q => (mac_other h1 q).imp_right fun q => ?_)
    cases q; exact .inl ((ext_slip _ st _ _).forger (by simp))
  · simp only [host, mid, lf.engine, map_eq_pure_bind, linkCost, Nat.cast_zero, zero_mul]
    exact cp_lift (apart_step gd y hy 0) fun r e' q => .pure (mac_pure q.good nf (calm q))
  · simp only [host, mid, lf.engine]
    exact (cp_lift (part_step gd i x mac) fun r e' q => mac_reply lf nf gd q k).mono (fun _ _ h => h) le_rfl (by simp)
  have stay : Coupled (MacRel C c Fw keys) 1 (1 / 2 ^ 256)
      (lawWith (base L g) (pure ((none : Option (Option Bytes × Bool)), ((z, st), f))) (TP, TH, e))
      (lawWith (base L g) (pure (none, (S, z, st))) (TP, TH, e)) :=
    (Coupled.pure (mac_pure gd nf fun _ => k)).mono (fun _ _ h => h) le_rfl (by simp)
  simp only [host, mid, linkCost, Nat.cast_one, one_mul, vw]
  rcases hr : z.runs[i]? with _ | r
  · exact stay
  rcases ev : r.view with _ | v
  · simp only [Option.bind_some, ev]; exact stay
  simp only [Option.bind_some, ev]
  split
  swap; · exact stay
  rename_i lv
  have hv : vw z i = some v := by simp [vw, hr, ev]
  by_cases foe : Foe c v
  swap
  · obtain ⟨⟨sd, q1, q3⟩, q2⟩ := src_honest lf gd l hv foe
    rw [q1, q2, pure_bind]; dsimp only; rw [q3]
    exact mac_honest lf nf gd l hr ev lv foe k x
  obtain ⟨q1, q2, q3⟩ := src_foe lf gd l hv foe
  rw [q1, q2, pure_bind]
  have fl := gd.failRun hr
  refine Coupled.mono (ε := 0) ?_ (fun _ _ h => h) le_rfl (by simp)
  simp only [onBytes, if_pos foe, unwrap]
  split
  swap
  · simp only [pure_bind, spoil_eq gd hr ev lv]; exact .pure (mac_pure fl.good nf (calm (u' := (_, _)) fl))
  simp only [foePad, bind_assoc, pure_bind]
  refine cs_hash fun r1 h1 => cs_hash fun r2 h2 => ?_
  have k2 : Link C c z st S TP r2.2 := k.quiet gd (.quiet gd i) l (.refl _) ((ro_facts h1).1.trans (ro_facts h2).1) fun _ _ _ q => by
    rcases mac_other h2 q with q | q
    · exact .inl ((mac_other h1 q).resolve_right (by simp))
    · cases q; exact .inr (.inl q3)
  generalize @ite (Option (Body F)) _ (_) _ _ = o
  cases o with
  | none =>
    simp only [spoil_eq gd hr ev lv]
    exact .pure (mac_pure fl.good nf fun l' => k2.quiet gd fl l' (.refl _) (.refl _) fun _ _ _ => .inl)
  | some b =>
    dsimp only
    rw [lf.take, ← body_eq gd hr ev foe]
    exact cp_lift (body_step gd i b) fun y e' q => mac_reply lf (fun q' => q'.elim nf fun q' => q'.1 foe) gd q k2
end Nunatak.Engine.Wire
