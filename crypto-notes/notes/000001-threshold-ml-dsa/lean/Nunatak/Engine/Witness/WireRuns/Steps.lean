import Nunatak.Engine.Witness.WireRuns.Fixed
import Nunatak.Engine.Witness.Wire
import Nunatak.Engine.Witness.WireCode
/-! # The steps of the byte game's host

Asks that do not touch the link go to the engine. Bytes that wrap a body give that body to the run at the other end, and the
run's answer is its next body, wrapped. -/
noncomputable section
namespace Nunatak.Engine.Wire.Carried
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery Nunatak.Engine.Wire.Witness
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} {Q σ α β : Type} {R : Q → Type} (C : Code F M L)

/-! ## Asks that are passed on -/
/-- The network makes no ask on the signers' link. -/
def Aloof : Prog ((W.Q ⊕ Call F M) ⊕ RAsk F M) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Aloof (k b)
  | .ask x k => (∀ y, x = .inr y → apart y) ∧ ∀ v, Aloof (k v)
theorem aloof_bind {p : Net W F M α} {f : α → Net W F M β} (hp : Aloof p) (hf : ∀ a, Aloof (f a)) : Aloof (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem aloof_map {p : Net W F M α} (f : α → β) (hp : Aloof p) : Aloof (f <$> p) := aloof_bind hp fun _ => trivial
theorem aloof_ask {x : RAsk F M} (h : apart x) : Aloof (Net.ask (W := W) x) := ⟨fun _ e => Sum.inr.inj e ▸ h, fun _ => trivial⟩
theorem aloof_hash (p : Engine.Ask F M α) : Aloof (Net.hash (W := W) p) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨fun _ e => (nomatch e), ih⟩
theorem serve_pass {h : Hook F M W Q R σ} {hash pad A c piece} {N : Net W F M α} (hN : Aloof N) (u : RState F M × σ) (f : Prop) :
    (pass N).serve (host C h hash pad A c piece) (u, f) = (fun r => (r.1, r.2, f)) <$> N.serve (engine h A c piece) u := by
  induction N generalizing u with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hN b) u)
  | ask x k ih =>
    have e : (passOn x).serve (host C h hash pad A c piece) (u, f) = (fun r => (r.1, r.2, f)) <$> engine h A c piece x u := by
      rcases x with y | y
      · exact serve_call ..
      · have := hN.1 y rfl
        cases y <;> first | exact serve_call .. | cases this
    show (passOn x >>= fun r => pass (k r)).serve _ _ = _ <$> (engine h A c piece x u >>= fun r => (k r.1).serve _ r.2)
    rw [serve_seq, e, bind_map_left, map_bind]
    exact bind_congr' _ fun r => ih r.1 (hN.2 _) r.2

/-! ## Wrapped bodies -/
variable (H : (y : Hash) → y.Reply) (Pd : Party → Sid → Pads L)
/-- The bytes that wrap body `b` on the link `v`. -/
def sealed (k : B32) (P : Sid → Pads L) (v : View F) (b : Body F) : Bytes :=
  Witness.carry C H P v (C.enc v.plan v.me (placeAfter v.mine) b) (H (.mac k v.me (C.transcript v ++ C.enc v.plan v.me (placeAfter v.mine) b)))
/-- The body that bytes give on the link `v`. -/
def opened (k : B32) (P : Sid → Pads L) (v : View F) (x : Bytes) : Option (Body F) :=
  ev (Q := Empty) (R := fun _ => Unit) (fun _ => ()) (unwrap C (fun y => pure (H y)) k (fun nm i j => pure (P nm i j)) v x)
theorem unwrap_eq (k : B32) (P : Sid → Pads L) (v : View F) (x : Bytes) :
    unwrap (Q := Q) (R := R) C (fun y => pure (H y)) k (fun nm i j => pure (P nm i j)) v x = pure (opened C H k P v x) := by
  unfold opened unwrap
  split <;> rfl
variable {C H}
theorem opened_sealed {k P} {v w : View F} (e : Ends v w) {b : Body F} (law : Lawful C v.plan v.me v.mine b) :
    opened C H k P w (sealed C H k P v b) = some b := by
  rw [opened, sealed, unwrap_carry C H k P e _ _ law.2.2, if_pos rfl, law.1]; rfl
theorem opened_shifted {k P} {v w : View F} (e : Ends v w) {b : Body F} (law : Lawful C v.plan v.me v.mine b) {d : Tag}
    (hd : d ≠ 0) : opened C H k P w (shiftMac d (sealed C H k P v b)) = none := by
  have fit := law.2.2
  unfold sealed
  generalize C.enc v.plan v.me (placeAfter v.mine) b = m at fit ⊢
  have shift (t : Tag) : shiftMac d (Witness.carry C H P v m t) = Witness.carry C H P v m fun i => t i ^^^ d i := by
    have l : (Witness.carry C H P v m t).length = m.length + 32 := by
      rw [Witness.carry, length_addPad (by simpa using fit)]; simp
    rw [shiftMac, l, Nat.add_sub_cancel]
    refine List.ext_getElem (by simp [Witness.carry, addPad]) fun i h1 h2 => Fin.ext ?_
    simp only [Witness.carry, addPad, List.getElem_zipWith, List.getElem_append, List.length_replicate, xor_val]
    split
    · simp
    · simp only [List.getElem_ofFn, xor_val]
      rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm (d _).val]
  rw [shift, opened, unwrap_carry C H k P e _ _ fit, if_neg]
  · rfl
  · refine fun q => hd (funext fun i => ?_)
    have := congrArg (fun t : Tag => (H (.mac k v.me (C.transcript v ++ m)) : Tag) i ^^^ t i) q
    simp only [xor_xor_left] at this
    exact this.trans (Fin.ext (by rw [xor_val, Nat.xor_self]; rfl))

/-! ## States that differ in the forger's keys alone -/
/-- The state without the forger's keys. -/
def clear (z : RState F M) : RState F M := { z with forgerKeys := [] }
theorem clear_runs {z z' : RState F M} (h : clear z = clear z') : z.runs = z'.runs := congrArg (·.runs) h

variable [EarlyRule] (G : Ctx F M) (o : (x : Call F M) → Call.Reply F M x)
set_option maxHeartbeats 4000000 in
theorem clear_takeBody (z : RState F M) (i r b st) :
    (fun x => (x.1, clear x.2.1, x.2.2)) <$> z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st =
      (fun x => (x.1, clear x.2.1, x.2.2)) <$> (clear z).takeBody (G.hk W) G.a.2 G.c G.piece i r b st := by
  unfold RState.takeBody
  split
  swap; · rfl
  split
  swap; · rfl
  simp only [Ctx.seedsZ_eq, pure_bind, map_bind, RState.slip_eq]
  refine bind_congr' _ ?_
  rintro ⟨⟨_ | out, st'⟩, s⟩
  · by_cases e : r.st.mine = [] <;> simp only [e, if_true, if_false] <;> rfl
  · simp only [map_ite']
    exact if_congr Iff.rfl (if_congr Iff.rfl rfl rfl) rfl
theorem on_takeBody_clear {z z' : RState F M} (h : clear z = clear z') {i r b st} {Φ}
    (e : On o Φ (z'.takeBody (G.hk W) G.a.2 G.c G.piece i r b st)) :
    On o (fun x => ∃ y, clear x.2.1 = clear y ∧ Φ (x.1, y, x.2.2)) (z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st) := by
  have := (on_map o (P := fun x => ∃ y, x.2.1 = clear y ∧ Φ (x.1, y, x.2.2)) (f := fun x => (x.1, clear x.2.1, x.2.2))).2
    (on_mono o e fun x hx => ⟨x.2.1, rfl, hx⟩)
  rw [clear_takeBody, ← h, ← clear_takeBody] at this
  rwa [on_map] at this
theorem on_hash_iff {p : Engine.Ask F M α} (hp : Plain p) (z : RState F M) (st : Protocol.State M) :
    ∃ z', clear z' = clear z ∧ ∀ Φ, On o Φ ((Net.hash (W := W) p).serve (G.eng W) (z, st)) ↔ Φ (ev o p, z', st) := by
  induction p generalizing z with
  | ret a => exact ⟨z, rfl, fun _ => Iff.rfl⟩
  | draw l k ih => exact hp.elim
  | ask x k ih =>
    obtain ⟨z', e, h⟩ := ih (o x) (hp.2 _) (noted z x (o x))
    refine ⟨z', e.trans ?_, fun Φ => ?_⟩
    · cases x
      · exact Bool.noConfusion hp.1
      all_goals rfl
    · change On o _ (G.eng W (.inl (.inr x)) (z, st) >>= fun r => (Net.hash (W := W) (k r.1)).serve (G.eng W) r.2) ↔ _
      rw [Ctx.eng_call, on_bind, on_map, on_call]
      exact h Φ

/-! ## A run takes a body -/
omit [EarlyRule] in
theorem take_cases (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) :
    (ev o (I.take P st b)).1 = none ∨ (∃ d, ev o (I.take P st b) = (some (none, d), took st b)) ∨
      ∃ d, ev o (I.take P st b) = (some (some (next o I P (took st b)), d), sent (took st b) (next o I P (took st b))) := by
  unfold Inputs.take
  simp only [ev_bind, ev_ite, ev_pure, ev_send]
  split_ifs
  exacts [.inr (.inl ⟨_, rfl⟩), .inl rfl, .inr (.inr ⟨_, rfl⟩), .inl rfl]
/-- Run `r'` is run `r` after it took the body `b` and answered `out`. -/
structure Took (C : Code F M L) (r r' : Run F M) (b : Body F) (out : Option (Body F)) : Prop where
  (me : r'.me = r.me) (plan : r'.plan = r.plan) (request : r'.request = r.request) (sid : r'.sid = r.sid) (gs : r'.gs = r.gs)
  theirs : r'.st.theirs = r.st.theirs ++ [b]
  mine : r'.st.mine = r.st.mine ++ out.toList
  law : ∀ x ∈ out, Lawful C r.plan r.me r.st.mine x
theorem takeBody_dead {z : RState F M} {i r b st} (h : ¬ (r.st.part.isSome ∧ r.st.failed = false ∧ r.done = false)) :
    z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st = pure (none, (z, st)) := by
  unfold RState.takeBody
  split
  · next e => exact if_neg fun q => h ⟨by simp [e], by simpa using q⟩
  · rfl
theorem on_took (C : Code F M L) {z : RState F M} {i r rq sd} (b st) (hrq : r.request = some rq) (hsd : r.sid = some sd)
    (ok : rq.plan.Ok) : On o (fun x => ∀ y ∈ x.1, ∃ r' out, x.2.1.runs = z.runs.set i r' ∧ Took C r r' b out ∧
        y.1 = out.map fun b' => if G.c.At rq.plan.roles (roleOf (1 - r.me)) then b' else b'.shape)
      (z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st) := by
  by_cases live : r.st.part.isSome ∧ r.st.failed = false ∧ r.done = false
  swap
  · rw [takeBody_dead G live]; exact fun _ e => nomatch e
  obtain ⟨hP, hf, hd⟩ := live
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hP
  have reply : On o (fun x => x.1 = (ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).take P r.st b)).1.map fun y =>
      (y.1.map fun b' => if G.c.At rq.plan.roles (roleOf (1 - r.me)) then b' else b'.shape, y.2))
      (z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st) := by
    unfold RState.takeBody
    simp only [hrq, hsd, hP, hf, hd, Bool.false_eq_true, not_false_eq_true, and_self, if_true, Ctx.seedsZ_eq, pure_bind]
    refine (G.on_run W o (noDraw_take _ _ _ _) st _).2 ?_
    generalize ev o ((Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).take P r.st b) = res
    obtain ⟨_ | out, st'⟩ := res
    · rfl
    · exact on_ite o (fun _ => on_ite o (fun _ => rfl) fun _ => rfl) fun _ => rfl
  refine on_mono o (on_and o reply (G.on_takeBody W o b st hrq hsd hP hf hd)) fun x ⟨e₁, e₂⟩ y hy => ?_
  have e₃ := (congrArg (·.2.1.runs) e₂).trans (G.after_runs ..)
  have law := Layout.leaves_ev o (C.sends (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)) P (took r.st b) ok)
  rw [ev_nextBody, show (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)).rq.plan = r.plan from request_plan hrq] at law
  rw [e₁] at hy
  rcases take_cases o (Run.inputs F M G.a.2 r rq sd (G.seeds rq sd)) P r.st b with e | ⟨d, e⟩ | ⟨d, e⟩ <;> rw [e] at hy
  · cases hy
  · rw [e] at e₃
    exact ⟨_, none, e₃, ⟨rfl, rfl, rfl, rfl, rfl, rfl, (List.append_nil _).symm, fun _ e => nomatch e⟩,
      by rw [← Option.some.inj hy]⟩
  · rw [e] at e₃
    exact ⟨_, some _, e₃, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => Option.some.inj e ▸ law⟩,
      by rw [← Option.some.inj hy]⟩

/-! ## The host's steps on the link -/
/-- The exchange key of a batch. -/
abbrev linkKey (plan : Plan) (sd : Sid) : B32 := (G.Fpr (G.key (plan.roles 0)) sd).exchangeMac
variable (C H) {z : RState F M} {i : ℕ} {r : Run F M} {sd : Sid} {gs : Fin 6 → B64}
/-- The link of a run with the name `sd` and the digests `gs`, after the bodies `mine` and `theirs`. -/
abbrev linkAt (sd : Sid) (me : Signer) (plan : Plan) (gs : Fin 6 → B64) (mine theirs : List (Body F)) : View F :=
  ⟨sd, me, plan, gs, mine, theirs, true⟩
theorem answer_eq (hi : z.runs[i]? = some r) (hsd : r.sid = some sd) (hgs : r.gs = some gs) {mine : List (Body F)}
    {out seen : Option (Body F)} (e : r.st.mine = mine ++ out.toList) (e' : seen.isSome = out.isSome) (d : Bool) (st) :
    answer C (G.hk W) (fun y => pure (H y)) (fun p nm i j => pure (Pd p nm i j)) i (some (seen, d)) (z, st) =
      pure (some (out.map (sealed C H (linkKey G r.plan sd) (Pd (r.plan.roles 0)) (linkAt sd r.me r.plan gs mine r.st.theirs)), d),
        (z, st)) := by
  unfold answer
  rcases out with _ | b <;> rcases seen with _ | b' <;> try cases e'
  · rfl
  · simp only [hi, Option.bind_some, view_of hsd hgs, View.last, e, Option.toList_some, List.getLast?_concat, Option.map_some,
      List.dropLast_concat]
    rfl
theorem host_bytes (hi : z.runs[i]? = some r) (hsd : r.sid = some sd) (hgs : r.gs = some gs) (hf : r.st.failed = false)
    (hd : r.done = false) (x : Bytes) (st f) :
    realHost W C H Pd G (.inr (.bytes i x)) ((z, st), f) =
      let v := linkAt sd r.me r.plan gs r.st.mine r.st.theirs
      match opened C H (linkKey G r.plan sd) (Pd (r.plan.roles 0)) v x with
      | none => pure (none, ((z.failRun i r, st), f))
      | some b => z.takeBody (G.hk W) G.a.2 G.c G.piece i r b st >>= fun y =>
        (fun u => (u.1, (u.2, f ∨ (¬ G.c.At r.plan.roles (roleOf (1 - r.me)) ∧ ¬ Sent z v b)))) <$>
          answer C (G.hk W) (fun y => pure (H y)) (fun p nm i j => pure (Pd p nm i j)) i y.1 y.2 := by
  simp only [host, hi, Option.bind_some, view_of hsd hgs, hf, hd, Bool.not_false, Bool.and_self, if_true, unwrap_eq, pure_bind]
  show (match opened C H (linkKey G r.plan sd) (Pd (r.plan.roles 0)) _ x with | none => _ | some b => _) = _
  split <;> rename_i e <;> rw [e]
theorem serve_wrap (k P v b) (z : RState F M) (st f) : ∃ z', clear z' = clear z ∧
    (wrap C (fun y => ask (.hash y)) k (fun nm i j => pure (P nm i j)) v b).serve (realHost W C H Pd G) ((z, st), f) =
      pure (sealed C H k P v b, ((z', st), f)) := by
  refine ⟨{ z with forgerKeys := z.forgerKeys ++ [k] }, rfl, ?_⟩
  simp only [wrap, ask, serve_seq, serve_call, host, pure_bind, serve_pure]
  rw [show (G.hk W).hiddenKeys st = [] from rfl, keyCheck_nil]
  rfl
theorem serve_unwrap (k P v x) (z : RState F M) (st f) : ∃ z', clear z' = clear z ∧
    (unwrap C (fun y => ask (.hash y)) k (fun nm i j => pure (P nm i j)) v x).serve (realHost W C H Pd G) ((z, st), f) =
      pure (opened C H k P v x, ((z', st), f)) := by
  unfold opened unwrap
  split
  · refine ⟨{ z with forgerKeys := z.forgerKeys ++ [k] }, rfl, ?_⟩
    simp only [ask, serve_seq, serve_call, host, pure_bind, serve_pure]
    rw [show (G.hk W).hiddenKeys st = [] from rfl, keyCheck_nil]
    rfl
  · exact ⟨z, rfl, rfl⟩
end Nunatak.Engine.Wire.Carried
