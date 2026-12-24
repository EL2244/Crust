import Sylvanite.Proof.Math.Uc.RefuseT11Ops
/-! Evaluation requests and responses. -/
open ENNReal
namespace Sylvanite.Final.Uc.T11
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A} {α β : Type}
set_option linter.unusedSectionVars false
variable {g : Ghost C F} {tb : Tab Q O F} {d : Desk Q O F} {sv : S.Servers} {cl : Cl C}

theorem run_mapM {X σ : Type} {RX : X → Type} {h : ∀ q, σ → PMF (RX q × σ)} {s : σ} {l : List α}
    {c : α → Comp X RX β} {v : α → β} (e : ∀ a ∈ l, (c a).run h s = PMF.pure (v a, s)) :
    (l.mapM c).run h s = PMF.pure (l.map v, s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [e a (.head _), ih fun a ha => e a (.tail _ ha)]

theorem gives_mapM {l : List α} {c : α → Comp Q (fun _ => A) β} {v : α → β}
    (e : ∀ a ∈ l, Gives H (c a) (v a)) : Gives H (l.mapM c) (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := ih fun a ha => e a (.tail _ ha)
    simp [Gives, e a (.head _), this]

theorem run_every {X σ : Type} {RX : X → Type} {h : ∀ q, σ → PMF (RX q × σ)} {s : σ} {l : List α}
    {c : α → Comp X RX Bool} {v : α → Bool} (e : ∀ a ∈ l, (c a).run h s = PMF.pure (v a, s)) :
    (every (l.map c)).run h s = PMF.pure (l.all v, s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [every_cons, e a (.head _), ih fun a ha => e a (.tail _ ha)]

variable (hl : Laws U bytes H)

/-- The symbol under `H`. -/
noncomputable def sym (k : P.Key) (r t x : Bytes) : Option F := (hl.symbol k r t x).choose
theorem sym_gives (k r t x) : Gives H (P.symbol k r t x) (sym hl k r t x) := (hl.symbol k r t x).choose_spec.1
theorem sym_ne {k r t x c} (e : sym hl k r t x = some c) : c ≠ 0 := ((hl.symbol k r t x).choose_spec.2 c e).1

/-- The output of a simulated client. -/
noncomputable def outOf (ck : S.CK) (t : Bytes) (xd : Bytes × C.Dev) : Bytes :=
  ((sym hl (U.keyOf ck) (S.cref ck) t xd.1).map fun c => outAt P bytes H (S.cref ck) t xd.1 (P.dev xd.2 * c)).getD []

theorem cli_finish {j resp a ck t xs st} (e : cl.sessions[j]?.join = some (a, (ck, t, xs), st)) :
    ∃ f : (Leak × Option (List C.Dev)) × C.St → Cl C, (∀ o, (f o).keys = cl.keys ∧ (f o).valid = cl.valid ∧
      (f o).sessions = cl.sessions.set j (some (a, (ck, t, xs), o.2))) ∧
    (cli (.finish j resp) : DProg Q A Leak _).run (dq C H) (sv, cl) = ((C.finish st resp).eval H).map
      fun o => (([o.1.1], o.1.2.map fun δ => (xs.zip δ).map (outOf hl ck t)), sv, f o) := by
  refine ⟨fun o => { cl with
    sessions := cl.sessions.set j (some (a, (ck, t, xs), o.2))
    accepted := cl.accepted ++ (o.1.2.map fun δ => (xs.zip δ).map (outOf hl ck t)).toList.map
      fun y => ⟨a.1, a.2.1, a.2.2, y⟩
    rejected := cl.rejected + if o.1.2.isSome then 0 else 1 }, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
  rw [dq_cli]; unfold scl clients; dsimp only
  erw [keys_some e]
  dsimp only
  rw [if_neg (by simp)]
  erw [eval_bind, eval_bind, PMF.bind_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨l, δ⟩, st'⟩ => ?_)
  rcases δ with _ | δ
  · erw [PMF.pure_bind, PMF.pure_map]; rfl
  · have := gives_mapM (H := H) (l := xs.zip δ) (v := outOf hl ck t)
      (c := fun xd => (·.getD []) <$> C.fn ck xd.2 t xd.1) fun xd _ => by
        rw [Gives, eval_map, hl.fn _ _ _ _ _ (sym_gives hl ..), PMF.pure_map]; rfl
    erw [eval_bind, this, PMF.pure_bind, PMF.pure_bind, PMF.pure_map]; rfl

theorem cli_finish_none {j resp} (e : cl.sessions[j]?.join = none) :
    (cli (.finish j resp) : DProg Q A Leak _).run (dq C H) (sv, cl) = PMF.pure (([], none), sv, cl) := by
  rw [dq_cli]; unfold scl clients; dsimp only
  rcases c : cl.sessions[j]? with _ | _ | a
  · erw [c]; exact PMF.pure_map ..
  · erw [c]; exact PMF.pure_map ..
  · simp [c] at e

theorem skel_get (j : ℕ) : (Ghost.skel g).2.2[j]?.join = g.sessions[j]?.join.map (·.own) := by
  simp only [Ghost.skel, List.getElem?_map]; rcases g.sessions[j]? with _ | _ | _ <;> rfl

theorem skel_set {j : ℕ} {e : GSession C} (h : g.sessions[j]?.join = some e) (st n) (t : List (Triple × (F → F))) :
    Ghost.skel { g with sessions := g.sessions.set j (some { e with st := st }), nonces := n, tested := t } =
      Ghost.skel g := by
  simp only [Ghost.skel, List.map_set, Prod.mk.injEq, true_and]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]; split
  · subst i
    obtain ⟨hj, c⟩ := List.getElem?_eq_some_iff.1 (keys_some h)
    simp [hj, c]
  · rfl

theorem sr_set (h : Rel U H (g, tb) (d, sv, cl)) {j : ℕ} {e c e' c'} {l : List (Option Decoy)}
    (he : g.sessions[j]?.join = some e) (hc : cl.sessions[j]?.join = some c)
    (hd : ∀ i, i ≠ j → l[i]?.join = d.sessions[i]?.join)
    (k : SR U H g.servers g.nonces (some e') l[j]?.join (some c')) (i : ℕ) :
    SR U H g.servers g.nonces (g.sessions.set j (some e'))[i]?.join l[i]?.join
      (cl.sessions.set j (some c'))[i]?.join := by
  rw [join_set he, join_set hc]; split
  · subst i; exact k
  · rw [hd i ‹_›]; exact h.sr i

include hl
theorem step_cfinish (j resp) (h : Rel U H (g, tb) (d, sv, cl)) (hp : Pre H g (.cli (.finish j resp))) :
    Step U bytes H (.cli (.finish j resp)) (g, tb) (d, sv, cl) := by
  have sr := h.sr j
  rw [Pre, skel_get] at hp
  simp only [Step, hL_op, hR_op, ghost, desk, run_map]
  dsimp only at sr
  rcases he : g.sessions[j]?.join with _ | e <;> rcases hd : d.sessions[j]?.join with _ | e' <;>
    rcases hc : cl.sessions[j]?.join with _ | ⟨a, c⟩ <;> rw [he, hd, hc] at sr <;> try exact sr.elim
  · erw [cli_finish_none hc]
    simp only [pure_def, run_pure, PMF.pure_map]
    apply Agree.pure; intro _; exact ⟨rfl, h, rfl⟩
  · obtain ⟨o, rfl, len⟩ := sr
    obtain ⟨f, hf, r⟩ := cli_finish (sv := sv) (resp := resp) hl hc
    erw [r]
    simp only [run_gplain, eval_bind, PMF.map_comp, PMF.map_bind]
    rw [show ∀ (f : _ → _) (p : PMF _), p.map f = p.bind (fun a => PMF.pure (f a)) from fun _ _ => rfl]
    apply Agree.bind_same; rintro ⟨⟨l, δ⟩, st⟩ -
    have rel : Rel U H ({ g with sessions := g.sessions.set j (some { e with st := st }) }, tb)
        (d, sv, f ((l, δ), st)) := { h with
      keys := (hf _).1.trans h.keys, valid := (hf _).2.1.trans h.valid
      len := by simpa using h.len, len' := by simpa [(hf _).2.2] using h.len'
      sr := by rw [(hf _).2.2]; exact sr_set h he hc (fun _ _ => rfl) (by rw [hd]; exact ⟨o, rfl, len⟩) }
    rcases δ with _ | δ
    · simp only [pure_def, eval_pure, PMF.pure_map]
      apply Agree.pure; intro _; exact ⟨rfl, rel, skel_set he ..⟩
    · have := gives_mapM (H := H) (l := e.inputs.zip δ) (v := outOf hl e.ck e.tag) (c := fun xd => do
        let some c ← P.symbol (U.keyOf e.ck) (S.cref e.ck) e.tag xd.1 | pure []
        (fun a => bytes (P.split a).1) <$> Comp.ask (P.last (S.cref e.ck, e.tag, xd.1, P.dev xd.2 * c)))
        fun xd _ => by
          rw [Gives, eval_bind, sym_gives hl, PMF.pure_bind, outOf]
          cases sym hl _ _ _ _ <;> simp [outAt, PMF.pure_map]
      simp only [o, Option.isSome_none, Bool.false_eq_true, if_false, eval_bind]
      rw [List.take_of_length_le (by simp [len])]
      erw [this]
      simp only [pure_def, eval_pure, PMF.pure_map, PMF.pure_bind]
      have s := skel_set he st g.nonces g.tested
      simp only [o] at rel s
      apply Agree.pure; intro _; exact ⟨rfl, rel, s⟩
  · simp [he, sr.1] at hp

theorem eval_eq {i t req k} (e : sv.keys[i]?.join = some k) : (S.servers (.eval i t req) sv).eval H =
    ((S.blindEval k.1 t req).eval H).map fun r => (([r.1], r.2), sv) := by
  simp [servers, onKey_eq e]

theorem step_eval (i t req) (h : Rel U H (g, tb) (d, sv, cl)) :
    Step U bytes H (.srv (.eval i t req)) (g, tb) (d, sv, cl) := by
  obtain rfl : sv = g.servers := h.servers
  have known : ∀ (j : ℕ) e, d.sessions[j]?.join = some e → ∃ e' sk a, Known U H g.servers e' e sk a :=
    fun j e he => by
      have sr := h.sr j
      dsimp only at sr
      rw [he] at sr
      rcases hg : g.sessions[j]?.join with _ | e' <;> rcases hc : cl.sessions[j]?.join with _ | c <;>
        rw [hg, hc] at sr <;> try exact sr.elim
      exact ⟨e', sr.2.2.2.2.2.2.2⟩
  simp only [Step, hL_op, hR_op, ghost, desk, run_map, run_gplain, PMF.map_comp]
  split
  · rename_i e he
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.reduceOption_mem_iff.1 (List.mem_of_find?_eq_some he))
    obtain ⟨e', sk, a, k⟩ := known j e (by simp [hj])
    have := List.find?_some he
    simp only [Decoy.is, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at this
    obtain ⟨⟨rfl, rfl, p⟩, f⟩ := this
    rw [eval_eq hl k.key, k.again _ p.symm, run_map, dq_pub, k.forged f]
    simp only [PMF.map_comp]
    apply Agree.of_map; intro o _ _; exact ⟨rfl, h, rfl⟩
  · rw [run_map]; erw [dq_srv]
    simp only [PMF.map_comp]
    apply Agree.of_map; intro o ho _
    obtain ⟨⟨l, r⟩, s⟩ := o
    obtain rfl : s = g.servers := (onKey_leaves g.servers i _ _).run (fun q s => PMF.pure (H q, s)) () (_, ())
      (by rw [eval_eq_run]; exact (PMF.mem_support_map_iff ..).2 ⟨_, by unfold servers at ho; exact ho, rfl⟩)
    rcases r with _ | a
    · exact ⟨rfl, h, rfl⟩
    refine ⟨rfl, { h with len := by simpa using h.len, sr := fun j => ?_, nonces := ?_ }, rfl⟩
    · have sr := h.sr j
      simp only [Function.comp, Option.elim, List.getElem?_map] at sr ⊢
      rcases hd : d.sessions[j]? with _ | _ | e <;> rw [hd] at sr <;> try exact sr
      rcases hg : g.sessions[j]?.join with _ | e' <;> rcases hc : cl.sessions[j]?.join with _ | c <;>
        rw [hg, hc] at sr <;> try exact sr.elim
      simp only [Option.map, Option.join, Option.bind, id]
      split
      swap; · exact sr
      rename_i p
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, sk, b, k⟩ := sr
      simp only [Decoy.is, decide_eq_true_eq, Prod.mk.injEq] at p
      obtain ⟨rfl, rfl, p⟩ := p
      rw [eval_eq hl k.key, k.again _ p.symm] at ho
      obtain ⟨⟨l', r⟩, hr, c⟩ := (PMF.mem_support_map_iff ..).1 ho
      cases c
      cases hl.again _ _ _ _ _ _ hr
      exact ⟨a1, a2, a3, a4, a5, a6, a7, sk, a, { k with honest := by simp, forged := by simp }⟩
    · refine h.nonces.trans (.of_eq (nonces_congr ?_))
      simp only [List.map_map]
      refine List.map_congr_left fun e _ => ?_
      rcases e with _ | e
      · rfl
      · simp only [Function.comp, Option.map]; split <;> rfl

theorem step_finish {free : Q → Prop} (hs : Static U bytes free) (j resp)
    (h : Rel U H (g, tb) (d, sv, cl)) (hp : Pre H g (.finish j resp)) :
    Step U bytes H (.finish j resp) (g, tb) (d, sv, cl) := by
  obtain rfl : sv = g.servers := h.servers
  have sr := h.sr j
  rw [Pre, skel_get] at hp
  simp only [Step, hL_op, hR_op, ghost, desk]
  dsimp only at sr
  rcases he : g.sessions[j]?.join with _ | e <;> rcases hd : d.sessions[j]?.join with _ | e' <;>
    rcases hc : cl.sessions[j]?.join with _ | ⟨a, ⟨ck, t, xs⟩, st⟩ <;> rw [he, hd, hc] at sr <;>
    try exact sr.elim
  · simp only [pure_def, run_pure, PMF.pure_map]
    apply Agree.pure; intro _; exact ⟨rfl, h, rfl⟩
  · simp [he, sr.1] at hp
  obtain ⟨own, tag, ins, c, est, len, non, sk, a₀, k⟩ := sr
  cases c
  obtain ⟨f, hf, r⟩ := cli_finish (sv := g.servers) (resp := resp) hl hc
  have fin := hl.relenFin st e'.lens resp
  rw [← est] at fin
  simp only [run_map, run_gplain, run_bind, fin, PMF.map_comp]
  erw [r]
  rw [PMF.bind_map, PMF.map_bind,
    show ∀ (f : _ → _) (p : PMF _), p.map f = p.bind (fun a => PMF.pure (f a)) from fun _ _ => rfl]
  apply Agree.bind_same; rintro ⟨⟨l, δ⟩, st'⟩ ho
  have may : May H (C.finish e.st resp) ((U.relenFin e'.lens l, δ), U.setLens e'.lens st') :=
    by rw [May, fin]; exact (PMF.mem_support_map_iff ..).2 ⟨_, ho, rfl⟩
  have rel : ∀ hon fg w ts, (∀ b, hon = some b → b = a₀) → (fg = true → hon = some a₀) → Rel U H
      ({ g with sessions := g.sessions.set j (some { e with st := U.setLens e'.lens st' }), tested := ts }, tb)
      (⟨d.sessions.set j (some { e' with honest := hon, forged := fg, done := true }), d.table, w⟩,
        g.servers, f ((l, δ), st')) := fun hon fg w ts h1 h2 => { h with
    keys := (hf _).1.trans h.keys, valid := (hf _).2.1.trans h.valid
    len := by simpa using h.len, len' := by simpa [(hf _).2.2] using h.len'
    sr := by
      rw [(hf _).2.2]
      refine sr_set h he hc (fun i c => by rw [join_set hd, if_neg c]) ?_
      rw [join_set hd, if_pos rfl]
      exact ⟨own, tag, ins, rfl, rfl, len, non, sk, a₀,
        { k with honest := h1, forged := h2, live := by simp, done := fun _ => ⟨_, _, _, may⟩ }⟩
    nonces := h.nonces.trans (.of_eq (nonces_set hd (by rfl)).symm) }
  rcases δ with _ | δ
  · simp only [Function.comp, Option.map, Option.filter, pure_def, run_pure, PMF.pure_map]
    apply Agree.pure; intro _; exact ⟨rfl, rel _ _ _ _ k.honest k.forged, skel_set he ..⟩
  have nd : e'.done = false := by
    by_contra c
    obtain ⟨_, _, _, c⟩ := k.done (by simpa using c)
    cases hl.honest.once _ _ _ _ c _ _ _ may
  obtain ⟨rat, one, lδ⟩ := k.live (by simp [nd]) _ _ _ _ may
  simp only [Function.comp, Option.map, Option.filter, nd, Bool.not_false, if_true]
  rcases hh : e'.honest with _ | b
  swap
  · cases k.honest b hh
    simp only [pure_def, run_pure, PMF.pure_map]
    apply Agree.pure; intro _
    exact ⟨by simp [rat, Aux.tools], rel _ _ _ _ (by simp) (by simp), skel_set he ..⟩
  have nf : e'.forged = false := by
    by_contra c; simpa [hh] using k.forged (by simpa using c)
  refine Lift.mono_support (Φ := fun o o' => ¬ Bad P H o.2.1 → _) ?_ fun _ _ _ _ => or_iff_not_imp_left.2
  by_cases nb : Bad P H { g with
      tested := (((e.inputs.zip δ).take S.nOut).map fun xd =>
        ((e.own.getD 0, e.tag, xd.1), (P.dev xd.2 * ·))) ++ g.tested }
  · exact Lift.of_forall fun a ha _ _ c => by cases (PMF.mem_support_pure_iff ..).1 ha; exact absurd nb c
  rw [List.take_of_length_le (by simp [len]), own] at nb
  have z : ∀ l : List Bytes, ∀ δ : List C.Dev, ∀ Y : Bytes × C.Dev → Bytes, l.zip ((l.zip δ).map Y) =
      (l.zip δ).map fun xd => (xd.1, Y xd) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => rintro (_ | ⟨b, δ⟩) Y <;> simp [ih]
  have chk : ∀ xd ∈ e.inputs.zip δ, (Prod.snd <$> srv (.check e'.i e'.tag xd.1 (outOf hl e.ck e.tag xd)) :
      DProg Q A Leak Bool).run (dq C H) (g.servers, f ((l, some δ), st')) =
      PMF.pure (decide (P.dev xd.2 = 1), g.servers, f ((l, some δ), st')) := fun xd hx => by
    have s := sym_gives hl (P.key sk) (S.ref sk) e'.tag xd.1
    obtain ⟨⟨l₁, c⟩, -⟩ := eval_check hs hl (outOf hl e.ck e.tag xd) k.key s
    have s' : Gives H (symbolAt P g.servers (e'.i, e'.tag, xd.1))
        ((sym hl (P.key sk) (S.ref sk) e'.tag xd.1).map (S.ref sk, ·)) := by
      rw [Gives, symbolAt_eq k.key, eval_map, s, PMF.pure_map]
    rw [run_map]; erw [dq_srv, c]
    simp only [PMF.pure_map, outOf, k.ref, k.keyOf, tag]
    congr 2
    rcases hc : sym hl (P.key sk) (S.ref sk) e'.tag xd.1 with _ | c <;> rw [hc] at s'
    · exact absurd (.inr ⟨_, non _ (ins ▸ (List.of_mem_zip hx).1), by simp [k.key], s'⟩) nb
    by_cases a : P.dev xd.2 = 1
    · simp [a]
    have := fun b => nb (.inl ⟨_, List.mem_append_left _ (List.mem_map_of_mem hx), _, c, tag ▸ s',
      fun b => a (mul_left_eq_self₀.1 b |>.resolve_right (sym_ne hl hc)), b⟩)
    rw [decide_eq_false a]
    exact decide_eq_false fun b => this (tag ▸ (hs.bytes_inj (Option.some.inj b)).symm)
  have all : ((e.inputs.zip δ).all fun xd => decide (P.dev xd.2 = 1)) = true ↔ ∀ x ∈ δ, P.dev x = 1 := by
    conv_rhs => rw [← List.map_snd_zip (l₁ := e.inputs) (l₂ := δ) (by omega)]
    simp only [List.all_eq_true, decide_eq_true_eq, List.forall_mem_map]
  dsimp only
  rw [← ins, z, List.map_map, run_bind]
  erw [run_every chk]
  rw [PMF.pure_bind]
  by_cases a : ∀ x ∈ δ, P.dev x = 1
  · rw [if_pos ⟨all.2 a, by simp [len, lδ]⟩]
    cases one fun x hx => (hs.dev_one x).1 (a x hx)
    erw [run_pure, PMF.pure_map]
    refine Lift.of_forall fun _ ha _ hb _ => ?_
    cases (PMF.mem_support_pure_iff ..).1 ha; cases (PMF.mem_support_pure_iff ..).1 hb
    refine (⟨?_, ins ▸ rel _ _ _ _ (fun _ c => (Option.some.inj c).symm) (fun _ => rfl), skel_set he ..⟩)
    have : δ.map P.dev = e.inputs.map fun _ => 1 := List.ext_getElem (by simp [len, lδ]) fun i _ _ => by
      simpa using a _ (List.getElem_mem _)
    exact congrArg (_, some ·) this
  · rw [if_neg fun b => a (all.1 b.1), run_map]
    erw [dq_srv, eval_eq hl k.key]
    refine Lift.map_right (Lift.map_right (Lift.map_right (Lift.map_right (Lift.of_forall ?_))))
    rintro _ ha ⟨l₂, r⟩ hr -
    cases (PMF.mem_support_pure_iff ..).1 ha
    cases k.answer _ hr
    refine ⟨?_, ins ▸ rel _ _ _ _ (by simp) (by simp), skel_set he ..⟩
    have : ∃ x ∈ δ, P.dev x ≠ 1 := by simpa using a
    simp [Aux.tools, ← rat, this]

end Sylvanite.Final.Uc.T11
