import Sylvanite.Proof.Math.Uc.RefuseT11Rel
/-! The ghost and the desk agree on last, out, test, server operations other than eval, load, and the two starts. -/
open ENNReal
namespace Sylvanite.Final.Uc.T11
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A} {α β : Type}
set_option linter.unusedSectionVars false
variable {g : Ghost C F} {tb : Tab Q O F} {d : Desk Q O F} {sv : S.Servers} {cl : Cl C}

theorem Agree.pure {p : α → Ghost C F → Prop} {a b}
    (h : ¬ Bad P H a.2.1 → a.1 = b.1 ∧ Rel U H a.2 b.2 ∧ p a.1 a.2.1) :
    Agree U H p (PMF.pure a) (PMF.pure b) :=
  Lift.of_forall (by simpa using or_iff_not_imp_left.2 h)

theorem Agree.of_map {p : α → Ghost C F → Prop} {μ : PMF β} {u v}
    (h : ∀ c ∈ μ.support, ¬ Bad P H (u c).2.1 → (u c).1 = (v c).1 ∧ Rel U H (u c).2 (v c).2 ∧
      p (u c).1 (u c).2.1) : Agree U H p (μ.map u) (μ.map v) :=
  Lift.of_map μ u v fun c hc => by exact or_iff_not_imp_left.2 (h c hc)

theorem Agree.bind_same {p : α → Ghost C F → Prop} {μ : PMF β} {u v}
    (h : ∀ c ∈ μ.support, Agree U H p (u c) (v c)) : Agree U H p (μ.bind u) (μ.bind v) :=
  Lift.bind_same μ h

/-- The goal for one operation. -/
abbrev Step (U : Aux P) (bytes : O → Bytes) (H : Q → A) (q : Op Q F) (s : Ghost C F × Tab Q O F)
    (t : Desk Q O F × S.Servers × Cl C) : Prop :=
  Agree U H (fun r g' => Eff H s.1 g' q r) (hL U bytes H (.inr q) s) (hR U bytes H (.inr q) t)

theorem step_last (q n) (h : Rel U H (g, tb) (d, sv, cl)) :
    Step U bytes H (.last q n) (g, tb) (d, sv, cl) := by
  obtain rfl : d.table = tb := h.table
  simp only [Step, hL_op, hR_op, ghost, desk, run_map, run_ask, rq, run_bind, dq_pub, eval_ask,
    PMF.pure_map, PMF.pure_bind, lookup, run_coin, PMF.map_comp]
  apply Agree.of_map; intro c _ _; exact ⟨rfl, { h with table := rfl }, rfl⟩

theorem symbolAt_gives (hl : Laws U bytes H) (sv : S.Servers) (p) : ∃ o, Gives H (symbolAt P sv p) o := by
  unfold symbolAt; split
  · obtain ⟨o, e, -⟩ := hl.symbol ..
    exact ⟨_, by rw [Gives, eval_map, e, PMF.pure_map]⟩
  · exact ⟨_, rfl⟩

theorem step_out (hl : Laws U bytes H) (p δ n) (h : Rel U H (g, tb) (d, sv, cl)) :
    Step U bytes H (.out p δ n) (g, tb) (d, sv, cl) := by
  obtain rfl : d.table = tb := h.table
  obtain ⟨o, e⟩ := symbolAt_gives hl g.servers p
  simp only [Step, hL_op, hR_op, ghost, desk, run_map, run_ask, rq, run_bind, run_gplain, e,
    PMF.pure_map, PMF.pure_bind, lookup, run_coin, PMF.map_comp]
  apply Agree.of_map; intro c _ _; exact ⟨by simp, { h with table := rfl }, rfl⟩

theorem onKey_eq {γ} {s : S.Servers} {i k} (e : s.keys[i]?.join = some k) (a : γ) (c) :
    S.onKey s i a c = (·, s) <$> c k.1 k.2 := by
  obtain ⟨_, h, rfl⟩ : ∃ x, s.keys[i]? = some x ∧ x = some k := by simpa [Option.join_eq_some_iff] using e
  simp [onKey, h]

variable (P bytes H) in
/-- The output at a symbol. -/
def outAt (ref t x : Bytes) (v : F) : Bytes := bytes (P.split (H (P.last (ref, t, x, v)))).1

variable {free : Q → Prop} (hs : Static U bytes free) (hl : Laws U bytes H)
include hs hl

theorem eval_check {sv : S.Servers} {i t x k o} (y) (e : sv.keys[i]?.join = some k)
    (ho : Gives H (P.symbol (P.key k.1) (S.ref k.1) t x) o) :
    (∃ l, Gives H (S.servers (.check i t x y) sv)
      ((l, decide (o.map (outAt P bytes H (S.ref k.1) t x) = some y)), sv)) ∧
    ∃ l, Gives H (S.servers (.value i t x) sv) ((l, o.map (outAt P bytes H (S.ref k.1) t x)), sv) := by
  obtain ⟨o', a, -, l, _, _, c, -, -, -, b⟩ := hl.last.point k.1 t x
  obtain ⟨l', b, -⟩ := b y
  obtain rfl := (Gives.eq a (Gives.may (hl.point _ _ _ _ ho))).symm
  have : ∀ o : Option F, (o.map fun c => P.last (S.ref k.1, t, x, c)).map (fun q => P.out q (H q)) =
      o.map (outAt P bytes H (S.ref k.1) t x) := fun o => by cases o <;> simp [outAt, hs.out]
  rw [this] at b c
  exact ⟨⟨[l'], by simp [Gives, servers, onKey_eq e, b, PMF.pure_map]⟩,
    [l], by simp [Gives, servers, onKey_eq e, c, PMF.pure_map]⟩

theorem step_test (p ref v) (h : Rel U H (g, tb) (d, sv, cl)) (hp : Pre H g (.test p ref v)) :
    Step U bytes H (.test p ref v) (g, tb) (d, sv, cl) := by
  obtain ⟨k, e, rfl⟩ := hp
  obtain rfl : sv = g.servers := h.servers
  obtain ⟨o, ho, -⟩ := hl.symbol (P.key k.1) (S.ref k.1) p.2.1 p.2.2
  obtain ⟨⟨l, c⟩, -⟩ := eval_check hs hl (outAt P bytes H (S.ref k.1) p.2.1 p.2.2 v) e ho
  have s : Gives H (symbolAt P g.servers p) (o.map (S.ref k.1, ·)) := by
    rw [Gives, symbolAt_eq e, eval_map, ho, PMF.pure_map]
  rw [outAt] at c
  simp only [Step, hL_op, hR_op, ghost, desk, run_map, run_bind, run_gplain, s, dq_pub,
    eval_ask, PMF.pure_map, PMF.pure_bind]
  erw [dq_srv, c]
  simp only [PMF.pure_map]
  apply Agree.pure; intro nb; refine ⟨?_, { h with }, rfl⟩
  clear c
  rcases o with _ | c
  · simp
  by_cases a : c = v
  · simp [a, outAt]
  · have := fun b => nb (.inl ⟨(p, fun _ => v), .head _, _, c, s, Ne.symm a, b⟩)
    exact (decide_eq_false (by simpa using a)).trans (decide_eq_false fun b =>
      this (hs.bytes_inj (Option.some.inj b)).symm).symm

omit hs in
theorem step_srv (q : Srv) (hq : ∀ i t r, q ≠ .eval i t r) (h : Rel U H (g, tb) (d, sv, cl)) :
    Step U bytes H (.srv q) (g, tb) (d, sv, cl) := by
  obtain rfl : sv = g.servers := h.servers
  have : desk P bytes U.tools (.srv q) d = (·, d) <$> srv q := by
    cases q <;> first | rfl | exact absurd rfl (hq _ _ _)
  simp only [Step, hL_op, hR_op, ghost, this, run_map, run_gplain, dq_srv, PMF.map_comp]
  apply Agree.of_map; intro o ho _; refine ⟨rfl, ?_⟩
  by_cases k : q.wKey = 0
  · have := (servers_keys q g.servers k).run (fun q s => PMF.pure (H q, s)) () (o, ())
      (by rw [eval_eq_run]; exact (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩)
    dsimp only at this
    refine ⟨{ h with servers := rfl, good := by simpa [Good, this.1, this.2] using h.good
                     sr := fun j => (h.sr j).mono (by simp [this.1]) (List.Subset.refl _) }, ?_⟩
    cases q <;> first | (cases k; done) | simp [Eff, Ghost.skel, this.1]
  · obtain ⟨src, rfl⟩ : ∃ src, q = .key src := by cases q <;> simp_all [Srv.wKey]
    obtain ⟨a, k, b, c⟩ := may_key hl h.good ho
    exact ⟨{ h with servers := rfl, good := a
                    sr := fun j => (h.sr j).mono (by simp [b]) (List.Subset.refl _) },
      k, by simp [Ghost.skel, b], c⟩

omit hs in
theorem step_load (ld) (h : Rel U H (g, tb) (d, sv, cl)) :
    Step U bytes H (.cli (.load ld)) (g, tb) (d, sv, cl) := by
  have hk : cl.keys = g.clients.keys := h.keys
  have hv : cl.valid = g.clients.valid := h.valid
  simp only [Step, hL_op, hR_op, ghost, desk, run_map, run_gplain, PMF.map_comp]
  erw [dq_cli, PMF.map_comp]
  rcases ld with ⟨pk, r⟩ | ⟨sh, r⟩
  · obtain ⟨⟨l, k⟩, e⟩ := hl.key.validate pk r
    rw [show (scl C (.load (.full pk r)) cl).eval H = ((S.validate pk r).eval H).bind _ from eval_bind .., e]
    simp only [clients, eval_bind, e, PMF.pure_bind, pure_def, eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, eval_pure, PMF.pure_map]
    apply Agree.pure; intro _; exact ⟨rfl, { h with
      keys := congrArg (· ++ [k]) hk, valid := congrArg (· ++ _) hv },
      k, rfl, fun _ _ c => by cases c; exact ⟨l, e⟩⟩
  · obtain ⟨⟨l, k⟩, e⟩ := hl.key.stored sh r
    by_cases c : r ∉ g.clients.valid.map Prod.fst
    · rw [show scl C (.load (.short sh r)) cl = _ from if_pos (hv ▸ c)]
      simp only [clients, if_pos c, pure_def, eval_pure, PMF.pure_map]
      erw [eval_pure, PMF.pure_map]
      apply Agree.pure; intro _; exact ⟨rfl, { h with keys := congrArg (· ++ [none]) hk }, _, rfl, nofun⟩
    · rw [show (scl C (.load (.short sh r)) cl).eval H = ((S.stored sh r).eval H).bind _ from
        (congrArg (Comp.eval H) (if_neg (hv ▸ c))).trans (eval_bind ..), e]
      simp only [clients, if_neg c, eval_bind, e, PMF.pure_bind, pure_def, eval_pure, PMF.pure_map]
      erw [PMF.pure_bind, eval_pure, PMF.pure_map]
      apply Agree.pure; intro _; exact ⟨rfl, { h with keys := congrArg (· ++ [k]) hk }, _, rfl, nofun⟩

omit hs hl in
theorem sr_append (h : Rel U H (g, tb) (d, sv, cl)) {n a b c} (hn : g.nonces ⊆ n)
    (e : SR U H g.servers n a b c) (j : ℕ) : SR U H g.servers n (g.sessions ++ [a])[j]?.join
      (d.sessions ++ [b])[j]?.join (cl.sessions ++ [c])[j]?.join := by
  rw [join_append, join_append, join_append, show d.sessions.length = _ from h.len,
    show cl.sessions.length = _ from h.len']
  split
  exacts [e, (h.sr j).mono List.prefix_rfl hn]

omit hs hl in
theorem keys_some {γ} {l : List (Option γ)} {k : ℕ} {a} (e : l[k]?.join = some a) : l[k]? = some (some a) := by
  simpa [Option.join_eq_some_iff] using e

omit hs hl in
theorem cli_start (k t xs) : (scl C (.start k t xs) cl).eval H =
    match cl.keys[k]?.join with
    | none => PMF.pure (([], none), { cl with sessions := cl.sessions ++ [none] })
    | some ck => ((C.start ck t (xs.map List.length)).eval H).map fun o => (([o.1], o.2.map Prod.fst),
        { cl with sessions := cl.sessions ++ [o.2.map fun r => ((S.cref ck, t, xs), (ck, t, xs), r.2)] }) := by
  rcases e : cl.keys[k]? with _ | _ | ck <;> unfold scl clients <;> dsimp only <;> erw [e]
  · rfl
  · rfl
  · refine (eval_bind ..).trans ((congrArg (PMF.bind · _) (eval_map ..)).trans ((PMF.bind_map ..).trans ?_))
    refine congrArg (PMF.bind _) (funext fun o => ?_)
    rcases o with ⟨l, _ | o⟩ <;> rfl

omit hs hl in
theorem nonces_append (l : List (Option Decoy)) (a : Option Decoy) (t t' : Tab Q O F) (w w') :
    Desk.nonces ⟨l ++ [a], t, w⟩ = Desk.nonces ⟨l, t', w'⟩ ++
      (a.map fun e => e.inputs.map (e.i, e.tag, ·)).getD [] := by
  cases a <;> simp [Desk.nonces, List.reduceOption_append]

omit hs in
theorem step_cstart (k t xs) (h : Rel U H (g, tb) (d, sv, cl)) :
    Step U bytes H (.cli (.start k t xs)) (g, tb) (d, sv, cl) := by
  have hk : cl.keys = g.clients.keys := h.keys
  have hk' : cl.keys[k]?.join = g.clients.keys[k]?.join := by rw [hk]
  have n := h.nonces
  simp only [Step, hL_op, hR_op, ghost, desk, run_map, PMF.map_comp]
  erw [dq_cli, cli_start, hk']
  have len := h.len
  have len' := h.len'
  cases g.clients.keys[k]?.join with
  | none =>
    simp only [pure_def, run_pure, PMF.pure_map]
    apply Agree.pure; intro _; exact (⟨rfl, { h with
      len := by simpa using len, len' := by simpa using len'
      sr := sr_append h (List.Subset.refl _) (by exact trivial)
      nonces := by simpa [nonces_append _ _ _ d.table _ d.won] using n }, none, by simp [Ghost.skel], rfl⟩)
  | some ck =>
    simp only [run_map, run_gplain, PMF.map_comp]
    apply Agree.of_map; intro o ho _; refine ⟨rfl, { h with
      len := by simpa using len, len' := by simpa using len'
      sr := sr_append h (List.Subset.refl _) ?_
      nonces := by simpa [nonces_append _ _ _ d.table _ d.won] using n }, o.2.map fun _ => none,
      by simp [Ghost.skel, Function.comp_def], by cases o.2 <;> rfl⟩
    rcases o with ⟨l, _ | o⟩
    exacts [trivial, ⟨rfl, rfl, by simpa using (hl.start _ _ _ _ _ ho).1⟩]

omit hs hl in
theorem mem_draw {n} : ∀ ys ∈ (draw O n).support, ys.length = n := by
  induction n with
  | zero => simp [draw]
  | succ n ih => simpa [draw] using fun _ _ _ h e => e ▸ congrArg (· + 1) (ih _ h)

theorem step_start (i pk k t lens) (h : Rel U H (g, tb) (d, sv, cl)) (hp : Pre H g (.start i pk k t lens)) :
    Step U bytes H (.start i pk k t lens) (g, tb) (d, sv, cl) := by
  obtain ⟨sk, l₀, ck, e, e', hv⟩ := hp
  have hk : cl.keys = g.clients.keys := h.keys
  have hk' : cl.keys[k]?.join = g.clients.keys[k]?.join := by rw [hk]
  have n := h.nonces
  have len := h.len
  have len' := h.len'
  have made := h.good.1 _ (List.mem_of_getElem? (keys_some e))
  simp only [Step, hL_op, hR_op, ghost, desk, e', Aux.tools]
  by_cases ok : U.okLens lens
  · simp only [ok, if_true, run_map, run_bind, run_coin, run_gplain,
      PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    apply Agree.bind_same; intro ys hy
    have ly := mem_draw ys hy
    have rl := hl.relen ck t lens _ ok (hs.nonce ys ly)
    erw [dq_cli, cli_start, hk', e']
    rw [rl, List.take_of_length_le ly.le]
    simp only [PMF.map_comp]
    rw [show (ys.map bytes).map List.length = ys.map fun y => (bytes y).length from List.map_map ..]
    apply Agree.of_map; intro o ho _; refine ?_
    have ho' := (PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩ |> (rl ▸ · : _ → May H (C.start ck t lens) _)
    rcases o with ⟨l, _ | ⟨req, st⟩⟩
    · exact ⟨rfl, { h with
        len := by simpa using len, len' := by simpa using len'
        sr := sr_append h (List.Subset.refl _) (by exact trivial)
        nonces := by simpa [nonces_append _ _ _ d.table _ d.won] using n }, none, by simp [Ghost.skel], nofun⟩
    obtain ⟨s, hs', l', hm⟩ := made
    obtain ⟨a, a1, a2, a3, -⟩ := hl.honest.answer s hs' l' sk pk hm l₀ ck hv t lens _ _ _ ho'
    refine ⟨rfl, { h with
        len := by simpa using len, len' := by simpa using len'
        sr := sr_append h (List.subset_append_right ..) ⟨rfl, rfl, rfl, rfl, rfl, by simpa using ly,
          fun x hx => List.mem_append_left _ (List.mem_map_of_mem hx), sk, a,
          e, hl.pinned _ _ _ _ hv, hl.keyOf _ _ _ _ ⟨s, hs', l', hm⟩ hv, a2, a3, nofun, nofun, ?_, nofun⟩
        nonces := ?_ }, some (some i), by simp [Ghost.skel], nofun⟩
    · exact fun _ r l δ st' hf => ⟨(hl.ratio _ _ _ _ _ _ ho' a a1 _ _ _ _ hf).1,
        (hl.ratio _ _ _ _ _ _ ho' a a1 _ _ _ _ hf).2,
        (hl.honest.devs _ _ _ _ _ _ ho' _ _ _ _ hf).trans (hl.start _ _ _ _ _ ho').1⟩
    · simpa [nonces_append _ _ _ d.table _ d.won] using List.perm_append_comm.trans (n.append_right _)
  · have b : (blanks lens).map List.length = lens := by simp [blanks, Function.comp_def]
    simp only [ok, Bool.false_eq_true, if_false, pure_def, pure_bind', run_map, run_gplain]
    erw [dq_cli, cli_start, hk', e', b]
    simp only [PMF.map_comp]
    apply Agree.of_map; intro o ho _; refine ?_
    rcases o with ⟨l, _ | o⟩
    · exact ⟨rfl, { h with
        len := by simpa using len, len' := by simpa using len'
        sr := sr_append h (List.Subset.refl _) (by exact trivial)
        nonces := by simpa [nonces_append _ _ _ d.table _ d.won] using n }, none, by simp [Ghost.skel], nofun⟩
    · exact absurd (hl.start _ _ _ _ _ ho).2.1 ok

end Sylvanite.Final.Uc.T11
