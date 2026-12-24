import Graupel.Turns.Crew.Proof.FollowOpen
/-! # Graupel by turns: the first online round on both sides -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans} {α β : Type}
  {u : Late} {γ : Ghost E} {side : Side E} {s : State E} {r : ℕ} {S : Finset Party} {rid view : Digest} {I : Finset Attempt} {msg : Bytes}
  {t : Task} {x : Bodies} {kept : ByAttempt (Kept E)}

variable (F C g) in
def gatesOut (p : Secrets) (e : Record) : ByParty Key :=
  eval g ((among (e.crew.erase e.party) fun j => gateValue p (F.hash e.high) j j).via (answers F C true p))
theorem left_open (run : s.run r = .idle) (batch : s.batch rid = some (.ready t view x kept)) (ok : Z.Opens S t.signers I kept) :
    let e : Record := ⟨s.secrets.id, r, t.signers, rid, view, I, S, muOf g s.secrets.table.pk msg, msg⟩
    let p := Ghost.act F Z C call lowCell r (.opening S rid I msg) s (u, γ)
    NoDraw p ∧ eval g p = ((.openers (F.hash e.high) e.crew (fun a => (if a ∈ I then kept a else none).map fun k =>
        let y := g (.inr (.inl (.own (e.session F) a)))
        if (e.session F, a) ∈ u.touched then xor k.opener (xor y (u.hides (e.session F) a)) else y) (gatesOut F C g s.secrets e),
      stateAfter e t x kept s (F.hash e.high)), lateAfter F C e kept u, ghostAfter F e γ) := by
  intro e p
  simp only [p, Ghost.act, Late.opening, Common.via_self, run, batch]
  rw [if_pos ok]
  refine ⟨noDraw_map _ (noDraw_bind (p := digest ..) (fun _ _ => trivial) fun _ => noDraw_bind
    (noDraw_via (valued_among _ fun _ => valued_gate ..).2 (noDraw_answers _)) fun _ => noDraw_bind (noDraw_each fun a => ?_)
      fun _ => trivial), ?_⟩
  · cases (if a ∈ I then kept a else none); exacts [trivial, fun _ => trivial]
  have mu : eval g (digest (fun y => oraCell (.H y)) s.secrets.table.pk msg) = muOf g s.secrets.table.pk msg := rfl
  rw [eval_map, eval_bind, mu, eval_bind, eval_bind, eval_pure, eval_each]
  refine Prod.ext (Prod.ext (congrArg (Output.openers _ _ · _) (funext fun a => ?_)) rfl) rfl
  cases (if a ∈ I then kept a else none) <;> rfl
theorem left_refused (no : ∀ t view x kept, s.run r = .idle → s.batch rid = some (.ready t view x kept) → ¬ Z.Opens S t.signers I kept) :
    Ghost.act F Z C call lowCell r (.opening S rid I msg) s (u, γ) = pure ((.other .refused, s), u, γ) := by
  simp only [Ghost.act, Late.opening, Common.via_self]
  split
  · next a b => rw [if_neg (no _ _ _ _ a b)]; rfl
  · rfl
theorem right_refused (no : ∀ t view x kept, s.run r = .idle → s.batch rid = some (.ready t view x kept) → ¬ Z.Opens S t.signers I kept) :
    act (F := F) (Z := Z) C r (.opening S rid I msg) s side = pure ((.other .refused, s), side) := by
  simp only [act]
  split
  · next a b => rw [if_neg (no _ _ _ _ a b)]
  · rfl
theorem calm_unmasked (p : Secrets) (z a) : Only Calm (unmasked (F := F) (Z := Z) C p side z a) ∧ NoDraw (unmasked (F := F) (Z := Z) C p side z a) :=
  ⟨(calm_ask _).map, fun _ => trivial⟩
variable (Z C g) in
def opened (p : Secrets) (side : Side E) (z : Session) (a : Attempt) : Opener := eval (calm g) (unmasked (F := F) (Z := Z) C p side z a)
theorem right_open {p : Secrets} {table} {d : Low F Z} (sec : s.secrets = bareSecrets C p) (tb : p.table = table) (run : s.run r = .idle)
    (batch : s.batch rid = some (.ready t view x kept)) (ok : Z.Opens S t.signers I kept) {y d' l l'} :
    let e : Record := ⟨p.id, r, t.signers, rid, view, I, S, muOf g table.pk msg, msg⟩
    (∀ X, under C g (pass p.id r (request e Z table side.seen)) (d, l) X = X (.openers y.1 y.2.1 y.2.2) (d', l')) → ∀ X,
    under C g (act C r (.opening S rid I msg) s side) (d, l) X = X ((.openers (F.hash e.high) e.crew (fun a => if a ∉ I then none else
        some (xor (if (e.session F, a) ∈ side.touched then opened (F := F) Z C g s.secrets (sideMid F C e side y) (e.session F) a else 0)
          (g (.inr (.inl (.own (e.session F) a)))))) (gatesOut F C g p e), stateAfter e t x kept s (F.hash e.low)),
      sideAfter F C e side y) (d', l') := by
  intro e passes X
  subst tb
  obtain ⟨_, rn, bt⟩ := s
  obtain rfl : _ = bareSecrets C p := sec
  change rn r = _ at run
  change bt rid = _ at batch
  have idE : (bareSecrets C p).id = p.id := rfl
  have tbE : (bareSecrets C p).table = p.table := rfl
  simp only [act, run, batch, idE, tbE]
  rw [if_pos ok, under_bind, under_digest, under_bind]
  refine (passes _).trans ((under_bind ..).trans ((under_valued g p (valued_among _ fun _ => valued_gate ..) ..).trans ?_))
  rw [under_bind, under_calm C g (noDraw_each fun a => ?_) (only_each fun a => ?_), under_pure, eval_each]
  · refine congrArg (X · _) (Prod.ext (Prod.ext (congrArg (Output.openers _ _ · _) (funext fun a => ?_)) rfl) rfl)
    by_cases m : a ∈ I
    · rw [if_neg (not_not.2 m), if_neg (not_not.2 m), eval_bind, eval_map]
      exact congrArg (fun o => some (xor o _)) (apply_ite (Hop.eval (calm g)) ..)
    · rw [if_pos m, if_pos m]; rfl
  · by_cases m : a ∉ I
    · rw [if_pos m]; trivial
    · rw [if_neg m]; refine fun _ => noDraw_map _ ?_
      split_ifs; exacts [(calm_unmasked ..).2, trivial]
  · exact .ite trivial ((calm_read _).bind fun _ => .map (.ite (calm_unmasked ..).1 trivial))
theorem openings : Openings := fun keeps one _ E F Z C g table handle i r x kind =>
    sim_of fun c u γ d l w side y X X' h ok hi e le top bad => by
  obtain ⟨S, rid, I, msg, rfl⟩ := kind _ y e
  have kept' := eval_leaves ((keeps E F Z C _ _ call lowCell handle c.state u γ h.sound).2 i hi r (.opening S rid I msg) nofun) g
  obtain ⟨id, hd⟩ := h.sound.secrets i hi
  obtain ⟨tb, tT, tN⟩ := h.sizes i hi
  obtain ⟨cmd, rfl, asks, signs⟩ := input_opening e
  have low := h.lowered i hi
  have copy : w.state i = bare C (lowered (c.state i) (γ.under i)) := (h.copies i hi).trans (congrArg _ low)
  by_cases go : ∃ t view x kept, (c.state i : State E).run r = .idle ∧ (c.state i : State E).batch rid = some (.ready t view x kept) ∧
    Z.Opens S t.signers I kept
  swap
  · erw [left_refused fun t v x k a b o => go ⟨t, v, x, k, a, b, o⟩, right_refused (s := w.state i) fun t v x k a b o => go ?_, under_pure]
    · exact (avg_pure ..).trans_le (le _ (_, u, γ) ((_, side), d, l) (h.refusing i r _))
    rw [copy] at a b
    change bareRun (lowRun _ ((c.state i : State E).run r)) = _ at a
    change ((c.state i : State E).batch rid).map bareBatch = _ at b
    obtain ⟨z, hz, b⟩ := Option.map_eq_some_iff.1 b
    rcases z with _ | ⟨t, v, x, k⟩ | _ <;> cases b
    refine ⟨t, v, x, k, ?_, hz, o.1, o.2.1, o.2.2.1, fun a m => by simpa using o.2.2.2 a m⟩
    revert a; cases (c.state i : State E).run r <;> first | exact fun _ => rfl | nofun
  obtain ⟨t, view, x, kept, run, batch, opens⟩ := go
  obtain ⟨still, val⟩ := left_open (F := F) (C := C) (g := g) (u := u) (γ := γ) (msg := msg) run batch opens
  rw [val] at kept'
  rw [fixed_eval g still, avg_pure, val]
  rw [id, tb] at kept' ⊢
  rw [id, tb] at signs
  clear val still
  set e : Record := ⟨i, r, t.signers, rid, view, I, S, muOf g table.pk msg, msg⟩ with he
  have secLow : (d.state i : State E).secrets = (c.state i : State E).secrets := by rw [low]; rfl
  have allowed : Out.Allowed F.toPrimitives _ _ d i r (request e Z table γ.seen) := allowed_of h.logs ok
    ((Nat.zero_add _).trans_le (h.logs.blocks.trans (blocks_add ..))) (attempts_open (e := e) h.logs asks _ _ _) fun _ => rfl
  have moved : Out.moved (d.state i : State E) r (request e Z table γ.seen) =
      Graupel.step (d.state i) r (.sign t.signers rid I (firstOf γ.seen e.μ msg)) := by
    simp only [Out.moved, request, Graupel.input, secLow, tb, tT, tN, if_true]; rfl
  obtain ⟨quiet, sent⟩ := sign_value (F := F) (C := C) (g := g) (s := d.state i) (r := r) (t := t) (rid := rid) (view := view) (x := x)
    (kept := kept) (I := I) (m := firstOf γ.seen e.μ msg) (by rw [low]; exact congrArg (lowRun _) run) (by rw [low]; exact batch)
    opens.2.2 e ⟨by rw [secLow, id], rfl, rfl, rfl, by rw [secLow, tb]; exact (firstOf_mu h.seen).symm⟩
  have pass := under_step C g allowed (moved ▸ quiet) l
  simp only [moved, sent] at pass
  rw [secLow] at pass
  have right := right_open (g := g) (side := side) (msg := msg) (kept := fun a => (kept a).map blank) (r := r) (x := x) (view := view)
    (y := lowSent F C e kept g (c.state i : State E).secrets) (h.copy g hi) tb (by rw [copy]; exact congrArg (bareRun <| lowRun _ ·) run)
    (by rw [copy]; exact congrArg (Option.map bareBatch) batch)
    (⟨opens.1, opens.2.1, opens.2.2.1, fun a m => by simpa using opens.2.2.2 a m⟩ : Z.Opens S t.signers I _)
    (by rw [id, h.same.2.2.2]; exact pass)
  rw [right, id]
  by_cases apart : Apart F.toPrimitives (e.low :: e.high :: side.hashed)
  swap; · exact (top _).trans (bad _ (_, _, _) apart)
  have next := h.opened (e := e) batch opens.2.2 one hi kept'.1 apart rfl (Eq.refl (muOf g table.pk msg)) ok asks signs kept'.2.1
  rw [show (fun a => if a ∉ I then none else _) = _ from funext fun a => ?_]
  · exact le _ (_, _, _) ((_, _), _, _) (next _ _)
  by_cases m : a ∈ I
  swap; · rw [if_pos m, if_neg m]; rfl
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (opens.2.2.2 a m)
  obtain ⟨zero, -, op⟩ := h.unread (e := e) batch opens.2.2 m
  rw [if_neg (not_not.2 m), if_pos m, hk, h.same.2.2.1, Option.map_some]
  dsimp only
  split_ifs with touched
  swap; · rw [zero_xor]
  rw [zero, xor_zero]
  have n := next (fun _ => none) fun _ => none
  obtain ⟨o, own, -⟩ := n.below e (List.mem_cons_self ..)
  have := unmasked_eq (side := sideMid F C e side _) g one n.sound n.apart (fun e he => let ⟨_, v, _⟩ := n.below e he; congrArg (·.2.2) v)
    (List.mem_cons_self ..) (fun z v => kept'.2.1.sent (op touched z v)) (a := a) (o := k.opener)
    ((congrFun (update_self i _ side.below) _).trans ((update_self ..).trans (by erw [secrets_after]; rfl)))
    (by erw [secrets_after]; simp only [e, m, if_true, hk]; rfl) (d, l) fun o _ => indB (o = k.opener)
  rw [under_calm C g (calm_unmasked ..).2 (calm_unmasked ..).1] at this
  erw [secrets_after] at this
  rw [opened, h.copy g hi, show Hop.eval _ _ = k.opener by simpa [indB] using this]
end Graupel.Turns.Crew.Follow
