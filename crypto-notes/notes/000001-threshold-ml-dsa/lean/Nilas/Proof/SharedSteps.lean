import Nilas.Proof.SharedInv
/-! # One step of a machine against one step of the reduction -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
variable {P : Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.PK] {n : ℕ}
variable {γ : (x : Point I.PK P.b) → x.Ans} {a : Rho × Mat} {keys : Fin n → I.PK × I.SK} {s : Relay P I n} {g : State P I}

variable (a keys) in
/-- Nilas's host, with the identity keys signing. -/
def below (x : Move P I) (g : State P I) : Code I.PK P.b (x.Reply × State P I) :=
  (host P I a x g).via (signing P I (List.ofFn keys))
omit [Inhabited I.PK] in
theorem serve_move (x : Move P I) (g : State P I) : (move x).serve (below a keys) g = below a keys x g := serve_call ..
omit [Inhabited I.PK] in
theorem below_point (x) (g : State P I) : below a keys (.point x) g = (·, g) <$> call x := rfl
omit [Inhabited I.PK] in
theorem serve_onPoints {α : Type} (p : Code I.PK P.b α) (g : State P I) :
    (onPoints p).serve (below a keys) g = (·, g) <$> p := by
  induction p with
  | ret x => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
omit [Inhabited I.PK] in
theorem via_onRun {α : Type} {ℓ r} (e : g.runs ℓ = some r) (c : r.p ∉ g.corrupt)
    (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
    (onRun P I ℓ g f).via (signing P I (List.ofFn keys)) = f r >>= fun x => pure (x.1, put g ℓ x.2) := by
  simp only [onRun, e, if_neg c, via_bind, lift_via]; rfl
omit [Inhabited I.PK] in
theorem via_signBy (i : Fin n) (m) : (signBy P I i m).via (signing P I (List.ofFn keys)) = onH P I (I.sign (keys i).2 m) := by
  have : signing P I (List.ofFn keys) (.inr (i, m)) = onH P I (I.sign (keys i).2 m) := by simp [signing]
  rw [← this]; exact bind_pure (m := Code I.PK P.b) _
theorem onKey_found {α : Type} {books : Fin n → Book I n} {i : Fin n} {k r} (e : (runsOf g i)[k]? = some r)
    (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) : onKey (mach a keys books g i) k f =
      f r >>= fun x => pure (x.1, ⟨a, keys i, (runsOf g i).set k x.2, books i⟩) := by
  simp only [onKey, mach, e, bind_pure_comp]
theorem onKey_missing {α : Type} {books : Fin n → Book I n} {i : Fin n} {k} (e : (runsOf g i)[k]? = none)
    (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
    onKey (mach a keys books g i) k f = pure (.error .state, mach a keys books g i) := by
  simp only [onKey, mach, e]
theorem serve_follow {α : Type} (h : Inv γ a keys s g) {ℓ r} (e : g.runs ℓ = some r)
    (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) (g' : State P I) : (s.follow ℓ f).serve (below a keys) g' =
      f (blank r) >>= fun x => pure ({ s with shown := update s.shown ℓ (some x.2) }, g') := by
  simp only [Relay.follow, h.shown, e, Option.map_some, serve_map, serve_onPoints, Functor.map_map, bind_pure_comp]

variable (γ a keys s g) in
/-- The replies agree, the machines are those of the new states, and the invariant holds once the step is logged. -/
def After (i : Fin n) (run : ℕ) (x : Threshold.Command (types I n) ⊕ Input P I) (y : Spoken P I n × Machine P I n)
    (z : (Spoken P I n × Relay P I n) × State P I) : Prop :=
  y.1 = z.1.1 ∧ update (mach a keys s.books g) i y.2 = mach a keys z.1.2.books z.2 ∧
    Inv γ a keys { z.1.2 with log := s.log.add (.step i run x y.1.1 y.1.2) } z.2
theorem after_same (h : Inv γ a keys s g) (i run x) (y : Spoken P I n) :
    After γ a keys s g i run x (y, mach a keys s.books g i) ((y, s), g) := ⟨rfl, mach_same .., h.same ..⟩
theorem sim_same (h : Inv γ a keys s g) (i run x) (y : Spoken P I n) : Sim γ (After γ a keys s g i run x)
    (pure (y, mach a keys s.books g i)) ((pure (y, s) : Below P I _).serve (below a keys) g) := Sim.pure (after_same h ..)

theorem sim_offer (h : Inv γ a keys s g) {i : Fin n} (hc : i.val ∉ g.corrupt) (run c j) :
    Sim γ (After γ a keys s g i run (.inl (.keygen c (.place j)))) (act i run (.inl (.keygen c (.place j))) (mach a keys s.books g i))
      ((pass i run (.inl (.keygen c (.place j))) s).serve (below a keys) g) := by
  have hk : g.keys[i.val]? = some (keys i) := by simp [h.keys]
  simp only [act, pass]
  by_cases h1 : c = committee I n c.label
  swap
  · rw [if_neg h1, if_neg fun e => h1 e.1]; exact sim_same h _ _ _ _
  rw [if_pos h1, serve_seq, serve_move]
  by_cases h2 : c.label.Ok ∧ c.label.t = P.T ∧ c.label.key j = some (keys i).1
  swap
  · rw [if_neg fun e => h2 e.2]
    have : below a keys (.offer i c.label j) g = pure (.error .malformed, g) := by
      simp only [below, host, hk]; rw [if_neg fun e => h2 e.2]; rfl
    rw [this, pure_bind]; exact sim_same h _ _ _ _
  rw [if_pos ⟨h1, h2⟩]
  have : below a keys (.offer i c.label j) g = sample P.share >>= fun t => sample (unif Seed) >>= fun op =>
      offer P a i c.label j t op >>= fun x =>
        pure (.ok x.2, { g with runs := update g.runs g.next (some x.1), next := g.next + 1 }) := by
    simp only [below, host, hk]; rw [if_pos ⟨hc, h2⟩]; simp only [via_bind, via_sample, lift_via, via_pure]
  rw [this]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine Sim.any _ fun t => Sim.any _ fun op => ?_
  have nd : NoDraw (offer P a i c.label j t op) := fun _ _ => trivial
  refine Sim.left nd (Sim.right nd ?_)
  simp only [serve_seq, serve_move, below_point, bind_map_left]
  refine Sim.right (Hop.noDraw_call _) (Sim.pure ⟨rfl, mach_fresh g i rfl _, ?_⟩)
  have := h.add i run (.inl (.keygen c (.place j))) (.share (Hop.eval γ (offer P a i c.label j t op)).2) [] (N := g.next + 1)
    (shown := update s.shown s.next (some (blank (Hop.eval γ (offer P a i c.label j t op)).1)))
    (runs := update g.runs g.next (some (Hop.eval γ (offer P a i c.label j t op)).1)) (fun ℓ => ?_) (fun ℓ r hr => ?_) ?_
  · rw [← h.next] at this ⊢; exact this
  · rw [h.next]
    by_cases d : ℓ = g.next
    · subst d; simp
    · simp [update_of_ne d, h.shown]
  · by_cases d : ℓ = g.next
    · subst d
      obtain rfl : (Hop.eval γ (offer P a i c.label j t op)).1 = r := by simpa using hr
      exact ⟨Nat.lt_succ_self _, rfl⟩
    · have := h.runs ℓ r ((update_of_ne d ..).symm.trans hr)
      exact ⟨by omega, this.2⟩
  · exact fun L d ⟨ℓ, r, e, h1, h2⟩ => ⟨ℓ, r, (update_of_ne (h.runs ℓ r e).1.ne ..).trans e, h1, h2⟩

theorem sim_sign (h : Inv γ a keys s g) (i : Fin n) (run q) (new : ∀ t, ¬ s.log.Started i run t) :
    Sim γ (After γ a keys s g i run (.inl (.sign q))) (act i run (.inl (.sign q)) (mach a keys s.books g i))
      ((pass i run (.inl (.sign q)) s).serve (below a keys) g) := by
  refine Sim.pure ⟨rfl, mach_book .., ?_⟩
  obtain ⟨u, nd, f, hu⟩ := h.used
  refine ⟨h.pub, h.keys, h.next, h.shown, h.runs, fun j => (corrupt_step ..).trans (h.corrupt j), fun j r t e => ?_,
    u, nd, f.imp fun _ _ => Entry.mono _ fun _ _ l => l, fun x hx => ⟨?_, (hu x hx).2.imp fun _ t => started_add t _⟩⟩
  · by_cases c : j = i
    · subst c
      by_cases d : r = run
      · subst d
        obtain rfl : q = t := by simpa using e
        exact ⟨_, _, List.mem_cons_self⟩
      · exact started_add (h.asked j r t (by simpa [update_of_ne d] using e)) _
    · exact started_add (h.asked j r t (by simpa [update_of_ne c] using e)) _
  · by_cases c : x.1 = i
    · obtain ⟨t, ht⟩ := (hu x hx).2
      have d : x.2 ≠ run := fun d => new t (c ▸ d ▸ ht)
      simpa [← c, update_of_ne d] using (hu x hx).1
    · simpa [update_of_ne c] using (hu x hx).1

theorem sim_other (h : Inv γ a keys s g) {i : Fin n} (hc : i.val ∉ g.corrupt) (run ctx M) :
    Sim γ (After γ a keys s g i run (.inl (.other (.text ctx M)))) (act i run (.inl (.other (.text ctx M))) (mach a keys s.books g i))
      ((pass i run (.inl (.other (.text ctx M))) s).serve (below a keys) g) := by
  have hk : g.keys[i.val]? = some (keys i) := by simp [h.keys]
  simp only [act, pass, serve_map]
  erw [serve_move]
  simp only [below, host, hk]
  by_cases h1 : ctx.length ≤ 255 ∧ ¬ Reserved P.T ctx M
  · rw [if_pos h1, if_pos ⟨hc, h1⟩, via_map, via_signBy, Functor.map_map, ← bind_pure_comp, ← bind_pure_comp]
    exact Sim.any _ fun σ => Sim.pure (after_same h ..)
  · rw [if_neg h1, if_neg fun e => h1 e.2]; exact Sim.pure (after_same h ..)

theorem sim_open (h : Inv γ a keys s g) {i : Fin n} (hc : i.val ∉ g.corrupt) (run k S ds salt sum τ) :
    Sim γ (After γ a keys s g i run (.inr (.open k S ds salt sum τ)))
      (act i run (.inr (.open k S ds salt sum τ)) (mach a keys s.books g i))
      ((pass i run (.inr (.open k S ds salt sum τ)) s).serve (below a keys) g) := by
  simp only [act, pass]
  cases e : s.number i k with
  | none => rw [onKey_missing (h.missing e)]; exact sim_same h _ _ _ _
  | some ℓ =>
    obtain ⟨r, h1, h2, h3, h4⟩ := h.found e
    simp only [onKey_found h3, serve_seq, serve_map]
    erw [serve_move, show below a keys (Move.«open» ℓ S ds salt sum τ) g = _ from via_onRun h1 (h2 ▸ hc) _]
    simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
    refine Sim.left (noDraw_open S ds salt sum τ r) (Sim.right (noDraw_open S ds salt sum τ r) ?_)
    rw [serve_follow h h1, LawfulMonad.bind_assoc]
    refine Sim.right (noDraw_open S ds salt sum τ _) ?_
    have l := later_open γ S ds salt sum τ r
    rw [pure_bind, eval_open]
    exact Sim.pure ⟨rfl, (h4 _ l.p _ _).trans (by rw [update_eq_self]), h.put i run _ _ _ h1 l.L l.h⟩

theorem sim_commit (h : Inv γ a keys s g) {i : Fin n} (hc : i.val ∉ g.corrupt) (run k) :
    Sim γ (After γ a keys s g i run (.inr (.commit k))) (act i run (.inr (.commit k)) (mach a keys s.books g i))
      ((pass i run (.inr (.commit k)) s).serve (below a keys) g) := by
  simp only [act, pass]
  cases e : s.number i k with
  | none =>
    simp only [onKey_missing (h.missing e)]
    intro F F' H
    simp only [fixed_seq, fixed_sample, mean_bind]
    refine mean_le _ fun _ _ => mean_le _ fun _ _ => ?_
    exact sim_same h i run _ (.refused .state, []) F F' H
  | some ℓ =>
    obtain ⟨r, h1, h2, h3, h4⟩ := h.found e
    have : below a keys (.commit ℓ) g = sample P.nonce >>= fun y => sample (unif Seed) >>= fun op =>
        commit P a y op r >>= fun x => pure (x.1, put g ℓ x.2) := by
      simp only [below, host, via_bind, via_sample, via_onRun h1 (h2 ▸ hc)]
    simp only [onKey_found h3, serve_map]
    erw [serve_move, this]
    simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
    refine Sim.any _ fun y => Sim.any _ fun op => Sim.both (blank_commit (a := a) y op r) fun x hx => ?_
    exact Sim.pure ⟨rfl, (h4 x.2 (congrArg Run.p hx :) s.books (s.books i)).trans (by rw [update_eq_self]), h.keep i run _ _ _ h1 hx⟩

theorem sim_answer (h : Inv γ a keys s g) {i : Fin n} (hc : i.val ∉ g.corrupt) (run ops) :
    Sim γ (After γ a keys s g i run (.inr (.answer ops))) (act i run (.inr (.answer ops)) (mach a keys s.books g i))
      ((pass i run (.inr (.answer ops)) s).serve (below a keys) g) := by
  have eb : (mach a keys s.books g i).book = s.books i := rfl
  simp only [act, pass, eb]
  cases (s.books i).bound run with
  | none => exact sim_same h _ _ _ _
  | some b =>
    dsimp only
    cases e : s.number i b.1 with
    | none => rw [onKey_missing (h.missing e)]; exact sim_same h _ _ _ _
    | some ℓ =>
      obtain ⟨r, h1, h2, h3, h4⟩ := h.found e
      simp only [onKey_found h3, serve_map]
      erw [serve_move, show below a keys (.answer ℓ b.2 ops) g = _ from via_onRun h1 (h2 ▸ hc) _]
      simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
      refine Sim.both (blank_answer (a := a) b.2 ops r) fun x hx => ?_
      exact Sim.pure ⟨rfl, (h4 x.2 (congrArg Run.p hx :) s.books (s.books i)).trans (by rw [update_eq_self]), h.keep i run _ _ _ h1 hx⟩

theorem sim_finish (h : Inv γ a keys s g) {i : Fin n} (hc : i.val ∉ g.corrupt) (run k ops) :
    Sim γ (After γ a keys s g i run (.inr (.finish k ops))) (act i run (.inr (.finish k ops)) (mach a keys s.books g i))
      ((pass i run (.inr (.finish k ops)) s).serve (below a keys) g) := by
  have ea : s.log.pub.1 = a := by rw [h.pub]
  simp only [act, pass, ea]
  cases e : s.number i k with
  | none => rw [onKey_missing (h.missing e), pure_bind]; exact sim_same h _ _ _ _
  | some ℓ =>
    obtain ⟨r, h1, h2, h3, h4⟩ := h.found e
    have l : r.Later (Hop.eval γ (finish P a ops r)).2 :=
      (fixed_leaves γ (keeps_finish (a := a) ops r) _ (by rw [Hop.fixed_eval γ (noDraw_finish ..)]; simp)).1.1
    have fin (y : Said P I) : Sim γ (After γ a keys s g i run (.inr (.finish k ops)))
        (pure ((y, []), ⟨a, keys i, (runsOf g i).set k (Hop.eval γ (finish P a ops r)).2, s.books i⟩))
        ((s.follow ℓ (finish P a ops)).serve (below a keys) (put g ℓ (Hop.eval γ (finish P a ops r)).2) >>= fun z =>
          pure (((y, []), z.1), z.2)) := by
      rw [serve_follow h h1, LawfulMonad.bind_assoc]
      refine Sim.right (noDraw_finish ops _) ?_
      rw [pure_bind, eval_finish]
      exact Sim.pure ⟨rfl, (h4 _ l.p _ _).trans (by rw [update_eq_self]), h.put i run _ _ _ h1 l.L l.h⟩
    have : below a keys (.finish ℓ ops) g = finish P a ops r >>= fun x => match x.1 with
        | .ok m => onH P I (I.sign (keys i).2 m) >>= fun σ => pure (σ.elim (.error .identity) .ok, put g ℓ x.2)
        | .error e => pure (.error e, put g ℓ x.2) := by
      simp only [below, host, via_bind, via_onRun h1 (h2 ▸ hc), LawfulMonad.bind_assoc, pure_bind]
      refine congrArg _ (funext fun x => ?_)
      cases x.1 with
      | error e => rfl
      | ok m => simp only [h1, Option.elim_some, h2, via_bind, via_signBy, via_pure]
    have em : (mach a keys s.books g i).a = a := rfl
    simp only [onKey_found h3, serve_seq, serve_map, em]
    erw [serve_move, this]
    simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
    refine Sim.left (noDraw_finish ops r) (Sim.right (noDraw_finish ops r) ?_)
    cases (Hop.eval γ (finish P a ops r)).1 with
    | error x => exact fin _
    | ok m =>
      simp only [LawfulMonad.bind_assoc, pure_bind]
      refine Sim.any _ fun σ => ?_
      cases σ <;> exact fin _

omit [Inhabited I.PK] in
theorem vouch_blank (r : Run I.PK P.b) : (blank r).vouch a = r.vouch a := rfl
theorem fits_blank (r : Run I.PK P.b) (q : Threshold.Request (types I n)) : Fits a (blank r) q ↔ Fits a r q := Iff.rfl
theorem sim_reveal (h : Inv γ a keys s g) {i : Fin n} (hc : i.val ∉ g.corrupt) (run k nonce salt ds sum) :
    Sim γ (After γ a keys s g i run (.inr (.reveal k nonce salt ds sum)))
      (act i run (.inr (.reveal k nonce salt ds sum)) (mach a keys s.books g i))
      ((pass i run (.inr (.reveal k nonce salt ds sum)) s).serve (below a keys) g) := by
  have ea : s.log.pub.1 = a := by rw [h.pub]
  have eb : (mach a keys s.books g i).book = s.books i := rfl
  have em : (mach a keys s.books g i).a = a := rfl
  have er : (mach a keys s.books g i).runs = runsOf g i := rfl
  simp only [act, pass, ea, eb, em, er]
  cases hq : (s.books i).asked run with
  | none => exact sim_same h _ _ _ _
  | some q =>
    cases e : s.number i k with
    | none =>
      dsimp only
      rw [if_neg (by simp [h.missing e])]; exact sim_same h _ _ _ _
    | some ℓ =>
      obtain ⟨r, h1, h2, h3, h4⟩ := h.found e
      dsimp only
      by_cases fit : Fits a r q
      swap
      · rw [if_neg (by simpa [h3] using fit), if_neg (by simpa [h.shown, h1, fits_blank] using fit)]; exact sim_same h _ _ _ _
      rw [if_pos ⟨r, h3, fit⟩, if_pos ⟨blank r, by simp [h.shown, h1], fit⟩]
      have : below a keys (.reveal ℓ nonce salt ds sum q.msg.ctx q.msg.M) g =
          reveal P a nonce salt ds sum q.msg.ctx q.msg.M r >>= fun x => pure (x.1, match x.1, x.2.vouch a with
            | .ok _, some v => { put g ℓ x.2 with log := (r.p, v, formatted q.msg.ctx q.msg.M) :: g.log }
            | _, _ => put g ℓ x.2) := by
        simp only [below, host, via_bind, via_onRun h1 (h2 ▸ hc), LawfulMonad.bind_assoc, pure_bind, via_pure, h1]
        refine congrArg _ (funext fun x => ?_)
        simp only [put, update_self, Option.elim_some]
        rfl
      simp only [onKey_found h3, serve_map]
      erw [serve_move, this]
      simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
      refine Sim.both (blank_reveal (a := a) nonce salt ds sum q.msg.ctx q.msg.M r) fun x hx => Sim.pure ?_
      obtain ⟨y, r'⟩ := x
      obtain ⟨hb, hl⟩ := hx
      have hv : r'.vouch a = some ⟨r.h, q.msg.S, q.msg.pk, q.msg.terms⟩ := by
        rw [← vouch_blank, show blank r' = blank r from hb, vouch_blank]; exact fit.2
      cases y with
      | error x =>
        refine ⟨rfl, h4 r' (congrArg Run.p hb :) s.books _, ?_⟩
        have := h.keep i run (.inr (.reveal k nonce salt ds sum)) (.refused x) [] h1 hb
        simpa only [Book.revealed, update_eq_self, say] using this
      | ok op =>
        simp only [hv]
        refine ⟨rfl, h4 r' (congrArg Run.p hb :) s.books _, ?_⟩
        have K := h.keep i run (.inr (.reveal k nonce salt ds sum)) (.opening op) [] h1 hb
        obtain ⟨u, nd, f, hu⟩ := K.used
        have st := started_add (h.asked i run q hq) (.step i run (.inr (.reveal k nonce salt ds sum)) (.opening op) [])
        refine ⟨K.pub, K.keys, K.next, K.shown, K.runs, K.corrupt, fun j t q' e' => K.asked j t q' ?_, (i, run) :: u,
          List.nodup_cons.2 ⟨fun m => ?_, nd⟩, .cons ⟨h2, r.L, q.msg, ?_, ⟨fit.1 ▸ st, k, nonce, salt, ds, sum, op, [], List.mem_cons_self⟩, rfl, rfl, hl op rfl⟩ f, fun x hx => ?_⟩
        · by_cases c : j = i
          · subst c
            by_cases d : t = run
            · subst d; simp [Book.revealed] at e'
            · simpa [Book.revealed, update_of_ne d] using e'
          · simpa [update_of_ne c] using e'
        · have := (hu _ m).1
          rw [show (s.books i).asked run = none from this] at hq
          cases hq
        · exact ⟨ℓ, r', update_self .., (congrArg Run.L hb :), (congrArg Run.h hb :)⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨by simp [Book.revealed], _, st⟩
          · refine ⟨?_, (hu x hx).2⟩
            by_cases c : x.1 = i
            · by_cases d : x.2 = run
              · simp [c, d, Book.revealed]
              · have : (s.books x.1).asked x.2 = none := (hu x hx).1
                simpa [← c, Book.revealed, update_of_ne d] using this
            · have : (s.books x.1).asked x.2 = none := (hu x hx).1
              simpa [update_of_ne c] using this

/-- Each step of a machine is matched by the reduction. -/
theorem sim_act (h : Inv γ a keys s g) {i : Fin n} (hc : i.val ∉ g.corrupt) (run) (x : Threshold.Command (types I n) ⊕ Input P I)
    (new : x.isLeft → ∀ t, ¬ s.log.Started i run t) : Sim γ (After γ a keys s g i run x)
      (act i run x (mach a keys s.books g i)) ((pass i run x s).serve (below a keys) g) := by
  rcases x with (⟨c, _ | _ | _⟩ | _ | q | _ | (_ | _ | _)) | (_ | _ | _ | _ | _ | _)
  · exact sim_offer h hc _ _ _
  · exact sim_same h _ _ _ _
  · exact sim_same h _ _ _ _
  · exact sim_same h _ _ _ _
  · exact sim_sign h i run q (new rfl)
  · exact sim_same h _ _ _ _
  · exact sim_same h _ _ _ _
  · exact sim_other h hc _ _ _
  · exact sim_same h _ _ _ _
  · exact sim_open h hc _ _ _ _ _ _ _
  · exact sim_commit h hc _ _
  · exact sim_finish h hc _ _ _
  · exact sim_reveal h hc _ _ _ _ _ _
  · exact sim_answer h hc _ _
  · exact sim_same h _ _ _ _
end Nilas.Shared
