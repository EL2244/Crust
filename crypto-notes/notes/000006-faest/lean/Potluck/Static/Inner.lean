import Potluck.Static.InnerMath
/-! # Hop 3: the ticket office against the inner layer of the simulator

The office's state is the simulator's, together with MAC keys that are uniform given the tickets issued so far. -/
namespace Faest.Static
open Prog hiding pure bind
open Group (Sid Coins put)
open Thr (ex val under ex_bind ex_pure ex_unif Core WinsCore)
open Thr.Hid (get_ofFn vext put_same put_ne Legal)
namespace Tick
set_option linter.unusedSectionVars false
variable {G : Group} [GF.IsField G.C.P.lam] (E : Setup G) (H : Query → G.C.Ans) (k : G.C.Key) (pk : PK G.C.P)

section
variable {β γ : Type}
theorem look_cons (a b : Sid G) (x : β) (l) : List.lookup a ((b, x) :: l) = if a = b then some x else l.lookup a := by
  rw [List.lookup_cons]; by_cases h : a = b <;> simp [h, beq_false_of_ne]
theorem look_map (f : Sid G → β → γ) (l : List (Sid G × β)) (a) :
    (l.map fun e => (e.1, f e.1 e.2)).lookup a = (l.lookup a).map (f a) := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨b, x⟩ := e; simp only [List.map_cons, look_cons, ih]; split <;> simp [*]
theorem look_mem {l : List (Sid G × β)} {a x} (h : l.lookup a = some x) : a ∈ l.map (·.1) := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
end

structure Ghost (G : Group) where
  s : Inner G
  ps : G.C.PreState
  pre : Sid G → G.C.Presig
  signed : G.C.Signed
  released : List (Sid G × Bits × G.C.Mu)

def sess (s : Inner G) (pre : Sid G → G.C.Presig) (ω : Sid G → Cs G) : List (Sid G × G.C.Presig × Cs G) :=
  s.sessions.map fun e => (e.1, pre e.1, E.merge e.1 (fix (s.issued.lookup e.1) (ω e.1)) e.2.2.2)

theorem look_sess (s pre ω sid) : (sess E s pre ω).lookup sid =
    (s.sessions.lookup sid).map fun e => (pre sid, E.merge sid (fix (s.issued.lookup sid) (ω sid)) e.2.2) :=
  look_map (fun sid (e : Nat × BitVec 128 × Cs G) => (pre sid, E.merge sid (fix (s.issued.lookup sid) (ω sid)) e.2.2)) _ _

noncomputable def mean (g : Ghost G) (V : Core G → Rat) : Rat :=
  tape (g.s.sessions.map (·.1)) fun ω => V ⟨⟨[], sess E g.s g.pre ω, g.signed⟩, g.released⟩

structure Good (g : Ghost G) : Prop where
  len : g.ps.presigs.length = g.s.sessions.length
  used : ∀ j ∈ g.ps.used, j < g.s.sessions.length
  sess : ∀ sid e, g.s.sessions.lookup sid = some e → g.ps.presigs[e.1]? = some (g.pre sid) ∧
    (∃ r, (g.pre sid).keys = G.C.fullKeys e.2.1 r) ∧ (g.s.issued.lookup sid = none → e.1 ∉ g.ps.used)
  inj : ∀ sid e sid' e', g.s.sessions.lookup sid = some e → g.s.sessions.lookup sid' = some e' → e.1 = e'.1 → sid = sid'
  iss : ∀ sid x, g.s.issued.lookup sid = some x → ∃ e, g.s.sessions.lookup sid = some e ∧ x.a = (g.pre sid).a ∧
    x.shown = shownOf H (g.pre sid) x.mu ∧ (∃ m, x.macs = E.merge sid m (e.2.2.map (G.mac · x.a x.mu))) ∧
    ∃ msg, (sid, msg, x.mu) ∈ g.released
  signed : ∀ x ∈ g.ps.signed, x ∈ g.signed ∨ ∃ sid e msg, g.s.sessions.lookup sid = some e ∧
    (sid, msg, val H (G.C.digest pk x.1)) ∈ g.released ∧ x.2 = val H (G.C.finish (g.pre sid) (val H (G.C.digest pk x.1)))

def Below (ε : Rat) (V₁ : Core G → Rat) (V₂ : Inner G → G.C.PreState → Rat) : Prop :=
  ∀ g, Good E H pk g → mean E g V₁ ≤ V₂ g.s g.ps + ε

/-- One query, followed by the rest of the games. -/
def Step (q : TicketQ G) (ε ε' : Rat) : Prop :=
  ∀ (V₁ : (TicketApi G).R q → Core G → Rat) (V₂ : (TicketApi G).R q → Inner G → G.C.PreState → Rat),
    (∀ r, Below E H pk ε (V₁ r) (V₂ r)) → (∀ r s, 0 ≤ V₁ r s ∧ V₁ r s ≤ 1 ∧ (¬Legal H pk s.released → V₁ r s ≤ 0)) →
    (∀ r s ps, 0 ≤ V₂ r s ps) →
    Below E H pk ε' (fun s => ex H (office E k pk q s) fun r => V₁ r.1 r.2)
      fun s ps => ex H ((inner E pk q s).simulate (G.C.preOracles k pk) ps) fun r => V₂ r.1.1 r.1.2 r.2

variable {E H k pk} {g : Ghost G} {ε : Rat}

theorem Good.lt (h : Good E H pk g) {sid e} (he : g.s.sessions.lookup sid = some e) : e.1 < g.s.sessions.length :=
  h.len ▸ (List.getElem?_eq_some_iff.1 (h.sess sid e he).1).1

theorem Good.unissued (h : Good E H pk g) {sid} (he : g.s.sessions.lookup sid = none) : g.s.issued.lookup sid = none :=
  Option.eq_none_iff_forall_ne_some.2 fun x hx => by obtain ⟨e, h, -⟩ := h.iss sid x hx; rw [he] at h; cases h

theorem Good.release (h : Good E H pk g) (x) : Good E H pk { g with released := x :: g.released } :=
  ⟨h.len, h.used, h.sess, h.inj, fun sid x hx =>
    let ⟨e, a, b, c, d, m, f⟩ := h.iss sid x hx; ⟨e, a, b, c, d, m, List.mem_cons_of_mem _ f⟩,
    fun x hx => (h.signed x hx).imp_right fun ⟨s, e, m, a, b, c⟩ => ⟨s, e, m, a, List.mem_cons_of_mem _ b, c⟩⟩

theorem tape_ex {Y : Type} {P : Y → Prop} {p : Prog G.C.O Y} (hp : All P (under H p)) {l : List (Sid G)}
    {F : Y → (Sid G → Cs G) → Rat} {V : Y → Rat} (h : ∀ y, P y → tape l (F y) ≤ V y + ε) :
    tape l (fun ω => ex H p fun y => F y ω) ≤ ex H p V + ε := by
  unfold ex; rw [tape_expect]
  have := expect_mono_on hp h
  rwa [expect_add, expect_const] at this

theorem sim_query {α : Type} (q : G.C.PreQ) (c : G.C.PreSig.R q → Prog G.C.PreSig α) (ps f) :
    ex H ((Prog.query (S := G.C.PreSig) q c).simulate (G.C.preOracles k pk) ps) f =
      ex H (G.C.preOracles k pk q ps) fun r => ex H ((c r.1).simulate (G.C.preOracles k pk) r.2) f := ex_bind ..

theorem step_ro (q) : Step E H k pk (.ro q) ε ε := fun _ _ ih _ _ g h => ih (H q) g h

theorem step_sign (msg rho) : Step E H k pk (.sign msg rho) ε ε := fun V₁ V₂ ih _ _ g h => by
  simp only [mean, office, inner, bind_eq, pure_eq, ex_bind, ex_pure]
  rw [sim_query]
  simp only [Ctx.preOracles, bind_eq, pure_eq, ex_bind, ex_pure, simulate_pure]
  refine tape_ex (all_of_forall (fun _ => trivial) _) fun σ _ =>
    ih σ { g with ps.signed := (msg, σ) :: g.ps.signed, signed := (msg, σ) :: g.signed }
      ⟨h.len, h.used, h.sess, h.inj, h.iss, List.forall_mem_cons.2
        ⟨.inl List.mem_cons_self, fun x hx => (h.signed x hx).imp_left (List.mem_cons_of_mem _)⟩⟩

theorem Good.presign (h : Good E H pk g) {sid} (hs : g.s.sessions.lookup sid = none) {p : G.C.Presig} {iv}
    (hp : ∃ r, p.keys = G.C.fullKeys iv r) (given) : Good E H pk
    { g with s.sessions := (sid, g.s.sessions.length, iv, given) :: g.s.sessions, ps.presigs := g.ps.presigs ++ [p]
             pre := put g.pre sid p } := by
  have ne {a e} (he : g.s.sessions.lookup a = some e) : a ≠ sid := by rintro rfl; rw [hs] at he; cases he
  refine ⟨by simp [h.len], fun j hj => Nat.lt_succ_of_lt (h.used j hj), fun a e he => ?_, fun a e b e' he he' => ?_,
    fun a x hx => ?_, fun x hx => (h.signed x hx).imp_right ?_⟩ <;> simp only [look_cons] at *
  · split at he
    · next ea =>
      cases he; subst ea; rw [put_same]
      exact ⟨by simp [← h.len], hp, fun _ hu => Nat.lt_irrefl _ (h.used _ hu)⟩
    · rw [put_ne _ _ ‹_›, List.getElem?_append_left (h.len ▸ h.lt he)]; exact h.sess a e he
  · split at he <;> split at he'
    · exact fun _ => Eq.trans ‹a = sid› (Eq.symm ‹b = sid›)
    · cases he; exact fun q => absurd q.symm (Nat.ne_of_lt (h.lt he'))
    · cases he'; exact fun q => absurd q (Nat.ne_of_lt (h.lt he))
    · exact h.inj a e b e' he he'
  · obtain ⟨e, he, r⟩ := h.iss a x hx
    rw [ite_eq_right (ne he), put_ne _ _ (ne he)]; exact ⟨e, he, r⟩
  · rintro ⟨a, e, m, he, r⟩
    exact ⟨a, e, m, by rw [ite_eq_right (ne he), put_ne _ _ (ne he)]; exact ⟨he, r⟩⟩

theorem ex_iv (pub : G.C.Pub) (ps f) :
    ex H ((((G.C.label pk).bind fun lbl => G.C.hash .H4 (G.C.zH4 pub.ivpre lbl) 128).lift fun q =>
      ask (S := G.C.PreSig) (.ro q)).simulate (G.C.preOracles k pk) ps) f = f (ivOf H pk pub, ps) := by
  have one (t inp n f) : ex H (((G.C.hash t inp n).lift fun q => ask (S := G.C.PreSig) (.ro q)).simulate
    (G.C.preOracles k pk) ps) f = f (val H (G.C.hash t inp n), ps) := rfl
  simp only [lift_bind, simulate_bind, ex_bind, Ctx.label, one, ivOf]

theorem step_presign (sid given) : Step E H k pk (.presign sid given) ε ε := fun V₁ V₂ ih _ _ g h => by
  simp only [mean, office, inner, bind_eq, pure_eq, look_sess, Option.isSome_map]
  cases hs : g.s.sessions.lookup sid with
  | some e => exact ih none g h
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, ex_bind, ex_pure, (Thr.samples_coins.vec _).ex]
    rw [sim_query]
    simp only [Ctx.preOracles, bind_eq, pure_eq, ex_bind, ex_pure]
    refine tape_ex (fresh_keys H pk k) fun p hp => ?_
    have next := ih (some p.pub) _ (h.presign hs hp given)
    dsimp only at next
    rw [simulate_bind, ex_bind, ex_iv]
    simp only [simulate_pure, ex_pure]
    refine Rat.le_trans ?_ next
    clear next
    simp only [mean, List.map_cons, tape]
    refine tape_mono _ fun ω => avg_mono fun c => ?_
    have : sess E { g.s with sessions := (sid, g.s.sessions.length, ivOf H pk p.pub, given) :: g.s.sessions }
        (put g.pre sid p) (put ω sid c) = (sid, p, E.merge sid c given) :: sess E g.s g.pre ω := by
      simp only [sess, List.map_cons, put_same, h.unissued hs]
      refine congrArg _ (List.map_congr_left fun e he => ?_)
      have n : e.1 ≠ sid := Ne.symm (bne_iff_ne.1 (List.lookup_eq_none_iff.1 hs e he))
      rw [put_ne _ _ n, put_ne _ _ n]
    rw [this]; exact Rat.le_refl

theorem merge_pin (sid a mu m m') (c given : Cs G) :
    E.merge sid (pin a mu (E.merge sid m m') c) given = E.merge sid (pin a mu m c) given := vext fun i => by
  simp only [Setup.merge, pin, get_ofFn]; split <;> rfl

theorem macs_pin (sid a mu m) (c given : Cs G) :
    (E.merge sid (pin a mu m c) given).map (G.mac · a mu) = E.merge sid m (given.map (G.mac · a mu)) := vext fun i => by
  have gm (v : Cs G) : (v.map (G.mac · a mu))[i] = G.mac v[i] a mu := Vector.getElem_map ..
  simp only [gm, Setup.merge, get_ofFn]; split
  · exact mac_pin ..
  · rfl

theorem Good.issue (h : Good E H pk g) {sid e msg} (hs : g.s.sessions.lookup sid = some e) (m) :
    let mu := val H (G.C.digest pk msg)
    Good E H pk { g with
      s.issued := (sid, ⟨mu, (g.pre sid).a, E.merge sid m (e.2.2.map (G.mac · (g.pre sid).a mu)), shownOf H (g.pre sid) mu⟩) :: g.s.issued
      ps := { g.ps with used := e.1 :: g.ps.used, signed := (msg, val H (G.C.finish (g.pre sid) mu)) :: g.ps.signed }
      released := (sid, msg, mu) :: g.released } := by
  intro mu
  have h' := h.release (sid, msg, mu)
  refine ⟨h.len, List.forall_mem_cons.2 ⟨h.lt hs, h.used⟩, fun a e' he => ⟨(h.sess a e' he).1, (h.sess a e' he).2.1, ?_⟩,
    h.inj, fun a x => ?_, List.forall_mem_cons.2 ⟨.inr ⟨sid, e, msg, hs, List.mem_cons_self, rfl⟩, h'.signed⟩⟩ <;>
    simp only [look_cons] <;> split
  · nofun
  · next n => exact fun hn hm => (List.mem_cons.1 hm).elim (fun q => n (h.inj _ _ _ _ he hs q)) ((h.sess a e' he).2.2 hn)
  · next q =>
    subst q; intro hx; rw [← Option.some.inj hx]
    exact ⟨e, hs, rfl, rfl, ⟨m, rfl⟩, msg, List.mem_cons_self⟩
  · exact h'.iss a x

theorem step_ticket (hP : Ctx.ParamsOK G.C.P) (h0 : 0 ≤ ε) (sid msg mu) : Step E H k pk (.ticket sid msg mu) ε ε := by
  intro V₁ V₂ ih h1 h2 g h
  simp only [mean, office, pure_eq, look_sess]
  cases hs : g.s.sessions.lookup sid with
  | none => simp only [inner, hs, h.unissued hs]; exact ih G.zeros g h
  | some e =>
    simp only [Option.map_some, ex_pure, Thr.Hid.eval_ticket]
    by_cases hl : ¬Legal H pk ((sid, msg, mu) :: g.released)
    · exact Rat.le_trans (tape_le _ fun _ => (h1 _ _).2.2 hl) (Rat.add_nonneg (expect_nonneg _ fun _ => h2 _ _ _) h0)
    replace hl := Classical.not_not.1 hl
    cases hi : g.s.issued.lookup sid with
    | some x =>
      obtain ⟨e', he, ha, -, ⟨m, hm⟩, m', hr⟩ := h.iss sid x hi
      obtain rfl := Option.some.inj (hs.symm.trans he)
      obtain rfl := hl.2 _ _ _ _ _ List.mem_cons_self (List.mem_cons_of_mem _ hr)
      have this (c) : (E.merge sid (fix (some x) c) e.2.2).map (G.mac · x.a x.mu) = x.macs := by
        rw [fix, hm, merge_pin, macs_pin]
      simp only [inner, hi, ← ha, this]
      exact ih (x.a ++ x.macs) _ (h.release _)
    | none =>
      obtain rfl : val H (G.C.digest pk msg) = mu := hl.1 _ List.mem_cons_self
      obtain ⟨hp, ⟨r, hk⟩, hu⟩ := h.sess sid e hs
      have hu : g.ps.used.contains e.1 = false := by simpa using hu hi
      have next (m) := ih ((g.pre sid).a ++ E.merge sid m (e.2.2.map (G.mac · (g.pre sid).a (val H (G.C.digest pk msg))))) _
        (h.issue (msg := msg) hs m)
      obtain ⟨j, iv, given⟩ := e
      dsimp only at hp hk hu next
      simp only [inner, hi, hs]
      rw [sim_query]
      simp only [Ctx.preOracles, hp, hu, bind_eq, pure_eq, ex_bind, ex_pure, Thr.Asm.ex_digest,
        Thr.ex_val H (Thr.noCoin_finish _ _ _), simulate_bind, simulate_pure, ((Thr.samples_random _).vec _).simulate,
        ((Thr.samples_random _).vec _).ex, shown_finish H hP hk]
      refine Rat.le_trans ?_ (Thr.Asm.avg_le_add next)
      clear next
      generalize val H (G.C.digest pk msg) = mu
      simp only [mean]
      rw [← tape_avg, tape_again (look_mem hs)]
      conv => rhs; rw [tape_again (look_mem hs)]
      refine tape_mono _ fun ω => ?_
      rw [avg_pin (g.pre sid).a mu, avg_comm]
      refine avg_mono fun c => avg_mono fun m => ?_
      have this (m' sh) : sess E { g.s with issued := (sid, ⟨mu, (g.pre sid).a, E.merge sid m m', sh⟩) :: g.s.issued } g.pre (put ω sid c) =
          sess E g.s g.pre (put ω sid (pin (g.pre sid).a mu m c)) := List.map_congr_left fun e _ => by
        simp only [look_cons]
        by_cases q : e.1 = sid
        · simp only [q, ite_true, put_same, hi, fix, merge_pin]
        · rw [ite_eq_right q, put_ne _ _ q, put_ne _ _ q]
      rw [this, put_same, fix, macs_pin]; exact Rat.le_refl

theorem ex_if {α : Type} (c : Prop) [Decidable c] (p q : Prog G.C.O α) (f) :
    ex H (if c then p else q) f = if c then ex H p f else ex H q f := by split <;> rfl

theorem unit_nn (n : Nat) : (0 : Rat) ≤ 1 / 2 ^ n := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))

theorem ite_le {c : Prop} [Decidable c] {a b : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) : (if c then a else b) ≤ b + ind c := by
  split
  · rw [ind_true ‹_›]; grind
  · rw [ind_false ‹_›]; grind

theorem step_redeem (sid i mu a m) : Step E H k pk (.redeem sid i mu a m) ε (ε + 1 / 2 ^ G.C.P.lam) := by
  intro V₁ V₂ ih h1 h2 g h
  have free (r) := Rat.le_trans (ih r g h) (Thr.Hid.le_add (unit_nn G.C.P.lam))
  simp only [mean, office, inner, bind_eq, pure_eq, look_sess, simulate_pure, ex_pure, ← Rat.add_assoc]
  cases hs : g.s.sessions.lookup sid with
  | none => rw [h.unissued hs]; exact free none
  | some e =>
    simp only [Option.map_some, ex_if, ex_bind, ex_pure, Thr.ex_val H (Thr.noCoin_challenge _ _ _ _)]
    by_cases hh : ¬(i ∈ sid.signers ∧ i ∉ E.corrupt)
    · simp only [hh, false_and, ite_false, Option.bind_fun_none]; exact free none
    replace hh := Classical.not_not.1 hh
    simp only [Setup.merge, get_ofFn, eq_true hh, ite_true, true_and]
    by_cases hx : ∃ x, g.s.issued.lookup sid = some x ∧ mu = x.mu ∧ a = x.a
    · obtain ⟨x, hi, rfl, rfl⟩ := hx
      obtain ⟨-, -, ha, hsh, -⟩ := h.iss sid x hi
      simp only [hi, fix, mac_pin, Option.bind_some, true_and]
      by_cases q : m = x.macs[i]
      · simp only [ite_eq_left q]; rw [hsh, shownOf, ha]; exact free _
      · simp only [ite_eq_right q]; exact free none
    · rw [Option.bind_eq_none_iff.2 fun x hi => ite_eq_right fun q => hx ⟨x, hi, q.1, q.2.1⟩]
      refine Rat.le_trans (tape_mono _ fun ω => ite_le (h1 _ _).2.1 (h1 _ _).1) ?_
      rw [tape_add]
      refine Rat.le_trans (Rat.add_le_add_right.2 (ih none g h)) (Rat.add_le_add_left.2 ?_)
      rw [tape_again (look_mem hs)]
      simp only [put_same]
      exact tape_le _ fun _ => forge_le (fun x hi q => hx ⟨x, hi, q⟩) i m

theorem released_grows {α : Type} (B : Prog (TicketApi G) α) (s : Core G) :
    All (fun r => ∀ e ∈ s.released, e ∈ r.2.released) (B.simulate (office E k pk) s) := by
  refine all_simulate (I := fun t : Core G => ∀ e ∈ s.released, e ∈ t.released) (fun q t h => ?_) B fun _ => id
  cases q <;> simp only [office, bind_eq, pure_eq]
  case ro => exact fun _ => h
  case ticket => split; exact h; exact fun e he => List.mem_cons_of_mem _ (h e he)
  all_goals repeat' first
    | with_reducible exact all_pure.2 h
    | (with_reducible refine Thr.Asm.skip fun _ => ?_)
    | split

theorem succ_div (n : Nat) (N : Rat) : ((n + 1 : Nat) : Rat) / N = n / N + 1 / N := by rw [Rat.natCast_add]; grind

theorem run (hP : Ctx.ParamsOK G.C.P) {α : Type} (W : α → G.C.Signed → Prop) (B : Prog (TicketApi G) α) (n : Nat)
    (hB : B.AtMost TicketQ.isRedeem n) : Below E H pk ((n : Rat) / 2 ^ G.C.P.lam)
      (fun s => ex H (B.simulate (office E k pk) s) fun r => ind (WinsCore pk H r.2 (W r.1)))
      fun s ps => ex H ((B.simulate (inner E pk) s).simulate (G.C.preOracles k pk) ps) fun r => ind (W r.1.1 r.2.signed) := by
  have nn (n : Nat) : (0 : Rat) ≤ n / 2 ^ G.C.P.lam := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (unit_nn G.C.P.lam)
    rwa [Rat.div_def, Rat.one_mul] at this
  induction B generalizing n with
  | pure a =>
    intro g h
    simp only [simulate_pure, ex_pure]
    refine Rat.le_trans (tape_le _ fun ω => ind_mono fun w => w.2.2 _ fun x hx => (h.signed x hx).imp_right ?_)
      (Thr.Hid.le_add (nn n))
    rintro ⟨sid, e, msg, hs, hr, hx⟩
    exact ⟨sid, (g.pre sid, _), by rw [look_sess, hs]; rfl, ⟨msg, hr⟩, hx⟩
  | unif j c ih =>
    intro g h
    simp only [simulate_unif, ex_unif, mean]
    rw [tape_avg]
    exact Thr.Asm.avg_le_add fun i => ih i n (hB i) g h
  | query q c ih =>
    obtain ⟨hq, hB⟩ := atMost_query.1 hB
    have step : Step E H k pk q (((if TicketQ.isRedeem q then n - 1 else n : Nat) : Rat) / 2 ^ G.C.P.lam) (n / 2 ^ G.C.P.lam) := by
      clear ih hB
      cases q with
      | ro q => exact step_ro q
      | sign => exact step_sign _ _
      | presign => exact step_presign _ _
      | ticket => exact step_ticket hP (nn n) _ _ _
      | redeem =>
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := hq rfl; omega⟩
        rw [succ_div]; exact step_redeem _ _ _ _ _
    simp only [simulate_query, simulate_bind, ex_bind]
    have := step _ _ (fun r => ih r _ (hB r)) (fun r s => ⟨expect_nonneg _ fun _ => ind_nonneg _,
      expect_le _ fun _ => ind_le_one _, fun hl => expect_le_on (Thr.Asm.all_lift (released_grows (c r) s) _) fun x hx => by
        rw [ind_false fun w => hl ⟨fun e he => w.1 e (hx e he), fun sid m m' _ _ a b => w.2.1 sid _ _ ⟨m, hx _ a⟩ ⟨m', hx _ b⟩⟩]
        exact Rat.le_refl⟩) fun _ _ _ => expect_nonneg _ fun _ => ind_nonneg _
    exact this

end Tick

theorem innerHop {G : Group} (E : Setup G) [GF.IsField G.C.P.lam] (hP : Ctx.ParamsOK G.C.P) : InnerHop E := by
  intro α H k pk B n hB W
  exact Tick.run (E := E) (H := H) (k := k) (pk := pk) hP W B n hB
    ⟨{}, {}, fun _ => ⟨⟨0, [], default, default, 0, default, default, 0⟩, default, #[]⟩, [], []⟩
    ⟨rfl, nofun, nofun, nofun, nofun, nofun⟩

end Faest.Static
