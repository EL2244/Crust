import Selection.Proof.Threshold.InnerMath
/-! The office against the inner layer of the simulator. The office's state is the simulator's, together with MAC keys that
are uniform given the tickets issued so far. -/
namespace Selection.Thr
open Faest
open Faest.Prog hiding pure bind
open Faest.Thr (samples_random)
open Protocol
namespace Tick
set_option linter.unusedSectionVars false
variable {G : Protocol} (F : G.S.Functions) (pk : G.S.PK) (w : G.S.Key)

section
variable {β γ : Type}
theorem look_map (f : Sid G → β → γ) (l : List (Sid G × β)) (a) :
    (l.map fun e => (e.1, f e.1 e.2)).lookup a = (l.lookup a).map (f a) := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨b, x⟩ := e; simp only [List.map_cons, lookup_cons, ih]; split <;> simp [*]
theorem look_mem {l : List (Sid G × β)} {a x} (h : l.lookup a = some x) : a ∈ l.map (·.1) := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
end

structure Ghost (G : Protocol) where
  s : Inner G
  ps : G.S.PreState
  pre : Sid G → G.S.Presig
  owned : List Bits
  released : List (Sid G × Bits × G.Digest)
  log : List (Bits × G.Digest)

def sess (s : Inner G) (pre : Sid G → G.S.Presig) (ω : Sid G → Cs G) : List (Sid G × G.S.Presig × Cs G) :=
  s.sessions.map fun e => (e.1, pre e.1, G.merge e.1 (fix (s.issued.lookup e.1) (ω e.1)) e.2.2.2)

theorem look_sess (s : Inner G) (pre ω sid) : (sess s pre ω).lookup sid =
    (s.sessions.lookup sid).map fun e => (pre sid, G.merge sid (fix (s.issued.lookup sid) (ω sid)) e.2.2) :=
  look_map (fun sid (e : Nat × G.S.Pub × Cs G) => (pre sid, G.merge sid (fix (s.issued.lookup sid) (ω sid)) e.2.2)) _ _

noncomputable def mean (g : Ghost G) (V : Office G → Rat) : Rat :=
  tape (g.s.sessions.map (·.1)) fun ω => V ⟨sess g.s g.pre ω, g.owned, g.released, g.log⟩

structure Good (g : Ghost G) : Prop where
  len : g.ps.presigs.length = g.s.next
  used : ∀ j ∈ g.ps.used, j < g.s.next
  sess : ∀ sid e, g.s.sessions.lookup sid = some e → g.ps.presigs[e.1]? = some (g.pre sid) ∧
    e.2.1 = (g.pre sid).1 ∧ (g.s.issued.lookup sid = none → e.1 ∉ g.ps.used)
  inj : ∀ sid e sid' e', g.s.sessions.lookup sid = some e → g.s.sessions.lookup sid' = some e' → e.1 = e'.1 → sid = sid'
  iss : ∀ sid x, g.s.issued.lookup sid = some x → ∃ e, g.s.sessions.lookup sid = some e ∧ x.a = (g.pre sid).2.1 ∧
    (∃ m, x.macs = G.merge sid m (e.2.2.map (G.mac · x.a x.Y))) ∧ x.z = G.S.phi x.ch (g.pre sid).2.2 ∧
    ∃ msg, (sid, msg, x.Y) ∈ g.released ∧ (msg, x.Y) ∈ g.log ∧ x.ch = (challengeOf F (g.pre sid).1 x.a (muOf F msg)).2
  signed : ∀ μ ∈ g.ps.signed, ∃ msg, (msg ∈ g.owned ∨ ∃ x ∈ g.released, x.2.1 = msg) ∧ μ = muOf F msg

def Below (ε : Rat) (V₁ : Office G → Rat) (V₂ : Inner G → G.S.PreState → Rat) : Prop :=
  ∀ g, Good F g → mean g V₁ ≤ V₂ g.s g.ps + ε

/-- One query, followed by the rest of the games. -/
def Step (q : TicketQ G) (ε ε' : Rat) : Prop :=
  ∀ (V₁ : G.TicketApi.R q → Office G → Rat) (V₂ : G.TicketApi.R q → Inner G → G.S.PreState → Rat),
    (∀ r, Below F ε (V₁ r) (V₂ r)) → (∀ r s, 0 ≤ V₁ r s ∧ V₁ r s ≤ 1 ∧ (¬Legal s → V₁ r s ≤ 0)) →
    (∀ r s ps, 0 ≤ V₂ r s ps) →
    Below F ε' (fun s => ex F (office pk w q s) fun r => V₁ r.1 r.2)
      fun s ps => X (S := G.S.PreSig) F (G.S.preOracles pk w) (G.inner q s) ps fun r ps => V₂ r.1 r.2 ps

variable {F pk w} {g : Ghost G} {ε : Rat}

theorem Good.lt (h : Good F g) {sid e} (he : g.s.sessions.lookup sid = some e) : e.1 < g.s.next :=
  h.len ▸ (List.getElem?_eq_some_iff.1 (h.sess sid e he).1).1

theorem Good.unissued (h : Good F g) {sid} (he : g.s.sessions.lookup sid = none) : g.s.issued.lookup sid = none :=
  Option.eq_none_iff_forall_ne_some.2 fun x hx => by obtain ⟨e, h, -⟩ := h.iss sid x hx; rw [he] at h; cases h

theorem Good.grow (h : Good F g) {rel log} (hr : ∀ x ∈ g.released, x ∈ rel) (hl : ∀ x ∈ g.log, x ∈ log) :
    Good F { g with released := rel, log := log } :=
  ⟨h.len, h.used, h.sess, h.inj, fun sid x hx =>
    let ⟨e, a, b, c, d, m, p, q, r⟩ := h.iss sid x hx; ⟨e, a, b, c, d, m, hr _ p, hl _ q, r⟩,
    fun x hx => let ⟨m, a, b⟩ := h.signed x hx; ⟨m, a.imp_right fun ⟨y, p, q⟩ => ⟨y, hr _ p, q⟩, b⟩⟩

theorem tape_ex {Y : Type} {p : Prog G.S.All Y} {l : List (Sid G)} {U : Y → (Sid G → Cs G) → Rat} {V : Y → Rat}
    (h : ∀ y, tape l (U y) ≤ V y + ε) : tape l (fun ω => ex F p fun y => U y ω) ≤ ex F p V + ε := by
  unfold ex; rw [tape_expect]
  exact ex_le_add F p h

theorem X_compute {α : Type} (p : Prog G.S.All α) (ps U) :
    X (S := G.S.PreSig) F (G.S.preOracles pk w) (G.compute p) ps U = ex F p (U · ps) :=
  X_lift (S := G.S.PreSig) F (G.S.preOracles pk w) (g := fun q => ask (S := G.S.PreSig) (.fn q)) (fun _ _ _ => rfl) p ps U

theorem ex_fin {ps : G.S.PreState} {j p} (hp : ps.presigs[j]? = some p) (hu : j ∉ ps.used) (μ U) :
    ex F (G.S.preOracles pk w (.fin j μ) ps) U = U (some (p.2.1, G.S.phi (challengeOf F p.1 p.2.1 μ).2 p.2.2),
      { ps with used := j :: ps.used, signed := μ :: ps.signed }) := by
  have hu : ps.used.contains j = false := by simpa using hu
  simp only [Scheme.preOracles, hp, hu, bind_eq, pure_eq, ex_bind, ex_pure, ex_challenge]

theorem step_fn (q) : Step F pk w (.fn q) ε ε := fun _ _ ih _ _ g h => ih (F q) g h

theorem Good.sign (h : Good F g) (p : G.S.Presig) (msg) : Good F
    { g with
      s.next := g.s.next + 1
      owned := msg :: g.owned
      ps := ⟨g.ps.presigs ++ [p], g.s.next :: g.ps.used, muOf F msg :: g.ps.signed⟩ } := by
  refine ⟨by simp [h.len], List.forall_mem_cons.2 ⟨Nat.lt_succ_self _, fun j hj => Nat.lt_succ_of_lt (h.used j hj)⟩,
    fun a e he => ?_, h.inj, h.iss, List.forall_mem_cons.2 ⟨⟨msg, .inl List.mem_cons_self, rfl⟩, fun x hx =>
      let ⟨m, a, b⟩ := h.signed x hx; ⟨m, a.imp_left (List.mem_cons_of_mem _), b⟩⟩⟩
  obtain ⟨a1, a2, a3⟩ := h.sess a e he
  refine ⟨?_, a2, fun hn hm => (List.mem_cons.1 hm).elim (Nat.ne_of_lt (h.lt he)) (a3 hn)⟩
  rw [List.getElem?_append_left (h.len ▸ h.lt he)]; exact a1

theorem step_sign (hG : G.Valid) (msg) : Step F pk w (.sign msg) ε ε := fun V₁ V₂ ih _ _ g h => by
  have hu : g.ps.used.contains g.s.next = false := by
    simpa using fun hm => Nat.lt_irrefl _ (h.used _ hm)
  have hp (p : G.S.Presig) : (g.ps.presigs ++ [p])[g.s.next]? = some p := by simp [← h.len]
  simp only [mean, office, inner, ownerSign, Scheme.preBy, Scheme.fin, bind_eq, pure_eq, ex_bind, ex_pure, X_query, X_bind, X_pure,
    X_compute, Scheme.preOracles, ex_mu F hG, ex_challenge, hp, hu, Option.getD_some]
  exact tape_ex fun p => tape_ex fun σ => ih σ _ (h.sign p msg)

theorem Good.presign (h : Good F g) {sid} (hs : g.s.sessions.lookup sid = none) (p : G.S.Presig) (given) : Good F
    { g with
      s := { g.s with next := g.s.next + 1, sessions := (sid, g.s.next, p.1, given) :: g.s.sessions }
      ps.presigs := g.ps.presigs ++ [p]
      pre := put g.pre sid p } := by
  have ne {a e} (he : g.s.sessions.lookup a = some e) : a ≠ sid := by rintro rfl; rw [hs] at he; cases he
  refine ⟨by simp [h.len], fun j hj => Nat.lt_succ_of_lt (h.used j hj), fun a e he => ?_, fun a e b e' he he' => ?_,
    fun a x hx => ?_, h.signed⟩ <;> simp only [lookup_cons] at *
  · split at he
    · next ea =>
      cases he; subst ea; rw [put_same]
      exact ⟨by simp [← h.len], rfl, fun _ hu => Nat.lt_irrefl _ (h.used _ hu)⟩
    · rw [put_ne _ _ ‹_›, List.getElem?_append_left (h.len ▸ h.lt he)]; exact h.sess a e he
  · split at he <;> split at he'
    · exact fun _ => Eq.trans ‹a = sid› (Eq.symm ‹b = sid›)
    · cases he; exact fun q => absurd q.symm (Nat.ne_of_lt (h.lt he'))
    · cases he'; exact fun q => absurd q (Nat.ne_of_lt (h.lt he))
    · exact h.inj a e b e' he he'
  · obtain ⟨e, he, r⟩ := h.iss a x hx
    rw [ite_eq_right (ne he), put_ne _ _ (ne he)]; exact ⟨e, he, r⟩

theorem step_presign (sid given) : Step F pk w (.presign sid given) ε ε := fun V₁ V₂ ih _ _ g h => by
  simp only [mean, office, inner, bind_eq, pure_eq, look_sess, Option.isSome_map]
  cases hs : g.s.sessions.lookup sid with
  | some e => exact ih none g h
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, ex_bind, ex_pure, ex_samples F (samples_coins.vec _),
      X_query, X_pure, Scheme.preOracles, Scheme.preBy, bind_eq, pure_eq]
    refine tape_ex fun p => ?_
    refine Rat.le_trans ?_ (ih (some p.1) _ (h.presign hs p given))
    simp only [mean, List.map_cons, tape]
    refine tape_mono _ fun ω => avg_mono fun c => ?_
    have : sess { g.s with next := g.s.next + 1, sessions := (sid, g.s.next, p.1, given) :: g.s.sessions }
        (put g.pre sid p) (put ω sid c) = (sid, p, G.merge sid c given) :: sess g.s g.pre ω := by
      simp only [sess, List.map_cons, put_same, h.unissued hs]
      refine congrArg _ (List.map_congr_left fun e he => ?_)
      have n : e.1 ≠ sid := Ne.symm (bne_iff_ne.1 (List.lookup_eq_none_iff.1 hs e he))
      rw [put_ne _ _ n, put_ne _ _ n]
    rw [this]; exact Rat.le_refl

theorem merge_pin (sid a Y m m') (c given : Cs G) :
    G.merge sid (pin a Y (G.merge sid m m') c) given = G.merge sid (pin a Y m c) given := vext fun i => by
  simp only [merge, pin, get_ofFn]; split <;> rfl

theorem macs_pin (sid a Y m) (c given : Cs G) :
    (G.merge sid (pin a Y m c) given).map (G.mac · a Y) = G.merge sid m (given.map (G.mac · a Y)) := vext fun i => by
  simp only [map_get, merge, get_ofFn]; split
  · exact mac_pin ..
  · rfl

theorem Good.issue (h : Good F g) {sid e} (msg Y) (hs : g.s.sessions.lookup sid = some e) (m) :
    let p := g.pre sid
    let ch := (challengeOf F p.1 p.2.1 (muOf F msg)).2
    Good F { g with
      s.issued := (sid, ⟨Y, p.2.1, G.merge sid m (e.2.2.map (G.mac · p.2.1 Y)), ch, G.S.phi ch p.2.2⟩) :: g.s.issued
      ps := { g.ps with used := e.1 :: g.ps.used, signed := muOf F msg :: g.ps.signed }
      released := (sid, msg, Y) :: g.released
      log := (msg, Y) :: g.log } := by
  intro p ch
  have h' := h.grow (rel := (sid, msg, Y) :: g.released) (log := (msg, Y) :: g.log) (fun _ => List.mem_cons_of_mem _)
    fun _ => List.mem_cons_of_mem _
  refine ⟨h.len, List.forall_mem_cons.2 ⟨h.lt hs, h.used⟩, fun a e' he => ⟨(h.sess a e' he).1, (h.sess a e' he).2.1, ?_⟩,
    h.inj, fun a x => ?_, List.forall_mem_cons.2 ⟨⟨msg, .inr ⟨_, List.mem_cons_self, rfl⟩, rfl⟩, h'.signed⟩⟩ <;>
    simp only [lookup_cons] <;> split
  · nofun
  · next n => exact fun hn hm => (List.mem_cons.1 hm).elim (fun q => n (h.inj _ _ _ _ he hs q)) ((h.sess a e' he).2.2 hn)
  · next q =>
    subst q; intro hx; rw [← Option.some.inj hx]
    exact ⟨e, hs, rfl, ⟨m, rfl⟩, rfl, msg, List.mem_cons_self, List.mem_cons_self, rfl⟩
  · exact h'.iss a x

theorem step_ticket (hG : G.Valid) (h0 : 0 ≤ ε) (sid msg Y) : Step F pk w (.ticket sid msg Y) ε ε := by
  intro V₁ V₂ ih h1 h2 g h
  simp only [mean, office, pure_eq, look_sess]
  cases hs : g.s.sessions.lookup sid with
  | none => simp only [inner, hs, h.unissued hs]; exact ih zeros g h
  | some e =>
    simp only [Option.map_some, ex_pure, eval_ticket]
    by_cases hl : ¬Legal (G := G) ⟨[], [], (sid, msg, Y) :: g.released, (msg, Y) :: g.log⟩
    · exact Rat.le_trans (tape_le _ fun _ => (h1 _ _).2.2 hl) (Rat.add_nonneg (expect_nonneg _ fun _ => h2 _ _ _) h0)
    replace hl := Classical.not_not.1 hl
    cases hi : g.s.issued.lookup sid with
    | some x =>
      obtain ⟨e', he, ha, ⟨m, hm⟩, -, m', hr, -⟩ := h.iss sid x hi
      obtain rfl := Option.some.inj (hs.symm.trans he)
      obtain rfl : Y = x.Y := hl.1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ hr) rfl
      have this (c) : (G.merge sid (fix (some x) c) e.2.2).map (G.mac · x.a x.Y) = x.macs := by
        rw [fix, hm, merge_pin, macs_pin]
      simp only [inner, hi, ← ha, this]
      exact ih (x.a ++ x.macs) _ (h.grow (fun _ => List.mem_cons_of_mem _) fun _ => List.mem_cons_of_mem _)
    | none =>
      obtain ⟨hp, hk, hu⟩ := h.sess sid e hs
      replace hu := hu hi
      have next (m) := ih ((g.pre sid).2.1 ++ G.merge sid m (e.2.2.map (G.mac · (g.pre sid).2.1 Y))) _ (h.issue msg Y hs m)
      obtain ⟨j, pub, given⟩ := e
      dsimp only at hp hk hu next
      subst hk
      simp only [inner, hi, hs, bind_eq, pure_eq, X_bind, X_compute, ex_mu F hG]
      rw [X_query, ex_fin hp hu]
      simp only [X_bind, X_pure, X_compute, ex_challenge, X_samples _ _ ((samples_random _).vec _)]
      refine Rat.le_trans ?_ (avg_le_add next)
      clear next
      simp only [mean]
      rw [← tape_avg, tape_again (look_mem hs)]
      conv => rhs; rw [tape_again (look_mem hs)]
      refine tape_mono _ fun ω => ?_
      rw [avg_pin (g.pre sid).2.1 Y, avg_comm]
      refine avg_mono fun c => avg_mono fun m => ?_
      have this (m' ch z) : sess { g.s with issued := (sid, ⟨Y, (g.pre sid).2.1, G.merge sid m m', ch, z⟩) :: g.s.issued } g.pre
          (put ω sid c) = sess g.s g.pre (put ω sid (pin (g.pre sid).2.1 Y m c)) := List.map_congr_left fun e _ => by
        simp only [lookup_cons]
        by_cases q : e.1 = sid
        · simp only [q, ite_true, put_same, hi, fix, merge_pin]
        · rw [ite_eq_right q, put_ne _ _ q, put_ne _ _ q]
      rw [this, put_same, fix, macs_pin]; exact Rat.le_refl

theorem ite_le_ind {c : Prop} [Decidable c] {a b : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) : (if c then a else b) ≤ b + ind c := by
  split
  · rw [ind_true ‹_›]; grind
  · rw [ind_false ‹_›]; grind

theorem step_redeem (hG : G.Valid) (h0 : 0 ≤ ε) (sid i msg Y a m) :
    Step F pk w (.redeem sid i msg Y a m) ε (ε + 1 / 2 ^ G.S.lam) := by
  intro V₁ V₂ ih h1 h2 g h
  have free (r g h) := Rat.le_trans (ih r g h) (le_add_nonneg (unit_nonneg G.S.lam))
  simp only [mean, office, inner, bind_eq, pure_eq, look_sess, X_pure, ← Rat.add_assoc]
  cases hs : g.s.sessions.lookup sid with
  | none => rw [h.unissued hs]; exact free none g h
  | some e =>
    simp only [Option.map_some, ex_ite, ex_bind, ex_pure, ex_mu F hG, ex_challenge]
    by_cases hh : ¬(i ∈ sid.signers ∧ i ∉ G.corrupt)
    · simp only [hh, false_and, ite_false, Option.bind_fun_none]; exact free none g h
    replace hh := Classical.not_not.1 hh
    simp only [merge, get_ofFn, eq_true hh, ite_true, true_and]
    by_cases hx : ∃ x, g.s.issued.lookup sid = some x ∧ Y = x.Y ∧ a = x.a
    · obtain ⟨x, hi, rfl, rfl⟩ := hx
      obtain ⟨-, -, -, -, hz, msg', -, hl, hc⟩ := h.iss sid x hi
      simp only [hi, fix, mac_pin, Option.bind_some, true_and]
      by_cases q : m = x.macs[i]
      · simp only [ite_eq_left q]
        by_cases e : msg = msg'
        · subst e
          rw [← hc, ← hz]
          exact free _ _ (h.grow (rel := g.released) (fun _ => id) fun _ => List.mem_cons_of_mem _)
        · refine Rat.le_trans (tape_le _ fun _ => (h1 _ _).2.2 fun l =>
            e (l.2 _ List.mem_cons_self _ (List.mem_cons_of_mem _ hl) rfl)) ?_
          exact Rat.add_nonneg (Rat.add_nonneg (h2 ..) h0) (unit_nonneg _)
      · simp only [ite_eq_right q]; exact free none g h
    · rw [Option.bind_eq_none_iff.2 fun x hi => ite_eq_right fun q => hx ⟨x, hi, q.1, q.2.1⟩]
      refine Rat.le_trans (tape_mono _ fun ω => ite_le_ind (h1 _ _).2.1 (h1 _ _).1) ?_
      rw [tape_add]
      refine Rat.le_trans (Rat.add_le_add_right.2 (ih none g h)) (Rat.add_le_add_left.2 ?_)
      rw [tape_again (look_mem hs)]
      simp only [put_same]
      exact tape_le _ fun _ => forge_le hG (fun x hi q => hx ⟨x, hi, q⟩) i m

theorem grows {α : Type} (B : Prog G.TicketApi α) (s : Office G) :
    All (fun r => (∀ e ∈ s.released, e ∈ r.2.released) ∧ ∀ e ∈ s.log, e ∈ r.2.log) (B.simulate (office pk w) s) := by
  refine all_simulate (I := fun t : Office G => (∀ e ∈ s.released, e ∈ t.released) ∧ ∀ e ∈ s.log, e ∈ t.log)
    (fun q t h => ?_) B ⟨fun _ => id, fun _ => id⟩
  cases q <;> simp only [office, bind_eq, pure_eq]
  case fn => exact fun _ => h
  case ticket =>
    split; exact h
    exact ⟨fun e he => List.mem_cons_of_mem _ (h.1 e he), fun e he => List.mem_cons_of_mem _ (h.2 e he)⟩
  case redeem =>
    split; exact h
    split
    · exact all_then fun _ => all_then fun _ => ⟨h.1, fun e he => List.mem_cons_of_mem _ (h.2 e he)⟩
    · exact h
  case sign => exact all_then fun _ => h
  case presign =>
    split; exact h
    exact all_then fun _ => all_then fun _ => h

theorem succ_div (n : Nat) (N : Rat) : ((n + 1 : Nat) : Rat) / N = n / N + 1 / N := by rw [Rat.natCast_add]; grind

theorem run (hG : G.Valid) {α : Type} (W : α → List Bits → Prop) (B : Prog G.TicketApi α) (n : Nat)
    (hB : B.AtMost TicketQ.isRedeem n) : Below F ((n : Rat) / 2 ^ G.S.lam)
      (fun s => ex F (B.simulate (office pk w) s) fun r => ind (WinsOffice F r.2 (W r.1)))
      fun s ps => X (S := G.S.PreSig) F (G.S.preOracles pk w) (B.simulate G.inner s) ps fun r ps => ind (W r.1 ps.signed) := by
  induction B generalizing n with
  | pure a =>
    intro g h
    simp only [simulate_pure, ex_pure, X_pure]
    exact Rat.le_trans (tape_le _ fun ω => ind_mono fun w => w.2 _ h.signed) (le_add_nonneg (div_nonneg _ _))
  | unif j c ih =>
    intro g h
    simp only [simulate_unif, ex_unif, X_unif, mean]
    rw [tape_avg]
    exact avg_le_add fun i => ih i n (hB i) g h
  | query q c ih =>
    obtain ⟨hq, hB⟩ := atMost_query.1 hB
    have step : Step F pk w q (((if TicketQ.isRedeem q then n - 1 else n : Nat) : Rat) / 2 ^ G.S.lam) (n / 2 ^ G.S.lam) := by
      clear ih hB
      cases q with
      | fn q => exact step_fn q
      | sign => exact step_sign hG _
      | presign => exact step_presign _ _
      | ticket => exact step_ticket hG (div_nonneg _ _) _ _ _
      | redeem =>
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := hq rfl; omega⟩
        rw [succ_div]; exact step_redeem hG (div_nonneg _ _) _ _ _ _ _ _
    simp only [simulate_query, ex_bind, X_bind]
    have := step _ _ (fun r => ih r _ (hB r)) (fun r s => ⟨expect_nonneg _ fun _ => ind_nonneg _,
      expect_le _ fun _ => ind_le_one _, fun hl => expect_le_on (all_lift _ (grows (c r) s)) fun x hx => by
        rw [ind_false fun w => hl ⟨fun a ha b hb => w.1.1 a (hx.1 a ha) b (hx.1 b hb),
          fun a ha b hb => w.1.2 a (hx.2 a ha) b (hx.2 b hb)⟩]
        exact Rat.le_refl⟩) fun _ _ _ => expect_nonneg _ fun _ => ind_nonneg _
    exact this

end Tick

theorem innerHop {G : Protocol} (hG : G.Valid) : InnerHop G := by
  intro α F pk w B n hB W
  exact Tick.run (F := F) (pk := pk) (w := w) hG W B n hB
    ⟨{}, {}, fun _ => val F (G.S.others (G.S.pre pk w)), [], [], []⟩ ⟨rfl, nofun, nofun, nofun, nofun, nofun⟩

end Selection.Thr
