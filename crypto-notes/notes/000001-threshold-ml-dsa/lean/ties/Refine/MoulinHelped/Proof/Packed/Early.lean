import Refine.MoulinHelped.Proof.Packed.Dealing
import Refine.MoulinHelped.Proof.Packed.Fourth
import Refine.MoulinHelped.Proof.Packed.Take
open Common Refine.Moulin MoulinHelped MoulinHelped.Packed
/-! # Rounds 2 to 4 of a packed batch -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed}
  {t : MoulinHelped.Task G} {i : Party G}
open Refine.Helped.Eng (RelationsIs)

/-- The points that the replies so far have filled are those of the session. -/
theorem Later.points (h : Later H γ o) (h0 : H.l.n ≠ 0) (b : Bool) {y : ℕ} (hy : y < place H.l.task b (H.l.n + 1)) :
    Packed.points H.l.task H.l.party o b y = Packed.points H.l.task H.l.party H.own b y := by
  have e : Packed.poly H.l.task H.l.party o b = Packed.poly H.l.task H.l.party H.own b := by unfold Packed.poly; rw [h.keys h0]
  unfold Packed.points
  split
  · simp only [MoulinMajority.cut, Pi.add_apply, h.handed b y hy, e, h.keys h0]; rfl
  · rfl
theorem tie_lt (F : Facts t) {n : ℕ} (hn : n < 2816 * t.candidates) :
    tieAt t (polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t) (n % 256 / polysPerUnit t) < rest t true := by
  have := F.c_pos; have := F.c_k; have := Nat.mod_lt (n % 256) (show 0 < polysPerUnit t by omega)
  have : polysPerUnit t * (n / 256 + 1) ≤ polysPerUnit t * (11 * t.candidates) := Nat.mul_le_mul_left _ (by omega)
  refine F.tieAt_lt ?_ (Nat.div_lt_of_lt_mul (by omega))
  rw [Nat.mul_succ, Nat.mul_left_comm, ← Nat.mul_assoc] at this; omega
theorem Later.cx (h : Later H γ o) (F : Facts H.l.task) (h2 : 2 ≤ H.l.n) {k : ℕ} (hk : k < 2816 * H.l.task.candidates) :
    nonceMask H.l.task H.l.party o k = nonceMask H.l.task H.l.party H.own k := by
  have c := F.counts; have := tie_lt F hk
  have c1 : rest H.l.task true ≤ (count H.l.task true).1 := by show _ ≤ _ + 2856 + _ + _ + _ + _; omega
  have c2 : (count H.l.task true).2 = 2816 * H.l.task.candidates + H.l.task.macCount.2 + 32 := rfl
  have p3 : place H.l.task true 3 = (count H.l.task true).1 := by simp [place, Finset.sum_range_succ, gives_true]
  have p4 := place_mono H.l.task true (show 3 ≤ H.l.n + 1 by omega)
  simp only [nonceMask, h.points (by omega) true (y := k) (by omega), h.points (by omega) true (this.trans_le (by omega))]
theorem State.holds (S : State t i γ o role n p) (h2 : 2 ≤ n) : p.holds = ok (decide (role ≠ .follower ∧ i ∈ t.holders)) := by
  rw [holds_eq]; congr 1; rw [decide_eq_decide]
  refine ⟨fun c => ⟨fun r => c (S.idle r).kept, by_contra fun k => c (S.helper k).kept⟩, fun ⟨r, k⟩ e => ?_⟩
  have := ((S.held r k).kept h2).1; have := kept_pos t
  simp [e] at *; omega
/-- A holder's points of the masks of the candidates. -/
theorem candidates_spec (S : State t i γ o role n p) (h2 : 2 ≤ n) : p.candidates ⦃ r => role ≠ .follower → i ∈ t.holders →
    HoldsP (show alloc.vec.Vec U64 from r).val (2816 * t.candidates) (nonceMask t i o) ⦄ := by
  have h := S.all.layout; have F := h.facts; have := F.cands_le; have C := coordinates_val; have ed := h.candidates; have m := h.max
  have := F.c_le; have := F.c_pos; have cs := F.counts
  unfold packed.Packed.candidates packed.none packed.Packed.candidates_loop
  simp only [secret_new, S.holds h2, bind_tc_ok]
  refine spec_bind (Pₘ := fun z : packed.Packed × Usize => z.1 = p ∧ z.2.val = if role ≠ .follower ∧ i ∈ t.holders then 2816 * t.candidates else 0) ?_
    fun ⟨p', k⟩ ⟨e1, e2⟩ => ?_
  · by_cases c : role ≠ .follower ∧ i ∈ t.holders
    · rw [if_pos (decide_eq_true c), if_pos c]
      have : dist.COORDINATES.val * p.l.candidates.val = 2816 * t.candidates := by rw [C, ed]
      step as ⟨a, ha⟩; omega
    · rw [if_neg (by simpa using c), if_neg c]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain rfl : p' = p := e1
  dsimp only at e2
  refine Circ.span_loop _ (fun a (r : alloc.vec.Vec U64) => Fps r.val a fun y => (nonceMask t i o y).1) _ _ _ _ (by simp) (Fps.nil _)
    (fun a it it' r _ ha e I => ?_) fun it it' r e I => ?_
  · have c : role ≠ .follower ∧ i ∈ t.holders := by by_contra c; rw [if_neg c] at e2; omega
    rw [if_pos c] at e2
    have lt := tie_lt F (n := a.val) (by omega)
    have c1 : rest t true ≤ (count t true).1 := by show _ ≤ _ + 2856 + _ + _ + _ + _; omega
    unfold packed.Packed.candidates_loop.body
    simp only [e, bind_tc_ok, secret_deref]
    step as ⟨u, hu⟩; step as ⟨g, hg⟩
    rw [C] at hu hg
    refine spec_bind (h.coordinate_spec u g (by omega) (by omega)) fun x hx => ?_
    rw [show 11 * u.val + g.val / 256 = a.val / 256 by omega, show g.val % 256 = a.val % 256 by omega] at hx
    have x0 := congrArg (·[0]?) hx; have x1 := congrArg (·[1]?) hx
    rw [nats_at (by simp)] at x0 x1
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at x0 x1
    step as ⟨q, hq⟩; step as ⟨s, hs⟩
    rw [← hq] at x0; rw [← hs] at x1
    have b1 : polysPerUnit t * (a.val / 256) ≤ 128 * 2 ^ 10 := Nat.mul_le_mul (by omega) (by omega)
    have b2 := Nat.mod_le (a.val % 256) (polysPerUnit t); have b3 := Nat.div_le_self (a.val % 256) (polysPerUnit t)
    refine spec_bind (h.tie_at_spec q s (by omega) (by omega)) fun z hz => ?_
    rw [x0, x1] at hz
    refine spec_bind (fps_vec ((S.held c.1 c.2).kept h2) z (by omega)) fun f hf => ?_
    rw [hz] at hf
    exact spec_bind (Pts.push_p r f I hf (by omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · unfold packed.Packed.candidates_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun a b => by rw [← if_pos (c := role ≠ .follower ∧ i ∈ t.holders) ⟨a, b⟩ (t := 2816 * t.candidates) (e := 0), ← e2]; exact I.holds⟩
/-- The follower's state in the first rounds. -/
theorem State.follows (S : State t i γ o role n p) (hr : role = .follower) (hn : n ≤ 5) {r} (h : ∀ v, RelationsIs r v [] [] false) :
    State t i γ o role (n + 1) (written p r) :=
  have I := S.idle hr
  ⟨⟨S.all.layout, by omega, fun _ => S.all.fresh (by omega), by omega, by omega, fun _ => S.all.parts (by omega), fun _ => I.folded⟩,
    fun _ => ⟨⟨I.kept, I.keptQ, I.nonces, I.tied, I.correlations, I.second⟩, h, I.folded⟩, fun c => absurd hr c, fun c => absurd hr c,
    fun _ => ⟨I.kept, I.keptQ, I.nonces, I.tied, I.correlations, I.second⟩⟩

theorem deal_round (R : Round X role 0 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 0 p) :
    packed.Packed.deal (X := X.ext) p e.ch ⦃ Sends X role 2 H' γ o ⦄ := by
  have h := S.all.layout; have n := R.count'; have E := R.early
  unfold packed.Packed.deal
  simp only [empty_eq, bind_tc_ok]
  refine spec_bind E.ch.is_party fun b hb => ?_
  refine spec_bind (Pₘ := fun z : packed.Packed × alloc.vec.Vec U8 => State H'.l.task H'.l.party γ o role 1 z.1 ∧ (role ≠ .follower →
    bytes z.2.val = (packing H'.l.task H'.l.party 2 (dealBody H'.l.task H'.l.party o)).flatMap fun x => MoulinHelped.pack [x.1] x.2)) ?_ fun ⟨p', y⟩ ⟨S', hy⟩ => ?_
  · by_cases c : role = .follower
    · rw [if_neg (by simp [hb, c])]
      exact (spec_ok _).2 ⟨S.follows c (by omega) (S.idle c).relations, fun a => absurd c a⟩
    · rw [if_pos (by simp [hb, c])]
      refine spec_bind (send_spec E.ch c (E.named (by omega)) h (R.later.keys (by omega))) fun ⟨z0, z1, z2, z3, z4⟩ ⟨y0, y1, y2, y3⟩ =>
        (spec_ok _).2 ⟨?_, fun _ => y0⟩
      have P := S.plain c
      refine ⟨⟨h, by omega, fun _ => S.all.fresh (by omega), by omega, by omega, fun _ => S.all.parts (by omega), fun _ => S.all.folded (by omega)⟩,
        fun a => absurd a c, fun _ => ⟨fun _ => y1, fun _ _ => y2, by omega, fun _ => ?_, by omega, by omega, by omega, by omega,
          fun _ => P.unmixed (by omega), by omega, by omega, by omega, by omega, by omega, by omega⟩, fun _ k => ?_, fun k => ?_⟩
      · refine (P.given (by omega)).cast ?_
        simp [place, Finset.sum_range_succ, gives_false]
      · have K := S.held c k
        rw [if_pos k] at y3
        exact ⟨fun _ => y3, by omega, by omega, by omega, fun _ => K.before (by omega), by omega, by omega, by omega, by omega,
          fun _ => K.untied (by omega), by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have U := S.helper k
        rw [if_neg k] at y3
        exact ⟨y3.1, y3.2, U.nonces, U.tied, U.correlations, U.second⟩
  refine spec_bind (S'.all.layout.field_spec E.ch.group 2#usize (by simp) (by simp) (L := (H'.sent' (sentAt H'.l.task γ H'.l.party 2)).l) rfl) fun c hc =>
    spec_bind (single_spec c y) fun m ⟨m1, m2⟩ => (spec_ok _).2 ⟨fun _ _ => ?_, S'⟩
  rw [programFields, if_pos n, R.fields', rounds_eq h.ok.packed]
  exact ⟨m1 ▸ .cons hc .nil, m2 ▸ .cons (fun a _ => hy a) .nil⟩

theorem push_small {T : Type} (v : alloc.vec.Vec T) (y : T) (h : v.val.length ≤ 8) : alloc.vec.Vec.push v y ⦃ r => r.val = v.val ++ [y] ⦄ := by
  step as ⟨r, e⟩; exact e
theorem body_three : ((sentAt t γ i 3).body o).covered = covered t i {} 3 (showsAt t {} 3) o ∧
    ((sentAt t γ i 3).body o).toCoordinator = t.plan.roundingMessage t i o := ⟨rfl, rfl⟩
theorem third_message (R : Round X role 1 H H' e d x common γ o) (ok : Ok H'.l.task) {m : Message} {c0 c1 c2 c3} {u0 u2 : alloc.vec.Vec U8}
    (f : m.1.val = [c0, c1, c2, c3]) (g : m.2.val = [u0, .new U8, u2, .new U8]) : let t := H'.l.task; let i := H'.l.party
    let s := sentAt t γ i 3; let L := (H'.sent' s).l
    FieldIs L c0 (.packed 3) → FieldIs L c1 (.echo "dealt" t.partyList (dealtTo t true)) →
    FieldIs L c2 (.toCoordinator (t.rounders.sort (· ≤ ·)) [(true, 2816 * t.candidates)]) → FieldIs L c3 (.word 64) →
    (role ≠ .follower → bytes u0.val = MoulinHelped.pack [(false, openedIn t 3)] (covered t i {} 3 (showsAt t {} 3) o)) →
    (role ≠ .follower → i ∈ t.rounders → bytes u2.val = MoulinHelped.pack [(true, 2816 * t.candidates)] (t.plan.roundingMessage t i o)) →
    Helped.PartIs X role (H'.sent' s) (s.body o) (programFields H'.l) m := by
  intro t i s L hc0 hc1 hc2 hc3 hu0 hu2
  have n := R.count'
  rw [programFields, if_neg (by omega), R.fields', rounds_eq ok.packed]
  refine ⟨f ▸ .cons hc0 (.cons hc1 (.cons hc2 (.cons hc3 .nil))), g ▸ .cons (fun r _ => ?_)
    (.cons (fun _ _ => ?_) (.cons (fun r k => ?_) (.cons (fun _ k => by cases k) .nil)))⟩
  · rw [hu0 r, entry_shown _ _ (by simp), body_three.1]; rfl
  · rw [Here.entryAt, echo_entry]; rfl
  · rw [hu2 r ((mem_sort _).1 k), ← (body_three (γ := γ)).2]; rfl
theorem third_round (R : Round X role 1 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 1 p) :
    packed.Packed.third (X := X.ext) p e d ⦃ Sends X role 3 H' γ o ⦄ := by
  have h := S.all.layout; have n := R.count'; have E := R.early; have ok := h.ok; have F := h.facts; have hg := E.ch.group
  have m := h.max; have cs := F.counts; have er := h.roots
  have lz : (showsAt H'.l.task {} 3).length = roots H'.l.task := by simp [showsAt]
  unfold packed.Packed.third packed.none
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, empty_eq]
  refine spec_bind E.ch.is_party fun b hb => ?_
  by_cases c : role = .follower
  case' pos =>
    rw [if_neg (by simp [hb, c])]
    have Q : State H'.l.task H'.l.party γ o role 2 p := S.follows c (by omega) (S.idle c).relations
    refine spec_bind (show_spec (i := H'.l.party) (o := o) (role := role) h hg 3#usize (by simp) (by simp) (r := {}) (by simp) _ (z := showsAt H'.l.task {} 3)
      (by rw [if_pos c]; rfl) (L := (H'.sent' (sentAt H'.l.task γ H'.l.party 3)).l) rfl) fun ⟨fs, es⟩ ⟨c0, u0, f0, g0, hc0, hu0⟩ => ?_
  case' neg =>
    rw [if_pos (by simp [hb, c])]
    have P := S.plain c; have old := mem_plain.2 (R.old ok)
    have T {F I b} {L : Laws I (modulus b)} (Sd : Side (F := F) L b) (v : Usize) :=
      take_spec Sd E.ch c h R.landed R.took.t.symm R.took.party.symm (k' := H.linkAt X x common) rfl rfl 2#usize v (by simp) (by simp)
    have pk := R.packed_at ok le_rfl (by omega)
    refine spec_bind (T side_p 0#usize (by simp) rfl pk _ (z := ownPart H'.l.task H'.l.party o false) fun _ => holdsIn_p.2 (P.own rfl).holds) fun s1 h1 => ?_
    refine spec_bind (T side_p 1#usize (by simp) rfl pk _ (z := ownPart H'.l.task H'.l.party o true)
      fun k => holdsIn_p.2 ((S.held c (mem_kept.1 k)).own rfl).1.holds) fun s3 h3 => ?_
    refine spec_bind (T side_q 2#usize (by simp) rfl pk _ (z := ownPart H'.l.task H'.l.party o true)
      fun k => holdsIn_q.2 ((S.held c (mem_kept.1 k)).own rfl).2) fun s5 h5 => ?_
    rw [if_pos (by exact old)] at h1
    replace h1 : Fps s1.val (count H'.l.task false).1 (vals H'.l.task H'.l.party o false) := (holdsIn_p.1 h1).fps.congr fun y hy => ((R.dealt ok rfl old).1 y hy).symm
    refine spec_bind (h.rest_spec false) fun a ha => spec_bind (h.rest_spec false) fun a1 ha1 => ?_
    have c3 : (count H'.l.task false).1 = rest H'.l.task false + start H'.l.task 11 + 24 := rfl
    have s4 : roots H'.l.task ≤ start H'.l.task 11 :=
      (show roots H'.l.task = start H'.l.task 4 by simp [start, zeroed]).trans_le (start_mono _ (by omega))
    step as ⟨a2, ha2⟩
    unfold packed.Packed.third_loop
    refine spec_bind (Circ.span_loop _ (fun k (r : alloc.vec.Vec U64) => Fps r.val (k - a.val) fun j => vals H'.l.task H'.l.party o false (a.val + j) *
        vals H'.l.task H'.l.party o false (a.val + j)) (fun r : alloc.vec.Vec U64 => Fps r.val (showsAt H'.l.task {} 3).length fun j =>
        (showsAt H'.l.task {} 3)[j]?.elim 0 fun y => onPoints (eval H'.l.task H'.l.party o) (y.pairs, y.l)) _ _ _ (by omega)
      (by rw [Nat.sub_self]; exact Fps.nil _) (fun k it it' r k1 k2 ex I => ?_) fun it it' r ex I => ?_) fun sq hq => ?_
    · unfold packed.Packed.third_loop.body
      simp only [ex, bind_tc_ok, secret_deref]
      refine spec_bind (fps_vec h1 k (by omega)) fun f hf => spec_bind (fps_vec h1 k (by omega)) fun g hg => spec_bind (Circ.mul_spec _ _ _ _ hf hg) fun y hy =>
        spec_bind (Pts.push_p r y I (by rwa [Nat.add_sub_cancel' k1]) (by omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, hr.cast (by omega)⟩
    · unfold packed.Packed.third_loop.body
      simp only [ex, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, (I.cast (by omega)).congr fun j hj => ?_⟩
      rw [lz] at hj
      simp only [showsAt, if_true, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.elim_some, onPoints, ha, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (add_zero _).symm
    have Q : State H'.l.task H'.l.party γ o role 2 { p with work := { p.work with plain := ⟨s1⟩ }, kept := ⟨s3⟩, kept_q := ⟨s5⟩ } := by
      refine ⟨⟨h, by omega, fun _ => S.all.fresh (by omega), by omega, by omega, fun _ => S.all.parts (by omega), fun _ => S.all.folded (by omega)⟩,
        fun a => absurd a c, fun _ => ⟨by omega, fun _ _ => P.covers le_rfl (by omega), fun _ _ => h1, fun _ => ?_, by omega, by omega, by omega, by omega,
          fun _ => P.unmixed (by omega), by omega, by omega, by omega, by omega, by omega, by omega⟩, fun _ k => ?_, fun k => ?_⟩
      · refine (P.given (by omega)).cast ?_
        simp [place, Finset.sum_range_succ, gives_false]
      · have K := S.held c k; have D := R.dealt ok rfl (mem_kept.2 k)
        rw [if_pos (by exact mem_kept.2 k)] at h3 h5
        exact ⟨by omega, fun _ => (holdsIn_p.1 h3).fps.congr fun y hy => (D.1 y hy).symm, fun _ => holdsIn_q.1 (h5.congr fun y hy => (D.2 y hy).symm),
          by omega, fun _ => K.before (by omega), by omega, by omega, by omega, by omega, fun _ => K.untied (by omega), by omega, by omega, by omega,
          by omega, by omega, by omega⟩
      · have U := S.helper k
        rw [if_neg (by exact mem_kept.not.2 k)] at h3 h5
        exact ⟨h3 ▸ U.kept, h5 ▸ U.keptQ, U.nonces, U.tied, U.correlations, U.second⟩
    refine spec_bind (show_spec (i := H'.l.party) (o := o) (role := role) h hg 3#usize (by simp) (by simp) (r := {}) (by simp) sq (z := showsAt H'.l.task {} 3)
      (by rw [if_neg c]; exact ⟨lz.trans (Nat.zero_add _).symm, hq, P.covers le_rfl (by omega)⟩) (L := (H'.sent' (sentAt H'.l.task γ H'.l.party 3)).l) rfl)
      fun ⟨fs, es⟩ ⟨c0, u0, f0, g0, hc0, hu0⟩ => ?_
  all_goals
    refine spec_bind (candidates_spec Q le_rfl) fun cx hx => ?_
    refine spec_bind (Audit.round_spec X E (by omega) H'.l.task.plan (l := (H'.sent' (sentAt H'.l.task γ H'.l.party 3)).l) rfl (deref_val _)
      (nx := 2816 * H'.l.task.candidates) (ny := (count H'.l.task true).2) (zx := nonceMask H'.l.task H'.l.party o) (zy := Packed.points H'.l.task H'.l.party o true)
      (fun r k => ?_) h.candidates) fun ⟨c1, u1⟩ ⟨hc1, hu1⟩ => ?_
    · have k := F.dealers (F.rounders k)
      refine ⟨by rw [deref_val]; exact hx r k, by rw [deref_val]; exact (Q.held r k).keptQ le_rfl, le_rfl, (Nat.le_add_right _ _).trans (Nat.le_add_right _ 32), fun y hy => ?_⟩
      rw [Plan.nonceMask, if_neg ok.packed, ← R.later.cx F (by omega) hy]; exact ⟨rfl, rfl⟩
    refine spec_bind hg.olds_spec fun ol ho => ?_
    refine spec_bind (new_echo (l := (H'.sent' (sentAt H'.l.task γ H'.l.party 3)).l) hg (w := "dealt") (by' := H'.l.task.partyList) (to' := dealtTo H'.l.task true)
      (F := []) (show _ = text "dealt" ++ [] by decide +kernel) (by rwa [deref_val]) (parties_sub _ _) (Packed.seats_nodup _) (by rw [deref_val]; exact hg.holders)
      .nil) fun c2 hc2 => ?_
    dsimp only at f0 g0
    refine spec_bind (push_small _ _ (by simp [f0])) fun fs1 f1 => spec_bind (push_small _ _ (by simp [f1, f0])) fun fs2 f2 =>
      spec_bind (octets_spec _) fun w hw => ?_
    refine spec_bind (plain_spec (l := (H'.sent' (sentAt H'.l.task γ H'.l.party 3)).l) hg (f := .word 64) rfl rfl rfl
      fun _ _ => by rw [one_slice]; exact .cons hw .nil) fun c3 hc3 => ?_
    refine spec_bind (push_small _ _ (by simp [f2, f1, f0])) fun fs3 f3 => spec_bind (push_small _ _ (by simp [g0])) fun es1 g1 =>
      spec_bind (push_small _ _ (by simp [g1, g0])) fun es2 g2 => spec_bind (push_small _ _ (by simp [g2, g1, g0])) fun es3 g3 => ?_
    exact (spec_ok _).2 ⟨fun _ eo => third_message R ok (by rw [f3, f2, f1, f0]; rfl) (by rw [g3, g2, g1, g0]; rfl) hc0 hc2 hc1 hc3 hu0 (eo ▸ hu1), Q⟩
theorem told_four : ((sentAt t γ i 4).body o).toCoordinator = (t.plan.audit t i o (γ 3)).toCoordinator := rfl
theorem shown_four : ((sentAt t γ i 4).body o).covered = covered t i (γ 3) 4 (showsAt t (γ 3) 4) o := rfl
theorem fourth_message (R : Round X role 2 H H' e d x common γ o) (ok : Ok H'.l.task) {m : Message} {c0 c1 c2} {u0 u1 u2 : alloc.vec.Vec U8}
    (f : m.1.val = [c0, c1, c2]) (g : m.2.val = [u0, u1, u2]) : let t := H'.l.task; let i := H'.l.party
    let s := sentAt t γ i 4; let L := (H'.sent' s).l
    FieldIs L c0 (.packed 4) → FieldIs L c1 (.octets (t.rounders.sort (· ≤ ·))) →
    FieldIs L c2 (.toCoordinator (t.holders.sort (· ≤ ·)) [(false, 40), (true, 40)]) →
    (role ≠ .follower → bytes u0.val = MoulinHelped.pack [(false, openedIn t 4)] (covered t i (γ 3) 4 (showsAt t (γ 3) 4) o)) →
    (role ≠ .follower → i ∈ t.rounders → bytes u1.val = (H'.l.audited.sort (· ≤ ·)).flatMap fun c => H'.seeds.getD c []) →
    (role ≠ .follower → i ∈ t.holders → bytes u2.val = MoulinHelped.pack [(false, 40), (true, 40)] (t.plan.audit t i o (γ 3)).toCoordinator) →
    Helped.PartIs X role (H'.sent' s) (s.body o) (programFields H'.l) m := by
  intro t i s L hc0 hc1 hc2 hu0 hu1 hu2
  have n := R.count'
  rw [programFields, if_neg (by omega), R.fields', rounds_eq ok.packed]
  refine ⟨f ▸ .cons hc0 (.cons hc1 (.cons hc2 .nil)), g ▸ .cons (fun r _ => ?_) (.cons (fun r k => ?_) (.cons (fun r k => ?_) .nil))⟩
  · rw [hu0 r, entry_shown _ _ (by simp), shown_four]; rfl
  · exact (hu1 r ((mem_sort _).1 k)).trans ((if_neg (show H'.l.n ≠ 0 by omega)).trans (if_neg (show H'.l.n ≠ 1 by omega))).symm
  · rw [hu2 r (mem_kept.1 k), ← told_four]; rfl
theorem fourth_round (R : Round X role 2 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 2 p) :
    packed.Packed.fourth p e d ⦃ Sends X role 4 H' γ o ⦄ := by
  have h := S.all.layout; have n := R.count'; have E := R.early; have ok := h.ok; have F := h.facts; have hg := E.ch.group
  have m := h.max; have C := coordinates_val; have := F.cands_le
  unfold packed.Packed.fourth
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind E.ch.is_party fun b hb => ?_
  by_cases c : role = .follower
  case' pos =>
    rw [if_neg (by simp [hb, c])]
    refine spec_bind (spec_all (A := fun _ : Dealt => True) (a₀ := 0) trivial fun v _ => Eng.waiting_spec ((S.idle c).relations v)) fun ⟨wt, r⟩ hw => ?_
    have Q : State H'.l.task H'.l.party γ o role 3 (written p r) := S.follows c (by omega) fun v =>
      have W := (hw v trivial).2; ⟨W.x, W.y, W.products, W.rest, W.waiting, W.masks, W.sum, W.count, W.short, W.room⟩
    refine spec_bind (show_spec (i := H'.l.party) (o := o) (role := role) h hg 4#usize (by simp) (by simp) (r := γ 3) (by simp) wt (z := showsAt H'.l.task (γ 3) 4)
      (by rw [if_pos c]; exact List.eq_nil_of_length_eq_zero (hw 0 trivial).1.length) (L := (H'.sent' (sentAt H'.l.task γ H'.l.party 4)).l) rfl)
      fun ms ⟨c0, u0, f0, g0, hc0, hu0⟩ => ?_
  case' neg =>
    rw [if_pos (by simp [hb, c])]
    have P := S.plain c
    refine spec_bind (R.gift_spec c le_rfl (by omega) h 3#usize rfl (P.given (by omega))) fun ⟨_, p1⟩ ⟨_, g, e1, hg1⟩ => ?_
    obtain rfl : p1 = _ := e1
    have p4 : place H'.l.task false (2 + 2) - (count H'.l.task false).1 = 2 * roots H'.l.task := by
      simp [place, Finset.sum_range_succ, gives_false]
    have S1 : Signed { p with given := g } H'.l.task (vals H'.l.task H'.l.party o) := ⟨h, P.plain le_rfl (by omega), _, p4.ge, hg1⟩
    refine spec_bind (roots_spec S1 γ) fun p2 ⟨w2, e2, w21, w22, w23⟩ => ?_
    subst e2
    refine spec_bind (h.zeroed_spec 4#usize (by simp) (by simp)) fun z hz => ?_
    refine spec_bind (sums_spec (p := { p with given := g, work := w2 }) ⟨h, w21 ▸ S1.plain, S1.given⟩ γ w22 w23 z hz) fun p3 ⟨w3, e3, W⟩ => ?_
    subst e3
    refine spec_bind (Eng.waiting_spec W.relations) fun ⟨wt, r⟩ ⟨hw, hr⟩ => ?_
    have l4 : (claimsAt H'.l.task 4).length = zeroed H'.l.task 4 := by simp [claims_four]
    have Q : State H'.l.task H'.l.party γ o role 3 (written { p with given := g, work := w3 } r) := by
      refine ⟨⟨h, by omega, fun _ => S.all.fresh (by omega), by omega, by omega, fun _ => S.all.parts (by omega), fun _ => S.all.folded (by omega)⟩,
        fun a => absurd a c, fun _ => ⟨by omega, fun _ _ => P.covers (by omega) (by omega), fun _ _ => W.plain, fun _ => hg1, fun _ _ => ?_, fun _ _ => hr,
          by omega, by omega, fun _ => P.unmixed (by omega), by omega, by omega, by omega, by omega, by omega, by omega⟩, fun _ k => ?_, fun k => ?_⟩
      · exact W.next.trans (by rw [l4, ← start_succ _ (by omega)])
      · have K := S.held c k
        exact ⟨by omega, fun _ => K.kept le_rfl, fun _ => K.keptQ le_rfl, by omega, fun _ => K.before (by omega), by omega, by omega, by omega, by omega,
          fun _ => K.untied (by omega), by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have U := S.helper k
        exact ⟨U.kept, U.keptQ, U.nonces, U.tied, U.correlations, U.second⟩
    refine spec_bind (show_spec (i := H'.l.party) (o := o) (role := role) h hg 4#usize (by simp) (by simp) (r := γ 3) (by simp) wt (z := showsAt H'.l.task (γ 3) 4)
      (by rw [if_neg c]; exact ⟨by simp [showsAt, less, leading, openedIn, l4], waiting_fps le_rfl (by omega) hw, P.covers (by omega) (by omega)⟩)
      (L := (H'.sent' (sentAt H'.l.task γ H'.l.party 4)).l) rfl) fun ms ⟨c0, u0, f0, g0, hc0, hu0⟩ => ?_
  all_goals
    rw [Q.holds (by omega), bind_tc_ok]
    refine spec_bind (Pₘ := fun z : packed.layout.Layout × Usize => z.1 = p.l ∧
      z.2.val = if role ≠ .follower ∧ H'.l.party ∈ H'.l.task.holders then 2816 * H'.l.task.candidates else 0) ?_ fun ⟨l', k⟩ ⟨e1, e2⟩ => ?_
    · by_cases a : role ≠ .follower ∧ H'.l.party ∈ H'.l.task.holders
      · rw [if_pos (decide_eq_true a), if_pos a]
        have : dist.COORDINATES.val * p.l.candidates.val = 2816 * H'.l.task.candidates := by rw [C, h.candidates]
        step as ⟨u, hu⟩
        all_goals first | exact hu.trans this | exact this.trans_le (by omega)
      · rw [if_neg (by simpa using a), if_neg a]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    obtain rfl : l' = p.l := e1
    refine spec_bind (candidates_spec Q (by omega)) fun cx hx => ?_
    have kq (r k) := holdsIn_q.2 ((Q.held r k).keptQ (by omega))
    refine spec_bind (Pts.vec_to p.kept_q k ?_) fun s3 h3 => ?_
    · dsimp only at e2; rw [e2]; split
      · exact ((kq ‹_ ∧ _›.1 ‹_ ∧ _›.2).length).ge.trans' ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 32))
      · omega
    refine spec_bind (Audit.answer_spec X E (by omega) H'.l.task.plan (l := (H'.sent' (sentAt H'.l.task γ H'.l.party 4)).l) rfl (show 2 ≤ H'.l.n by omega) (deref_val _)
      (nx := 2816 * H'.l.task.candidates) (ny := 2816 * H'.l.task.candidates) (zx := nonceMask H'.l.task H'.l.party o) (zy := Packed.points H'.l.task H'.l.party o true) (fun r k => ?_) ms
      (by simp [f0, g0])) fun z ⟨c1, c2, u1, u2, f1, g1, hc1, hc2, hu1, hu2⟩ => (spec_ok _).2 ⟨fun eg eo => ?_, Q⟩
    · refine ⟨by rw [deref_val]; exact hx r k, ?_, by omega, le_rfl, fun y hy => ?_⟩
      · dsimp only at e2
        rw [h3, e2, if_pos ⟨r, k⟩, HoldsQ, nats, List.map_take, ← nats, (Q.held r k).keptQ (by omega), ← List.map_take, List.take_range]
        congr 2; exact min_eq_left ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 32))
      · rw [Plan.nonceMask, if_neg ok.packed, ← R.later.cx F (by omega) hy]; exact ⟨rfl, rfl⟩
    exact fourth_message R ok (by rw [f1, f0]; rfl) (by rw [g1, g0]; rfl) hc0 hc1 hc2 hu0 hu1 (by rw [eg, eo]; exact hu2)
end Refine.Helped.Packed
