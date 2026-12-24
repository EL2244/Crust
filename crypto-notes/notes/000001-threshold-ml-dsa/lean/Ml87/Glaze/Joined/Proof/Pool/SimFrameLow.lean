import Ml87.Glaze.Joined.Proof.Pool.SimFrameBase
import Ml87.Glaze.Joined.Proof.Pool.SimFrameOwn
-- A copy of `Glaze.Joined.Proof.Pool.SimFrameLow` at the constants of ML-DSA-87.
/-! # Reads of the oracles of the pool keep the relation -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public)

/-- The relation, with all above the coins and above the simulator's tables fixed. -/
def LowRel (g : Log (pooled Γ ν) × (Party Γ.ρ → Own Γ)) (H : Bytes → Option Out) (u : Up Γ) (w : Log (pooled Γ ν))
    (st : Party Γ.ρ → State₂ Γ) (a : LowSt Γ) (b : Stand Γ × Game₁ Γ) : Prop := Rel C k (g, H, u, a) ((w, st, b.1), b.2)
variable {C k}
theorem joined_update {b b' : BaseSt Γ} {z : Ora₂ Γ} {v : z.Ans} (h₁ : joined b' z = some v) (h₂ : ∀ y, y ≠ z → joined b' y = joined b y) :
    joined b' = update (joined b) z (some v) := funext fun y => by
  by_cases e : y = z
  · subst e; rw [update_self, h₁]
  · rw [update_of_ne e, h₂ y e]
theorem put_self (T : Tab (Ora₂.Ans (Γ := Γ))) (z v) : update T z (some v) z = some v := update_self ..
variable {s : Left Γ ν} {t : Right Γ ν}
theorem Rel.low_good (h : Rel C k s t) : ¬ BaseSt.Bad s.2.2.2.2 := fun e => h.good (.inr e)
theorem Rel.put_table (h : Rel C k s t) {b : BaseSt Γ} {z : Ora₂ Γ} {v : z.Ans} (h₁ : joined b z = some v)
    (h₂ : ∀ y, y ≠ z → joined b y = joined s.2.2.2.2 y) (h₃ : b.1.hidden = s.key.hidden) {s' : Left Γ ν} {w st γ}
    (R : Rel C k s' ((w, st, { t.stand with table := joined b, hidden := b.1.hidden }), γ)) :
    Rel C k s' ((w, st, { t.stand with table := update t.stand.table z (some v) }), γ) := by
  rwa [joined_update h₁ h₂, h₃, ← h.tables.pool, ← h.tables.hidden] at R
/-- The secrets after a public read that gave `v`. -/
abbrev SecSt.asked (s : SecSt Γ) (z : Point Γ) (v : Dig) : SecSt Γ := { s with
  table := update s.table z (some v), seen := update s.seen z (some v)
  dup := s.dup ∨ s.table z = none ∧ ((z.1, v) ∈ s.accepted ∨ ∃ x, s.table (z.1, x) = some v) }
/-- A new output that is no duplicate keeps outputs apart. -/
theorem unique_put {T : Point Γ → Option Dig} (h : ∀ n x x' d, T (n, x) = some d → T (n, x') = some d → x = x') {z v} (e : T z = none ∨ T z = some v)
    (new : T z = none → ∀ x, T (z.1, x) ≠ some v) (n x x' d) (a : update T z (some v) (n, x) = some d) (a' : update T z (some v) (n, x') = some d) : x = x' := by
  rcases e with e | e
  swap; · rw [← e, update_eq_self] at a a'; exact h _ _ _ _ a a'
  by_cases c : (n, x) = z <;> by_cases c' : (n, x') = z
  · exact (Prod.mk.inj (c.trans c'.symm)).2
  · subst c; rw [update_self] at a; rw [update_of_ne c', ← a] at a'; exact absurd a' (new e _)
  · subst c'; rw [update_self] at a'; rw [update_of_ne c, ← a'] at a; exact absurd a (new e _)
  · exact h _ _ _ _ ((update_of_ne c ..).symm.trans a) ((update_of_ne c' ..).symm.trans a')
theorem Seats.asked (S : Seats C s) {z v} (e : s.sec.table z = none ∨ s.sec.table z = some v) (good : ¬ (s.sec.asked z v).dup) :
    Secrets C s.up (s.sec.asked z v) := { S.secrets with
  names id i := ⟨(S.secrets.names id i).1, fun p hp one => ⟨((S.secrets.names id i).2 p hp one).1, fun x hx =>
    Grows.put (V := fun _ => Dig) e _ _ (((S.secrets.names id i).2 p hp one).2 x hx)⟩⟩
  seen y ne := by
    by_cases c : y = z
    · subst c; simp at ne
    · exact S.secrets.seen y (by simpa only [update_of_ne c] using ne)
  unique := unique_put S.secrets.unique e fun n x a => good (.inr ⟨n, .inr ⟨x, a⟩⟩)
  stuck i id p hp nl all := by
    obtain ⟨l, hl, no⟩ := S.secrets.stuck i id p hp nl all
    refine ⟨l, hl, fun x a => ?_⟩
    by_cases c : ((id, l), x) = z
    · subst c
      obtain rfl : v = (p.lines l).commit := by simpa using a
      obtain ⟨p', hp', two, -⟩ := all i (mem_sdiff.2 ⟨(S.sat i id p hp).honest.2.1, (S.sat i id p hp).honest.1⟩)
      obtain rfl := Option.mem_unique hp hp'
      exact good (.inr ⟨e.resolve_right (no x), .inl (S.secrets.accepted i id p hp two l hl)⟩)
    · exact no x ((update_of_ne c ..).symm.trans a) }
/-- A public read of a commitment. -/
theorem Rel.ask (h : Rel C k s t) {id i x} {v : Dig} (e : s.sec.table ((id, i), x) = none ∨ s.sec.table ((id, i), x) = some v)
    (good : ¬ (s.sec.asked ((id, i), x) v).dup) : Rel C k (s.1, s.hash, s.up, s.coin, s.key, s.sec.asked ((id, i), x) v, s.toss)
      ((t.log, t.st, { t.stand with table := update t.stand.table (.tossCommit id i x) (some v) }), t.2) := by
  refine h.put_table (b := (s.key, s.sec.asked ((id, i), x) v, s.toss)) (z := .tossCommit id i x) (update_self ((id, i), x) ..) (fun y hy => ?_) rfl
    (h.base _ _ _ rfl rfl rfl (.refl _) rfl (Grows.put (V := fun _ => Dig) e) (h.seats.asked e good) rfl rfl rfl rfl rfl
      (.refl _) (fun _ _ _ _ _ e => .inl e) fun b => b.elim good fun b => h.low_good (.inr b))
  cases y <;> first | rfl | exact update_of_ne (fun e => hy (by cases e; rfl)) ..
/-- A public read of a pad. -/
theorem Rel.pub (h : Rel C k s t) {key id a b g} {v : Quartet} :
    Rel C k (s.1, s.hash, s.up, s.coin, { s.key with pub := update s.key.pub (.pads key id a b g) (some v) }, s.sec, s.toss)
      ((t.log, t.st, { t.stand with table := update t.stand.table (.pads key id a b g) (some v) }), t.2) :=
  h.put_table (b := ({ s.key with pub := update s.key.pub (.pads key id a b g) (some v) }, s.sec, s.toss)) (z := .pads key id a b g) (put_self _ (.pads key id a b g) v)
    (fun y hy => by cases y <;> first | rfl | exact update_of_ne hy ..) rfl
    (h.base _ _ _ rfl rfl rfl (.refl _) rfl (.refl _) h.seats.secrets rfl rfl rfl rfl rfl (.refl _) (fun _ _ _ _ _ e => .inl e) h.low_good)
/-- A read in the table of the tosses. -/
theorem Rel.read (h : Rel C k s t) {z : Ora₂ Γ} (hz : z matches .toss .. | .link _ | .tie .. | .turn .. | .shifts ..) {v : z.Ans} {tied : Prop}
    (e : s.toss.table z = none ∨ s.toss.table z = some v)
    (tie : ∀ tag id, s.toss.tossed tag = some id → ∀ l, ∀ Υ ∈ update s.toss.table z (some v) (.tie tag l),
      s.toss.table (.tie tag l) = some Υ ∨ ¬ s.toss.Fits id l Υ) (good : ¬ tied) :
    Rel C k (s.1, s.hash, s.up, s.coin, s.key, s.sec, { s.toss with table := update s.toss.table z (some v), tied })
      ((t.log, t.st, { t.stand with table := update t.stand.table z (some v) }), t.2) :=
  h.put_table (b := (s.key, s.sec, { s.toss with table := update s.toss.table z (some v), tied }))
    (by cases z <;> cases hz <;> exact put_self ..) (fun y hy => by cases y <;> first | rfl | exact update_of_ne hy ..) rfl
    (h.base _ _ _ rfl rfl rfl (.refl _) rfl (.refl _) h.seats.secrets rfl rfl rfl rfl rfl (.put e) tie
      fun b => h.low_good (b.imp_right (·.imp_right (·.imp_right fun e => (good e).elim))))
/-- The check holds each pool whose list is complete. -/
theorem Rel.listed (h : Rel C k s t) {id} (e : s.up.lists id ≠ none) : ∃ q c, t.cfg.shared id = some q ∧ s.coin.coins id = some c ∧
    Pooled C s t id q c ∧ q.order = s.toss.order id ∧ q.tossed ≠ none := by
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨c, hc, all, -⟩ := (h.seats.lists id).2 L hL
  obtain ⟨p, hp, -, -, order⟩ := all _ (h.seats.last hc)
  obtain ⟨q, hq, P⟩ := h.pooled hp hc
  exact ⟨q, c, hq, hc, P, (P.order.2 _ p hp).trans order.symm, fun n => e ((h.seats.lists id).1.2 (by rw [← P.tossed.1, n]; rfl))⟩
/-- The network reads the rotations of a block from the check. -/
theorem net_spin {γ : Game₁ Γ} {id q} (hq : γ.1.shared id = some q) (b) : checkHost Qa Qs (.ideal none (.spin id b)) γ =
    if q.tossed ≠ none ∧ b < q.order.blocks then (peek (q.spins b) (spun _ Γ.R q.order.K)).map fun ω => (some (some ω),
      { γ.1 with shared := update γ.1.shared id (some { q with spins := update q.spins b (some ω) }) }, γ.2)
    else .pure (some none, γ) := by
  rw [check_ideal _ _ (by simp)]
  split_ifs with c
  · rw [check_spin none hq c.1 c.2, PMF.map_comp]; rfl
  · simp only [check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, lawWith_map, if_neg c, lawWith_pure, PMF.pure_map]
    rw [← hq, update_eq_self]

variable {g : Log (pooled Γ ν) × (Party Γ.ρ → Own Γ)} {H : Bytes → Option Out} {u : Up Γ} {w : Log (pooled Γ ν)}
  {st : Party Γ.ρ → State₂ Γ} {c : Option (Party Γ.ρ)} {Qa Qs}
theorem lowR_read {z : Ora₂ Γ} (e : ∀ g, below ν C c (.inl (.inr (.inr z))) g = g.read False z) {b : Stand Γ × Game₁ Γ} {o} (eo : b.1.table z = o) :
    lawWith (lowR ν C Qa Qs c) (ora₂ z) b =
      (peek o z.law).map fun v => (v, { b.1 with table := update b.1.table z (some v) }, b.2) := by
  rw [lowR_ora₂, e, law_read, PMF.map_comp, ← eo]; rfl
theorem lowL_ask (pt : Point Γ) (a : LowSt Γ) : lawWith (lowL C) (sec (.ask pt)) a =
    (peek (a.2.2.1.table pt) (Common.unif Dig)).map fun v => (v, a.1, a.2.1, a.2.2.1.asked pt v, a.2.2.2) := by
  rw [lowL_sec, secHost, SecSt.read, ro_peek, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem lowL_pub (z : Ora₂ Γ) (a : LowSt Γ) : lawWith (lowL C) (keyed (.pub z)) a =
    (peek (a.2.1.pub z) z.law).map fun v => (v, a.1, { a.2.1 with pub := update a.2.1.pub z (some v) }, a.2.2) := by
  rw [lowL_keyed, keyHost, KeySt.readPub, ro_peek, PMF.map_comp, PMF.map_comp]; rfl
theorem toss_read (z : Ora₂ Γ) (s : TossSt Γ) :
    s.read z = (peek (s.table z) z.law).map fun v => (v, { s with table := update s.table z (some v) }) := by
  rw [TossSt.read, ro_peek, PMF.map_comp]; rfl
/-- Reads of commitments. -/
theorem sim_commit (id i x) : Sim (lowL C) (lowR ν C Qa Qs c) LowSt.Bad (LowRel C k g H u w st) (oracle (.tossCommit id i x)) (ora₂ (.tossCommit id i x)) :=
  fun a b h => Till.of_eq (lowL_ask _ a) (lowR_read (fun _ => rfl) (congrFun h.tables.pool _)) fun v hv =>
    (Classical.em _).imp .inl fun good => ⟨rfl, Rel.ask h (mem_peek hv) good⟩
/-- The simulator reads a pad in public, or as a hidden cell. -/
theorem below_pub {key id i l q} (h : ¬ ((∃ j ∈ c, j ∉ C) ∧ i ∉ C ∧ l ∉ C)) (g : Stand Γ) :
    below ν C c (.inl (.inr (.inr (.pads key id i l q)))) g = g.read False (.pads key id i l q) :=
  have e (key') (P : Prop) (e : key' = key) (hP : ¬ P) : g.read P (.pads key' id i l q) = g.read False (.pads key id i l q) := by rw [e, eq_false hP]
  e _ _ (if_neg h) h
theorem below_hidden {key id i l q} (h : (∃ j ∈ c, j ∉ C) ∧ i ∉ C ∧ l ∉ C) (g : Stand Γ) :
    below ν C c (.inl (.inr (.inr (.pads key id i l q)))) g = g.read True (.pads 0 id i l q) :=
  have e (key') (P : Prop) (e : key' = 0) (hP : P) : g.read P (.pads key' id i l q) = g.read True (.pads 0 id i l q) := by rw [e, eq_true hP]
  e _ _ (if_pos h) h
/-- Reads of pads in public. -/
theorem sim_pub {key id i l q} (e : ∀ g, below ν C c (.inl (.inr (.inr (.pads key id i l q)))) g = g.read False (.pads key id i l q)) :
    Sim (lowL C) (lowR ν C Qa Qs c) LowSt.Bad (LowRel C k g H u w st) (keyed (.pub (.pads key id i l q))) (ora₂ (.pads key id i l q)) := fun a _ h =>
  Till.of_eq (lowL_pub _ a) (lowR_read e (congrFun h.tables.pool _)) fun _ _ => .inr ⟨rfl, Rel.pub h⟩
theorem till_read {z : Ora₂ Γ} (hz : z matches .toss .. | .link _ | .turn .. | .shifts ..) {a : LowSt Γ} {b}
    (h : LowRel C k g H u w st a b) (e : tossHost true (.ask z) a.2.2.2 = a.2.2.2.read z)
    (e' : lawWith (checkHost Qa Qs) (below ν C c (.inl (.inr (.inr z))) b.1) b.2 = lawWith (checkHost Qa Qs) (b.1.read False z) b.2) :
    Till (lowL C) (lowR ν C Qa Qs c) LowSt.Bad (toss (.ask z)) a (ora₂ z) b fun r r' =>
      r.1 = r'.1 ∧ LowRel C k g H u w st r.2 r'.2 ∧ r.2.2.2.2.table z = some r.1 := by
  refine Till.of_eq (μ := peek (a.2.2.2.table z) z.law) (f := fun v => (v, a.1, a.2.1, a.2.2.1,
    { a.2.2.2 with table := update a.2.2.2.table z (some v) })) (g := fun v => (v, { b.1 with table := update b.1.table z (some v) }, b.2))
    ?_ ?_ fun v hv => .inr ⟨rfl, ?_, put_self ..⟩
  · rw [lowL_toss, e, toss_read, PMF.map_comp]; rfl
  · rw [lowR_ora₂, e', law_read, PMF.map_comp, show b.1.table z = a.2.2.2.table z from (congrFun h.tables.pool z).trans ?_]; rfl
    cases z <;> first | rfl | cases hz
  · refine Rel.read h (by cases z <;> first | rfl | cases hz) (mem_peek hv) (fun tag id _ l Υ hl => .inl ?_) fun e => h.low_good (.inr (.inr (.inr e)))
    rwa [Option.mem_def, update_of_ne (by rintro rfl; cases hz)] at hl
/-- Reads of seeds and columns. -/
theorem till_plain {z : Ora₂ Γ} (hz : z matches .toss .. | .link _) {a : LowSt Γ} {b} (h : LowRel C k g H u w st a b) :
    Till (lowL C) (lowR ν C Qa Qs c) LowSt.Bad (oracle z) a (ora₂ z) b fun r r' =>
      r.1 = r'.1 ∧ LowRel C k g H u w st r.2 r'.2 ∧ r.2.2.2.2.table z = some r.1 := by
  cases z <;> cases hz
  all_goals exact till_read rfl h rfl rfl
/-- A read of the matrix of a tie. -/
theorem till_tie (seed l) {a : LowSt Γ} {b} (h : LowRel C k g H u w st a b) :
    Till (lowL C) (lowR ν C Qa Qs c) LowSt.Bad (oracle (.tie seed l)) a (ora₂ (.tie seed l)) b fun r r' =>
      r.1 = r'.1 ∧ LowRel C k g H u w st r.2 r'.2 ∧ r.2.2.2.2.table (.tie seed l) = some r.1 := by
  let tied (v : Tie) : Prop := a.2.2.2.tied ∨ a.2.2.2.table (.tie seed l) = none ∧ ∃ id ∈ a.2.2.2.tossed seed, a.2.2.2.Fits id l v
  refine Till.of_eq (μ := peek (a.2.2.2.table (.tie seed l)) (Ora₂.tie seed l).law) (f := fun v => (v, a.1, a.2.1, a.2.2.1,
    { a.2.2.2 with table := update a.2.2.2.table (.tie seed l) (some v), tied := tied v })) ?_
    (lowR_read (fun _ => rfl) (congrFun h.tables.pool _)) fun v hv => ?_
  · refine (lowL_toss C _ a).trans ?_
    simp only [tossHost, toss_read, PMF.map_comp]; rfl
  by_cases bad : tied v
  · exact .inl (.inr (.inr (.inr bad)))
  refine .inr ⟨rfl, Rel.read h rfl (mem_peek hv) (fun tag id ht l' Υ hl => ?_) bad, put_self ..⟩
  by_cases e : Ora₂.tie tag l' = .tie seed l
  · cases e
    obtain rfl : v = Υ := by simpa using hl
    exact (mem_peek hv).symm.imp_right fun e b => bad (.inr ⟨e, id, ht, b⟩)
  · rw [Option.mem_def, update_of_ne e] at hl; exact .inl hl
/-- What the simulator reads under a seed. -/
theorem LowRel.spun {a : LowSt Γ} {b} (h : LowRel C k g H u w st a b) {seed id} (ht : a.2.2.2.tossed seed = some id) :
    u.lists id ≠ none ∧ ∃ q, b.2.1.shared id = some q ∧ ∀ f : ℕ → ℕ, let B := a.2.2.2.order id
      lawWith (checkHost Qa Qs) (b.1.spin seed f) b.2 = if f B.K < B.blocks then
        (peek (a.2.2.2.spins (id, f B.K)) (spun _ Γ.R B.K)).map fun ω => (some (B.K, ω),
          { b.2.1 with shared := update b.2.1.shared id (some { q with spins := update q.spins (f B.K) (some ω) }) }, b.2.2)
      else .pure (none, b.2) := by
  have hl : u.lists id ≠ none := fun e => by cases (h.seats.tossed seed id ht).symm.trans (h.seats.no_tag e)
  obtain ⟨q, c, hq, hc, P, order, tg⟩ := h.listed hl
  refine ⟨hl, q, hq, fun f => ?_⟩
  have e₁ : b.1.tossed seed = some id := (congrFun h.tables.tossed seed).trans ht
  have e₂ : b.1.ideal.1 id = some c := (congrFun (congrArg Prod.fst h.tables.ideal) id).trans hc
  have e₃ : c.order.K = (a.2.2.2.order id).K := by rw [← P.order.1]; exact congrArg Order.K (a₁ := q.order) order
  simp only [Stand.spin, e₁, e₂, e₃, Option.bind_some, Option.map_some, Option.elim_some, lawWith_map, move, lawWith_call, net_spin _ _ hq, tg, ne_eq,
    not_false_eq_true, true_and, show q.order = a.2.2.2.order id from order, show ∀ n, q.spins n = a.2.2.2.spins (id, n) from P.spins]
  split_ifs
  · rw [PMF.map_comp]; rfl
  · rw [PMF.pure_map]; rfl
/-- A read of a rotation. -/
theorem sim_turn (seed l n) :
    Sim (lowL C) (lowR ν C Qa Qs c) LowSt.Bad (LowRel C k g H u w st) (oracle (.turn seed l n)) (ora₂ (.turn seed l n)) := fun a b h => by
  rcases ht : a.2.2.2.tossed seed with _ | id
  · refine (till_read rfl h (by simp only [tossHost, ht]) ?_).mono fun _ _ e => ⟨e.1, e.2.1⟩
    simp only [below, Stand.spin, show b.1.tossed seed = none from (congrFun h.tables.tossed seed).trans ht, Option.bind_none, Option.elim_none, pure_bind]
  obtain ⟨hl, q, hq, e⟩ := h.spun (Qa := Qa) (Qs := Qs) ht
  by_cases hn : n < (a.2.2.2.order id).blocks
  · refine Till.of_eq (lower_turn C l ht hn) (g := fun ω => ((ω l).1, b.1,
      { b.2.1 with shared := update b.2.1.shared id (some { q with spins := update q.spins n (some ω) }) }, b.2.2)) ?_ fun ω _ => .inr ⟨rfl, h.spin hq hl ω⟩
    refine (lowR_ora₂ C Qa Qs c _ b).trans ?_
    simp only [below, lawWith_seq, e, if_pos hn, PMF.bind_map, PMF.map_bind, Function.comp, Option.elim_some, lawWith_pure, PMF.pure_map]; rfl
  · refine (till_read rfl h (by simp only [tossHost, ht, if_neg hn]) ?_).mono fun _ _ e => ⟨e.1, e.2.1⟩
    simp only [below, lawWith_seq, e, if_neg hn, PMF.pure_bind, Option.elim_none]
/-- A read of shifts. -/
theorem sim_shifts (row : Γ.OnLines) (seed l n) :
    Sim (lowL C) (lowR ν C Qa Qs c) LowSt.Bad (LowRel C k g H u w st) (oracle (.shifts seed l n)) (ora₂ (.shifts seed l n)) := fun a b h => by
  rcases ht : a.2.2.2.tossed seed with _ | id
  · refine (till_read rfl h (by simp only [tossHost, ht]) ?_).mono fun _ _ e => ⟨e.1, e.2.1⟩
    simp only [below, Stand.spin, show b.1.tossed seed = none from (congrFun h.tables.tossed seed).trans ht, Option.bind_none, Option.elim_none, pure_bind]
  obtain ⟨hl, q, hq, e⟩ := h.spun (Qa := Qa) (Qs := Qs) ht
  have lt : n / (a.2.2.2.order id).K < (a.2.2.2.order id).blocks ↔ n < (a.2.2.2.order id).size :=
    Nat.div_lt_iff_lt_mul (by have := K_pos row (a.2.2.2.order id); omega)
  by_cases hn : n < (a.2.2.2.order id).size
  · refine Till.of_eq (lower_shifts C l ht hn) (g := fun ω => ((ω l).2 (n % (a.2.2.2.order id).K), b.1, { b.2.1 with
      shared := update b.2.1.shared id (some { q with spins := update q.spins (n / (a.2.2.2.order id).K) (some ω) }) }, b.2.2)) ?_ fun ω _ => .inr ⟨rfl, h.spin hq hl ω⟩
    refine (lowR_ora₂ C Qa Qs c _ b).trans ?_
    simp only [below, lawWith_seq, e, if_pos (lt.2 hn), PMF.bind_map, PMF.map_bind, Function.comp, Option.elim_some, lawWith_pure,
      PMF.pure_map]; rfl
  · refine (till_read rfl h (by simp only [tossHost, ht, if_neg hn]) ?_).mono fun _ _ e => ⟨e.1, e.2.1⟩
    simp only [below, lawWith_seq, e, if_neg (mt lt.1 hn), PMF.pure_bind, Option.elim_none]
/-- Each read of an oracle of the pool but that of a pad. -/
theorem sim_read (row : Γ.OnLines) {z : Ora₂ Γ} (hz : ¬ z matches .pads ..) :
    Sim (lowL C) (lowR ν C Qa Qs c) LowSt.Bad (LowRel C k g H u w st) (oracle z) (ora₂ z) := by
  cases z
  case tossCommit => exact sim_commit _ _ _
  case tie => exact fun a b h => (till_tie _ _ h).mono fun _ _ e => ⟨e.1, e.2.1⟩
  case turn => exact sim_turn _ _ _
  case shifts => exact sim_shifts row _ _ _
  case pads => exact (hz rfl).elim
  all_goals exact fun a b h => (till_plain rfl h).mono fun _ _ e => ⟨e.1, e.2.1⟩
/-- Each read by the network. -/
theorem sim_oracle (row : Γ.OnLines) (z : Ora₂ Γ) : Sim (lowL C) (lowR ν C Qa Qs none) LowSt.Bad (LowRel C k g H u w st) (oracle z) (ora₂ z) := by
  cases z
  case pads => exact sim_pub (below_pub (by simp))
  all_goals exact sim_read row (by simp)

end Glaze.Game.Joined.Hybrid
