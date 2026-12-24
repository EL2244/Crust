import Ml87.Glaze.Centred.Game.Proof.Pool.SimPoolSeat
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimPoolSteps` at the constants of ML-DSA-87.
/-! # Steps 3 to 7 of a pool, on triples and on coins -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {i : Party Γ.ρ} {id : B32} {p : Seat Γ}

/-! ## Values -/
theorem triple_plus (lam : Four) (x y : Coin) : triple lam (x + y) = triple lam x + triple lam y := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl)
  · simp only [triple, Coin.link, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · simp only [triple, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]; abel
theorem triple_nil (lam : Four) : triple lam 0 = 0 := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl) <;> simp [triple, Coin.link]
theorem base_part (hi : i ∉ C) (c : Coins Γ) (n) (b : BaseSt Γ)
    (pads : ∀ l ∈ (c.set \ C).erase i, b.1.hidden (.pads 0 id (min i l) (max i l) n) ≠ none) :
    lawWith (base C true true) (part C c id i n) b = .pure (c.shares.elim 0 (· n i) +
      signed (c.set \ C) i fun l => (b.1.hidden (.pads 0 id (min i l) (max i l) n)).getD (0 : Coin), b) := by
  rw [part, lawWith_map, forMembers, lawWith_each_pure (v := fun l => if l ∈ (c.set \ C).erase i then
    (b.1.hidden (.pads 0 id (min i l) (max i l) n)).getD (0 : Coin) else 0), PMF.pure_map]
  · exact congrArg (fun x => PMF.pure (_ + x, b)) (sum_congr rfl fun l hl => by simp only [if_pos hl])
  · intro l
    split_ifs with hl
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (pads l hl)
      refine (lawWith_call ..).trans ?_
      simp only [base, padHost, if_neg (mem_erase.1 hl).1.symm, hi, (mem_sdiff.1 (mem_erase.1 hl).2).2, not_false_eq_true, and_self, if_true,
        KeySt.readHidden]
      rw [ro_some _ hv, PMF.pure_map, PMF.pure_map, hv]; rfl
    · rfl
theorem lowL_link {s : Left Γ} (S : Seats C s) (hp : s.up.seats i id = some p) (two : p.step = 2) (lam : Four) : ∃ x : ℕ → Triple,
    lawWith (lowL C) (coin (.link i id lam)) s.2.2.2 = .pure (x, { s.coin with lam := update s.coin.lam (id, i) (some lam) }, s.2.2.2.2) ∧
    ∀ n, x n + triple lam (p.known n) = triple lam (coinOf C s.coin s.key.hidden i id p n) := by
  obtain ⟨hi, -, -, c, hc, set, order, taken, -, pads⟩ := S.honest i id p hp
  have size : c.order.size = p.size := congrArg Order.size order
  have free : s.coin.lam (id, i) = none := by_contra fun e => by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨q, hq, b⟩ := (S.lam id i).1 x hx
    rw [Option.mem_unique hq hp] at b; omega
  refine ⟨fun n => if n < p.size then triple lam (c.shares.elim 0 (· n i) +
    signed (c.set \ C) i fun l => (s.key.hidden (.pads 0 id (min i l) (max i l) n)).getD (0 : Coin)) else 0, ?_, fun n => ?_⟩
  · refine (lowL_coin C _ _).trans ?_
    simp only [coinLayer, Option.mem_def.1 hc, Option.elim_some]
    rw [if_pos ⟨hi, taken, by rw [free]; rfl⟩, lawWith_map, lawWith_each_pure fun n => base_part hi c n _ (set ▸ pads n (size ▸ n.2)),
      PMF.pure_map, PMF.pure_map]
    simp only [dite_eq_ite, size]
  · unfold coinOf
    beta_reduce
    split_ifs with hn
    · rw [← triple_plus, Option.mem_def.1 hc, set, add_right_comm]; rfl
    · rw [(S.blank i id p hp).2.2.2.2.1 n (by omega), triple_nil, add_zero]
/-- The secrets once the secret `x` under the name `h` is shown. -/
abbrev SecSt.shown (z : SecSt Γ) (h : Name Γ) (x : B32) : SecSt Γ :=
  { z with seen := (z.made h).elim z.seen fun m => update z.seen (h, m.1, x) (some m.2) }
theorem lowL_show {h : Name Γ} {x} {a : LowSt Γ} (hx : a.2.2.1.names h = some x) : lawWith (lowL C) (sec (.show h)) a =
    .pure (x, a.1, a.2.1, a.2.2.1.shown h x, a.2.2.2) := by
  refine (lowL_sec C _ a).trans ?_
  simp only [secHost]
  rw [ro_some _ hx, PMF.pure_map, PMF.pure_map]
theorem lowL_make {h : Name Γ} (y) {a : LowSt Γ} (hx : a.2.2.1.names h = none) : lawWith (lowL C) (sec (.make h y)) a =
    (Common.unif B32).bind fun x => (peek (a.2.2.1.table (h, y, x)) (Common.unif Dig)).map fun v => (v, a.1, a.2.1,
      { a.2.2.1 with
        names := update a.2.2.1.names h (some x), table := update a.2.2.1.table (h, y, x) (some v)
        made := update a.2.2.1.made h (some (y, v)) }, a.2.2.2) := by
  refine (lowL_sec C _ a).trans ?_
  simp only [secHost, ro_eq, hx, peek, Option.elim_none, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
theorem lowL_named (id) (a : LowSt Γ) : lawWith (lowL C) (coin (.named id)) a = .pure
    ((a.1.coins id).elim 0 fun p n => if n < p.order.size then p.named n p.last + ∑ l ∈ p.set ∩ C, p.named n l else 0, a) := by
  refine (lowL_coin C _ _).trans ?_
  simp only [coinLayer, lawWith_pure, PMF.pure_map]

theorem lowL_ready (id seed ok) (a : LowSt Γ) : lawWith (lowL C) (toss (.ready id seed ok)) a = .pure ((), a.1, a.2.1, a.2.2.1,
    { a.2.2.2 with unready := a.2.2.2.unready ∨ ¬ (ok ∧ a.2.2.2.tags id = some seed) }) :=
  (lowL_toss C _ a).trans (PMF.pure_map ..)
theorem Seats.third {s : Left Γ} (S : Seats C s) (hp : s.up.seats i id = some p) : (s.sec.names (2, id, i) ≠ none ↔ 5 ≤ p.step) ∧
    (5 ≤ p.step → s.sec.made (2, id, i) = some (p.share, p.commit) ∧
      ∀ x ∈ s.sec.names (2, id, i), s.sec.table ((2, id, i), p.share, x) = some p.commit) := by
  have := S.names 2 id i
  simp only [hp, Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq', if_true] at this
  exact ⟨this.1, fun b => ⟨(this.2 b).1, fun x hx => (this.2 b).2 x hx _ (this.2 b).1⟩⟩
theorem shown_first (z : SecSt Γ) {a : Fin 3} (ne : a ≠ 0) (h x id i y) :
    ((z.made (a, h)).elim z.seen fun m => update z.seen ((a, h), m.1, x) (some m.2)) ((0, id, i), 0, y) = z.seen ((0, id, i), 0, y) := by
  cases z.made (a, h)
  · rfl
  · exact update_of_ne (fun e => ne (congrArg (·.1.1) e).symm) ..

/-! ## The steps -/
variable {g : Log (scheme₂ Γ) × (Party Γ.ρ → Own Γ)} {H : Bytes → Option Out} {u : Up Γ} {w : Log (scheme₂ Γ)}
  {st : Party Γ.ρ → State₂ Γ} {a : LowSt Γ} {b : Stand Γ × Game₁ Γ} {tr : Bytes}
theorem LowRel.round (h : LowRel C k g H u w st a b) (hp : u.seats i id = some p) :
    (st i).2 id = some (roundOf C (g, H, u, a) i id p) := by
  have := h.parties.stand i (h.seats.honest i id p hp).1
  simp only [Right.st] at this
  simp only [this, Left.up, hp, Option.map_some]
theorem LowRel.same (h : LowRel C k g H u w st a b) (hp : u.seats i id = some p) {a' b'} (h' : LowRel C k g H u w st a' b') :
    roundOf C (g, H, u, a) i id p = roundOf C (g, H, u, a') i id p := Option.some.inj ((h.round hp).symm.trans (h'.round hp))
theorem sim_checkPad' {l : Party Γ.ρ} (hi : i ∉ C) (ne : i ≠ l) (id v) :
    Sim (lowL C) (lowR C Qa Qs (some i)) LowSt.Bad (LowRel C k g H u w st) (keyed (.check id v i l))
      (ora₂ (.checkPad ((st i).1.2.2.pair l) id v (min i l) (max i l))) := fun a b h => by
  have := h.parties.stand i hi
  simp only [Right.st] at this
  rw [this]
  exact (sim_checkPad hi ne id v a.2.1.K a b ⟨h, rfl⟩).mono fun _ _ e => ⟨e.1, e.2.1⟩
theorem till_make {α β : Type} {f : Dig → Low Γ α} {f' : B32 → Dig → Calls₂ Γ β} {Post} (h : LowRel C k g H u w st a b)
    (hx : a.2.2.1.names (2, id, i) = none) {y y'} (e : y' = y)
    (c : ∀ x v, a.2.2.1.table ((2, id, i), y, x) = none ∨ a.2.2.1.table ((2, id, i), y, x) = some v →
      Till (lowL C) (lowR C Qa Qs (some i)) LowSt.Bad (f v) (a.1, a.2.1, { a.2.2.1 with
        names := update a.2.2.1.names (2, id, i) (some x), table := update a.2.2.1.table ((2, id, i), y, x) (some v)
        made := update a.2.2.1.made (2, id, i) (some (y, v)) }, a.2.2.2)
        (f' x v) ({ b.1 with table := update b.1.table (.shareCommit id i y x) (some v) }, b.2) Post) :
    Till (lowL C) (lowR C Qa Qs (some i)) LowSt.Bad (sec (.make (2, id, i) y) >>= f) a
      (sample (Common.unif B32) >>= fun x => ora₂ (.shareCommit id i y' x) >>= f' x) b Post := by
  subst e
  unfold Till
  rw [lawWith_seq, lowL_make _ hx, PMF.bind_bind, lawWith_sample_seq]
  refine Coupled.bind' (Coupled.refl _) ?_
  rintro x _ rfl
  rw [lawWith_seq, lowR_read (fun _ => rfl) (congrFun h.tables.pool _), PMF.bind_map, PMF.bind_map]
  refine Coupled.bind' (coupled_support (Coupled.refl _) fun a ha b e => (⟨e, ha⟩ : a = b ∧ a ∈ _)) ?_
  rintro v _ ⟨rfl, hv⟩
  exact c x v (mem_peek hv)
variable (C k g H w st i id)
/-- The end of a step of a pool: both sides say the same, and the relation holds with the new seat and the new round. -/
def Stepped (r : (Option (Said₂ Γ) × Up Γ) × LowSt Γ) (r' : Option (Said₂ Γ × Round Γ) × Stand Γ × Game₁ Γ) : Prop :=
  r.1.1 = r'.1.map (·.1) ∧
    LowRel C k g H r.1.2 w (r'.1.elim st fun x => update st i ((st i).1, update (st i).2 id (some x.2))) r.2 r'.2
variable {C k g H w st i id}
section
variable (h : LowRel C k g H u w st a b) (hp : u.seats i id = some p)
include h hp
theorem till_three (x) : Till (lowL C) (lowR C Qa Qs (some i)) LowSt.Bad (pooling C i tr id p u (.pool3 id x)) a
    ((roundOf C (g, H, u, a) i id p).next tr (st i).1.2.2.pair i (.pool3 id x)) b (Stepped C k i id g H w st) := by
  refine Sim.next (low_stays C) (Sim.members (low_stays C) fun l _ => sim_commit rfl) h fun cms a₁ b₁ _ h₁ => ?_
  by_cases ok : p.step = 2 ∧ ∀ l ∈ p.set, cms l = (p.lines l).2.1
  swap
  · erw [if_neg ok, if_neg ok]; exact Till.pure ⟨rfl, h₁⟩
  erw [if_pos ok, if_pos ok]
  refine Sim.next (low_stays C) (sim_plain rfl) h₁ fun seed a₂ b₂ _ h₂ => ?_
  refine (till_link seed h₂).seq (low_stays C) ?_
  rintro ⟨lam, a₃⟩ ⟨_, b₃⟩ ⟨rfl, h₃, read⟩
  obtain ⟨y, e, trip⟩ := lowL_link h₃.seats hp ok.1 lam
  have same := h.same hp h₃
  refine Till.left e (Till.pure ⟨?_, ?_⟩)
  · simp only [trip, same]; rfl
  · refine h₃.advance hp (p' := { p with step := 3, seed, lam, trip := fun n => y n + triple lam (p.known n) })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ok.1.ge (by omega) le_rfl (by simp) (by omega) (fun _ e => update_of_ne e ..)
      ⟨update_self .., read, trip⟩ (fun _ _ => ⟨rfl, rfl⟩) ⟨(h₃.seats.third hp).1.trans (by simp [ok.1]), by simp⟩ (.refl _) (fun _ _ _ => ⟨rfl, rfl⟩) (by simp)
      (fun e => h₃.low_good (.inr (.inr (.inr e)))) ?_ h₃.tables.pool
    rw [same]; rfl
theorem till_four (x) : Till (lowL C) (lowR C Qa Qs (some i)) LowSt.Bad (pooling C i tr id p u (.pool4 id x)) a
    ((roundOf C (g, H, u, a) i id p).next tr (st i).1.2.2.pair i (.pool4 id x)) b (Stepped C k i id g H w st) := by
  simp only [pooling, Round.next]
  by_cases ok : p.step = 3
  swap
  · erw [if_neg ok, if_neg ok]; exact Till.pure ⟨rfl, h⟩
  erw [if_pos ok, if_pos ok]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((h.seats.names 1 id i).1.2 ⟨p, hp, by simp [ok]⟩)
  refine Till.left (lowL_show hy) (Till.pure ⟨?_, ?_⟩)
  · simp only [roundOf, hy]; rfl
  · refine h.advance hp (p' := { p with step := 4, links := x }) (sec := a.2.2.1.shown (1, id, i) y)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by omega) (by omega)
      (by simp) (by simp) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) ((h.seats.lam id i).2 p hp ok.ge) (fun _ _ => ⟨rfl, rfl⟩)
      ⟨(h.seats.third hp).1.trans (by simp [ok]), by simp⟩ (.refl _) (fun _ _ _ => ⟨?_, rfl⟩) (by simp)
      (fun e => h.low_good (.inr (.inr (.inr e)))) ?_ ?_
    exacts [shown_first _ (by simp) .., rfl, h.tables.pool.trans (funext fun z => by cases z <;> rfl)]
theorem till_five (x) : Till (lowL C) (lowR C Qa Qs (some i)) LowSt.Bad (pooling C i tr id p u (.pool5 id x)) a
    ((roundOf C (g, H, u, a) i id p).next tr (st i).1.2.2.pair i (.pool5 id x)) b (Stepped C k i id g H w st) := by
  refine Sim.next (low_stays C) (Sim.members (low_stays C) fun l _ => sim_commit rfl) h fun cms a₁ b₁ _ h₁ => ?_
  by_cases ok : p.step = 4 ∧ ∀ l ∈ p.set, cms l = (p.lines l).2.2
  swap
  · erw [if_neg ok, if_neg ok]; exact Till.pure ⟨rfl, h₁⟩
  erw [if_pos ok, if_pos ok]
  refine Sim.next (low_stays C) (sim_plain rfl) h₁ fun seed a₂ b₂ _ h₂ => ?_
  refine Sim.next (low_stays C) (Sim.each (low_stays C) fun _ => sim_plain rfl) h₂ fun r a₃ b₃ _ h₃ => ?_
  refine Sim.next (low_stays C) (sim_plain rfl) h₃ fun view a₄ b₄ _ h₄ => ?_
  refine Sim.next (low_stays C) (Sim.members (low_stays C) fun l hl => sim_checkPad' (h.seats.honest i id p hp).1 (mem_erase.1 hl).1.symm _ _)
    h₄ fun pads a₅ b₅ _ h₅ => ?_
  have four := ok.1
  have trip := ((h.seats.lam id i).2 p hp (by omega)).2.2
  have e : ∑ n : Fin p.size, ((roundOf C (g, H, u, a) i id p).coins n).check p.lam (p.links n) (r n) =
      ∑ n : Fin p.size, (p.trip n).check (p.links n) (r n) := sum_congr rfl fun n _ => by rw [trip]; rfl
  have free : a₅.2.2.1.names (2, id, i) = none := by_contra fun e => absurd ((h₅.seats.third hp).1.1 e) (by omega)
  have same := h.same hp h₅
  refine till_make h₅ free (congrArg (· + signed p.set i pads) e) fun salt v hv => Till.pure ⟨rfl, ?_⟩
  generalize (∑ n : Fin p.size, (p.trip n).check (p.links n) (r n)) = y at e hv ⊢
  refine h₅.advance hp (p' := { p with step := 5, share := y + signed p.set i pads, commit := v }) (sec := { a₅.2.2.1 with
      names := update a₅.2.2.1.names (2, id, i) (some salt)
      table := update a₅.2.2.1.table ((2, id, i), y + signed p.set i pads, salt) (some v)
      made := update a₅.2.2.1.made (2, id, i) (some (y + signed p.set i pads, v)) })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by omega)
    (by omega) (by simp) (by simp) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) ((h₅.seats.lam id i).2 p hp (by omega))
    (fun _ e => ⟨update_of_ne e .., update_of_ne e ..⟩) ⟨by simp, fun _ => ⟨update_self .., fun y hy => ?_⟩⟩
    (Grows.put (V := fun _ => Dig) hv) (fun _ _ _ => ⟨rfl, ?_⟩) (by simp)
    (fun e => h₅.low_good (.inr (.inr (.inr e)))) ?_ ?_
  · obtain rfl : salt = y := by simpa using hy
    exact update_self ..
  · simp [Left.sec]
  · refine Eq.trans (b := { roundOf C (g, H, u, a₅) i id p with step := 5, share := y + signed p.set i pads, salt, commit := v }) ?_ ?_
    · rw [← same, ← e]; rfl
    · have ne (j : Fin 3) (e : j ≠ 2) : update a₅.2.2.1.names (2, id, i) (some salt) (j, id, i) = a₅.2.2.1.names (j, id, i) :=
        update_of_ne (by simpa using e) ..
      simp only [roundOf, Left.sec, update_self, ne 0 (by simp), ne 1 (by simp)]; rfl
  · rw [show b₅.1.table = _ from h₅.tables.pool]
    refine .symm (joined_update ?_ fun y hy => ?_)
    · exact update_self ..
    cases y <;> first | rfl | exact update_of_ne (fun e => hy (by cases e; rfl)) ..
theorem till_six (x) : Till (lowL C) (lowR C Qa Qs (some i)) LowSt.Bad (pooling C i tr id p u (.pool6 id x)) a
    ((roundOf C (g, H, u, a) i id p).next tr (st i).1.2.2.pair i (.pool6 id x)) b (Stepped C k i id g H w st) := by
  simp only [pooling, Round.next]
  by_cases ok : p.step = 5 ∧ x i = p.commit
  swap
  · erw [if_neg ok, if_neg ok]; exact Till.pure ⟨rfl, h⟩
  erw [if_pos ok, if_pos ok]
  have five := ok.1
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((h.seats.third hp).1.2 five.ge)
  refine Till.left (lowL_show hy) (Till.pure ⟨?_, ?_⟩)
  · simp only [roundOf, hy]; rfl
  · refine h.advance hp (p' := { p with step := 6, commits := x }) (sec := a.2.2.1.shown (2, id, i) y)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by omega) (by omega)
      (by simp) (by simp) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) ((h.seats.lam id i).2 p hp (by omega)) (fun _ _ => ⟨rfl, rfl⟩)
      ⟨(h.seats.third hp).1.trans (by simp [five]), fun _ => (h.seats.third hp).2 five.ge⟩ (.refl _)
      (fun _ _ _ => ⟨?_, rfl⟩) (by simp)
      (fun e => h.low_good (.inr (.inr (.inr e)))) ?_ ?_
    exacts [shown_first _ (by simp) .., rfl, h.tables.pool.trans (funext fun z => by cases z <;> rfl)]
theorem till_seven (x) : Till (lowL C) (lowR C Qa Qs (some i)) LowSt.Bad (pooling C i tr id p u (.pool7 id x)) a
    ((roundOf C (g, H, u, a) i id p).next tr (st i).1.2.2.pair i (.pool7 id x)) b (Stepped C k i id g H w st) := by
  refine Sim.next (low_stays C) (Sim.members (low_stays C) fun l _ => sim_commit rfl) h fun cms a₁ b₁ _ h₁ => ?_
  by_cases ok : p.step = 6 ∧ ∀ l ∈ p.set, cms l = p.commits l
  swap
  · erw [if_neg ok, if_neg ok]; exact Till.pure ⟨rfl, h₁⟩
  erw [if_pos ok, if_pos ok]
  have six := ok.1
  have same := h.same hp h₁
  by_cases sum : ∑ l ∈ p.set, (x l).1 = 0
  · erw [if_pos sum, if_pos sum]
    refine Till.left (lowL_named _ _) (Till.left (lowL_ready ..) ?_)
    refine (Classical.em _).elim (fun bad => Till.bad (low_stays C) (.inr (.inr (.inr bad)))) fun good => Till.pure ⟨rfl, ?_⟩
    refine h₁.advance hp (p' := { p with step := 7 }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by omega) (by omega)
      (by simp) (by simp) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) ((h₁.seats.lam id i).2 p hp (by omega)) (fun _ _ => ⟨rfl, rfl⟩)
      ⟨(h₁.seats.third hp).1.trans (by simp [six]), fun _ => (h₁.seats.third hp).2 (by omega)⟩ (.refl _)
      (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ => ?_) good (by rw [same]; rfl) h₁.tables.pool
    have := not_not.1 (not_or.1 good).2
    refine ⟨by omega, this.2, fun c hc => ?_⟩
    have e := this.1
    rw [show a₁.1.coins id = some c from hc] at e
    exact e
  · erw [if_neg sum, if_neg sum]
    exact Till.pure ⟨rfl, h₁.advance hp (p' := { p with step := 8 }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by omega) (by omega)
      (by simp) (by simp) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) ((h₁.seats.lam id i).2 p hp (by omega)) (fun _ _ => ⟨rfl, rfl⟩)
      ⟨(h₁.seats.third hp).1.trans (by simp [six]), fun _ => (h₁.seats.third hp).2 (by omega)⟩ (.refl _)
      (fun _ _ _ => ⟨rfl, rfl⟩) (by simp) (fun e => h₁.low_good (.inr (.inr (.inr e)))) (by rw [same]; rfl) h₁.tables.pool⟩
end

end Glaze.Game.Hybrid
