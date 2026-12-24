import Sylvanite.Proof.Impl.Tokens.DeskRefineKitCount
import Sylvanite.Proof.Impl.Tokens.DeskRefineKitFront
/-! The phases on the failure count, but for the requests. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}
open Visits.Twin

theorem rust3 : rust (.read 3) = .Read 3#u8 := rust_rd 3#u8

theorem rust_sw3 {o n : Bytes} (h : Visits.Twin.Small o) (h' : Visits.Twin.Small n) : rust (.swap 3 o n) = .Swap 3#u8 (vec o h) (vec n h') := rust_sw 3#u8 (by decide) h h'
theorem small_enc {l} (h : Rec.TimesOk l) : Visits.Twin.Small (L.writeTimes l) := small_of (Rec.readTimes_enc h)
theorem put_at {α} (f : Bool → ℕ → α) (u i y) : put f u i y u i = y := by simp [put]

theorem one_read {a : Whole} {σ} {c : Bl S Z.X} {i ev fault now cf b} (hc : a.cfg = some cf) (hb : (a.seats true i).busy = some b)
    (r : Ind.Reads 300 σ.time cf.2 now) (ht : b.todo = .Read 3#u8) (hs : b.swap = none) (f : filled (cfgV (completed cf.1)) σ b (a.no, true, i) = b.pos)
    (sm : Visits.Twin.Small a.count) {y} (e : Client.step (cfgV (completed cf.1)) (a.seats true i).mem b.pos
      (if fault.isSome then .failed .store else .bytes a.count) = y) (n : ∀ x, y.2.2 ≠ .header x) :
    Z.one (.step true i ev fault now) a σ c = pure (([rust (Visits.cut b now y).2.2],
      { a with count := a.count, seats := put a.seats true i (Visits.landed b now (Visits.cut b now y)) }, σ), c) := by
  rw [one_step hc hb r (by simp [Late, ht, counts]), f]
  obtain ⟨pos, td, sw, bg, ak, dr, op⟩ := b
  dsimp only at ht hs e; subst ht hs e
  have x : (3#u8 : U8) ≠ 0#u8 ∧ (3#u8 : U8) ≠ 1#u8 ∧ Action.Read 3#u8 ≠ .Read 2#u8 := ⟨by decide, by decide, by simp⟩
  simp only [Ind.perform, x.1, x.2.1, x.2.2, if_false, if_true, outer, access, Ind.flat_pure', pure_bind, Notes.keep, asks, Bool.or_false,
    show ((1#u8 : U8) = 0#u8) = False by simp]
  cases fault
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false, plain_small sm] at n ⊢; exact flat_seated n
  · exact flat_seated n

theorem one_swap {a : Whole} {σ} {c : Bl S Z.X} {i ev fault now cf b new} (hc : a.cfg = some cf) (hb : (a.seats true i).busy = some b)
    (r : Ind.Reads 300 σ.time cf.2 now) (ht : b.todo = rust (.swap 3 a.count new)) (hs : b.swap = none)
    (f : filled (cfgV (completed cf.1)) σ b (a.no, true, i) = b.pos) (sm : Visits.Twin.Small a.count) (sn : Visits.Twin.Small new)
    (l : b.drawn = false → now.val ≤ b.asked + 300) {y} (e : Client.step (cfgV (completed cf.1)) (a.seats true i).mem b.pos
      (if fault.isSome then .failed .store else .flag true) = y) (n : ∀ x, y.2.2 ≠ .header x) :
    Z.one (.step true i ev fault now) a σ c = pure (([rust (Visits.cut b now y).2.2],
      { a with count := if fault = some false then a.count else new
               seats := put a.seats true i (Visits.landed b now (Visits.cut b now y)) }, σ), c) := by
  rw [one_step hc hb r (fun x => by have := l x.2.1; have := x.2.2; omega), f]
  rw [show rust (.swap 3 a.count new) = _ from rust_sw 3#u8 (by decide) sm sn] at ht
  obtain ⟨pos, td, sw, bg, ak, dr, op⟩ := b
  dsimp only at ht hs e; subst ht hs e
  have x : (3#u8 : U8) ≠ 0#u8 ∧ (3#u8 : U8) ≠ 1#u8 := ⟨by decide, by decide⟩
  simp only [Ind.perform, x.1, x.2, reduceCtorEq, if_false, if_true, outer, access, Ind.flat_pure', pure_bind, Notes.keep, asks, Bool.or_false,
    show ((1#u8 : U8) = 0#u8) = False by simp, vec_val, Prod.map, id, Function.update_self, true_and, decide_true,
    Function.update_of_ne x.1.symm, Function.update_of_ne x.2.symm, ne_eq, ite_not]
  cases fault <;> exact flat_seated n

theorem times_of {b} (h : (Rec.readTimes b).isSome) : Rec.readTimes b = some (times b) := by
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 h; simp [times, e]

theorem times_enc {l} (h : Rec.TimesOk l) : times (L.writeTimes l) = l := by
  change times (Rec.encTimes l) = l; simp [times, Rec.readTimes_enc h]

/-- The seat after an error or a result. -/
theorem mild_end {y} (h : Mild y) (m) : ∃ x, rust (Client.finish m y : Client.Next L Unit Unit Stock).2.2 = x ∧ ended x ∧ inward x = false ∧
    (∀ d, timed d x = false) ∧ counts x = false ∧ (∀ n, passed n x = some (outOf y)) ∧ (outOf y).ends ∧
    (∀ z, (Client.finish m y : Client.Next L Unit Unit Stock).2.2 ≠ .header z) ∧ ((∃ n, x = .Count n) ∨ ∃ e, x = .Fail e) := by
  cases y with
  | «show» => exact h.elim
  | fail e => obtain ⟨x, rfl⟩ := h; exact ⟨_, Visits.rust_fail x, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, nofun, .inr ⟨_, rfl⟩⟩
  | count n =>
    have v : (Usize.ofNatCore n (by have : n ≤ 31 := h; scalar_tac)).val = n := by simp
    exact ⟨.Count _, Visits.rust_of (congrArg Client.BAction.count v.symm), rfl, rfl, fun _ => rfl, rfl, fun _ => by simp only [passed, v, outOf], rfl,
      nofun, .inl ⟨_, rfl⟩⟩

open _root_.Classical in
/-- The operation ends, and the lease is to be given back. -/
theorem Knit.ending {N w a σ c s σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) {h j cm cl cnt σ₂ σ₂' c₂ c₂' y seat x fault b d g p} {z : Note} {now : U64} (hp : j.phase = p)
    (hj : s.jobs h = some j) (hc : s.clients j.owner = some cm) (hk : w.clerks h = some cl) (sh : cl.shelf < 3) (op : cl.op = 1#u8) (hd : cl.holds)
    (ph : j.phase ∈ [Phase.fetch, .count, .raise, .post, .barred, .tally, .refund]) (lv : Live w.now.1 j)
    (ss : Sessions σ σ₂ σ' σ₂' c c₂ c' c₂') (ct : CountOk Z w.now.1 cm.1.cells.length (a cl.owner).dir cnt)
    (hz : z.key = (zs h).key ∧ z.url = (zs h).url) (hx : (∀ n, passed n x = some y) ∧ y.ends ∧ ((∃ n, x = .Count n) ∨ ∃ e, x = .Fail e)) :
    let cl' := cl.plan x d now.val
    cl'.emit now = some (.put 4) ∧ Knit Z (N + 18) (w.set h { cl' with dead := (cl'.emit now).isNone },
        (Function.update a cl.owner { a cl.owner with count := cnt, seats := put (a cl.owner).seats true (3 * h + cl.shelf) seat }, σ₂), c₂)
      ((s.effect Z.P Z.k h j cm fault b (if p.Next .release g then .release else .idle), σ₂', Function.update zs h { z with result := y }), c₂') := by
  subst hp
  have nx : j.phase.Next .release g ∧ j.phase.ctorIdx ≤ Phase.release.ctorIdx := by
    generalize j.phase = p at ph
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ph
    rcases ph with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨.inr ⟨by decide, fun _ => by decide, by simp⟩, by decide⟩
  have e : cl.plan x d now.val = { cl with todo := x, last := cl.began + 3600, stage := stageOf .release } := by
    obtain ⟨n, rfl⟩ | ⟨e, rfl⟩ := hx.2.2 <;> simp [Clerk.plan, counts, op, hd, stageOf]
  simp only [e, if_pos nx.1]
  exact ⟨rfl, K.held (p' := .release) (Nat.le_add_right ..) hj hc hk ph lv ss (fun i n => put_other _ _ sh n) ct
    fun _ => ⟨nx.2, rfl, hz, fun x => absurd x (by decide), fun _ => ⟨hx.1, hx.2.1⟩, fun x => (x rfl).elim⟩⟩

open _root_.Classical in
/-- The operation goes on with a step on the count or with the request. -/
theorem Knit.passing {N w a σ c s σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) {h j cm cl cnt σ₂ σ₂' c₂ c₂' m fault b g p' p}
    {y : Busy} {z : Note} {now : U64} (hp₀ : j.phase = p) (hj : s.jobs h = some j) (hc : s.clients j.owner = some cm) (hk : w.clerks h = some cl) (sh : cl.shelf < 3)
    (op : cl.op = 1#u8) (ph : j.phase ∈ [Phase.fetch, .count, .raise, .post, .barred, .tally, .refund]) (lv : Live w.now.1 j)
    (ss : Sessions σ σ₂ σ' σ₂' c c₂ c' c₂') (ct : CountOk Z w.now.1 cm.1.cells.length (a cl.owner).dir cnt)
    (hz : z.key = (zs h).key ∧ z.url = (zs h).url) (hp : p' ∈ [Phase.raise, .post, .tally, .refund]) (lt : j.phase.ctorIdx < p'.ctorIdx)
    (hx : y.todo = .Read 3#u8 ∨ (∃ o n, y.todo = .Swap 3#u8 o n) ∨ ∃ u f b n, y.todo = .Post u f b n)
    (la : if p' = .raise then counts y.todo ∧ y.drawn = false ∧ y.opened = [] ∧ z.opened = [] ∧ now.val = z.asked + cm.2.lead else y.drawn)
    (bg : y.began.val = cl.began)
    (d : Doing Z (env Z (w, (a, σ), c)) (cfgV (completed cm.1)) cl.began
      { a cl.owner with count := cnt, seats := put (a cl.owner).seats true (3 * h + cl.shelf) ⟨m, some y⟩ } { j with phase := p' } z y) :
    let cl' := cl.plan y.todo y.drawn now.val
    cl'.emit now = passed (cl'.last - now.val) y.todo ∧ (p' ≠ .raise → cl'.last = cl.began + 3600) ∧
    Knit Z (N + 18) (w.set h { cl' with dead := (cl'.emit now).isNone },
        (Function.update a cl.owner { a cl.owner with count := cnt, seats := put (a cl.owner).seats true (3 * h + cl.shelf) ⟨m, some y⟩ }, σ₂), c₂)
      ((s.effect Z.P Z.k h j cm fault b (if p.Next p' g then p' else .idle), σ₂', Function.update zs h z), c₂') := by
  subst hp₀
  have lo : Phase.mark.ctorIdx < j.phase.ctorIdx := by
    generalize j.phase = p at ph
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ph
    rcases ph with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have q : p' ≠ .release ∧ p' ≠ .barred ∧ p' ≠ .add ∧ stageOf p' = .pass ∧ (Within' p' .marks .raise → p' = .raise) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have nx : j.phase.Next p' g := .inr ⟨lt, fun x => (q.1 x).elim, by
    rintro (x | x | x)
    exacts [absurd x.1 (not_le.2 lo), (q.2.1 x).elim, (q.2.2.1 x).elim]⟩
  have e : cl.plan y.todo y.drawn now.val = { cl with
      todo := y.todo, last := (if p' = .raise then min (cl.began + 3600) (z.asked + cm.2.lead + 300) else cl.began + 3600), stage := stageOf p' } := by
    have : (if counts y.todo ∧ y.drawn = false then min (cl.began + 3600) (now.val + 300) else cl.began + 3600) =
        if p' = .raise then min (cl.began + 3600) (z.asked + cm.2.lead + 300) else cl.began + 3600 := by
      split at la <;> rename_i x <;> simp [x, la]
    simp only [Clerk.plan, op, if_true, this, q.2.2.2.1]
    obtain e | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ := hx <;> simp [e]
  have pn (n) : (passed n y.todo).isNone = false := by obtain e | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ := hx <;> rw [e] <;> rfl
  simp only [e, if_pos nx, Clerk.emit, q.2.2.2.1, pn]
  refine ⟨trivial, fun x => if_neg x, ?_⟩
  have := K.held (p' := p') (fault := fault) (b := b) (todo := y.todo) (Nat.le_add_right _ 18) hj hc hk ph lv ss (fun i n => put_other _ (⟨m, some y⟩ : Seat) sh n) ct
    fun _ => ⟨lt.le, rfl, hz, fun x => by rw [if_pos (q.2.2.2.2 x)] at la; exact la.2.2.2.1, fun x => (q.1 x).elim,
      fun _ => ⟨y, by rw [put_at], bg, rfl, fun x => by rw [if_pos (q.2.2.2.2 x)] at la; exact ⟨la.2.1, la.2.2.1⟩, d⟩⟩
  rwa [q.2.2.2.1] at this

theorem landed_of {b now m p act x} (e : rust act = x) (n : ended x = false) :
    Visits.landed b now (m, p, act) = ⟨m, some { b with pos := hollow p, todo := x, swap := writes act, asked := now.val }⟩ := by
  simp [Visits.landed, e, n]

theorem cut_of {b now} {y : Client.Next L Unit Unit Stock} {x} (e : rust y.2.2 = x) (n : timed b.drawn x = false) : Visits.cut b now y = y := by
  simp [Visits.cut, e, n]

theorem erase_ok {b} (h : (Rec.readTimes b).isSome) (n) : Rec.TimesOk ((times b).erase n) :=
  have := Rec.readTimes_ok (times_of h)
  ⟨List.length_erase_le.trans this.1, fun x m => this.2 x (List.mem_of_mem_erase m)⟩

theorem goes_tally : Goes .tally := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm - K hj hc hp g ad tm
  obtain ⟨cl, now, hk, ow, -, ha, -, rc, -, t, bz, ⟨-, op, sg, lv, -⟩, ⟨-, rd, nl⟩, go⟩ := K.refill hj hc hp rfl g ad tm
  refine go ?_
  clear go
  obtain ⟨b, hb, bg, td, -, d⟩ := bz.doing (by rw [hp]; decide)
  simp only [Doing, hp] at d
  obtain ⟨y, my, zr, ⟨p₁, p₂, p₃⟩, dr⟩ := d
  have hd := (t.holds.1 op (by rw [hp]; decide)).2 (by rw [Holding, hp]; decide)
  rw [← ow] at ha rc hb
  rw [rust3] at p₂
  have rt := times_of rc.count.1
  have f : filled (cfgV (completed cm.1)) σ b ((a cl.owner).no, true, 3 * h + cl.shelf) = b.pos := by simp [filled, p₁]
  have ph : j.phase ∈ [Phase.fetch, .count, .raise, .post, .barred, .tally, .refund] := by rw [hp]; decide
  simp only [answer, if_neg (nl (by decide)), sg, stageOf, td, p₂, if_true, refill, Ind.flat_pure']
  rcases e : r.fault with _ | fl
  · have rs := rust_sw3 (small_of rt) (small_enc (erase_ok rc.count.1 cl.began))
    have st := one_read (Z := Z) (c := c) (ev := r.ev) (fault := none) ha hb rd p₂ p₃ f (small_of rt)
      (y := (_, .refundSwap cl.began y 0, .swap 3 _ (L.writeTimes ((times (a cl.owner).count).erase cl.began))))
      (by simp only [p₁, Option.isSome_none, Bool.false_eq_true, if_false, Client.step, toTimes_bytes rt]; rfl) nofun
    rw [cut_of rs (by simp [timed, dr]), landed_of rs rfl] at st
    rw [rs] at st
    rw [give_plain st rfl hb (by simp [p₁]) (by simp [p₁])]
    have := fun g => K.passing (p' := .refund) (fault := none) (b := bit Z.P cm.2 j w.now.1 r.jitter) (now := now) (g := g)
      (m := ((a cl.owner).seats true (3 * h + cl.shelf)).mem)
      (y := { b with pos := .refundSwap cl.began y 0, todo := _, swap := none, asked := now.val }) hp hj hc hk t.shelf op ph lv K.sessions
      rc.count ⟨rfl, rfl⟩ (by decide) (by rw [hp]; decide) (.inr (.inl ⟨_, _, rfl⟩)) dr bg
      ⟨y, _, my, zr, ⟨rfl, rs.symm, rfl⟩, dr, rc.count.2.1, fun _ => rfl⟩
    refine .pure ?_
    simp only [put_at, Option.any_some]
    exact ⟨(this True).1, (this _).2.2⟩
  · obtain ⟨x, e₁, e₂, e₃, e₄, -, e₅, e₆, e₇, e₈⟩ := mild_end my ((a cl.owner).seats true (3 * h + cl.shelf)).mem
    have st := one_read (Z := Z) (c := c) (ev := r.ev) (fault := some fl) ha hb rd p₂ p₃ f (small_of rt)
      (y := Client.finish _ y) (by rw [p₁]; rfl) e₇
    rw [cut_of e₁ (e₄ _), e₁] at st
    rw [give_plain st e₃ hb (by simp [p₁]) (by simp [p₁])]
    exact .pure (K.ending hp hj hc hk t.shelf op hd ph lv K.sessions rc.count ⟨rfl, rfl⟩ (zr ▸ ⟨e₅, e₆, e₈⟩))

theorem CountOk.sub {t n dir cnt l} (h : CountOk Z t n dir cnt) (ok : Rec.TimesOk l) (s : l.Sublist (times cnt)) :
    CountOk Z t n dir (L.writeTimes l) := by
  have c (m) : counted Z m (L.writeTimes l) ≤ counted Z m cnt := by unfold counted; rw [times_enc ok]; exact s.countP_le
  exact ⟨by erw [Rec.readTimes_enc ok]; rfl, Rec.length_encTimes ok, fun x m => h.2.2.1 x (s.subset (times_enc ok ▸ m)),
    fun m => (c m).trans (h.2.2.2.1 m), (c _).trans h.2.2.2.2⟩

theorem goes_refund : Goes .refund := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm - K hj hc hp g ad tm
  obtain ⟨cl, now, hk, ow, -, ha, -, rc, -, t, bz, ⟨-, op, sg, lv, -⟩, ⟨-, rd, nl⟩, go⟩ := K.refill hj hc hp rfl g ad tm
  refine go ?_
  clear go
  obtain ⟨b, hb, bg, td, -, d⟩ := bz.doing (by rw [hp]; decide)
  simp only [Doing, hp] at d
  obtain ⟨y, old, my, zr, ⟨p₁, p₂, p₃⟩, dr, -, eo⟩ := d
  have hd := (t.holds.1 op (by rw [hp]; decide)).2 (by rw [Holding, hp]; decide)
  rw [← ow] at ha rc hb eo
  obtain rfl := eo lv
  have rt := times_of rc.count.1
  have ok := erase_ok rc.count.1 cl.began
  have f : filled (cfgV (completed cm.1)) σ b ((a cl.owner).no, true, 3 * h + cl.shelf) = b.pos := by simp [filled, p₁]
  have ph : j.phase ∈ [Phase.fetch, .count, .raise, .post, .barred, .tally, .refund] := by rw [hp]; decide
  simp only [answer, if_neg (nl (by decide)), sg, stageOf, td, p₂, rust_sw3 (small_of rt) (small_enc ok), if_true, refill, Ind.flat_pure']
  obtain ⟨x, e₁, e₂, e₃, e₄, -, e₅, e₆, e₇, e₈⟩ := mild_end my ((a cl.owner).seats true (3 * h + cl.shelf)).mem
  have st := one_swap (Z := Z) (c := c) (ev := r.ev) (fault := r.fault) ha hb rd p₂ p₃ f (small_of rt) (small_enc ok) (by simp [dr])
    (y := Client.finish _ y) (by rw [p₁]; split <;> rfl) e₇
  rw [cut_of e₁ (e₄ _), e₁] at st
  rw [give_plain st e₃ hb (by simp [p₁]) (by simp [p₁])]
  refine .pure (K.ending hp hj hc hk t.shelf op hd ph lv K.sessions ?_ ⟨rfl, rfl⟩ (zr ▸ ⟨e₅, e₆, e₈⟩))
  split
  exacts [rc.count, CountOk.sub rc.count ok List.erase_sublist]

theorem recent_count {P n : ℕ} (p : 86400 ≤ P) {l : List ℕ} (h : ∀ x ∈ l, x / P ≤ n / P) :
    (∀ m, (Client.recent l n).countP (· / P = m) ≤ l.countP (· / P = m)) ∧
      ∀ x ∈ Client.recent l n, x / P ≤ n / P ∧ n / P ≤ x / P + 1 := by
  induction l with
  | nil => exact ⟨fun _ => le_rfl, nofun⟩
  | cons e l ih =>
    obtain ⟨a, b⟩ := ih fun x m => h x (.tail _ m)
    have he := h e (.head _)
    have q : (if e - n ≤ 3600 then e else n) / P = e / P := by
      split
      · rfl
      · exact le_antisymm (Nat.div_le_div_right (by omega)) he
    rw [recent_cons]
    generalize (if e - n ≤ 3600 then e else n) = v at q
    split
    · rename_i z
      refine ⟨fun m => ?_, List.forall_mem_cons.2 ⟨⟨q ▸ he, ?_⟩, b⟩⟩
      · simp only [List.countP_cons, q]; exact Nat.add_le_add_right (a m) _
      · rw [← Nat.add_div_right _ (by omega)]; exact Nat.div_le_div_right (by omega)
    · exact ⟨fun m => by have := a m; rw [List.countP_cons]; omega, b⟩

theorem length_le_two {P E : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x / P ≤ E ∧ E ≤ x / P + 1) :
    l.length ≤ l.countP (· / P = E) + l.countP (· / P = E - 1) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have u := ih fun x m => h x (.tail _ m)
    have v := h e (.head _)
    simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
    generalize e / P = y at v
    split <;> split <;> omega

theorem goes_count : Goes .count := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm - K hj hc hp g ad tm
  obtain ⟨cl, now, hk, ow, -, ha, se, rc, -, t, bz, ⟨oj, op, sg, lv, -⟩, ⟨nv, rd, nl⟩, go⟩ := K.refill hj hc hp rfl g ad tm
  refine go ?_
  clear go
  obtain ⟨b, hb, bg, td, fr, d⟩ := bz.doing (by rw [hp]; decide)
  obtain ⟨dr, on⟩ := fr (by rw [hp]; decide)
  simp only [Doing, hp] at d
  obtain ⟨k, zk, ⟨p₁, p₂, p₃⟩, rm⟩ := d
  have hd := (t.holds.1 op (by rw [hp]; decide)).2 (by rw [Holding, hp]; decide)
  have er : era Z.P w.now.1 = cl.began / Z.P := bz.era (Nat.le_of_lt_succ cm.2.lead.isLt) oj lv
  rw [← ow] at ha rc hb rm
  rw [rust3] at p₂
  have rt := times_of rc.count.1
  have f : filled (cfgV (completed cm.1)) σ b ((a cl.owner).no, true, 3 * h + cl.shelf) = b.pos := by simp [filled, p₁]
  have ph : j.phase ∈ [Phase.fetch, .count, .raise, .post, .barred, .tally, .refund] := by rw [hp]; decide
  have b₁ : cl.began = j.began + cm.2.lead := bz.began.1
  have b₂ : j.began ≤ w.now.1 + 300 := bz.began.2
  simp only [answer, if_neg (nl (by decide)), sg, stageOf, td, p₂, if_true, refill, Ind.flat_pure']
  rcases e : r.fault with _ | fl
  · have room : (Client.recent (times (a cl.owner).count) cl.began).length < (cfgV (completed cm.1)).failures := by
      obtain ⟨x, y⟩ := recent_count Z.day (n := cl.began) (er ▸ rc.count.2.2.1)
      have h₁ := length_le_two y
      have h₂ := x (cl.began / Z.P)
      have h₃ := (x (cl.began / Z.P - 1)).trans (rc.count.2.2.2.1 _)
      have h₄ := (rm lv).trans_le (marks_le rc)
      have h₅ := se.cells.2
      change counted Z (era Z.P w.now.1) _ < _ at h₄
      rw [er] at h₄; unfold counted at h₄; omega
    have lt : cl.began < 2 ^ 64 := bg ▸ b.began.bv.isLt
    have ok : Rec.TimesOk (Client.recent (times (a cl.owner).count) cl.began ++ [cl.began]) :=
      ⟨by have := se.ok.failures; simp only [List.length_append, List.length_singleton]; omega,
        List.forall_mem_append.2 ⟨recent_lt (Rec.readTimes_ok rt) lt, by simpa using lt⟩⟩
    have rs := rust_sw3 (small_of rt) (small_enc ok)
    have st := one_read (Z := Z) (c := c) (ev := r.ev) (fault := none) ha hb rd p₂ p₃ f (small_of rt)
      (y := (_, .beginSwap { Client.plan (cfgV (completed cm.1)) 1 j.cell cl.began with key := (zs h).key, url := (zs h).url } k 0,
        .swap 3 _ (L.writeTimes (Client.recent (times (a cl.owner).count) cl.began ++ [cl.began]))))
      (by simp only [p₁, Option.isSome_none, Bool.false_eq_true, if_false, Client.step, toTimes_bytes rt, Client.orStop]
          exact if_neg (not_le.2 room)) nofun
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    by_cases sl : j.began + 3000 < w.now.1 + r.jitter
    · rw [show Visits.cut b now _ = (_, .idle, .fail .network) from if_pos ⟨.inl (by omega), by rw [rs]; simp [timed, dr]⟩,
        Visits.rust_network] at st
      rw [give_plain st rfl hb (by simp [p₁]) (by simp [p₁]), if_pos sl]
      exact .pure (K.ending hp hj hc hk t.shelf op hd ph lv K.sessions rc.count ⟨rfl, rfl⟩ ⟨fun _ => rfl, rfl, .inr ⟨_, rfl⟩⟩)
    rw [show Visits.cut b now _ = _ from if_neg fun x => by have := x.1; unfold Stale at this; omega, landed_of rs rfl, rs] at st
    rw [give_plain st rfl hb (by simp [p₁]) (by simp [p₁]), if_neg sl]
    have := fun g => K.passing (p' := .raise) (fault := none) (b := bit Z.P cm.2 j w.now.1 r.jitter) (now := now) (g := g)
      (m := ((a cl.owner).seats true (3 * h + cl.shelf)).mem) (z := { zs h with asked := w.now.1 + r.jitter })
      (y := { b with pos := .beginSwap _ k 0, todo := _, swap := none, asked := now.val }) hp hj hc hk t.shelf op ph lv K.sessions
      rc.count ⟨rfl, rfl⟩ (by decide) (by rw [hp]; decide) (.inr (.inl ⟨_, _, rfl⟩))
      ⟨rfl, dr, on, bz.none (by rw [hp]; decide), by dsimp only; omega⟩ bg
      ⟨k, zk, _, ⟨rfl, rs.symm, rfl⟩, rm, rc.count.2.1, room, by dsimp only; omega, fun _ => rfl⟩
    refine .pure ?_
    simp only [put_at, Option.any_some]
    exact ⟨(this True).1, (this _).2.2⟩
  · have st := one_read (Z := Z) (c := c) (ev := r.ev) (fault := some fl) ha hb rd p₂ p₃ f (small_of rt)
      (y := (_, .idle, .fail .store)) (by rw [p₁]; rfl) nofun
    rw [cut_of Visits.rust_store rfl, Visits.rust_store] at st
    rw [give_plain st rfl hb (by simp [p₁]) (by simp [p₁])]
    exact .pure (K.ending hp hj hc hk t.shelf op hd ph lv K.sessions rc.count ⟨rfl, rfl⟩ ⟨fun _ => rfl, rfl, .inr ⟨_, rfl⟩⟩)

end Sylvanite.Tok.Desk
