import Sylvanite.Proof.Impl.Tokens.DeskRefineCount
import Sylvanite.Proof.Impl.Tokens.DeskRefineKitKey
/-! The count is raised, and the requests are made. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}
open Visits.Twin

theorem put_put {α} (f : Bool → ℕ → α) (u i x y) : put (put f u i x) u i y = put f u i y := by simp [put]

theorem cut_stale {b now m p act x} (s : Stale b.began now) (e : rust act = x) (n : timed b.drawn x) :
    Visits.cut b now (m, p, act) = (m, .idle, .fail .network) := if_pos ⟨s, e ▸ n⟩

theorem ex_usize {n} (h : n ≤ 2 ^ 26) : ∃ x : Usize, x.val = n := ⟨.ofNatCore n (by scalar_tac), by simp⟩

theorem core_start {c c' : Bl S Z.X} (k : ∀ r, c.keys.lookup r = c'.keys.lookup r) (e : c.sessions = c'.sessions ∧ c.rejected = c'.rejected)
    (ref t lens) : Lf Z.H (fun o o' => o.1 = o'.1 ∧ o.2.keys = c.keys ∧ o'.2.keys = c'.keys ∧ o.2.sessions = o'.2.sessions ∧
      o.2.rejected = o'.2.rejected) (core Z.X false Z.r (.start (some ref) t lens) c) (core Z.X false Z.r (.start (some ref) t lens) c') := by
  simp only [core, Option.bind_some, k]
  split
  · simp only [map_eq_pure_bind]; exact .same _ fun _ _ => .pure ⟨rfl, rfl, rfl, by rw [e.1], e.2⟩
  · exact .pure ⟨rfl, rfl, rfl, by rw [e.1], e.2⟩

theorem blind_event (r : Option Bytes) : Ind.plain (ofBytes r) = .failed (.oprf 0) ∨ Ind.plain (ofBytes r) = .bytes (r.getD []) := by
  rw [Ind.plain, Un.ofBytes_view]
  rcases r with _ | b
  · exact .inl rfl
  · by_cases x : b.length ≤ Usize.max
    · exact .inr (by simp [Pub.ofBytes, x, Option.filter]; rfl)
    · exact .inl (by simp [Pub.ofBytes, x, Option.filter]; rfl)

/-- How the requests end. -/
def Made (c : Client.Config L) (p : Client.Plan) (k : Entry) (began : U64) (stale : Prop) (act : Action) (seat : Seat) (z : Note) :
    Except Client.Err (List Bytes) → Prop
  | .error e => ∃ x, errV x = e ∧ act = .Fail x
  | .ok rs => (stale → act = .Fail .Network) ∧ (¬ stale → ∃ m y u f b n, seat = ⟨m, some y⟩ ∧ y.todo = act ∧ act = .Post u f b n ∧
      vV u = p.url ∧ f.val = c.form ∧ vV b = (if 1 < c.count then encRequests rs else rs.headD []) ∧
      n.val = c.count * (c.kind.response + 3) + 8 ∧ y.pos = .post p k (.replicate (Visits.batch c) ()) ∧ y.swap = none ∧
      y.opened = z.opened ∧ y.drawn ∧ y.began = began)

theorem blind_loop {s₀ : ℕ → Whole} {a₀ : Whole} {o i₀ broken now cf p p' k tag σ σ' c c'} {z₀ : Note} {began : U64} {stale : Prop}
    (hc : a₀.cfg = some cf) (ok : Client.ConfigOk (cfgV (completed cf.1))) (kd : (cfgV (completed cf.1)).kind = Z.k)
    (rd : Ind.Reads 300 σ.time cf.2 now) (ext : vV tag = p.ext ∧ p'.ext = p.ext ∧ p.ext.length ≤ 256 ∧ p.url.length ≤ 2 ^ 18)
    (st : Stale began now ↔ stale) (lk : ∀ r, c.keys.lookup r = c'.keys.lookup r) :
    ∀ n i rs (z : Note) m asked σ₂ σ₂' c₂ c₂', i + (n + 1) = (cfgV (completed cf.1)).count → Sessions σ σ₂ σ' σ₂' c c₂ c' c₂' →
    z.opened.map (fun j => Client.request (cfgV (completed cf.1)) p k (σ₂.reqs j)) = rs → (∀ j ∈ z.opened, j < σ₂.starts) → rs.length = i →
    rs.flatten.length ≤ i * 2 ^ 19 → (z.key = z₀.key ∧ z.url = z₀.url) →
    Lf Z.H (fun x y => ∃ act seat σ₃, x.1 = some act ∧ x.2.1 = (Function.update s₀ o (seatIn a₀ i₀ seat), σ₃) ∧
        Sessions σ σ₃ σ' y.1.2.2 c x.2.2 c' y.2 ∧ (y.1.2.1.key = z₀.key ∧ y.1.2.1.url = z₀.url) ∧
        Made (cfgV (completed cf.1)) p k began stale act seat y.1.2.1 y.1.1)
      (flat Z.under (drive o i₀ broken now (16 - i) (some (.Blind (.new _) tag)))
        ((Function.update s₀ o (seatIn a₀ i₀ ⟨m, some ⟨.blind p k (.replicate (Visits.batch (cfgV (completed cf.1))) ()) (.replicate i []),
          .Blind (.new _) tag, none, began, asked, true, z.opened⟩⟩), σ₂), c₂))
      (flat (core Z.X false Z.r) (blinds (M := rom Q R) (Leak := Leak) Z.k (cfgV (completed cf.1)) p' k broken (n + 1) i rs z σ₂') c₂') := by
  generalize hcc : cfgV (completed cf.1) = cc at ok kd ⊢
  have cn : cc.count ≤ 16 := by have := ok.batch; unfold Client.Config.count; split <;> omega
  have kb : Z.k.maxRequest ≤ 2 ^ 18 ∧ Z.k.response ≤ 2 ^ 14 := by
    have : ∀ k ∈ kinds, k.maxRequest ≤ 2 ^ 18 ∧ k.response ≤ 2 ^ 14 := by decide
    exact this _ (kd ▸ ok.kind)
  have rb (xs) : rust (.blind xs p.ext) = .Blind (.new _) tag := ext.1 ▸ Visits.rust_of rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro i rs z m asked σ₂ σ₂' c₂ c₂' hi ss hr lt ln fl zk
  rw [show 16 - i = (15 - i) + 1 by omega]
  simp only [drive, inward, if_true, Engine.draws, and_true, show 16 - (15 - i) = i + 1 by omega, blinds, Ind.flat_bind, under_send, Function.update_self,
    Function.update_idem, bind_map_left]
  rw [one_step (a := seatIn a₀ i₀ _) hc (by simp only [put_at]; rfl) (ss.left.1 ▸ rd) (by simp [Late, counts])]
  simp only [hcc, put_at, filled, hr, Ind.perform, entry, Bool.true_or, bind_assoc]
  have stop {e x} {b : Busy} {τ τ' d d'} (ex : errV x = e) (t : Sessions σ τ σ' τ' c d c' d') (z' : Note) (zk : z'.key = z₀.key ∧ z'.url = z₀.url) (A) :
      Lf Z.H (fun x y => ∃ act seat σ₃, x.1 = some act ∧ x.2.1 = (Function.update s₀ o (seatIn a₀ i₀ seat), σ₃) ∧
        Sessions σ σ₃ σ' y.1.2.2 c x.2.2 c' y.2 ∧ (y.1.2.1.key = z₀.key ∧ y.1.2.1.url = z₀.url) ∧ Made cc p k began stale act seat y.1.2.1 y.1.1)
      (flat (core Z.X false Z.r) (seated (M := rom Q R) (Leak := Leak) Z.X.one (seatIn a₀ i₀ A) true i₀ b now τ (m, .idle, .fail e)) d >>= fun x =>
        flat Z.under (drive o i₀ broken now (15 - i) x.1.1.head?) ((Function.update s₀ o x.1.2.1, x.1.2.2), x.2))
      (pure (((.error e : Except Client.Err (List Bytes)), z', τ'), d')) := by
    subst ex
    rw [flat_seated (by intro _ e; cases e), cut_of (Visits.rust_fail x) rfl, Visits.rust_fail, pure_bind]
    have : drive (M := rom Q R) o i₀ broken now (15 - i) (some (.Fail x)) = pure (some (.Fail x)) := by cases 15 - i <;> rfl
    simp only [List.head?_cons, this, Ind.flat_pure', put_put]
    exact .pure ⟨_, _, _, rfl, rfl, t, zk, x, rfl, rfl⟩
  by_cases br : broken = some (i + 1)
  · simp only [if_pos br, Option.isSome_some, if_true, Ind.flat_pure', pure_bind, Notes.keep]
    exact stop (x := .Oprf 0#u8) rfl ss z zk _
  simp only [if_neg br, Option.isSome_none, Bool.false_eq_true, if_false, Ind.flat_map, Ind.flat_bind, bind_map_left, Notes.keep]
  erw [Ind.flat_call, Ind.flat_call]
  rw [ext.2.1, show bytesV tag.val = p.ext from ext.1]
  refine (core_start (fun r => by rw [ss.core.1, ss.core.2.1]; exact lk r) ss.core.2.2 _ _ _).bind ?_
  rintro ⟨r, d⟩ ⟨_, d'⟩ ⟨rfl, k₁, k₂, k₃⟩
  have s' : Sessions σ { σ₂ with starts := σ₂.starts + 1, reqs := Function.update σ₂.reqs σ₂.starts (r.2.getD []) } σ'
      { σ₂' with starts := σ₂'.starts + 1 } c d c' d' :=
    ⟨ss.left, ⟨ss.right.1, congrArg (· + 1) ss.right.2⟩, k₁.trans ss.core.1, k₂.trans ss.core.2.1, k₃⟩
  dsimp only
  rcases blind_event r.2 with e | e <;> rw [e]
  · exact stop (x := .Oprf 0#u8) rfl s' z zk _
  generalize r.2.getD [] = q at s' ⊢
  simp only [Client.step, Client.Event.toBytes, kd]
  by_cases lq : q.length ≤ Z.k.maxRequest
  swap
  · simp only [if_neg lq]; exact stop (x := .Malformed) rfl s' z zk _
  have rq : Client.request cc p' k q = Client.request cc p k q := by simp only [Client.request, ext.2.1]
  have fl' : (rs ++ [Client.request cc p k q]).flatten.length ≤ (i + 1) * 2 ^ 19 := by
    have := length_vecVar_le q
    have := ext.2.2.1
    simp only [List.flatten_append, List.length_append, List.flatten_singleton, Client.request, Request.enc, length_be, List.length_singleton]
    omega
  simp only [if_pos lq, Client.orStop, Client.blinded, rq, List.length_append, ln, List.length_singleton, ss.right.2, Nat.add_sub_cancel, kd]
  rw [ss.right.2] at s'
  rcases n with _ | n
  · rw [if_neg (by omega)]
    generalize rs ++ [Client.request cc p k q] = rs' at fl'
    obtain ⟨u, hu⟩ := ex_vec (x := p.url) (ext.2.2.2.trans (by norm_num))
    obtain ⟨bd, hb⟩ := ex_vec (x := if 1 < cc.count then encRequests rs' else rs'.headD []) (by
      have := length_vecVar_le rs'.flatten
      have : (rs'.headD []).length ≤ rs'.flatten.length := by cases rs' <;> simp
      have := Nat.mul_le_mul_right (2 ^ 19) (show i + 1 ≤ 16 by omega)
      unfold encRequests; split <;> omega)
    obtain ⟨nn, hn⟩ := ex_usize (n := cc.count * (Z.k.response + 3) + 8) (by
      have := Nat.mul_le_mul cn (Nat.add_le_add_right kb.2 3); omega)
    obtain ⟨ff, hf⟩ : ∃ x : U8, x.val = cc.form := by
      unfold Client.Config.form; split_ifs; exacts [⟨2#u8, rfl⟩, ⟨1#u8, rfl⟩, ⟨0#u8, rfl⟩]
    have rp : rust (.post p.url cc.form (if 1 < cc.count then encRequests rs' else rs'.headD []) (cc.count * (Z.k.response + 3) + 8)) =
        .Post u ff bd nn := by rw [← hu, ← hb, ← hn, ← hf]; exact Visits.rust_of rfl
    have dv (x) (h : inward x = false) : drive (M := rom Q R) o i₀ broken now (15 - i) (some x) = pure (some x) := by
      cases 15 - i <;> simp [drive, h]
    rw [flat_seated (by intro _ e; cases e), pure_bind]
    by_cases sl : stale
    · rw [cut_stale (st.2 sl) rp rfl, Visits.rust_network]
      simp only [List.head?_cons, dv _ (rfl : inward (.Fail .Network) = false), Ind.flat_pure', put_put, blinds]
      exact .pure ⟨_, _, _, rfl, rfl, s', zk, fun _ => rfl, fun x => (x sl).elim⟩
    · rw [show Visits.cut _ now _ = _ from if_neg fun x => sl (st.1 x.1), landed_of rp rfl, rp]
      simp only [List.head?_cons, dv _ (rfl : inward (.Post u ff bd nn) = false), Ind.flat_pure', put_put, blinds]
      exact .pure ⟨_, _, _, rfl, rfl, s', zk, fun x => (sl x).elim, fun _ => ⟨_, _, u, ff, bd, nn, rfl, rfl, rfl, hu, hf, hb, kd ▸ hn, rfl, rfl,
        rfl, rfl, rfl⟩⟩
  · rw [if_pos (by omega), flat_seated (by intro _ e; cases e), pure_bind, cut_of (rb _) rfl, landed_of (rb _) rfl, rb]
    have := ih n (by omega) (i + 1) _ { z with opened := z.opened ++ [σ₂.starts] } m now.val _ _ _ _ (by omega) s' ?_ ?_ (by simp [ln]) fl' zk
    · simpa only [List.head?_cons, put_put, hollow, writes, List.map_append, List.map_const', ln, List.map_cons, List.map_nil,
        ← List.replicate_succ', show 16 - (i + 1) = 15 - i by omega, ss.right.2] using this
    · simp only [List.map_append, List.map_cons, List.map_nil, Function.update_self, ← hr]
      congr 1
      exact List.map_congr_left fun j hj => by rw [Function.update_of_ne (lt j hj).ne]
    · exact List.forall_mem_append.2 ⟨fun j hj => (lt j hj).trans (Nat.lt_succ_self _), by simp⟩

theorem give_eq {w : Hall Λ} {h} {cl : Clerk} {ev fault broken now} {a : ℕ → Whole} {σ c b}
    (hb : ((a cl.owner).seats true (3 * h + cl.shelf)).busy = some b) (n₁ : ∀ p o y, b.pos ≠ .list p o y) (n₂ : ∀ p k, b.pos ≠ .keySwap p k) :
    flat Z.under (give Z.P w h cl ev fault broken now) ((a, σ), c) = (fun o =>
      let k := o.1.elim { cl with stage := .idle } fun x => cl.plan x (((o.2.1.1 cl.owner).seats true (3 * h + cl.shelf)).busy.any (·.drawn)) now.val
      let y := o.1.bind fun _ => k.emit now
      ((y, w.set h { k with dead := y.isNone }), o.2)) <$>
      flat Z.under (send cl.owner (.step true (3 * h + cl.shelf) ev fault now) >>= drive cl.owner (3 * h + cl.shelf) broken now 17) ((a, σ), c) := by
  simp only [give, Ind.flat_bind, under_whole, pure_bind, hb, Option.map_some, map_eq_pure_bind, bind_assoc]
  congr 1; funext x; congr 1; funext ⟨y, ⟨s, τ⟩, d⟩
  simp only [under_whole, pure_bind, Ind.flat_pure']
  generalize b.pos = p at n₁ n₂
  cases p <;> first | exact (n₁ _ _ _ rfl).elim | exact (n₂ _ _ rfl).elim | rfl

theorem CountOk.raise {t n dir cnt u} (h : CountOk Z t n dir cnt) (er : era Z.P t = u / Z.P) (h₄ : counted Z (era Z.P t) cnt < marks Z t dir)
    (h₅ : marks Z t dir ≤ n) (ok : Rec.TimesOk (Client.recent (times cnt) u ++ [u])) :
    CountOk Z t n dir (L.writeTimes (Client.recent (times cnt) u ++ [u])) := by
  obtain ⟨x, y⟩ := recent_count Z.day (n := u) (er ▸ h.2.2.1)
  have q (m) : counted Z m (L.writeTimes (Client.recent (times cnt) u ++ [u])) ≤ counted Z m cnt + if era Z.P t = m then 1 else 0 := by
    have := x m
    simp only [counted, times_enc ok, List.countP_append, List.countP_singleton, decide_eq_true_eq, er]; omega
  refine ⟨by erw [Rec.readTimes_enc ok]; rfl, Rec.length_encTimes ok, ?_, fun m => ?_, ?_⟩
  · rw [times_enc ok, er]; exact List.forall_mem_append.2 ⟨fun u m => (y u m).1, by simp⟩
  · have := q m
    have := h.2.2.2.1 m
    split at * <;> [(subst m; omega); omega]
  · have := q (era Z.P t); rw [if_pos rfl] at this; omega

theorem goes_raise : Goes .raise := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨a, σ⟩, c⟩ ⟨⟨s, σ', zs⟩, c'⟩ h r j cm - K hj hc hp g ad tm
  obtain ⟨cl, now, hk, ow, -, ha, se, rc, -, t, bz, ⟨oj, op, sg, lv, -⟩, ⟨nv, rd, -⟩, go⟩ := K.refill hj hc hp rfl g ad tm
  refine go ?_
  clear go
  obtain ⟨b, hb, bg, td, fr, d⟩ := bz.doing (by rw [hp]; decide)
  obtain ⟨dr, on⟩ := fr (by rw [hp]; decide)
  simp only [Doing, hp] at d
  obtain ⟨k, zk, old, ⟨p₁, p₂, p₃⟩, rm, -, room, ak, eo⟩ := d
  have hd := (t.holds.1 op (by rw [hp]; decide)).2 (by rw [Holding, hp]; decide)
  have er : era Z.P w.now.1 = cl.began / Z.P := bz.era (Nat.le_of_lt_succ cm.2.lead.isLt) oj lv
  rw [← ow] at ha rc hb rm eo
  obtain rfl := eo lv
  have rt := times_of rc.count.1
  have f : filled (cfgV (completed cm.1)) σ b ((a cl.owner).no, true, 3 * h + cl.shelf) = b.pos := by simp [filled, p₁]
  have ph : j.phase ∈ [Phase.fetch, .count, .raise, .post, .barred, .tally, .refund] := by rw [hp]; decide
  have b₁ : cl.began = j.began + cm.2.lead := bz.began.1
  have b₂ : j.began ≤ w.now.1 + 300 := bz.began.2
  have la := bz.last
  rw [if_pos hp] at la
  simp only [life, oj, if_true] at tm
  by_cases lt : (zs h).asked + 300 < w.now.1 + r.jitter
  · simp only [answer, if_pos (show cl.last < now.val by omega), refill, if_pos lt, Ind.flat_pure']
    have := K.held (p' := .idle) (fault := r.fault) (b := bit Z.P cm.2 j w.now.1 r.jitter) (todo := cl.todo) (last := cl.last) (z' := zs h)
      (Nat.le_add_right _ 18) hj hc hk ph lv K.sessions (fun _ _ => rfl) rc.count fun x => (x rfl).elim
    rw [← t.same.2.2.2.2, Function.update_eq_self] at this
    exact .pure ⟨rfl, by simp only [ite_self, reduceCtorEq, if_false]; exact this⟩
  have l64 : cl.began < 2 ^ 64 := bg ▸ b.began.bv.isLt
  have ok : Rec.TimesOk (Client.recent (times (a cl.owner).count) cl.began ++ [cl.began]) :=
    ⟨by have := se.ok.failures; simp only [List.length_append, List.length_singleton]; omega,
      List.forall_mem_append.2 ⟨recent_lt (Rec.readTimes_ok rt) l64, by simpa using l64⟩⟩
  have rs := rust_sw3 (small_of rt) (small_enc ok)
  have ct := CountOk.raise (t := w.now.1) rc.count er (rm lv) (by simpa only [env] using marks_le rc) ok
  simp only [answer, if_neg (show ¬ cl.last < now.val by omega), sg, stageOf, td, p₂, rs, if_true, refill, if_neg lt]
  have lk : b.drawn = false → now.val ≤ b.asked + 300 := fun _ => by omega
  rcases e : r.fault with _ | fl
  swap
  · have st := one_swap (Z := Z) (c := c) (ev := r.ev) (fault := some fl) ha hb rd p₂ p₃ f (small_of rt) (small_enc ok) lk
      (y := (_, .idle, .fail .store)) (by rw [p₁]; rfl) nofun
    rw [cut_of Visits.rust_store rfl, Visits.rust_store] at st
    rw [give_plain st rfl hb (by simp [p₁]) (by simp [p₁])]
    refine .pure (K.ending hp hj hc hk t.shelf op hd ph lv K.sessions ?_ ⟨rfl, rfl⟩ ⟨fun _ => rfl, rfl, .inr ⟨_, rfl⟩⟩)
    split
    exacts [rc.count, ct]
  have bb := Visits.batch_bound se.ok
  obtain ⟨nn, hn⟩ := ex_usize (n := 32 * Visits.batch (cfgV (completed cm.1))) (by omega)
  have rr : rust (.random (Visits.batch (cfgV (completed cm.1)))) = .Random nn := Visits.rust_of (congrArg Client.BAction.random hn.symm)
  generalize hP : ({ Client.plan (cfgV (completed cm.1)) 1 j.cell cl.began with key := (zs h).key, url := (zs h).url } : Client.Plan) = p at p₁
  have st := one_swap (Z := Z) (c := c) (ev := r.ev) (fault := none) ha hb rd p₂ p₃ f (small_of rt) (small_enc ok) lk
    (y := (_, .nonces p k, .random (Visits.batch (cfgV (completed cm.1))))) (by rw [p₁]; rfl) nofun
  rw [cut_of rr rfl, landed_of rr rfl, rr] at st
  rw [give_eq hb (by simp [p₁]) (by simp [p₁]), Ind.flat_bind, under_send, st]
  simp only [map_pure, pure_bind, List.head?_cons, drive, inward, if_true, Engine.draws, and_true, Ind.flat_bind, under_send, Function.update_self,
    Function.update_idem, bind_map_left, reduceCtorEq, if_false, Option.isSome_none, Bool.false_eq_true, Nat.sub_self]
  rw [one_step (a := seatIn { a cl.owner with
    count := L.writeTimes (Client.recent (times (a cl.owner).count) cl.began ++ [cl.began]) } _ _) ha (by simp only [put_at]; rfl) rd (by simp [Late, counts])]
  simp only [put_at, filled, hollow, Ind.perform, Ind.flat_pure', pure_bind, asks, Bool.or_true, Notes.keep, writes]
  by_cases br : r.broken = some 0
  · simp only [if_pos br, Option.isSome_some, if_true, Ind.flat_pure']
    rw [show Client.step _ _ (.nonces p k) (Ind.plain failed) = (_, .refundRead p.now (.fail (.oprf 0)) 0, .read 3) from rfl,
      flat_seated (by intro _ e; cases e), cut_of rust3 rfl, landed_of rust3 rfl, rust3]
    simp only [pure_bind, List.head?_cons, drive, inward, Bool.false_eq_true, if_false, Ind.flat_pure', map_pure, put_put, Option.elim_some,
      Option.bind_some, Function.update_self, put_at, Option.any_some]
    have := fun g => K.passing (p' := .tally) (fault := none) (b := bit Z.P cm.2 j w.now.1 r.jitter) (now := now) (g := g)
      (m := ((a cl.owner).seats true (3 * h + cl.shelf)).mem) (z := { zs h with result := .fail (.oprf 0) })
      (y := { b with pos := .refundRead p.now (.fail (.oprf 0)) 0, todo := _, swap := none, asked := now.val, drawn := true })
      hp hj hc hk t.shelf op ph lv K.sessions ct ⟨rfl, rfl⟩ (by decide) (by rw [hp]; decide) (.inl rfl) rfl bg
      ⟨.fail (.oprf 0), ⟨.Oprf 0#u8, rfl⟩, rfl, ⟨by rw [← hP]; rfl, rust3.symm, rfl⟩, rfl⟩
    exact .pure ⟨(this True).1, (this _).2.2⟩
  have cx : p.ext.length ≤ 256 := by
    have cl := bz.cell (by rw [oj]; decide)
    rw [← se.cells.1] at cl
    have := (se.ok.cells.2 _ (List.getElem_mem cl)).2
    simp only [← hP, Client.plan, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem cl, Option.getD_some]
    split at this
    exacts [this.length.2, by simp [this]]
  obtain ⟨tag, tg⟩ := ex_vec (x := p.ext) (cx.trans (by norm_num))
  have rb (xs) : rust (.blind xs p.ext) = .Blind (.new _) tag := tg ▸ Visits.rust_of rfl
  have cp := Visits.count_pos se.ok
  have lp := blind_loop (Z := Z) (s₀ := a) (a₀ := { a cl.owner with
      count := L.writeTimes (Client.recent (times (a cl.owner).count) cl.began ++ [cl.began]) }) (o := cl.owner) (i₀ := 3 * h + cl.shelf)
    (broken := r.broken) (p := p) (p' := Client.plan (cfgV (completed cm.1)) 1 j.cell j.began) (k := k) (z₀ := zs h) (began := b.began)
    (stale := j.began + 3000 < w.now.1 + r.jitter) ha se.ok se.kind rd ⟨tg, by rw [← hP]; rfl, cx, by
      rw [← hP]; exact (bz.key (by rw [hp]; decide)).1⟩ (by unfold Stale; omega) K.glob.core.2.2
    ((cfgV (completed cm.1)).count - 1) 0 [] (zs h) ((a cl.owner).seats true (3 * h + cl.shelf)).mem now.val σ σ' c c'
    ((Nat.zero_add _).trans (Nat.sub_add_cancel cp)) K.sessions
    (by rw [bz.none (by rw [hp]; decide)]; rfl) (by rw [bz.none (by rw [hp]; decide)]; nofun) rfl le_rfl ⟨rfl, rfl⟩
  dsimp only at lp
  rw [Nat.sub_add_cancel cp, bz.none (by rw [hp]; decide)] at lp
  simp only [if_neg br, Option.isSome_none, Bool.false_eq_true, if_false, hn, Nat.mul_div_cancel_left _ (show 0 < 32 by decide), Client.step,
    List.length_replicate, zk, Option.getD_some, Ind.flat_map]
  rw [if_pos (by rfl), flat_seated (by intro _ e; cases e), cut_of (rb _) rfl, landed_of (rb _) rfl, rb]
  simp only [pure_bind, List.head?_cons, put_put, on, hollow, writes, List.map_nil]
  by_cases sl : j.began + 3000 < w.now.1 + r.jitter <;> simp only [sl, if_true, if_false] <;> refine .map (lp.mono ?_)
  all_goals
    rintro ⟨_, _, d⟩ ⟨⟨y, z, τ⟩, d'⟩ ⟨act, seat, σ₃, rfl, rfl, ss, zz, md⟩
    dsimp only at ss zz md
    simp only [Option.elim_some, Option.bind_some, Function.update_self, put_at]
    rcases y with x | rq
    · obtain ⟨x, rfl, rfl⟩ := md
      exact K.ending hp hj hc hk t.shelf op hd ph lv ss ct zz ⟨fun _ => rfl, rfl, .inr ⟨_, rfl⟩⟩
  · obtain rfl := md.1 sl
    exact K.ending (x := .Fail .Network) (y := .fail .network) hp hj hc hk t.shelf op hd ph lv ss ct zz ⟨fun _ => rfl, rfl, .inr ⟨_, rfl⟩⟩
  obtain ⟨m, y, u, ff, bd, n, rfl, rfl, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₀⟩ := md.2 sl
  have := fun g => K.passing (p' := .post) (fault := none) (b := bit Z.P cm.2 j w.now.1 r.jitter) (now := now) (g := g)
    (m := m) (z := z) (y := y) hp hj hc hk t.shelf op ph lv ss ct zz (by decide) (by rw [hp]; decide) (.inr (.inr ⟨_, _, _, _, e₁⟩)) e₉
    (e₀ ▸ bg) ⟨k, zz.1.trans zk, by rw [e₆, ← hP, zz.1, zz.2], by rw [e₁], e₇, e₈, e₉⟩
  refine ⟨(this True).1.trans ?_, (this _).2.2⟩
  rw [(this True).2.1 (by decide), e₁, passed, e₂, e₃, e₄, e₅, se.kind, ← hP]
  dsimp only
  rw [show cl.began + 3600 - now.val = j.began + 3600 - (w.now.1 + r.jitter) by omega]
  simp only [zz.2]

end Sylvanite.Tok.Desk
