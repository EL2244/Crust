import Sylvanite.Proof.Math.Passwords.Thief
import Sylvanite.Witness.Passwords.HardenKit
/-! Honest exchanges in the thief's game, on any scheme whose calls work. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Recover
variable {K St SK : Type} (W : Works K St SK) (kref : Bytes) (Made : SK → Bytes → Prop)

/-- Key generation succeeds with the reference `kref`, its keys validate, and the other calls are as in `Works`;
Finalize only if `strict`. -/
def Live' (strict : Prop) : ∀ q : Call K St SK, q.Ans → Prop
  | .oprf .gen, r => ∃ sk pk, r = some (sk, pk, kref) ∧ Made sk pk
  | .oprf (.validate pk k'), r => ∀ sk, Made sk pk → k' = kref → ∃ k, r = some k ∧ W.Pair k sk
  | .oprf (.finalize st y), r => strict → W.Good (.oprf (.finalize st y)) r
  | q, r => W.Good q r
abbrev Live := Live' W kref Made True

abbrev shOf : Bytes → Option Shape := fun _ => some W.shape

theorem live_base {z} : Base (Live' W kref Made z) W.H W.hard := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- The library's limits. `net₀` has one live key, the time zero and an empty cache. -/
def rates₀ : Rate × Rate := (⟨10, 360000⟩, ⟨30, 8640000⟩)
def net₀ : Net := ⟨[0], 0, false, fun _ => false⟩
def costs : Stretch := ⟨2 ^ 16, 3, 4⟩
def cfg₀ : Cfg := ⟨[], 0, [], costs, List.replicate 32 0⟩
def Small (m : ℕ) (q : Quota) : Prop := ∀ id, (q id).1 ≤ 360000 * m ∧ (q id).2 ≤ 8640000 * m
def tagOf (handle : Bytes) : Bytes := 6 :: str "harden" ++ [0] ++ 32 :: handle
def msgOf (handle req : Bytes) : Bytes := handle ++ (BitVec.ofNat 8 kref.length :: kref) ++ put32 req

theorem tag_of {h : Bytes} (e : h.length = 32) : tag "harden" [] h = .ok (tagOf h) := by
  simp [tag, put8, e, tagOf, bind, Except.bind, pure, Except.pure]

theorem charge_one {b e old} (h : old + e ≤ b * e) (l : b * e ≤ 2 ^ 64 - 1) :
    Rate.charge ⟨b, e⟩ old 1 0 = (old + e, 0) := by
  simp only [Rate.charge, sat]
  generalize b * e = z at *
  congr 1 <;> omega

theorem charge_small {m q id} (h : Small m q) (hm : m < 10) :
    ∃ new, charge rates₀ (q id) 1 0 = .ok new ∧ Small (m + 1) (Function.update q id new) := by
  have := h id
  refine ⟨((q id).1 + 360000, (q id).2 + 8640000), ?_, fun i => ?_⟩
  · rw [charge, rates₀, charge_one (by omega) (by omega), charge_one (by omega) (by omega)]; rfl
  · have := h i
    by_cases e : i = id
    · subst e; rw [Function.update_self, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
      exact ⟨Nat.add_le_add_right this.1 _, Nat.add_le_add_right this.2 _⟩
    · rw [Function.update_of_ne e]; omega

variable {W kref Made} (hk : kref.length < 256) (hv : W.shape.verifiable = true)

include hk in
theorem read_msg {h req : Bytes} (e : h.length = 32) (l : req.length < 2 ^ 32) :
    readMsg.all (msgOf kref h req) = .ok (h, kref, [req]) := by
  rw [Parser.all_eq_ok, readMsg, msgOf, List.append_assoc, Parser.bind_of_ok (take_append e _),
    Parser.bind_of_ok (field8_eq_ok.2 ⟨_, put8_eq_ok.2 ⟨hk, rfl⟩, rfl⟩),
    Parser.bind_of_ok (a := [req]) (r := [])]
  · rfl
  · rw [requests, Parser.bind_of_ok (field32_eq_ok.2 ⟨l, (List.append_nil _).symm⟩)]; rfl

/-- The request that a session made. -/
structure Asked (W : Works K St SK) (st : St) (k : K) (t x req : Bytes) : Prop where
  sess : W.Sess st k t x req
  (lo : W.shape.minReq ≤ req.length) (hi : req.length ≤ W.shape.maxReq) (lt : req.length < 2 ^ 32)

include hk in
theorem send_ok {z} {s : Site K SK} {sk k₀ k m h req st x} (ks : s.keys = [(kref, sk, k₀)]) (hp : W.Pair k sk)
    (q : Small m s.quota) (hm : m < 10) (e : h.length = 32) (a : Asked W st k (tagOf h) x req) :
    Always (Live' W kref Made z) (fun o => ∃ resp q c, o = (.ok resp, { s with asked := (kref, tagOf h, req) :: s.asked, quota := q, cache := c }) ∧
      W.Resp sk (tagOf h) req resp ∧ resp.length = W.shape.resp ∧ Small (m + 1) q)
      (s.send (shOf W) rates₀ [] (msgOf kref h req) net₀ : Hon K St SK _) := by
  have B := live_base (z := z) W kref Made
  obtain ⟨new, c, sm⟩ := charge_small (id := hashF W.H 16 "quota" [tagOf h]) q hm
  have sp : ∀ b l, OkL (Live' W kref Made z) (spend rates₀ (tagOf h) 0 false 1 b s.quota) l fun r l' =>
      r = (if b then Function.update s.quota (hashF W.H 16 "quota" [tagOf h]) new else s.quota) ∧ l' = l :=
    fun b l => .step (B.hashL ..) (.step (.lift c) (.step (.check rfl) (.pure ⟨rfl, rfl⟩)))
  refine Always.bind (Φ := fun o => ∃ r, o.1 = .ok r ∧ ∃ resp, r.1 = some resp ∧ W.Resp sk (tagOf h) req resp ∧
    resp.length = W.shape.resp ∧ Small (m + 1) r.2.2 ∧ o.2 = (kref, tagOf h, req) :: s.asked) ?_ ?_
  · change OkL (Live' W kref Made z) (serve ..) s.asked fun r l => ∃ resp, r.1 = some resp ∧ W.Resp sk (tagOf h) req resp ∧
      resp.length = W.shape.resp ∧ Small (m + 1) r.2.2 ∧ l = (kref, tagOf h, req) :: s.asked
    unfold serve
    refine OkL.step (.lift (read_msg hk e a.lt)) ?_
    refine OkL.step (.lift (tag_of e)) ?_
    simp only [evaluate, ks, net₀, List.map, List.filterMap, List.mapM_cons, List.mapM_nil, List.getElem?_cons_zero]
    refine .step (.step (.step (.need (a := (kref, sk)) (by simp)) (.step (.need rfl) (.step (.check (by simp [a.lo, a.hi]))
      (.step (B.hashL ..) (.pure ⟨rfl, rfl⟩))))) (.step (.pure ⟨rfl, rfl⟩) (.pure ⟨rfl, rfl⟩))) ?_
    simp only [answers, Bool.false_eq_true, if_false, Option.filter_none, List.countP_cons, List.countP_nil,
      Option.isNone_none, if_true, Nat.zero_add, Nat.lt_one_iff, Functor.discard, Functor.mapConst, Function.comp,
      map_eq_pure_bind]
    refine .step (.step (sp _ _) (.pure ⟨rfl, rfl⟩)) ?_
    refine OkL.bind (Φ := fun o l => ∃ resp, o = (some resp, [(hashF W.H num(digestBytes) "seen" [kref, tagOf h, req], resp)]) ∧
      W.Resp sk (tagOf h) req resp ∧ resp.length = W.shape.resp ∧ l = (kref, tagOf h, req) :: s.asked) ?_ ?_
    · refine OkL.bind (Φ := fun o l => (Live' W kref Made z) (.oprf (.evaluate sk (tagOf h) req)) o ∧
        l = if o.isSome then (kref, tagOf h, req) :: s.asked else s.asked)
        (Always.query _ _ fun r hr => .pure _ ⟨r, rfl, hr, rfl⟩) ?_
      rintro r _ ⟨hr, rfl⟩
      obtain ⟨resp, rfl, h1, h2⟩ := hr ⟨st, k, x, hp, a.sess⟩
      dsimp only
      rw [if_neg (by simp [h2])]
      exact .step (.pure ⟨rfl, rfl⟩) (.pure ⟨resp, by simp, h1, h2, rfl⟩)
    · rintro _ _ ⟨resp, rfl, h1, h2, rfl⟩
      exact .step (sp _ _) (.pure ⟨resp, rfl, h1, h2, sm, rfl⟩)
  · rintro ⟨_, _⟩ ⟨⟨_, c, q⟩, rfl, resp, rfl, h1, h2, h3, rfl⟩
    exact .pure _ ⟨resp, q, _, rfl, h1, h2, h3⟩

theorem ask_ok {z} (k t x) : Ok (Live' W kref Made z) (ask (shOf W) (kref, k) t x) fun o =>
    ∃ req st, o = (put32 req, st, W.shape.resp) ∧ Asked W st k t x req := by
  unfold ask
  refine .step (.need rfl) ((Ok.call _).bind ?_)
  rintro _ ⟨req, st, rfl, h⟩
  refine .step (a := (req, st)) (.need rfl) ?_
  refine Ok.step (.check (decide_eq_true h.2.2.2)) (Ok.pure ?_)
  exact ⟨req, st, rfl, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem agree_ok {k sk st t x req resp} (hp : W.Pair k sk) (a : Asked W st k t x req) (r : W.Resp sk t req resp)
    (l : resp.length = W.shape.resp) : Ok (Live W kref Made) (agree [(st, W.shape.resp)] resp) (· = W.F k t x) := by
  refine .step (a := ([W.F k t x], [])) ?_ (.step (.need rfl) (.step (.check (by simp)) (.pure rfl)))
  refine .step (.check (by simp [l])) ((Ok.call _).bind fun y hy => ?_)
  rw [← l, List.take_length] at hy
  rw [hy trivial k sk t x req hp a.sess r, ← l, List.drop_length]
  exact .step (.need rfl) (.step (.pure rfl) (.pure rfl))

/-- The web server of `cfg₀`. -/
def web₀ (kref : Bytes) (k : K) : Web K := ⟨[], (kref, k), [], costs, List.replicate 32 0⟩

include hk in
theorem start_ok {z} (k account x) {r : Record} (e : r.kref = kref) (h : r.handle.length = 32) :
    Ok (Live' W kref Made z) (start (shOf W) (web₀ kref k) account x r 1) fun o => ∃ req st, Asked W st k (tagOf r.handle) x req ∧
      o = (msgOf kref r.handle req, ⟨account, x, tagOf r.handle, r, [(st, W.shape.resp)]⟩) := by
  refine .step (.need (a := k) (by simp [web₀, e])) (.step (.lift (tag_of h))
    (.step (.lift (put8_eq_ok.2 ⟨e ▸ hk, rfl⟩)) ?_))
  simp only [List.replicate, List.mapM_cons, List.mapM_nil, e]
  refine Ok.bind (Φ := fun l => ∃ req st, l = [(put32 req, st, W.shape.resp)] ∧ Asked W st k (tagOf r.handle) x req)
    ((ask_ok ..).bind ?_) ?_
  · rintro _ ⟨req, st, rfl, a⟩
    exact .step (.pure rfl) (.pure ⟨req, st, rfl, a⟩)
  · rintro _ ⟨req, st, rfl, a⟩
    exact .pure ⟨req, st, a, by simp [msgOf]⟩

/-- One exchange. -/
theorem exchange_gen {z β γ P} (hP : ∀ q r, P q r → Live' W kref Made z q r) (hk : kref.length < 256) {s : Site K SK} {sk k m ex account x} {first second} {Φ : Record → β → Prop}
    {Ψ : Record → β → Except Err γ → Prop}
    (ks : s.keys = [(kref, sk, k)]) (hp : W.Pair k sk) (q : Small m s.quota) (hm : m < 10)
    (h₁ : Ok P (first (web₀ kref k)) fun o => ∃ r req st, r.kref = kref ∧ r.handle.length = 32 ∧ Φ r o.2.2 ∧
      Asked W st k (tagOf r.handle) x req ∧
      (o.1, o.2.1) = (msgOf kref r.handle req, ⟨account, x, tagOf r.handle, r, [(st, W.shape.resp)]⟩))
    (h₂ : ∀ r b st req resp, r.kref = kref → r.handle.length = 32 → Φ r b → Asked W st k (tagOf r.handle) x req →
      W.Resp sk (tagOf r.handle) req resp → resp.length = W.shape.resp → Always P (Ψ r b)
        (second ⟨account, x, tagOf r.handle, r, [(st, W.shape.resp)]⟩ b resp).run) :
    Always P (fun o => ∃ r b req resp res q c, Φ r b ∧ Ψ r b res ∧ Small (m + 1) q ∧ r.handle.length = 32 ∧
      o = (.ok (msgOf kref r.handle req, .ok (resp, res)), { s with
        mine := (kref, tagOf r.handle, req) :: s.mine, asked := (kref, tagOf r.handle, req) :: s.asked
        exposed := if ex then (kref, tagOf r.handle) :: s.exposed else s.exposed, quota := q, cache := c }))
      (s.exchange (shOf W) rates₀ cfg₀ net₀ ex first second : Hon K St SK (Seen γ × _)) := by
  refine Always.bind (Ok.step (a := web₀ kref k) (.step (.check rfl) (.step (.need (by simp [ks, cfg₀])) (.pure rfl))) h₁) ?_
  rintro _ ⟨⟨m', p', b⟩, rfl, r, req, st, e, l, f, a, h⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  simp only [read_msg hk l a.lt, Except.toOption, Option.map_some, Option.getD_some, List.map, List.cons_append,
    List.nil_append, e]
  refine Always.bind (weaken (send_ok hk (by exact ks) hp (by exact q) hm l a) hP) ?_
  rintro _ ⟨resp, q', c, rfl, h1, h2, h3⟩
  refine Always.bind (h₂ r b st req resp e l f a h1 h2) fun res hr => ?_
  exact .pure _ ⟨r, b, req, resp, res, q', c, f, hr, h3, l, rfl⟩

include hk in
/-- One exchange: the second step gets rw of the key's function. -/
theorem exchange_ok {β γ} {s : Site K SK} {sk k m ex account x} {first second} {Φ : Record → β → Prop}
    {Ψ : Record → β → Except Err γ → Prop}
    (ks : s.keys = [(kref, sk, k)]) (hp : W.Pair k sk) (q : Small m s.quota) (hm : m < 10)
    (h₁ : Ok (Live W kref Made) (first (web₀ kref k)) fun o => ∃ r req st, r.kref = kref ∧ r.handle.length = 32 ∧ Φ r o.2.2 ∧
      Asked W st k (tagOf r.handle) x req ∧
      (o.1, o.2.1) = (msgOf kref r.handle req, ⟨account, x, tagOf r.handle, r, [(st, W.shape.resp)]⟩))
    (h₂ : ∀ r b sts resp, r.kref = kref → r.handle.length = 32 → Φ r b →
      Ok (Live W kref Made) (Waiting.rw ⟨account, x, tagOf r.handle, r, sts⟩ resp)
        (· = rwF W.H W.hard r.stretch kref (tagOf r.handle) x (W.F k (tagOf r.handle) x)) →
      Always (Live W kref Made) (Ψ r b) (second ⟨account, x, tagOf r.handle, r, sts⟩ b resp).run) :
    Always (Live W kref Made) (fun o => ∃ r b req resp res q c, Φ r b ∧ Ψ r b res ∧ Small (m + 1) q ∧ r.handle.length = 32 ∧
      o = (.ok (msgOf kref r.handle req, .ok (resp, res)), { s with
        mine := (kref, tagOf r.handle, req) :: s.mine, asked := (kref, tagOf r.handle, req) :: s.asked
        exposed := if ex then (kref, tagOf r.handle) :: s.exposed else s.exposed, quota := q, cache := c }))
      (s.exchange (shOf W) rates₀ cfg₀ net₀ ex first second : Hon K St SK (Seen γ × _)) :=
  exchange_gen (fun _ _ => id) hk ks hp q hm h₁ fun r b _ _ resp e l f a h1 h2 =>
    h₂ r b _ resp e l f (.step (agree_ok hp a h1 h2) (e ▸ (live_base W kref Made).rw ..))

def recOf (kref handle env : Bytes) : Bytes := 1 :: (BitVec.ofNat 8 kref.length :: kref) ++ handle ++ costs.bytes ++ env

include hk in
theorem read_rec {h e : Bytes} (lh : h.length = 32) (le : e.length = num(64 + digestBytes)) :
    Record.read.all (recOf kref h e) = .ok ⟨kref, h, costs, e⟩ := by
  rw [Parser.all_eq_ok, Record.read, recOf, List.cons_append, List.cons_append, List.cons_append,
    Parser.bind_of_ok (num_byte ..), if_neg (by decide), List.append_assoc, List.append_assoc]
  dsimp only
  rw [Parser.bind_of_ok (field8_eq_ok.2 ⟨_, put8_eq_ok.2 ⟨hk, rfl⟩, rfl⟩),
    Parser.bind_of_ok (take_append lh _), Parser.bind_of_ok (Stretch.read_eq_ok.2 ⟨by decide, rfl⟩),
    Parser.bind_of_ok (take_eq_ok.2 ⟨le, (List.append_nil _).symm⟩)]
  rfl

/-- rw of the password `pw` under the handle `h`, with the function of the key `k`. -/
def rwOf (W : Works K St SK) (kref : Bytes) (k : K) (h pw : Bytes) : Bytes :=
  rwF W.H W.hard costs kref (tagOf h) (hashF W.H num(digestBytes) "input" [pw]) (W.F k (tagOf h) (hashF W.H num(digestBytes) "input" [pw]))
abbrev ctx (account : Bytes) : List Bytes := [str "harden", account]

theorem key_ok {z} {s : Site K SK} {b} (ks : s.keys = []) :
    Always (Live' W kref Made z) (fun o => ∃ sk pk k, Made sk pk ∧ W.Pair k sk ∧ o = (some (pk, kref), { s with keys := [(kref, sk, k)] }))
      (Site.step (shOf W) rates₀ b .key s : Hon K St SK _) := by
  refine .query _ _ ?_
  rintro _ ⟨sk, pk, rfl, m⟩
  refine .query _ _ fun r hr => ?_
  obtain ⟨k, rfl, p⟩ := hr sk m rfl
  exact .pure _ ⟨sk, pk, k, m, p, by rw [ks]; rfl⟩

include hk hv in
theorem enrol_first {z} (k account pw secret) : Ok (Live' W kref Made z) (enrol (shOf W) (web₀ kref k) account pw (some secret))
    fun o => ∃ r req st, r.kref = kref ∧ r.handle.length = 32 ∧ (r.stretch = costs ∧ o.2.2 = secret) ∧
      Asked W st k (tagOf r.handle) (hashF W.H num(digestBytes) "input" [pw]) req ∧ (o.1, o.2.1) = (msgOf kref r.handle req,
        ⟨account, hashF W.H num(digestBytes) "input" [pw], tagOf r.handle, r, [(st, W.shape.resp)]⟩) := by
  have B := live_base (z := z) W kref Made
  refine .step (.pure rfl) ((B.rand' 32).bind fun h lh => ?_)
  refine .step (a := 1) (.step (.need rfl) (.pure (by simp [hv]))) (.step (B.hash ..) ?_)
  refine (start_ok hk k account _ (r := (web₀ kref k).blank h) rfl lh).bind ?_
  rintro _ ⟨req, st, a, rfl⟩
  exact .pure ⟨_, req, st, rfl, lh, ⟨rfl, rfl⟩, a, rfl⟩

include hk hv in
theorem enrol_ok {s : Site K SK} {b sk k m D pw account s₀ s₁ stolen} (ks : s.keys = [(kref, sk, k)]) (hp : W.Pair k sk)
    (q : Small m s.quota) (hm : m < 10) (hw : s.pw = some (D, pw)) (l₀ : s₀.length = 32) (l₁ : s₁.length = 32) :
    Always (Live W kref Made) (fun o => ∃ h nonce req resp q c, h.length = 32 ∧ nonce.length = 32 ∧ Small (m + 1) q ∧
      let r := recOf kref h (encloseF W.H (rwOf W kref k h pw) (ctx account) (if b then s₁ else s₀) nonce)
      o = (.ok (msgOf kref h req, .ok (resp, .ok (if stolen then some r else none))), { s with
        mine := (kref, tagOf h, req) :: s.mine, asked := (kref, tagOf h, req) :: s.asked
        exposed := if stolen then (kref, tagOf h) :: s.exposed else s.exposed, quota := q, cache := c
        made := s.made ++ [([], account, r, if b then s₁ else s₀)] }))
      (Site.step (shOf W) rates₀ b (.enrol cfg₀ account s₀ s₁ stolen net₀) s : Hon K St SK _) := by
  have B := live_base (z := True) W kref Made
  refine Always.bind (exchange_ok hk (x := hashF W.H num(digestBytes) "input" [pw]) (account := account)
    (Φ := fun r z => r.stretch = costs ∧ z = if b then s₁ else s₀)
    (Ψ := fun r z res => ∃ nonce : Bytes, nonce.length = 32 ∧ res = .ok ([], account, recOf kref r.handle
      (encloseF W.H (rwOf W kref k r.handle pw) (ctx account) z nonce), z)) ks hp q hm ?_ ?_) ?_
  · exact .step (.check (by simp [l₀, l₁])) (.step (.need hw) (enrol_first hk hv ..))
  · rintro r _ sts resp e l ⟨c, rfl⟩ h
    refine Always.mono (Ok.map (Ψ := fun y => ∃ nonce : Bytes, nonce.length = 32 ∧ y = ([], account, recOf kref r.handle
      (encloseF W.H (rwOf W kref k r.handle pw) (ctx account) (if b then s₁ else s₀) nonce), if b then s₁ else s₀))
      (.step h ((B.enclose _ _ (by cases b <;> assumption)).bind ?_))) (by rintro _ ⟨_, rfl, n, l, rfl⟩; exact ⟨n, l, rfl⟩)
    rintro _ ⟨n, ln, rfl⟩
    refine (Ok.lift (a := _) ?_).mono (by rintro _ rfl; exact ⟨n, ln, rfl⟩)
    simp [Record.bytes, e, c, put8_eq_ok.2 ⟨hk, rfl⟩, recOf, rwOf, bind, Except.bind, pure, Except.pure]
  · rintro _ ⟨r, _, req, resp, _, q, c, ⟨-, rfl⟩, ⟨n, ln, rfl⟩, sm, l, rfl⟩
    exact .pure _ ⟨r.handle, n, req, resp, q, c, l, ln, sm, by
      simp [Site.shown, Site.result, Except.map, Except.toOption]⟩

include hk in
theorem verify_ok {z} (k account pw) {h e : Bytes} (lh : h.length = 32) (le : e.length = num(64 + digestBytes)) :
    Ok (Live' W kref Made z) (verify (shOf W) (web₀ kref k) account pw (some (recOf kref h e))) fun o => ∃ req st,
      Asked W st k (tagOf h) (hashF W.H num(digestBytes) "input" [pw]) req ∧ o = (msgOf kref h req,
        ⟨account, hashF W.H num(digestBytes) "input" [pw], tagOf h, ⟨kref, h, costs, e⟩, [(st, W.shape.resp)]⟩, false) := by
  have B := live_base (z := z) W kref Made
  refine .step (B.hash ..) (.step (.lift (read_rec hk lh le)) (.step (B.hash ..) ?_))
  refine (start_ok hk k account _ (r := ⟨kref, h, costs, e⟩) rfl lh).bind ?_
  rintro _ ⟨req, st, a, rfl⟩
  exact .pure ⟨req, st, a, by simp [web₀]⟩

theorem verified_ok {z} {p : Waiting St} {stale resp rw} (h : Ok (Live' W kref Made z) (p.rw resp) (· = rw)) :
    Always (Live' W kref Made z) (· = (discloseF W.H rw (ctx p.account) p.record.envelope).map fun z =>
      ⟨z, p.account, p.record.handle, if stale then some p.x else none⟩) (verified p stale resp).run := by
  refine Always.bind h ?_
  rintro _ ⟨_, rfl, rfl⟩
  refine Always.bind ((live_base W kref Made).disclose ..) ?_
  rintro _ rfl
  cases discloseF W.H _ _ _ <;> exact .pure _ rfl

end Sylvanite.Pw.Harden
