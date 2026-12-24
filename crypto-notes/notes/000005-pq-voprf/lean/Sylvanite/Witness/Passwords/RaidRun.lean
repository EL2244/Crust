import Sylvanite.Witness.Passwords.HardenRun
import Sylvanite.Spec.Passwords.HardenRaid
/-! Honest calls in the raid, on any scheme whose calls work, with one request or two. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Model Recover Harden
variable [Channel]
variable {K St SK : Type} {W : Works K St SK} {kref : Bytes} {Mk : SK → Bytes → Prop} {z : Prop}

/-- Requests with their sessions. -/
abbrev Asks (St : Type) := List (Bytes × St)
def msgL (kref handle : Bytes) (L : Asks St) : Bytes :=
  handle ++ (BitVec.ofNat 8 kref.length :: kref) ++ ((L.map Prod.fst).map put32).flatten
/-- One or two requests for `x` under the key `k`. -/
structure AskedL (W : Works K St SK) (k : K) (t x : Bytes) (L : Asks St) : Prop where
  all : ∀ a ∈ L, Asked W a.2 k t x a.1
  len : L.length = 1 ∨ L.length = 2
def Answers (W : Works K St SK) (sk : SK) (t : Bytes) (L : Asks St) (rs : List Bytes) : Prop :=
  List.Forall₂ (fun a r => W.Resp sk t a.1 r ∧ r.length = W.shape.resp) L rs
def waits (W : Works K St SK) (L : Asks St) : List (Pending St) := L.map fun a => (a.2, W.shape.resp)
def asksOf (kref t : Bytes) (L : Asks St) : List Ask := (L.map Prod.fst).map (kref, t, ·)

variable (hk : kref.length < 256)

include hk in
theorem read_msgL {h : Bytes} {k t x} {L : Asks St} (e : h.length = 32) (a : AskedL W k t x L) :
    readMsg.all (msgL kref h L) = .ok (h, kref, L.map Prod.fst) := by
  rw [Parser.all_eq_ok, readMsg, msgL, List.append_assoc, Parser.bind_of_ok (take_append e _),
    Parser.bind_of_ok (field8_eq_ok.2 ⟨_, put8_eq_ok.2 ⟨hk, rfl⟩, rfl⟩),
    Parser.bind_of_ok (a := L.map Prod.fst) (r := []) (requests_eq_ok.2 ⟨fun q hq => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq; exact (a.all b hb).lt, (List.append_nil _).symm, by simpa using a.len⟩)]
  rfl

theorem charge_n {m n q id} (h : Small m q) (hm : m + n ≤ 10) :
    ∃ new, charge rates₀ (q id) n 0 = .ok new ∧ Small (m + n) (Function.update q id new) := by
  have := h id
  refine ⟨((q id).1 + n * 360000, (q id).2 + n * 8640000), ?_, fun i => ?_⟩
  · have e : ∀ b e old, old + n * e ≤ b * e → b * e ≤ 2 ^ 64 - 1 → Rate.charge ⟨b, e⟩ old n 0 = (old + n * e, 0) := by
      intro b e old h l
      simp only [Rate.charge, sat]
      generalize b * e = y at *
      generalize n * e = y' at *
      congr 1 <;> omega
    rw [charge, rates₀, e _ _ _ (by omega) (by omega), e _ _ _ (by omega) (by omega)]; rfl
  · have := h i
    by_cases e : i = id
    · subst e; rw [Function.update_self]; constructor <;> dsimp only <;> omega
    · rw [Function.update_of_ne e]; omega

theorem answers_ok {sk k t x} (hp : W.Pair k sk) (id : Bytes → Bytes) (L : Asks St) (a : ∀ b ∈ L, Asked W b.2 k t x b.1) (l) :
    OkL (Live' W kref Mk z) (answers (fun _ => none) t (L.map fun b => ((kref, sk), b.1, id b.1, W.shape.resp))) l
      fun o l' => ∃ rs, Answers W sk t L rs ∧ o.1 = some rs.flatten ∧ o.2.length = L.length ∧
        l' = (asksOf kref t L).reverse ++ l := by
  induction L generalizing l with
  | nil => exact .pure ⟨[], .nil, rfl, rfl, rfl⟩
  | cons b L ih =>
    simp only [List.map_cons, answers, Option.filter_none]
    refine OkL.bind (Φ := fun o l' => (Live' W kref Mk z) (.oprf (.evaluate sk t b.1)) o ∧
      l' = if o.isSome then (kref, t, b.1) :: l else l) (Always.query _ _ fun r hr => .pure _ ⟨r, rfl, hr, rfl⟩) ?_
    rintro r _ ⟨hr, rfl⟩
    obtain ⟨resp, rfl, h1, h2⟩ := hr ⟨b.2, k, x, hp, (a b (.head _)).sess⟩
    dsimp only
    rw [if_neg (by simp [h2]), map_eq_pure_bind]
    refine (ih (fun c hc => a c (.tail _ hc)) _).bind ?_
    rintro ⟨_, fr⟩ _ ⟨rs, h3, rfl, h4, rfl⟩
    exact .pure ⟨resp :: rs, .cons ⟨h1, h2⟩ h3, rfl, congrArg (· + 1) h4, by simp [asksOf]⟩

include hk in
theorem serve_ok {sk k m h x q l} {L : Asks St} (hp : W.Pair k sk) (sm : Small m q) (hm : m + 2 ≤ 10) (e : h.length = 32)
    (a : AskedL W k (tagOf h) x L) :
    OkL (Live' W kref Mk z) (Harden.serve (shOf W) [(kref, kref, sk)] (fun _ => none) rates₀ [] (msgL kref h L) 0 false q) l
      fun o l' => ∃ rs, Answers W sk (tagOf h) L rs ∧ o.1 = some rs.flatten ∧ Small (m + 2) o.2.2 ∧
        l' = (asksOf kref (tagOf h) L).reverse ++ l := by
  have B := live_base (z := z) W kref Mk
  have n2 : L.length ≤ 2 := by have := a.len; omega
  have n0 : 0 < L.length := by have := a.len; omega
  obtain ⟨new, c, sm'⟩ := charge_n (n := L.length) (id := hashF W.H 16 "quota" [tagOf h]) sm (by omega)
  have sp : ∀ b l, OkL (Live' W kref Mk z) (spend rates₀ (tagOf h) 0 false L.length b q) l fun r l' =>
      r = (if b then Function.update q (hashF W.H 16 "quota" [tagOf h]) new else q) ∧ l' = l :=
    fun b l => .step (B.hashL ..) (.step (.lift c) (.step (.check rfl) (.pure ⟨rfl, rfl⟩)))
  unfold Harden.serve
  refine .step (.lift (read_msgL hk e a)) (.step (.lift (tag_of e)) ?_)
  unfold evaluate
  refine .step (a := L.map fun b => ((kref, sk), b.1, hashF W.H num(digestBytes) "seen" [kref, tagOf h, b.1], W.shape.resp)) ?_ ?_
  · have := a.all
    clear sp c sm' n0 n2 a
    induction L with
    | nil => exact .pure ⟨rfl, rfl⟩
    | cons b L ih =>
      have ab := this b (.head _)
      simp only [List.map_cons, List.mapM_cons]
      exact .step (.step (.need (a := (kref, sk)) (by simp)) (.step (.need rfl) (.step (.check (by simp [ab.lo, ab.hi]))
        (.step (B.hashL ..) (.pure ⟨rfl, rfl⟩))))) (.step (ih fun c hc => this c (.tail _ hc)) (.pure ⟨rfl, rfl⟩))
  simp only [Option.filter_none, Option.isNone_none, List.countP_true, List.length_map, n0, if_true, Functor.discard,
    Functor.mapConst, Function.comp]
  refine .step (.step (sp _ _) (.pure ⟨rfl, rfl⟩)) ((answers_ok hp (fun y => hashF W.H num(digestBytes) "seen" [kref, tagOf h, y]) L a.all _).bind ?_)
  rintro ⟨_, fr⟩ _ ⟨rs, h1, rfl, h2, rfl⟩
  dsimp only at h2 ⊢
  rw [if_neg (by rintro rfl; simp at h2; omega), h2]
  exact .step (sp _ _) (.pure ⟨rs, h1, rfl, fun i => by have := sm' i; simp only [if_true]; omega, rfl⟩)

theorem finalize_ok {k sk t x} (hp : W.Pair k sk) {L : Asks St} {rs} (a : ∀ b ∈ L, Asked W b.2 k t x b.1)
    (r : Answers W sk t L rs) :
    Ok (Live W kref Mk) (finalize (waits W L) rs.flatten) (· = (L.map fun _ => W.F k t x, [])) := by
  induction r with
  | nil => exact .pure rfl
  | @cons b y L rs h _ ih =>
    simp only [waits, List.map_cons, finalize, List.flatten_cons]
    rw [List.take_left' h.2, List.drop_left' h.2]
    refine .step (.check (by simp [h.2])) ((Ok.call _).bind fun o ho => ?_)
    rw [ho trivial k sk t x b.1 hp (a b (.head _)).sess h.1]
    exact .step (.need rfl) (.step (ih fun c hc => a c (.tail _ hc)) (.pure rfl))

theorem rw_ok {k sk h x account} {r : Record} (hp : W.Pair k sk) {L : Asks St} {rs} (a : AskedL W k (tagOf h) x L)
    (hr : Answers W sk (tagOf h) L rs) :
    Ok (Live W kref Mk) (Waiting.rw ⟨account, x, tagOf h, r, waits W L⟩ rs.flatten)
      (· = rwF W.H W.hard r.stretch r.kref (tagOf h) x (W.F k (tagOf h) x)) := by
  refine .step (a := W.F k (tagOf h) x) (.step (finalize_ok hp a.all hr) ?_) ((live_base W kref Mk).rw ..)
  obtain _ | ⟨b, L⟩ := L
  · simpa using a.len
  exact .step (.need rfl) (.step (.check (by simp)) (.pure rfl))

include hk in
theorem start_okL (k account x) {r : Record} {n} (hn : n = 1 ∨ n = 2) (e : r.kref = kref) (h : r.handle.length = 32) :
    Ok (Live' W kref Mk z) (start (shOf W) (web₀ kref k) account x r n) fun o => ∃ L, AskedL W k (tagOf r.handle) x L ∧
      L.length = n ∧ o = (msgL kref r.handle L, ⟨account, x, tagOf r.handle, r, waits W L⟩) := by
  refine .step (.need (a := k) (by simp [web₀, e])) (.step (.lift (tag_of h))
    (.step (.lift (put8_eq_ok.2 ⟨e ▸ hk, rfl⟩)) ?_))
  rw [e]
  refine Ok.bind (Φ := fun l => ∃ L : Asks St, l = L.map (fun b => (put32 b.1, b.2, W.shape.resp)) ∧ L.length = n ∧
    ∀ b ∈ L, Asked W b.2 k (tagOf r.handle) x b.1) ?_ ?_
  · clear hn
    induction n with
    | zero => exact .pure ⟨[], rfl, rfl, by simp⟩
    | succ n ih =>
      rw [List.replicate_succ, List.mapM_cons]
      refine (ask_ok ..).bind ?_
      rintro _ ⟨req, st, rfl, a⟩
      refine ih.bind ?_
      rintro _ ⟨L, rfl, rfl, b⟩
      exact .pure ⟨(req, st) :: L, rfl, rfl, by simpa using ⟨a, fun c d hc => b _ hc⟩⟩
  · rintro _ ⟨L, rfl, rfl, a⟩
    exact .pure ⟨L, ⟨a, hn⟩, rfl, by simp [msgL, waits, Function.comp_def]⟩

/-! ### The calls of the game -/

/-- One key, of the service and of the web server, and room in the quota. -/
structure Ready (W : Works K St SK) (kref : Bytes) (sk : SK) (k : K) (m : ℕ) (s : Site K St SK) : Prop where
  secrets : s.secrets = [(kref, sk)]
  keys : s.keys = [(kref, k)]
  pair : W.Pair k sk
  small : Small m s.quota

theorem key_ok {b} {s : Site K St SK} (h₁ : s.secrets = []) (h₂ : s.keys = []) :
    Always (Live' W kref Mk z) (fun o => ∃ sk pk k, Mk sk pk ∧ W.Pair k sk ∧
      o = (some (pk, kref), { s with secrets := [(kref, sk)], keys := [(kref, k)] }))
      (Site.step (shOf W) rates₀ b .key s) := by
  refine .query _ _ ?_
  rintro _ ⟨sk, pk, rfl, m⟩
  refine .query _ _ fun r hr => ?_
  obtain ⟨k, rfl, p⟩ := hr sk m rfl
  exact .pure _ ⟨sk, pk, k, m, p, by rw [h₁, h₂]; rfl⟩

include hk in
theorem send_ok {s : Site K St SK} {sk k₀ k m h x} {L : Asks St} (R : Ready W kref sk k₀ m s) (hp : W.Pair k sk)
    (hm : m + 2 ≤ 10) (e : h.length = 32) (a : AskedL W k (tagOf h) x L) :
    Always (Live' W kref Mk z) (fun o => ∃ rs q c cl, Answers W sk (tagOf h) L rs ∧ Small (m + 2) q ∧
      o = (.ok rs.flatten, { s with
        asked := (asksOf kref (tagOf h) L).reverse ++ s.asked, calls := cl
        quota := q, cache := c })) (s.send (shOf W) rates₀ [] (msgL kref h L) net₀) := by
  unfold Site.send
  simp only [R.secrets, net₀, List.filterMap, List.getElem?_cons_zero, List.map, Bool.false_eq_true, if_false]
  refine Always.bind (serve_ok hk hp R.small hm e a) ?_
  rintro ⟨_, _⟩ ⟨⟨_, c, q⟩, rfl, rs, h1, rfl, h2, rfl⟩
  exact .pure _ ⟨rs, q, _, _, h1, h2, by rw [← R.secrets]; rfl⟩

include hk in
theorem begin_ok {P} {s : Site K St SK} {k first} {account x} {Φ : Record → Asks St → Kind → Prop} (ks : s.keys = [(kref, k)])
    (h : Ok P (first (web₀ kref k)) fun o => ∃ r L, r.kref = kref ∧ r.handle.length = 32 ∧ AskedL W k (tagOf r.handle) x L ∧
      Φ r L o.2.2 ∧ (o.1, o.2.1) = (msgL kref r.handle L, ⟨account, x, tagOf r.handle, r, waits W L⟩)) :
    Always P (fun o => ∃ r L kind, r.kref = kref ∧ r.handle.length = 32 ∧ AskedL W k (tagOf r.handle) x L ∧ Φ r L kind ∧
      o = (.ok (msgL kref r.handle L), { s with
        jobs := s.jobs ++ [some ⟨[], msgL kref r.handle L, ⟨account, x, tagOf r.handle, r, waits W L⟩, kind⟩]
        mine := asksOf kref (tagOf r.handle) L ++ s.mine
        exposed := if kind matches .named (some _) _ then (kref, tagOf r.handle) :: s.exposed else s.exposed }))
      (s.begin cfg₀ first) := by
  refine Always.bind (Ok.step (a := web₀ kref k) (.step (.check rfl) (.step (.need (by simp [ks, cfg₀])) (.pure rfl))) h) ?_
  rintro _ ⟨⟨m, p, kind⟩, rfl, r, L, e, l, a, f, h⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  refine .pure _ ⟨r, L, kind, e, l, a, f, ?_⟩
  simp only [read_msgL hk l a, Except.toOption, Option.map_some, Option.getD_some, e, asksOf, cfg₀]
  rcases kind with _ | ⟨_ | _, _⟩ | _ <;> rfl

include hk in
theorem enrol_ok {b} {s : Site K St SK} {k D w s₀ s₁} (ks : s.keys = [(kref, k)]) (hw : s.pw = some (D, w))
    (l₀ : s₀.length = 32) (l₁ : s₁.length = 32) :
    Always (Live' W kref Mk z) (fun o => ∃ h L, h.length = 32 ∧ AskedL W k (tagOf h) (hashF W.H num(digestBytes) "input" [w]) L ∧
      L.length = (if W.shape.verifiable then 1 else 2) ∧
      o = (.ok (msgL kref h L), { s with
        jobs := s.jobs ++ [some ⟨[], msgL kref h L, ⟨[], hashF W.H num(digestBytes) "input" [w], tagOf h,
          (web₀ kref k).blank h, waits W L⟩, .set (if b then s₁ else s₀)⟩]
        mine := asksOf kref (tagOf h) L ++ s.mine })) (Site.step (shOf W) rates₀ b (.enrol cfg₀ [] s₀ s₁) s) := by
  have B := live_base (z := z) W kref Mk
  refine (begin_ok hk (W := W) (account := []) (x := hashF W.H num(digestBytes) "input" [w]) ks
    (Φ := fun r L kind => r = (web₀ kref k).blank r.handle ∧ L.length = (if W.shape.verifiable then 1 else 2) ∧
      kind = .set (if b then s₁ else s₀)) ?_).mono ?_
  · refine .step (.check (by simp [l₀, l₁])) (.step (.need hw) (.map ?_))
    refine .step (.pure rfl) ((B.rand' 32).bind fun h lh => ?_)
    refine .step (a := if W.shape.verifiable then 1 else 2) (.step (.need rfl) (.pure rfl)) (.step (B.hash ..) ?_)
    refine (start_okL hk k [] _ (r := (web₀ kref k).blank h) (by split <;> simp) rfl lh).bind ?_
    rintro _ ⟨L, a, n, rfl⟩
    exact .pure ⟨_, L, rfl, lh, a, ⟨rfl, n, rfl⟩, rfl⟩
  · rintro _ ⟨r, L, _, -, l, a, ⟨e, n, rfl⟩, rfl⟩
    exact ⟨r.handle, L, l, a, n, by rw [← e]; rfl⟩

include hk in
theorem verify_okL (k account pw) {h e : Bytes} (lh : h.length = 32) (le : e.length = num(64 + digestBytes)) :
    Ok (Live' W kref Mk z) (verify (shOf W) (web₀ kref k) account pw (some (recOf kref h e))) fun o => ∃ L,
      AskedL W k (tagOf h) (hashF W.H num(digestBytes) "input" [pw]) L ∧ L.length = 1 ∧ o = (msgL kref h L,
        ⟨account, hashF W.H num(digestBytes) "input" [pw], tagOf h, ⟨kref, h, costs, e⟩, waits W L⟩, false) :=
  (verify_ok hk k account pw lh le).mono (by
    rintro _ ⟨req, st, a, rfl⟩
    exact ⟨[(req, st)], ⟨by simpa using a, .inl rfl⟩, rfl, by simp [msgL, msgOf, waits]⟩)

include hk in
/-- Delivery: the service answers, and the second step gets the responses. -/
theorem deliver_ok {P b} (hP : ∀ q r, P q r → Live' W kref Mk z q r) {s : Site K St SK} {sk k m j h x account r kind}
    {L : Asks St} {Ψ : Except Err Unit × Site K St SK → Prop} (R : Ready W kref sk k m s) (hm : m + 2 ≤ 10)
    (e : h.length = 32) (a : AskedL W k (tagOf h) x L)
    (hj : s.jobs[j]? = some (some ⟨[], msgL kref h L, ⟨account, x, tagOf h, r, waits W L⟩, kind⟩))
    (fin : ∀ rs q c cl, Answers W sk (tagOf h) L rs → Small (m + 2) q → Always P Ψ (Site.finish { s with
        asked := (asksOf kref (tagOf h) L).reverse ++ s.asked, calls := cl
        quota := q, cache := c, jobs := s.jobs.set j none }
        ⟨[], msgL kref h L, ⟨account, x, tagOf h, r, waits W L⟩, kind⟩ rs.flatten false)) :
    Always P (fun o => ∃ resp y, o.1 = .ok (resp, y) ∧ Ψ (y, o.2)) (Site.step (shOf W) rates₀ b (.deliver j net₀) s) := by
  simp only [Site.step, hj, Option.join_some, Option.elim_some]
  refine Always.bind (weaken (send_ok hk R R.pair hm e a) hP) ?_
  rintro _ ⟨rs, q, c, cl, h1, h2, rfl⟩
  exact Always.bind (fin rs q c cl h1 h2) fun o ho => .pure _ ⟨_, _, rfl, ho⟩

include hk in
theorem enrolled_ok {k sk h w secret} {L : Asks St} {rs} (hp : W.Pair k sk) (ls : secret.length = 32)
    (a : AskedL W k (tagOf h) (hashF W.H num(digestBytes) "input" [w]) L) (hr : Answers W sk (tagOf h) L rs) :
    Ok (Live W kref Mk) (enrolled ⟨[], hashF W.H num(digestBytes) "input" [w], tagOf h, (web₀ kref k).blank h, waits W L⟩ secret rs.flatten)
      fun y => ∃ n : Bytes, n.length = 32 ∧ y = recOf kref h (encloseF W.H (rwOf W kref k h w) (ctx []) secret n) := by
  refine .step (rw_ok hp a hr) (((live_base W kref Mk).enclose _ _ ls).bind ?_)
  rintro _ ⟨n, ln, rfl⟩
  refine (Ok.lift (a := _) ?_).mono (by rintro _ rfl; exact ⟨n, ln, rfl⟩)
  simp [Record.bytes, Web.blank, web₀, put8_eq_ok.2 ⟨hk, rfl⟩, recOf, rwOf, bind, Except.bind, pure, Except.pure]

theorem checked_ok {k sk h w e} {L : Asks St} {rs} (hp : W.Pair k sk)
    (a : AskedL W k (tagOf h) (hashF W.H num(digestBytes) "input" [w]) L) (hr : Answers W sk (tagOf h) L rs) :
    Always (Live W kref Mk) (· = (discloseF W.H (rwOf W kref k h w) (ctx []) e).map fun y => ⟨y, [], h, none⟩)
      (verified ⟨[], hashF W.H num(digestBytes) "input" [w], tagOf h, ⟨kref, h, costs, e⟩, waits W L⟩ false rs.flatten).run := by
  have := verified_ok (stale := false) (rw_ok (kref := kref) (Mk := Mk) (account := []) (r := ⟨kref, h, costs, e⟩) hp a hr)
  simp only [Bool.false_eq_true, if_false] at this
  rw [rwOf]
  exact this

end Sylvanite.Pw.Raid
