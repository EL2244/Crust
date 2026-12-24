import Sylvanite.Witness.PwCrowdSearch
import Sylvanite.Spec.Passwords.YardOffline
/-! Offline search against the web server's machine: it wins within its count and is refused below it. -/
open ENNReal
namespace Sylvanite.Pw.Yard.Search
open Final hiding Always
open Final.Model Recover Harden Web Raid
open Sylvanite.Comp hiding pure
variable {Leak α : Type} {K St SK : Type} {P : ∀ q : Call K St SK, q.Ans → Prop}

theorem unfaulted {Φ : α → Prop} {p : Hon K St SK α} (h : Always P Φ p) :
    Always P (fun o => ∃ a, o = (some a, []) ∧ Φ a) (faulty p []) := by
  induction h with
  | pure a h => exact .pure _ ⟨a, rfl, h⟩
  | sample p _ _ ih => exact .sample p _ ih
  | query q k _ ih => rcases q with _ | _ | _ | _ <;> exact .query _ _ ih

theorem party_ok {Φ : α → Prop} {p : Party K St SK α} (h : Harden.Ok P p Φ) {d : Desk} (e : d.faults = []) :
    Always P (fun o => ∃ a, o = (.ok a, d) ∧ Φ a) (party p d) := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := d
  cases e
  refine Always.bind (unfaulted h) ?_
  rintro _ ⟨_, rfl, a, rfl, x⟩
  exact .pure _ ⟨a, rfl, x⟩

theorem via {β γ} {Φ : α → Prop} {Ψ : γ → Prop} {c : Hon K St SK α} {u : α → β} {g : β → Hon K St SK γ}
    (h : Always P Φ c) (k : ∀ a, Φ a → Always P Ψ (g (u a))) : Always P Ψ ((u <$> c) >>= g) :=
  Always.bind (Φ := fun b => ∃ a, Φ a ∧ b = u a) (h.bind fun a x => .pure _ ⟨a, x, rfl⟩) (by rintro _ ⟨a, x, rfl⟩; exact k a x)

def desk : Desk := { rate := ⟨1, 1⟩, now := 0, ledger := List.replicate 4 (some 0), get := .works, swap := .works, faults := [] }

variable [Channel] {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {f : Bytes → Block}
  {W : Works S.CK S.St S.SK} {kref : Bytes} {Mk : S.SK → Bytes → Prop}

abbrev Plan (S : Scheme Bytes H Leak) := Script S.CK S.St S.SK Op Op.Ans
def op (q : Op) : Plan S q.Ans := Script.op q

/-- Enrols the hidden password at the web server, and steals the record. -/
noncomputable def robbing : Plan S Bytes :=
  op .key >>= fun _ => op (.enrol cfg₀ desk [] none) >>= fun _ => op (.answer desk 0 (.service net₀) false) >>= fun _ =>
    op (.steal []) >>= fun r => pure (r.getD [])

/-- Steals the record and the key, tests `w₀` on its own, and names `w₁` if that fails. -/
noncomputable def searcher (φ : Bytes → Bytes → Bytes → Bytes) (D : PMF Bytes) (w₀ w₁ : Bytes) : Plan S Bytes :=
  op (.draw D) >>= fun _ => robbing >>= fun r => op (.corrupt 0) >>= fun e : Option Bytes =>
    (Script.own (Harden.opener (φ (e.getD [])) w₀ r)).run >>= fun o => pure (if o.toOption.isSome then w₀ else w₁)

/-- The state after the theft. -/
def Robbed (W : Works S.CK S.St S.SK) (kref : Bytes) (D : PMF Bytes) (w r : Bytes) (s : State S.CK S.St S.SK) : Prop :=
  ∃ sk ck c q cl A, ∃ hd nonce key : Bytes, W.Pair ck sk ∧ hd.length = 32 ∧ nonce.length = 32 ∧ key.length = 32 ∧
    r = recOf kref hd (encloseF W.H (rwOf W kref ck hd w) (ctx []) key nonce) ∧ s.first = none ∧ Harden.Small 2 q ∧ s.jobs = [none] ∧
    s.book = { secrets := [(kref, sk)], keys := [(kref, ck)], pw := some (D, w), cache := c, quota := q, calls := cl
               asked := List.reverse A, mine := A, stolen := [([], [], r)], exposed := [(kref, tagOf hd)] }

variable (h : Lives S hard f W kref Mk) (hr : W.shape.resp < 2 ^ 22)
include h hr

theorem robbing_runs {win : ∀ {K St SK}, α → State K St SK → Prop} {D w} (lw : w.length < 2 ^ 20) :
    Runs (yardOff (shOf W) rates₀ [] win) (Live W kref Mk) (Robbed W kref D w) robbing
      ({ book := { pw := some (D, w) } } : State S.CK S.St S.SK) := by
  have hk := h.short
  have B := live_base (z := True) W kref Mk
  refine .op (fun o => ∃ sk k, W.Pair k sk ∧
    o.2 = { book := { pw := some (D, w), secrets := [(kref, sk)], keys := [(kref, k)] } }) ?_ ?_
  · refine Always.bind (key_ok (b := false) (s := { pw := some (D, w) }) rfl rfl) ?_
    rintro _ ⟨sk, pk, k, -, p, rfl⟩
    exact .pure _ ⟨sk, k, p, rfl⟩
  rintro ⟨_, _⟩ ⟨sk, k, p, rfl⟩
  refine .op (fun o => ∃ hd key L, hd.length = 32 ∧ key.length = 32 ∧ AskedL W k (tagOf hd) (hashF W.H num(digestBytes) "input" [w]) L ∧
    o.2 = { book := { pw := some (D, w), secrets := [(kref, sk)], keys := [(kref, k)], mine := asksOf kref (tagOf hd) L }
            jobs := [some (.set ⟨[], hashF W.H num(digestBytes) "input" [w], tagOf hd, (web₀ kref k).blank hd, waits W L⟩ key none,
              ⟨msgL kref hd L, .sets, false⟩)] }) ?_ ?_
  · have e : Harden.Ok (Live W kref Mk) (enrol (shOf W) (web₀ kref k) [] w none) fun o => ∃ hd L, hd.length = 32 ∧ o.2.2.length = 32 ∧
        AskedL W k (tagOf hd) (hashF W.H num(digestBytes) "input" [w]) L ∧ (o.1, o.2.1) = (msgL kref hd L,
          ⟨[], hashF W.H num(digestBytes) "input" [w], tagOf hd, (web₀ kref k).blank hd, waits W L⟩) := by
      refine (B.rand' 32).bind fun key lk => (B.rand' 32).bind fun hd lh => ?_
      refine .step (a := if W.shape.verifiable then 1 else 2) (.step (.need rfl) (.pure rfl)) (.step (B.hash ..) ?_)
      refine (start_okL hk k [] _ (r := (web₀ kref k).blank hd) (by split <;> simp) rfl lh).bind ?_
      rintro _ ⟨L, a, -, rfl⟩
      exact .pure ⟨hd, L, lh, lk, a, rfl⟩
    have n : ¬ 2 ^ 20 ≤ w.length := by omega
    change Always _ _ (_ <$> (Account.begin (shOf W) (web₀ kref k) (.enrol [] w)).run _)
    refine Always.bind (Φ := fun o => ∃ hd key L, hd.length = 32 ∧ key.length = 32 ∧
      AskedL W k (tagOf hd) (hashF W.H num(digestBytes) "input" [w]) L ∧ o = (.ok (.send (msgL kref hd L) (.set ⟨[], hashF W.H num(digestBytes) "input" [w],
        tagOf hd, (web₀ kref k).blank hd, waits W L⟩ key none)), { desk with ledger := [some 0, some 0], written := [0] })) ?_ ?_
    · simp only [Account.begin, List.any, n]
      change Always _ _ (party (enrol (shOf W) (web₀ kref k) [] w none)
        { desk with ledger := [some 0, some 0], written := [0] } >>= _)
      refine (party_ok e rfl).bind ?_
      rintro _ ⟨⟨m, y, key⟩, rfl, hd, L, lh, lk, a, z⟩
      cases z
      exact .pure _ ⟨hd, key, L, lh, lk, a, rfl⟩
    rintro _ ⟨hd, key, L, lh, lk, a, rfl⟩
    refine .pure _ ⟨hd, key, L, lh, lk, a, ?_⟩
    simp only [read_msgL hk lh a]
    exact congrArg (fun x => ({ book := { pw := _, secrets := _, keys := _, mine := x }, jobs := _ } : State ..)) (List.append_nil _)
  rintro ⟨_, _⟩ ⟨hd, key, L, lh, lk, a, rfl⟩
  refine .op (fun o => ∃ c q cl, ∃ n : Bytes, n.length = 32 ∧ o.2.first = none ∧ Harden.Small 2 q ∧ o.2.jobs = [none] ∧ o.2.held [] = some false ∧
    o.2.records [] = some (recOf kref hd (encloseF W.H (rwOf W kref k hd w) (ctx []) key n)) ∧
    o.2.book = { secrets := [(kref, sk)], keys := [(kref, k)], pw := some (D, w), cache := c, quota := q, calls := cl
                 asked := (asksOf kref (tagOf hd) L).reverse, mine := asksOf kref (tagOf hd) L }) ?_ ?_
  · change Always _ _ ((_ <$> Raid.Site.send (shOf W) rates₀ _ [] (msgL kref hd L) net₀) >>= _)
    refine via (send_ok (z := True) hk (m := 0) ⟨rfl, rfl, p, fun _ => ⟨le_rfl, le_rfl⟩⟩ p (by decide) lh a) ?_
    rintro _ ⟨rs, q, c, cl, an, sm, rfl⟩
    have len : rs.flatten.length < 2 ^ 23 := by
      have := a.len
      rcases an with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp_all <;> omega
    have e := enrolled_ok (Mk := Mk) (w := w) hk p lk a an
    let r₀ : Bytes → Option Bytes := Function.update (fun _ => none) [] none
    let y (n) := recOf kref hd (encloseF W.H (rwOf W kref k hd w) (ctx []) key n)
    let d (n) : Desk := { desk with ledger := [], written := [1, 0], stored := true, records := Function.update r₀ [] (some (y n)) }
    have z : Always (Live W kref Mk) (fun o => ∃ n : Bytes, n.length = 32 ∧ o = (.ok (.done key), d n))
        ((Account.resume (.ok rs.flatten) (.set ⟨[], hashF W.H num(digestBytes) "input" [w], tagOf hd, (web₀ kref k).blank hd, waits W L⟩ key none) :
          Web.Act _ _ S.SK _).run { desk with records := r₀ }) := by
      simp only [Account.resume, Account.heard, len, if_true]
      change Always _ _ (((_ <$> party _ { desk with ledger := [some 0, some 0], written := [1], records := r₀ }) >>= _) >>= _)
      refine Always.bind (Φ := fun o => ∃ n : Bytes, n.length = 32 ∧
        o = (.ok (y n), { desk with ledger := [], written := [1, 0], records := r₀ })) (via (party_ok e rfl) ?_) ?_
      · rintro _ ⟨_, rfl, n, ln, rfl⟩
        exact .pure _ ⟨n, ln, rfl⟩
      · rintro _ ⟨n, ln, rfl⟩
        exact .pure _ ⟨n, ln, rfl⟩
    refine Always.bind (via z (Ψ := fun o => ∃ n : Bytes, n.length = 32 ∧ o.2.first = none ∧ Harden.Small 2 q ∧ o.2.jobs = [none] ∧ o.2.held [] = some false ∧
      o.2.records [] = some (y n) ∧ o.2.book = _) ?_) fun o ⟨n, x⟩ => .pure _ ⟨c, q, cl, n, x⟩
    rintro _ ⟨n, ln, rfl⟩
    exact .pure _ ⟨n, ln, rfl, sm, rfl, rfl, rfl, by simp [raid]⟩
  rintro ⟨_, s⟩ ⟨c, q, cl, n, ln, e₁, sm, ej, e₂, e₃, e₄⟩
  dsimp only at ej e₁ e₂ e₃ e₄
  refine .op (fun o => Robbed W kref D w (o.1.getD []) o.2) (.pure _ ?_) fun o x => .pure x
  refine ⟨sk, k, c, q, cl, asksOf kref (tagOf hd) L, hd, n, key, p, lh, ln, lk, ?_⟩
  simp only [e₂, e₃, e₄, read_rec hk lh (length_env lk ln), Option.getD_some, Except.toOption, Option.bind_some, tag_of lh]
  exact ⟨trivial, e₁, sm, ej, rfl⟩

omit h hr in
theorem from_draw {win : ∀ {K St SK}, α → State K St SK → Prop} {D} (lD : ∀ x ∈ D.support, x.length < 2 ^ 20) (k : Plan S α) :
    from' S hard f (yardOff (shOf W) rates₀ [] win) (op (.draw D) >>= fun _ => k) ({} : State S.CK S.St S.SK) =
      D.bind fun w => from' S hard f (yardOff (shOf W) rates₀ [] win) k
        ({ book := { pw := some (D, w) } } : State S.CK S.St S.SK) := by
  have : (yardOff (shOf W) rates₀ [] win).step (.draw D) ({} : State S.CK S.St S.SK) =
      .sample D fun w => .pure ((), { book := { pw := some (D, w) } }) := (if_pos lD).trans rfl
  have e (g : Game Op Op.Ans α) (s) : (Script.adv S hard (M := fixed (R := H) f) (op (.draw D) >>= fun _ => k)).sim
      (g.handle S hard) (s, []) = hon ((fun o => (o.1.1, o.1.2, o.2)) <$> (g.step (.draw D) s).sim (world S hard) []) >>=
        fun o => (Script.adv S hard k).sim (g.handle S hard) o.2 := rfl
  simp only [from', Model.run, fixed, PMF.pure_bind, ← PMF.map_bind]
  erw [e, this]
  rfl

/-- Plants the stolen record with its ciphertext changed, and lets the user check against it. -/
noncomputable def forger (D : PMF Bytes) : Plan S Unit :=
  op (.draw D) >>= fun _ => robbing >>= fun r => op (.plant [] (some (tamper r))) >>= fun _ =>
    op (.check cfg₀ desk [] none) >>= fun _ => op (.answer desk 1 (.service net₀) false) >>= fun _ => pure ()

/-- Under a hash function whose tag omits the ciphertext a changed record opens, with no guess. -/
theorem yard_forge {D off p} (hD : Dict 0 p D) (lD : ∀ x ∈ D.support, x.length < 2 ^ 20)
    (loose : ∀ k fs fs', hashF W.H num(digestBytes) "envelope tag" (k :: fs) = hashF W.H num(digestBytes) "envelope tag" (k :: fs')) :
    (forgingOff (shOf W) rates₀ [] off 0 p).play S hard (Script.adv S hard (M := fixed (R := H) f) (forger D)) =
      PMF.pure true := by
  have hk := h.short
  rw [play_from (s := ({} : State S.CK S.St S.SK)) rfl, ← PMF.bind_const D (PMF.pure true)]
  refine (from_draw lD _).trans (bind_congr_support _ fun w hw => from_eq h.obeys ((robbing_runs h hr (lD w hw)).bind ?_))
  rintro _ ⟨_, rec, _, ren, held, past, _⟩ ⟨sk, ck, c, q, cl, A, hd, nonce, key, pr, l, ln, lk, rfl, rfl, sm, rfl, rfl⟩
  generalize he : encloseF W.H (rwOf W kref ck hd w) (ctx []) key nonce = env
  have le : env.length = num(64 + digestBytes) := he ▸ length_env lk ln
  set env' := (env.take 64).map (~~~ ·) ++ env.drop 64 with hE
  have le' : env'.length = num(64 + digestBytes) := by simp [hE, le]
  have et : tamper (recOf kref hd env) = recOf kref hd env' := by
    have : (recOf kref hd env).length - num(64 + digestBytes) = (1 :: (BitVec.ofNat 8 kref.length :: kref) ++ hd ++ costs.bytes).length := by
      simp only [recOf, List.length_append, le]; omega
    rw [tamper, this, recOf, List.take_left, List.drop_left]; rfl
  have ne : env' ≠ env := by
    obtain _ | ⟨x, t⟩ := env
    · cases le
    · intro e
      have : ~~~x = x := (List.cons.inj e).1
      have := congrArg (·.getLsbD 0) this
      simp at this
  have opens : ∃ y, discloseF W.H (rwOf W kref ck hd w) (ctx []) env' = .ok y := by
    refine ⟨_, if_pos ⟨le', ?_⟩⟩
    rw [hE, List.drop_left' (by simp [le]), ← he, encloseF, List.drop_left' (by simp [ln, lk])]
    exact loose ..
  obtain ⟨y, opens⟩ := opens
  rw [et]
  generalize env' = e' at le' ne opens
  let r := recOf kref hd e'
  let rs₀ := Function.update rec [] (some r)
  let b₀ : Raid.Site S.CK S.St S.SK :=
    { secrets := [(kref, sk)], keys := [(kref, ck)], pw := some (D, w), cache := c, quota := q, calls := cl
      asked := List.reverse A, mine := A, stolen := [([], [], recOf kref hd env)], exposed := [(kref, tagOf hd)] }
  let job (L) : Account.Job S.St := .check ⟨[], hashF W.H num(digestBytes) "input" [w], tagOf hd, ⟨kref, hd, costs, e'⟩, waits W L⟩ (some r) none true
  refine .op (fun o => o.2 = ⟨b₀, rs₀, [none], ren, Function.update held [] none, past, none⟩) (.pure _ rfl) ?_
  rintro ⟨_, _⟩ rfl
  refine .op (fun o => ∃ L, AskedL W ck (tagOf hd) (hashF W.H num(digestBytes) "input" [w]) L ∧ o.2 =
    ⟨{ b₀ with mine := asksOf kref (tagOf hd) L ++ A, exposed := [(kref, tagOf hd), (kref, tagOf hd)] }, rs₀,
      [none, some (job L, ⟨msgL kref hd L, .named, true⟩)], ren, Function.update held [] none, past, none⟩) ?_ ?_
  · have n : ¬ 2 ^ 20 ≤ w.length := by have := lD w hw; omega
    change Always _ _ (_ <$> (Account.begin (shOf W) (web₀ kref ck) (.check [] w)).run _)
    refine Always.bind (Φ := fun o => ∃ L, AskedL W ck (tagOf hd) (hashF W.H num(digestBytes) "input" [w]) L ∧ o =
      (.ok (.send (msgL kref hd L) (job L)), { desk with ledger := [some 0, some 0], written := [0], records := rs₀ })) ?_ ?_
    · simp only [Account.begin, List.any, n]
      change Always _ _ ((match Record.read.all r with | .ok r => _ | _ => _ : Web.Act _ _ _ _).run
        { desk with ledger := [some 0, some 0], written := [0], records := rs₀ })
      rw [read_rec hk l le']
      simp only [web₀, List.lookup_cons_self, Option.isSome_some, if_true]
      refine (party_ok (verify_okL (Mk := Mk) (z := True) hk ck [] w l le') rfl).bind ?_
      rintro _ ⟨_, rfl, L, a, -, rfl⟩
      exact .pure _ ⟨L, a, rfl⟩
    rintro _ ⟨L, a, rfl⟩
    refine .pure _ ⟨L, a, ?_⟩
    simp only [read_msgL hk l a]
    simp [State.tries, rs₀, job, waiting, raid, asksOf, Except.toOption, b₀, desk]
    rfl
  rintro ⟨_, _⟩ ⟨L, a, rfl⟩
  refine .op (fun o => ∃ b ∈ o.2.first, b.Fair off 0 0 p) ?_ fun _ x => .pure (@decide_eq_true _ (_) x)
  change Always _ _ ((_ <$> Raid.Site.send (shOf W) rates₀ _ [] (msgL kref hd L) net₀) >>= _)
  refine via (send_ok (z := True) hk (m := 2) ⟨rfl, rfl, pr, sm⟩ pr (by decide) l a) ?_
  rintro _ ⟨rs, q, c, cl, an, -, rfl⟩
  have len : rs.flatten.length < 2 ^ 23 := by
    have := a.len
    rcases an with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp_all <;> omega
  have e : Harden.Ok (Live W kref Mk) (verified ⟨[], hashF W.H num(digestBytes) "input" [w], tagOf hd, ⟨kref, hd, costs, e'⟩, waits W L⟩ true
      rs.flatten) (· = ⟨y, [], hd, some (hashF W.H num(digestBytes) "input" [w])⟩) :=
    (verified_ok (rw_ok (kref := kref) (Mk := Mk) pr a an)).mono fun _ x => ⟨_, by rw [x]; erw [opens]; rfl, rfl⟩
  let r₀ := Function.update rs₀ [] (some r)
  have z : Always (Live W kref Mk) (· = (.ok (.done y), { desk with ledger := [], written := [1, 0], records := r₀ }))
      ((Account.resume (.ok rs.flatten) (job L) : Web.Act _ _ S.SK _).run { desk with records := r₀ }) := by
    simp only [job, Account.resume, Account.heard, len, if_true]
    change Always _ _ (((_ <$> party _ { desk with ledger := [some 0, some 0], written := [1], records := r₀ }) >>= _) >>= _)
    refine Always.bind (Φ := (· = (.ok ⟨y, [], hd, some (hashF W.H num(digestBytes) "input" [w])⟩,
      { desk with ledger := [], written := [1, 0], records := r₀ }))) (via (party_ok e rfl) ?_) ?_
    · rintro _ ⟨_, rfl, rfl⟩
      exact .pure _ rfl
    · rintro _ rfl
      change Always _ _ ((if some r ≠ some r then _ else _ : Web.Act _ _ _ _).run _)
      rw [if_neg (fun x => x rfl)]
      exact .pure _ rfl
  refine Always.bind (via z (Ψ := fun o => ∃ b ∈ o.2.first, b.Fair off 0 0 p) ?_) fun o x => .pure _ x
  rintro _ rfl
  refine .pure _ ?_
  simp +contextual [job, record, waiting, raid, b₀, r, recOf, ne, Except.map, Except.isOk, Except.toBool, Raid.Site.Fair,
    Raid.Site.guesses, Raid.Site.online, hD, or_imp]

variable {φ : Bytes → Bytes → Bytes → Bytes} (hφ : ∀ k sk, W.Pair k sk → W.F k = φ (S.secret sk))
  {w₀ w₁ : Bytes} (t : Tells W kref w₀ w₁)
include hφ t

/-- After the theft of record and key, a test of one candidate takes four or five hash queries. It names one of two
passwords if `g` allows five, and nothing if `g` is below four or offline search is not allowed. -/
theorem yard_search {D off g p} (hD : Dict (g + 1) p D) (lD : ∀ x ∈ D.support, x.length < 2 ^ 20) (hg : g ≤ 3 ∨ 5 ≤ g) :
    (guessingOff (shOf W) rates₀ [] off g p).play S hard (Script.adv S hard (M := fixed (R := H) f) (searcher φ D w₀ w₁)) =
      D.map fun x => decide ((x = w₀ ∨ x = w₁) ∧ off ∧ 5 ≤ g) := by
  have eH : W.H = fun s => f (domain ++ s) := funext fun s =>
    (h.obeys (.block s) [] (_, []) ((PMF.mem_support_pure_iff ..).2 (by rfl))).symm
  have eh : W.hard = hard := by
    funext c a y; exact (h.obeys (.hard c a y) [] (_, []) ((PMF.mem_support_pure_iff ..).2 (by rfl))).symm
  rw [play_from (s := ({} : State S.CK S.St S.SK)) rfl]
  refine (from_draw lD _).trans (bind_congr_support _ fun w hw => Reaches.from ?_)
  refine Reaches.bind (.of h.obeys (robbing_runs h hr (lD w hw))) ?_
  rintro _ s ⟨sk, ck, c, q, cl, A, hd, nonce, key, pr, l, ln, lk, rfl, e₁, -, -, e₂⟩
  generalize he : encloseF W.H (rwOf W kref ck hd w) (ctx []) key nonce = env at e₂ ⊢
  have le : env.length = num(64 + digestBytes) := he ▸ length_env lk ln
  let tk (k : ℕ) : State S.CK S.St S.SK := { s with book.corrupt := [(kref, k)] }
  refine Reaches.bind (Φ := fun e s => e = some (S.secret sk) ∧ s = tk 0) (fun l t o ho => ?_) ?_
  · obtain ⟨b, _, _, _, _, _, _⟩ := s
    cases e₂
    obtain rfl : o = ((some (S.secret sk), tk 0, l), t) := (PMF.mem_support_pure_iff ..).1 ho
    exact ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine Reaches.bind (Reaches.hashing (g := guessingOff (shOf W) rates₀ [] off g p) (k := 0) tk (fun _ => rfl)
    (opener_counts h.short (φ (S.secret sk)) w₀ l le)) ?_
  rintro r _ ⟨m, ⟨er, lo, hi⟩, rfl⟩
  refine .of h.obeys (.pure ?_)
  have fair : (tk m).book.Fair off g (g + 1) p ↔ off ∧ 5 ≤ g := by
    have : (tk m).book.online = 0 := by simp +contextual [tk, e₂, Raid.Site.online]
    simp only [Raid.Site.Fair, Raid.Site.guesses, this]
    cases off <;> simp [tk, e₂, hD]
    omega
  refine (@decide_eq_decide _ _ (_) _).2 (and_congr ?_ ((and_iff_left e₁).trans fair))
  have e : discloseF W.H (rwOf W kref ck hd w₀) (ctx []) env = r := by rw [er, rwOf, eH, eh, hφ ck sk pr]
  subst he
  show Option.map Prod.snd s.book.pw = some (if r.toOption.isSome then w₀ else w₁) ↔ _
  rw [e₂]
  clear er fair
  rcases r with _ | z
  · have : w ≠ w₀ := by
      rintro rfl
      erw [discloseF_encloseF _ _ _ lk ln] at e
      cases e
    simp [Except.toOption, this]
  · have : w = w₁ → w = w₀ := by rintro rfl; exact (t _ _ _ _ _ _ e).elim
    simpa [Except.toOption] using this

omit h hr hφ t in
/-- The toy scheme meets the hypotheses. -/
theorem yard_toy (ver : Bool) (hard) : (∀ f, (toyV ver f hard).shape.resp < 2 ^ 22) ∧ type_of% (@toy_search _ ver hard) ∧
    ∃ f, ∀ k fs fs', hashF (toyV ver f hard).H num(digestBytes) "envelope tag" (k :: fs) = hashF (toyV ver f hard).H num(digestBytes) "envelope tag" (k :: fs') :=
  ⟨fun _ => by show _ < _; simp only [toyV, toyW]; decide, @toy_search _ ver hard, (exists_echo 4).imp fun _ E _ _ _ => (E.tag ..).trans (E.tag ..).symm⟩

end Sylvanite.Pw.Yard.Search
