import Sylvanite.Proof.Impl.Tokens.IndRealRel
import Sylvanite.Proof.Math.Tokens.Tie
/-!
Both sides of one input for one user: the client and `below`, the host with the clients, keep the relation `After`
(`one_setup`, `one_begin`, `one_step`).
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Client Impl Impl.Tok Impl.Tok.Cl Tok.Engine Impl.Tok.Engine Gate Pub Comp

variable {T K St Sk E Q : Type} {R : Q → Type} {M : Model Q R} {I : sylvanite_core.scheme.Scheme T K St Sk E}
  {l : Limits} {slack : ℕ} {ok : accept.Config → Prop} {code : U8} {k : Kind} [sylvanite_core.Hasher] [Secrets]
  {Leak : Type} {secret : accept.Config → ℕ → Array U8 32#usize}
  {h : Shared} {y : Tally} {H : Host} {W : Site K St} {u : User K St} {s : Side}

variable (M I l slack code k Leak secret) in
/-- The host with the clients. -/
noncomputable abbrev below := through (host (M := M) (Leak := Leak) l slack) fun q s => hon (shipped I code secret k false q s)
abbrev nothing (M : Model Q R) : ∀ q : Empty, Unit → M.Prog (Empty.elim q × Unit) := nofun

variable (l slack code k h H W u s) in
def After (o : (List machine.Action × User K St × Shared) × Unit) (o' : (List machine.Action × Side × Tally) × Host × Site K St) :
    Prop :=
  o.1.1 = o'.1.1 ∧ Global o.1.2.2 o'.1.2.2 o'.2.1 o'.2.2 ∧ URel l slack code k o.1.2.2 o'.2.1 o'.2.2 o.1.2.1 o'.1.2.1 ∧
    Moved h H W u s o.1.2.2 o'.2.1 o'.2.2 o.1.2.1 o'.1.2.1

theorem After.same (g : Global h y H W) (r : URel l slack code k h H W u s) :
    After l slack code k h H W u s (([], u, h), ()) (([], s, y), H, W) := ⟨rfl, g, r, .refl⟩

theorem below_reveal (j t) : below M I l slack code k Leak secret (.reveal j, t) (H, W) =
    pure (W.headers[j]?.join, H, { W with headers := W.headers.set j none }) := by
  simp [through, host, shipped, pure_def]

theorem below_new {c j x} (t) (a : j / 3 < l.stores ∧ c.failures.val ≤ l.failures) (e : made I code k c (secret c j) = some x) :
    below M I l slack code k Leak secret (.new c j, t) (H, W) =
      .pure (true, { H with objs := H.objs ++ [⟨j / 3, none, 0, false⟩] }, { W with objs := W.objs ++ [⟨x, x, none, j⟩] }) := by
  simp [through, host, shipped, a, e, pure_def]

open Classical in
theorem below_step {n j a t d o a₀ now} (ev fault) (eH : H.objs[n]? = some ⟨j, some a₀, t, d⟩)
    (ty : ¬ ended a₀ ∧ Timely slack (H.latest j) t now.val d a₀) (eW : W.objs[n]? = some o) (ea : o.todo = some a) :
    below M I l slack code k Leak secret (.step n ev fault, now) (H, W) =
      let x := stored (H.count j) ev fault a₀
      let go (r : Option machine.Action × Site K St) : (List Leak × Option machine.Action) × Host × Site K St :=
        (([], r.1), if r.1.isSome then { H.saw n j r.1 now.val (d || asks a₀) with count := Function.update H.count j x.2 } else H, r.2)
      match val (engine.coins I o.now a) with
      | some (some m) => if fault.isSome ∧ draws a then .pure (go (W.enter n o (engine.inner I o.now a none now))) else
        Comp.coin (draw m) >>= fun v => .pure (go ({ W with refs := gained I code a ++ W.refs }.enter n o
          (engine.inner I o.now a (some v) now)))
      | some none => .pure (go ((W.outer o.wallet x.1 fault a).2.enter n o (engine.resume o.now (W.outer o.wallet x.1 fault a).1 now)))
      | none => .pure (go (W.enter n o (.fail .panic))) := by
  simp only [through, host, eH, if_pos ty, drive_map, drive_call, shipped, eW, ea]
  rcases val (engine.coins I o.now a) with _ | _ | m
  · rfl
  · rfl
  · dsimp only; split <;> rfl

omit [sylvanite_core.Hasher] [Secrets] in
theorem of_self (u : User K St) (j) : u.whole.of j (Function.update u.records 2#u8 (u.shelves j)) = u.whole := by
  rw [of_set]; simp [Whole.set, User.whole]

/-- The action is shown. `W₀` has the headers from before the call. -/
theorem shows {y₁ : Tally} {H₁ : Host} {W₀ : Site K St} (n o ra x now) (e : y₁.headers = W₀.headers.length) : ∃ hs,
    drive (below M I l slack code k Leak secret) (show' y₁ now (redact ra)) (H₁, (W₀.enter n o (.ok (ra, x))).2) =
      pure (([shown ra], { y₁ with headers := hs.length }), H₁, { W₀ with
        objs := W₀.objs.set n { o with now := x, todo := rest' ra }, headers := hs }) := by
  cases ra
  case Header hd =>
    refine ⟨W₀.headers ++ [none], ?_⟩
    simp [show', redact, below_reveal, Site.enter, val_ok, e, toVec_bytes, shown, rest', ended, pure_def]
  case Swap => exact ⟨W₀.headers, by simp only [redact, shown]; split <;> simp [show', Site.enter, val_ok, ← e, rest', ended, pure_def]⟩
  all_goals exact ⟨W₀.headers, by simp [show', redact, shown, Site.enter, val_ok, ← e, rest', ended, pure_def]⟩

omit [sylvanite_core.Hasher] [Secrets] in
theorem enter_fst (W : Site K St) (n o ra x) : (W.enter n o (.ok (ra, x))).1 = some (redact ra) := by
  simp [Site.enter, val_ok]

/-- The object `n` has returned an action. -/
theorem arrive (r : URel l slack code k h H W u s) {c} (hc : u.cfg = some c) (lane i) {n f t₀ d₀ now} {W₀ : Site K St}
    {H₀ : Host} {rs sh h₁ y₁} (g : Global h₁ y₁ H₀ W₀) (hn : s.obj lane i = some n ∨ W.objs.length ≤ n) (lt : n < W₀.objs.length)
    (objs : ∀ m < W.objs.length, W₀.objs[m]? = W.objs[m]? ∧ H₀.objs[m]? = H.objs[m]?) (len : W.objs.length ≤ W₀.objs.length)
    (stores : ∀ j ≠ s.no, (∀ x, W₀.wallets (3 * j + x % 3) = W.wallets (3 * j + x % 3)) ∧ H₀.count j = H.count j) (lat : H₀.latest = H.latest)
    (wal : ∀ x, W₀.wallets (3 * s.no + x % 3) = sh (x % 3)) (cnt : H₀.count s.no = rs 3#u8) (st : ∀ x, Stocked (sh x))
    (later : ∀ x c p a, Sane c (u.shelves x) p a → Sane c (sh x) p a) (time : h₁.time = h.time ∧ h₁.users = h.users)
    (rd : Reads slack h.time c.2 now) {z ra x} {t : Tab K St} {b : Busy} {z'}
    (w : Went (completed c.1) (sh (i % 3)) z b.began ra x) (m : Match z (redact ra) z')
    (hb : b.drawn = t.drawn ∧ b.opened = t.opened) :
    PRel (M := M) (After l slack code k h H W u s)
      (.pure (let e := User.enter { u with records := rs, shelves := sh } lane i t now (.ok (ra, x)); ((e.1, e.2, h₁), ())))
      (drive (below M I l slack code k Leak secret) ((fun o => (o.1, ({ s with
          whole := seat (u.whole.set rs sh) lane i b now z' (redact ra), obj := put s.obj lane i n } : Side), o.2)) <$>
        show' y₁ now (redact ra))
        (H₀.saw n s.no (redact ra) now.val t.drawn, (W₀.enter n ⟨t₀, f, d₀, 3 * s.no + i % 3⟩ (.ok (ra, x))).2)) := by
  obtain ⟨hs, e⟩ := shows (M := M) (I := I) (l := l) (slack := slack) (code := code) (k := k) (Leak := Leak) (secret := secret)
    (H₁ := H₀.saw n s.no (redact ra) now.val t.drawn) n ⟨t₀, f, d₀, 3 * s.no + i % 3⟩ ra x now g.headers
  rw [drive_map, e]
  have set := r.set c hc
  have ne : ∀ j, h₁.users ≤ j → j ≠ s.no := fun j a => by have := set.used; omega
  refine PRel.pure ⟨by simp [User.enter, val_ok], ⟨g.shared, by simp [g.objs], by simp [Host.saw, g.guests], rfl, fun j a => ?_⟩, ?_⟩
  · simpa [Host.saw, Function.update_of_ne (ne j a)] using g.free j a
  simp only [User.enter, val_ok]
  refine r.place hc lane i ?_ st ⟨time.2 ▸ set.used, set.room, set.plain, wal, cnt, ?_⟩ (.some ⟨⟨f, ?_⟩, ⟨redact ra, now.val, t.drawn, ?_, ?_⟩, w.fine⟩)
    (by rintro _ ⟨⟩; exact hn) (fun j a b => ?_) (by simpa using len) (fun j a => ?_) later ⟨time.1, time.2.ge⟩
  · simp only [seat, Option.elim, Tab.seat, ended_redact, m.1, w.mem]
    cases en : ended ra
    · obtain ⟨p, q⟩ := w.pos en
      obtain ⟨m₁, m₂⟩ := m.2 ((ended_redact _).trans en)
      simp [m₁, m₂, p, erP, w.swap en, w.began, hb, Whole.set]
    · simp [Whole.set]
  · have := set.clock; have := rd.2
    simp only [Host.saw, Function.update_self, lat, time.1]; omega
  · simp [lt, rest']
  · simp [Host.saw, g.guests, lt]
  · intro a ha
    simp only [Option.mem_def, Option.ite_none_left_eq_some, Option.some.injEq] at ha
    exact ⟨ha.2 ▸ rfl, rfl, rfl⟩
  · have : n ≠ j := by rintro rfl; exact hn.elim b a.not_ge
    simpa [Host.saw, List.getElem?_set_ne this] using objs j a
  · simpa [Host.saw, Function.update_of_ne a, lat] using stores j a

/-- The object is closed or has panicked. -/
theorem gone (r : URel l slack code k h H W u s) (lane i) {W₀ : Site K St} {H₀ h₁ y₁} (g : Global h₁ y₁ H₀ W₀)
    (objs : ∀ m < W.objs.length, s.obj lane i ≠ some m → W₀.objs[m]? = W.objs[m]? ∧ H₀.objs[m]? = H.objs[m]?)
    (len : W.objs.length ≤ W₀.objs.length) (e : W₀.wallets = W.wallets ∧ H₀.count = H.count ∧ H₀.latest = H.latest)
    (time : h₁.time = h.time ∧ h₁.users = h.users) (out) :
    After l slack code k h H W u s ((out, { u with tabs := put u.tabs lane i none }, h₁), ())
      ((out, s.gone lane i, y₁), H₀, W₀) := by
  rcases hc : u.cfg with _ | c
  · have n : ∀ b j, u.tabs b j = none ∧ s.obj b j = none := fun b j => by
      have := r.tabs b j
      generalize u.tabs b j = a, s.obj b j = z at this
      rcases this with ⟨c, e, -⟩ | _
      exacts [by simp [hc] at e, ⟨rfl, rfl⟩]
    have p : ∀ {α} (f : Bool → ℕ → α) x, f lane i = x → put f lane i x = f := fun f x e => by simp [put, ← e]
    have : s.gone lane i = s := by
      rw [Side.gone, p _ _ (n lane i).2, p s.whole.seats {} (by rw [r.whole]; simp [User.whole, (n lane i).1])]
    rw [p _ _ (n lane i).1, this, ← hc]
    exact ⟨rfl, g, ⟨r.whole, r.stocked, r.unset, by simp [hc], fun b j => by rw [(n ..).1, (n ..).2]; exact .none, r.inj, r.num⟩,
      fun m a b => objs m a (b _ _), len, fun _ _ _ => .inl, fun j _ => by simp [e], ⟨time.1, time.2.ge⟩,
      .inl ⟨rfl, rfl⟩⟩
  · have set := r.set c hc
    have := r.place hc lane i (x := none) (n := none) (w := (s.gone lane i).whole) (rs := u.records) (sh := u.shelves) (H' := H₀) (W' := W₀)
      (by rw [Side.gone, r.whole]; rfl) r.stocked
      ⟨time.2 ▸ set.used, set.room, set.plain, e.1 ▸ set.wallet, e.2.1 ▸ set.count, e.2.2 ▸ time.1 ▸ set.clock⟩ .none
      nofun objs len (fun j _ => by simp [e]) (fun _ _ _ _ => id) ⟨time.1, time.2.ge⟩
    rw [← hc]
    exact ⟨rfl, g, this⟩

variable
  (hz : ∀ c j, secret c j = Ind.secret c (j / 3))
  (g : Global h y H W) (r : URel l slack code k h H W u s)

/-- Both sides of one input. -/
abbrev Joint (i : In) : Prop := PRel (M := M) (After l slack code k h H W u s)
  (drive (nothing M) (client l slack ok I code k i u h) ())
  (drive (below M I l slack code k Leak secret) (relay1 l slack ok code k i s y) (H, W))

include g r in
theorem one_setup (c a) : Joint (M := M) (I := I) (ok := ok) (Leak := Leak) (secret := secret) (l := l) (slack := slack)
    (code := code) (k := k) (h := h) (y := y) (H := H) (W := W) (u := u) (s := s) (.setup c a) := by
  obtain ⟨m, -, e⟩ := made_eq (code := code) (I := I) k c (.repeat _ 0#u8)
  have cf : s.whole.cfg = u.cfg := by rw [r.whole]; rfl
  obtain rfl := g.shared
  simp only [Joint, client, relay1, e, Option.isSome_map, pure_def, drive_pure]
  by_cases z : u.cfg = none ∧ Allowed l ok y.users c ∧ (admitted code k c).isSome = true
  swap; · rw [if_neg (by simpa [e] using z), if_neg (cf ▸ z)]; exact .pure (.same g r)
  rw [if_pos (by simpa [e] using z), if_pos (cf ▸ z)]
  obtain ⟨n, al, ad⟩ := z
  have fr := g.free _ le_rfl
  have un := r.unset n
  have nt : ∀ b j, u.tabs b j = none ∧ s.obj b j = none := fun b j => by
    have := r.tabs b j
    generalize u.tabs b j = a, s.obj b j = z at this
    rcases this with ⟨c, e, -⟩ | _
    exacts [by simp [n] at e, ⟨rfl, rfl⟩]
  refine .pure ⟨rfl, { g with shared := rfl, free := fun j x => g.free j (Nat.le_of_succ_le x) },
    ⟨by rw [r.whole]; rfl, r.stocked, nofun, ?_, fun b j => by rw [(nt ..).1, (nt ..).2]; exact .none, r.inj, rfl⟩,
    { Moved.refl (h := y.toShared) (H := H) (W := W) (u := u) (s := s) with
      stores := fun _ _ => ⟨fun _ => rfl, rfl, rfl⟩, time := ⟨rfl, Nat.le_succ _⟩, no := .inr ⟨n, rfl⟩ }⟩
  rintro _ ⟨⟩
  exact ⟨Nat.lt_succ_self _, ⟨al.1, al.2.1⟩, ⟨trivial, ad⟩, fun x => (fr.1 x).trans (un.1 _).symm, fr.2.1.trans un.2.symm, by simp [fr.2.2]⟩

include hz g r in
theorem one_begin (lane i op f o now) : Joint (M := M) (I := I) (ok := ok) (Leak := Leak) (secret := secret) (l := l)
    (slack := slack) (code := code) (k := k) (h := h) (y := y) (H := H) (W := W) (u := u) (s := s)
    (.begin lane i op f o now) := by
  have cf : s.whole.cfg = u.cfg := by rw [r.whole]; rfl
  obtain rfl := g.shared
  simp only [Joint, client, relay1, cf]
  rcases e : u.cfg with _ | c
  · exact .pure (.same g r)
  simp only [Option.bind_some]
  by_cases z : Reads slack y.time c.2 now ∧ Starts l now
  swap; · rw [if_neg z, if_neg z]; exact .pure (.same g r)
  rw [if_pos z, if_pos z]
  have set := r.set c e
  obtain ⟨ad, ok', -, -⟩ := admitted_ok set.plain.2
  have ck : H.latest s.no ≤ now.val + slack := by have := set.clock; have := z.1.1; omega
  have go : ∀ {x n fr td a t d W₀ H₀ y₁}, Upright (completed c.1) (u.shelves (i % 3)) x td →
      memV x.memory = (s.whole.seats lane i).mem → Global y.toShared y₁ H₀ W₀ → W₀.objs[n]? = some ⟨x, fr, td, 3 * s.no + i % 3⟩ →
      H₀.objs[n]? = some ⟨s.no, a, t, d⟩ → (s.obj lane i = some n ∨ W.objs.length ≤ n) →
      (∀ m < W.objs.length, W₀.objs[m]? = W.objs[m]? ∧ H₀.objs[m]? = H.objs[m]?) → W.objs.length ≤ W₀.objs.length →
      W₀.wallets = W.wallets ∧ H₀.count = H.count ∧ H₀.latest = H.latest →
      PRel (M := M) (After l slack code k y.toShared H W u s)
        (.pure (let e := u.enter lane i { now := x } now (engine.begin x op f o now); ((e.1, e.2, y.toShared), ())))
        (drive (below M I l slack code k Leak secret) (call (RG := Timed.Ans Leak) (.start n op f o now, now) >>= fun
          | none => Pure.pure ([], s.gone lane i, y₁)
          | some next => (fun o' => (o'.1, { s with
            obj := put s.obj lane i n
            whole := seat s.whole lane i ⟨.idle, .List, none, now, 0, false, []⟩ now
              (Client.start (cfgV (completed c.1)) (s.whole.seats lane i).mem op.val (bytesV f.val)
                (bytesV o.val) now.val) next }, o'.2)) <$> show' y₁ now next) (H₀, W₀)) := by
    intro x n fr td a t d W₀ H₀ y₁ fine mem g₁ eW eH hn objs len same
    obtain ⟨ra, x', eb, w⟩ := went_begin ok' fine op f o now
    simp only [drive_bind, drive_call, through, host, eH, show l.start ≤ now.val ∧ _ from z.2, same.2.2, ck, and_self, if_true, drive_map,
      shipped, eW, eb, pure_def, hon_pure, map_def, pure_bind', enter_fst, Option.isSome_some]
    rw [← mem, r.whole]
    exact arrive r e lane i g₁ hn (List.getElem?_eq_some_iff.1 eW).1 objs len (fun j _ => by simp [same]) same.2.2
      (same.1 ▸ set.wallet) (same.2.1 ▸ set.count) r.stocked (fun _ _ _ _ => id) ⟨rfl, rfl⟩ z.1 (t := { now := x })
      (b := ⟨.idle, .List, none, now, 0, false, []⟩) w (by rw [er_start]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) ⟨rfl, rfl⟩
  have tr := r.tabs lane i
  have sm : s.whole.seats lane i = (u.tabs lane i).elim {} (·.seat) := by rw [r.whole]; rfl
  rcases et : u.tabs lane i with _ | t <;> rcases eo : s.obj lane i with _ | n <;> rw [et, eo] at tr <;> cases tr
  · obtain ⟨m, em, mk⟩ := made_eq (code := code) (I := I) k c.1 (Ind.secret c.1 u.no)
    rw [ad] at mk
    have dv : (3 * s.no + i % 3) / 3 = s.no := by omega
    simp only [Option.map_none, Option.elim, mk, Option.map_some, map_def, bind_assoc', pure_bind', pure_def, drive_pure]
    rw [drive_bind]
    rw [drive_call, below_new now (dv.symm ▸ set.room) ((congrArg _ (by rw [hz, dv, r.num])).trans mk), pure_bind']
    refine go (td := none) (a := none) (t := 0) (d := false) ⟨rfl, nofun⟩ (by rw [sm, et]; cases Result.ok_injective em; rfl)
      { g with shared := rfl, objs := by simp [g.objs], guests := by simp [g.guests] } (by rw [g.objs]; exact List.getElem?_concat_length) (by simp [g.objs, ← g.guests, dv])
      (.inr g.objs.ge) (fun m lt => ⟨List.getElem?_append_left lt, List.getElem?_append_left (g.guests ▸ lt)⟩) (by simp) ⟨rfl, rfl, rfl⟩
  · obtain ⟨c', e', x⟩ := ‹∃ c ∈ _, _›
    cases e.symm.trans e'
    obtain ⟨fr, eW⟩ := x.obj
    obtain ⟨a, t', d, eH, -⟩ := x.guest
    exact go x.fine (by rw [sm, et]; rfl) g eW eH (.inl eo) (fun _ _ => ⟨rfl, rfl⟩) le_rfl ⟨rfl, rfl, rfl⟩

omit [sylvanite_core.Hasher] [Secrets] in
theorem outer_eq {a a' p cur} {c : Config L} {m} (e : actionV a = a'.bytes) (sane : Sane c cur p a') (o : Open (m, p, a'))
    (rs : U8 → Tok.Bytes) (w : Whole) (W : Site K St) (j no ev f) (hw : W.wallets no = rs 2#u8) :
    let x := stored (rs 3#u8) (handed (w.of j rs) ev f (redact a)) f (redact a)
    W.outer no x.1 f a = ((outer rs ev f a).1, { W with wallets := Function.update W.wallets no ((outer rs ev f a).2 2#u8) }) ∧
      x.2 = (outer rs ev f a).2 3#u8 := by
  have num : ∀ (j : U8) (n : U8), j.val = n.val → j = n := fun _ _ => UScalar.eq_of_val_eq
  have all : ∀ q : U8, (a = .Read q ∨ ∃ x y, a = .Swap q x y) → q = 0#u8 ∨ q = 1#u8 ∨ q = 2#u8 ∨ q = 3#u8 := by
    rintro j (rfl | ⟨_, _, rfl⟩) <;> cases a' <;> simp only [actionV, Action.bytes, reduceCtorEq, BAction.read.injEq,
      BAction.swap.injEq] at e
    · subst e; exact o.2.imp (num _ _) fun z => z.imp (num _ _) fun z => .inr (num _ _ z)
    · exact .inr (.inr (.inl (num _ _ e)))
    · obtain ⟨rfl, -⟩ := e; exact o.2.imp (num _ _) fun z => z.imp (num _ _) fun z => .inr (num _ _ z)
    · exact .inr (.inr (.inl (num _ _ e.1)))
  cases a
  case Read q =>
    rcases all q (.inl rfl) with rfl | rfl | rfl | rfl <;>
      simp [stored, handed, outer, access, Site.outer, redact, Whole.of, ← hw]
  case Swap q x y =>
    rcases all q (.inr ⟨_, _, rfl⟩) with rfl | rfl | rfl | rfl <;>
      simp [stored, handed, outer, access, Site.outer, redact, Whole.of, hw]
    all_goals first | (simp [← hw]; done) | (split <;> simp [← hw])
  all_goals simp [stored, handed, outer, Site.outer, redact, ← hw]

omit [sylvanite_core.Hasher] [Secrets] in
theorem outer_sane {a a' p} {c : Config L} {rs : U8 → Tok.Bytes} (e : actionV a = a'.bytes) (sane : Sane c (rs 2#u8) p a')
    (st : Stocked (rs 2#u8)) (ev f) : Stocked ((outer rs ev f a).2 2#u8) ∧
      ∀ c p a', Sane c (rs 2#u8) p a' → Sane c ((outer rs ev f a).2 2#u8) p a' := by
  cases a <;> try exact ⟨st, fun _ _ _ => id⟩
  rename_i j x y
  by_cases z : j = 2#u8
  swap; · simp only [outer, Prod.map, Function.update_of_ne (Ne.symm z)]; exact ⟨st, fun _ _ _ => id⟩
  subst z
  simp only [outer, Prod.map, Function.update_self, access]
  split
  swap; · exact ⟨st, fun _ _ _ => id⟩
  cases a' <;> simp only [actionV, Action.bytes, reduceCtorEq, BAction.swap.injEq] at e
  · exact absurd e.1.symm (by cases sane <;> first | assumption | (exfalso; simp_all [Action.ends]))
  · obtain ⟨-, -, n, -, k⟩ := sane.hit
    rw [← vV_eq, e.2.2]
    rename_i z _ _
    exact ⟨n, k (z.1.trans e.2.1)⟩

theorem Went.later {c cur cur' z t r} {x : engine.Client K St} (w : Went c cur z t r x)
    (m : ∀ c p a, Sane c cur p a → Sane c cur' p a) : Went c cur' z t r x :=
  { w with fine := ⟨w.fine.cfg, fun a ha =>
    let ⟨i, a', p, q, r, o⟩ := w.fine.live a ha; ⟨i, a', p, q, m _ _ _ r, o⟩⟩ }

omit [sylvanite_core.Hasher] [Secrets] in
theorem outer_inner {a} {x : engine.Client K St} (e : val (engine.coins I x a) ≠ some none) (rs ev f) : (outer rs ev f a).2 = rs := by
  cases a <;> first | rfl | exact absurd (val_ok _) e

omit [sylvanite_core.Hasher] [Secrets] in
theorem guess_inner {a} {x : engine.Client K St} (e : val (engine.coins I x a) ≠ some none) (w : Whole) (rs) (b : Busy)
    (hb : b.swap = swapOf a) (ev f n next j) : ∃ E b', guess k j (w.of j rs) b ev f n next (redact a) =
      (E, w.of j rs, b', (opens b.opened n f a).2) := by
  cases a <;> try exact absurd (val_ok _) e
  case Blind => simp only [guess, redact, opens]; split <;> exact ⟨_, _, rfl⟩
  all_goals exact ⟨_, _, rfl⟩

theorem draw_len {n : Usize} {v} (e : v ∈ (draw n).support) : v.length = n.val := by
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  have : (List.ofFn x).length ≤ Usize.max := by simp; scalar_tac
  rw [toVec, dif_pos this]; simp

theorem PRel.draw {α β γ} {Φ : α → β → Prop} (p : PMF γ) {k : γ → M.Prog α} {k' : γ → M.Prog β}
    (hk : ∀ x ∈ p.support, PRel Φ (k x) (k' x)) : PRel Φ (coin p >>= k) (coin p >>= k') := fun t => by
  simp only [coin_bind, run_sample]
  exact Lift.bind_same _ fun x m => hk x m t

include g r in
theorem one_step (lane i ev fault now) : Joint (M := M) (I := I) (ok := ok) (Leak := Leak) (secret := secret) (l := l)
    (slack := slack) (code := code) (k := k) (h := h) (y := y) (H := H) (W := W) (u := u) (s := s)
    (.step lane i ev fault now) := by
  have cf : s.whole.cfg = u.cfg := by rw [r.whole]; rfl
  have sm : s.whole.seats lane i = (u.tabs lane i).elim {} (·.seat) := by rw [r.whole]; rfl
  obtain rfl := g.shared
  have tr := r.tabs lane i
  simp only [Joint, client, relay1, cf, sm]
  rcases et : u.tabs lane i with _ | t <;> rcases eo : s.obj lane i with _ | n <;> rw [et, eo] at tr <;> cases tr
  · cases u.cfg <;> exact .pure (.same g r)
  obtain ⟨c, e, x⟩ := ‹∃ c ∈ _, _›
  simp only [show u.cfg = _ from e, Option.elim, Tab.seat]
  rcases ea : t.todo with _ | a
  · exact .pure (.same g r)
  simp only [Option.map_some]
  have cr : counts (redact a) = counts a ∧ asks (redact a) = asks a := by
    cases a <;> first | exact ⟨rfl, rfl⟩ | (simp only [redact]; split <;> exact ⟨rfl, rfl⟩)
  by_cases z : ¬ Reads slack y.time c.2 now ∨ Late slack t.asked t.drawn a now
  · rw [if_pos z, if_pos (show ¬ _ ∨ Late _ _ _ _ _ by simpa only [Late, cr.1] using z)]; exact .pure (.same g r)
  rw [if_neg z, if_neg (show ¬ (¬ _ ∨ Late _ _ _ _ _) by simpa only [Late, cr.1] using z)]
  rw [not_or, not_not] at z
  have set := r.set c e
  obtain ⟨-, ok', kk, sl⟩ := admitted_ok set.plain.2
  obtain ⟨fr, eW⟩ := x.obj
  obtain ⟨_, _, _, eH, gs⟩ := x.guest
  obtain ⟨rfl, rfl, rfl⟩ := gs a ea
  have fine := ea ▸ x.fine
  obtain ⟨-, a', e₁, e₂, sane, op⟩ := fine.live a rfl
  have ty : ¬ ended (redact a) ∧ Timely slack (H.latest s.no) t.asked now.val t.drawn (redact a) :=
    ⟨by simp [ended_redact, ended_eq e₁, e₂], by have := set.clock; have := z.1.1; omega, fun p q => by
      have := z.2; simp only [Late, ← cr.1, p, q, true_and] at this; omega⟩
  generalize hr₀ : Function.update u.records 2#u8 (u.shelves (i % 3)) = r₀
  have r2 : r₀ 2#u8 = u.shelves (i % 3) := by simp [← hr₀]
  have r3 : r₀ 3#u8 = u.records 3#u8 := by simp [← hr₀]
  have self : u.whole.of (i % 3) r₀ = u.whole := hr₀ ▸ of_self u _
  rw [← r2] at sane fine
  have stk : Stocked (r₀ 2#u8) := r2 ▸ r.stocked _
  obtain ⟨o₁, o₂⟩ := outer_eq e₁ sane op r₀ u.whole W (i % 3) (3 * s.no + i % 3) ev fault ((set.wallet i).trans r2.symm)
  obtain ⟨st, later⟩ := outer_sane e₁ sane stk ev fault
  have ss : (if fault.isSome ∧ draws a then (t.opened, y.starts) else sessions t y.starts a) = opens t.opened y.starts fault a := by
    cases a <;> simp [sessions, opens, draws]
  simp only [ss, drive_bind, drive_call, below_step _ _ eH ty eW ea, set.count, ← r3, r.whole, drive_alone]
  rw [← self]
  simp only [o₁, o₂, cr.2]
  have lt := x.lt
  generalize hκ : (fun o : (List Leak × Option machine.Action) × Host × Site K St => _) = κ
  let rs := (outer r₀ ev fault a).2
  let t' : Tab K St := ⟨t.now, a, t.asked, t.drawn || asks a, (opens t.opened y.starts fault a).1⟩
  let h' : Shared := ⟨y.time, y.users, (opens t.opened y.starts fault a).2⟩
  let go (r : Option machine.Action × Site K St) : (List Leak × Option machine.Action) × Host × Site K St :=
    (([], r.1), if r.1.isSome then { H.saw n s.no r.1 now.val (t.drawn || asks a) with
      count := Function.update H.count s.no (rs 3#u8) } else H, r.2)
  have fin : ∀ e ev' rf rs' sh, sh = Function.update u.shelves (i % 3) (rs 2#u8) → (∀ q ≠ 2#u8, rs' q = rs q) →
      e.secret = t.now.engine.secret → Gave r₀ ev fault ev' a →
      let R := engine.resume { t.now with engine := e } ev' now
      PRel (M := M) (After l slack code k y.toShared H W u s)
        (.pure (let q := User.enter { u with records := rs', shelves := sh } lane i t' now R; ((q.1, q.2, h'), ())))
        (κ (go (Site.enter { W with wallets := Function.update W.wallets (3 * s.no + i % 3) (rs 2#u8), refs := rf } n ⟨t.now, fr, t.todo, 3 * s.no + i % 3⟩ R))) := by
    intro en ev' rf rs' sh hsh hrs es gv
    have fine' : Upright _ (r₀ 2#u8) { t.now with engine := en } (some a) := ⟨fine.cfg, fine.live⟩
    obtain ⟨ra, x', eR, w⟩ := went_resume ok' fine' ev' now fun _ e₁ sane op e₂ _ hn =>
      (keeps kk stk sane op e₂ e₁ gv hn {} ⟨.idle, a, _, now, 0, false, []⟩ rfl 0 0).1
    obtain ⟨E, eg, mt⟩ := (keeps kk stk sane op e₂ e₁ gv w.shows u.whole
      ⟨hollow (erP (atV t.now.at)), redact a, swapOf a, t.now.began, t.asked, t.drawn, t.opened⟩ rfl y.starts (i % 3)).2
    have e₅ : u.whole.of (i % 3) rs = u.whole.set rs' sh := by
      rw [of_set, ← hsh]; simp [Whole.set, hrs]
    have shi : sh (i % 3) = rs 2#u8 := by simp [hsh]
    have oth : ∀ j ≠ s.no, ∀ x, 3 * j + x % 3 ≠ 3 * s.no + i % 3 := fun j q x => by omega
    rw [e₅] at eg
    subst hκ
    dsimp only [erP] at eg
    simp only [eR, go, enter_fst, Option.isSome_some, if_true, Option.getD_some, eg]
    have pt : put s.obj lane i (some n) = s.obj := by simp [put, ← eo]
    have := arrive (M := M) (I := I) (Leak := Leak) (secret := secret) r e lane i (f := fr) (t₀ := t.now) (d₀ := t.todo) (t := t') (rs := rs') (sh := sh) (h₁ := h')
      (y₁ := { y with starts := h'.starts }) (W₀ := { W with wallets := Function.update W.wallets (3 * s.no + i % 3) (rs 2#u8), refs := rf })
      (H₀ := { H with count := Function.update H.count s.no (rs 3#u8) })
      (b := ⟨hollow (erP (atV t.now.at)), redact a, swapOf a, t.now.began, t.asked, t'.drawn, t'.opened⟩)
      ⟨rfl, g.objs, g.guests, g.headers, fun j q => by
        have : j ≠ s.no := (set.used.trans_le q).ne'
        simpa [Function.update_of_ne this, Function.update_of_ne (oth j this _)] using g.free j q⟩
      (.inl eo) lt (fun _ _ => ⟨rfl, rfl⟩) le_rfl (fun j q => by simp [Function.update_of_ne q, Function.update_of_ne (oth j q _)]) rfl
      (fun x => by
        by_cases q : x % 3 = i % 3
        · simp [q, shi]
        · simp [hsh, Function.update_of_ne q, Function.update_of_ne (show 3 * s.no + x % 3 ≠ 3 * s.no + i % 3 by omega), set.wallet])
      (by simp [hrs]) (fun x => by
        by_cases q : x = i % 3
        · exact q ▸ shi ▸ st
        · simpa [hsh, Function.update_of_ne q] using r.stocked x) (fun x c p a => by
        by_cases q : x = i % 3
        · rw [q, shi, ← r2]; exact later c p a
        · simp [hsh, Function.update_of_ne q])
      ⟨rfl, rfl⟩ z.1 (by rw [shi]; exact w.later later) mt ⟨rfl, rfl⟩
    rw [pt] at this
    exact this
  have bad : ∀ R rf, val R = none → val (engine.coins I t.now a) ≠ some none →
      PRel (M := M) (After l slack code k y.toShared H W u s)
        (.pure (let q := u.enter lane i t' now R; ((q.1, q.2, h'), ())))
        (κ (go (Site.enter { W with refs := rf } n ⟨t.now, fr, t.todo, 3 * s.no + i % 3⟩ R))) := by
    intro R rf eR ec
    obtain ⟨E, b', eg⟩ := guess_inner (k := k) ec u.whole r₀
      ⟨hollow (erP (atV t.now.at)), redact a, swapOf a, t.now.began, t.asked, t.drawn, t.opened⟩ rfl ev fault y.starts .List (i % 3)
    subst hκ
    dsimp only [erP] at eg
    simp only [go, Site.enter, User.enter, eR, Option.isSome_none, Bool.false_eq_true, if_false, Option.getD_none, eg]
    refine .pure ?_
    have := gone r lane i (h₁ := h') (y₁ := { y with starts := h'.starts }) (H₀ := H)
      (W₀ := { W with refs := rf, objs := W.objs.set n ⟨fr, fr, none, 3 * s.no + i % 3⟩ })
      { g with shared := rfl, objs := by simp [g.objs], guests := by simp [g.guests] }
      (fun m _ q => ⟨List.getElem?_set_ne fun z : n = m => q (z ▸ eo), rfl⟩) (by simp) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ []
    rwa [self, ← r.whole]
  have inn : ∀ m zz rf, val (engine.coins I t.now a) = some (some m) →
      (if fault.isSome ∧ draws a then zz = none else ∃ v ∈ zz, v.length = m.val) →
      PRel (M := M) (After l slack code k y.toShared H W u s)
        (.pure (let q := u.enter lane i t' now (engine.inner I t.now a zz now); ((q.1, q.2, h'), ())))
        (κ (go (Site.enter { W with refs := rf } n ⟨t.now, fr, t.todo, 3 * s.no + i % 3⟩ (engine.inner I t.now a zz now)))) := by
    intro m zz rf ec hzz
    have ne : val (engine.coins I t.now a) ≠ some none := by simp [ec]
    rcases inner_gave fine ec r₀ ev fault now zz hzz with eR | ⟨en, ev', eR, es, gv⟩
    · exact bad _ rf eR ne
    · have := fin en ev' rf u.records u.shelves (by simp [rs, outer_inner ne, r2])
        (fun q x => by simp [rs, outer_inner ne, ← hr₀, Function.update_of_ne x]) es gv
      simp only [rs, outer_inner ne, r2, ← set.wallet i, Function.update_eq_self] at this
      rw [eR]; exact this
  rcases ec : val (engine.coins I t.now a) with _ | _ | m <;> dsimp only
  · exact bad _ W.refs (by simp [val]) (by simp [ec])
  · have := fin t.now.engine _ W.refs rs _ rfl (fun _ _ => rfl) rfl (outer_gave ec r₀ ev fault)
    rw [show u.cfg = _ from e] at this
    exact this
  · split
    · exact inn m none W.refs ec (if_pos ‹_› ▸ rfl)
    · rename_i nf
      simp only [drive_map, drive_coin, map_def, bind_assoc', pure_bind']
      exact PRel.draw _ fun v hv => inn m (some v) _ ec ((if_neg nf).mpr ⟨v, rfl, draw_len hv⟩)

end Sylvanite.Tok.Ind
