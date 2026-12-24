import Sylvanite.Proof.Math.Passwords.HardenOblRules
/-! Each call of the game agrees with the symbolic game until the reads clash. -/
open ENNReal
namespace Sylvanite.Pw.Obl
open Final Final.Model Sylvanite.Comp Harden Back

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} (ob : O → Bytes) {Leak : Type}
  (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} (ω : Fn0 O) (b : Bool) (d : Bytes)
  {shape : Bytes → Option Shape}

def xOf (pw : Bytes) : Bytes := hashF (fn ω) num(digestBytes) "input" [pw]
def rwIn (r : Record) (tag x y : Bytes) : List Bytes :=
  [r.kref, tag, r.stretch.bytes, hashF (fn ω) 32 "salt" [r.kref, tag], x, y,
    hard r.stretch (hashF (fn ω) 32 "salt" [r.kref, tag]) y]

/-- The envelope of `r` was made under this tag and name, account and password. -/
def Made (l : Lg O) (r : Record) (tag lab account pw : Bytes) : Prop :=
  ∃ (p : Uc.Index × Bytes) (secret nonce : Bytes), lab = enc p ∧ secret.length = 32 ∧ nonce.length = 32 ∧
    let y := ob (val ω (p.1, p.2, xOf ω pw))
    let rw := rwF (fn ω) hard r.stretch r.kref tag (xOf ω pw) y
    r.envelope = encloseF (fn ω) rw [str "harden", account] secret nonce ∧
    InH ω l "input" [pw] ∧ InP ω l (p.1, p.2, xOf ω pw) ∧ InH ω l "rw" (rwIn hard ω r tag (xOf ω pw) y) ∧
    InH ω l "envelope tag" [rw, r.envelope.take 64, str "harden", account]

def Fit (r r' : Record) : Prop := r' = { r with envelope := r'.envelope } ∧ r.handle.length = 32 ∧ r.stretch.ok

def KR (l : Lg O) (r : Record) (account pw : Bytes) :
    Bytes ⊕ (Option Bytes × Bool) → Option (Option (Bytes × Bytes) × Bool) → Prop
  | .inl secret, none => secret.length = 32
  | .inr (_, st), some (ex, st') => st = st' ∧ (r.envelope = zeros num(64 + digestBytes) ∧ ex = none ∨
      ∃ tag lab pw', Made ob hard ω l r tag lab account pw' ∧
        (ex = some (tag, lab) ∧ pw = pw' ∨ ex = none ∧ pw ≠ pw'))
  | _, _ => False

def JR (l : Lg O) (s : HS X) (a : Job ℕ) (c : JobS) : Prop :=
  a.p = ⟨pick b c.v.1, xOf ω a.pw, c.p.tag, a.p.record, c.p.states⟩ ∧ a.pw = pick b c.v.2 ∧
  Fit a.p.record c.p.record ∧ InH ω l "input" [a.pw] ∧ (∀ p ∈ c.p.states, Has s p.1 (xOf ω a.pw)) ∧
  KR ob hard ω l a.p.record (pick b c.v.1) a.pw a.kind c.kind

def OR' (l : Lg O) (o : Opened × Bytes) (c : Bytes × Bool × Sides) : Prop :=
  o.1 = ⟨o.1.secret, pick b c.2.2.1, c.1, if c.2.1 then some (xOf ω o.2) else none⟩ ∧ o.2 = pick b c.2.2.2 ∧
  o.1.secret.length = 32 ∧ c.1.length = 32 ∧ InH ω l "input" [o.2]

def SR (l : Lg O) (a : Bytes × Sides) (c : Record × Bytes × Bytes × Sides) : Prop :=
  a.2 = c.2.2.2 ∧ ∃ r, Record.read.all a.1 = .ok r ∧ Fit r c.1 ∧
    Made ob hard ω l r c.2.1 c.2.2.1 (pick b a.2.1) (pick b a.2.2)

structure R (l : Lg O) (s : HS X) (a : Back ℕ ℕ) (c : Sym) : Prop where
  decoy : a.decoy = d
  keys : a.shop.keys = c.keys
  unknown : a.unknown = c.unknown
  len : a.jobs.length = c.jobs.length
  jobs : List.Forall₂ (Option.Rel (JR ob hard ω b l s)) a.shop.jobs c.jobs
  sides : ∀ (j : ℕ) x, c.jobs[j]?.join = some x → a.jobs[j]? = some (x.v, x.kind.isNone)
  opened : List.Forall₂ (OR' ω b l) a.shop.opened c.opened
  osides : a.opened = c.opened.map (·.2.2)
  stored : List.Forall₂ (SR ob hard ω b l) a.stored c.stored

variable {ob hard ω b d}
omit [Fintype O] [Nonempty O] in
theorem Made.mono {l l' : Lg O} {r t a c p} (h : Made ob hard ω l r t a c p) (e : l ⊆ l') : Made ob hard ω l' r t a c p := by
  obtain ⟨p, s, n, a, b, c, d, f, g, h, i⟩ := h
  exact ⟨p, s, n, a, b, c, d, e f, e g, e h, e i⟩

omit [Fintype O] [Nonempty O] in
theorem KR.mono {l l' : Lg O} {r a p k k'} (h : KR ob hard ω l r a p k k') (e : l ⊆ l') : KR ob hard ω l' r a p k k' := by
  rcases k with _ | _ <;> rcases k' with _ | _ <;> try exact h
  exact ⟨h.1, h.2.imp_right fun ⟨t, a, p, m, y⟩ => ⟨t, a, p, m.mono e, y⟩⟩

theorem JR.mono {l l' : Lg O} {s s' : HS X} {a c} (h : JR ob hard ω b l s a c) (e : l ⊆ l') (x : Ext s s') :
    JR ob hard ω b l' s' a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, e h4, fun p m => x _ _ (h5 p m), h6.mono e⟩

theorem R.mono {l l' : Lg O} {s s' : HS X} {a c} (h : R ob hard ω b d l s a c) (e : l ⊆ l') (x : Ext s s') :
    R ob hard ω b d l' s' a c :=
  { h with
    jobs := h.jobs.imp fun _ _ y => by cases y; exacts [.some (JR.mono ‹_› e x), .none]
    opened := h.opened.imp fun _ _ y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, e y.2.2.2.2⟩
    stored := h.stored.imp fun _ _ ⟨y, r, z, u, w⟩ => ⟨y, r, z, u, w.mono e⟩ }

theorem forall₂_get {α β} {P : α → β → Prop} {a e} (h : List.Forall₂ P a e) (i : ℕ) : Option.Rel P a[i]? e[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons p _ ih => cases i; exacts [.some p, ih _]
theorem forall₂_set {α β} {P : α → β → Prop} {a c} (h : List.Forall₂ P a c) (i : ℕ) {x y} (p : P x y) :
    List.Forall₂ P (a.set i x) (c.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons q h ih => cases i; exacts [.cons p h, .cons q (ih _)]

theorem record_round {r : Record} {bs} (e : r.bytes = .ok bs) (h : r.handle.length = 32) (k : r.stretch.ok)
    (v : r.envelope.length = num(64 + digestBytes)) : Record.read.all bs = .ok r := by
  unfold Record.bytes at e
  cases p : put8 r.kref with
  | error _ => rw [p] at e; cases e
  | ok x =>
    rw [p] at e; cases e
    refine Parser.all_eq_ok.2 ?_
    simp only [Record.read, List.cons_append, List.append_assoc]
    rw [Parser.bind_of_ok (show num 1 (1 :: (x ++ _)) = .ok (1, x ++ _) from num_eq_ok.2 ⟨[1], rfl, rfl, rfl⟩)]
    erw [if_neg (by decide)]
    rw [Parser.bind_of_ok (field8_eq_ok.2 ⟨x, p, rfl⟩), Parser.bind_of_ok (take_eq_ok.2 ⟨h, rfl⟩),
      Parser.bind_of_ok (Stretch.read_eq_ok.2 ⟨k, rfl⟩), Parser.bind_of_ok (take_eq_ok.2 ⟨v, (List.append_nil _).symm⟩)]
    rfl

/-- The post-condition of a call. -/
abbrev Post {β : Type} (o : β × Back ℕ ℕ × HS X) (o' : β × Sym × HS X) (l : Lg O) : Prop :=
  o.1 = o'.1 ∧ o'.2.2 = eraseH X o.2.2 ∧ R ob hard ω b d l o.2.2 o.2.1 o'.2.1
abbrev Run {β : Type} (l : Lg O) (s : HS X) (c : Hon ℕ ℕ ℕ (β × Back ℕ ℕ)) (c' : Hon ℕ ℕ ℕ (β × Sym)) : Prop :=
  PR (ef := ef) (blank := blank) ob ω (Post (hard := hard) (ω := ω) (b := b) (d := d)) l
    ((fun o => (o.1.1, o.1.2, o.2)) <$> c.sim (hcall hard S X ver) s)
    ((fun o => (o.1.1, o.1.2, o.2)) <$> c'.sim (scall hard S X ver) (eraseH X s))

theorem T.run {α α' β} {l} {s : HS X} {c : Party ℕ ℕ ℕ α} {c' : Party ℕ ℕ ℕ α'} {Φ} (h : T hard S ver ω l s c c' Φ)
    {f : Except Err α → β × Back ℕ ℕ} {f' : Except Err α' → β × Sym}
    (hf : ∀ r r' l' s', l ⊆ l' → Ext s s' → Res (fun x y => Φ x y l' s') r r' →
      (f r).1 = (f' r').1 ∧ R ob hard ω b d l' s' (f r).2 (f' r').2) :
    Run (ω := ω) (b := b) (d := d) (hard := hard) (S := S) (ver := ver) l s (f <$> c.run) (f' <$> c'.run) := by
  unfold Run
  erw [sim_map, sim_map, Functor.map_map, Functor.map_map]
  exact PR.map h fun o o' l' e x => have := hf _ _ l' _ e x.2.1 x.2.2; ⟨this.1, x.1, this.2⟩

variable (hd : d.length = 32)
include hd in
/-- A first step. -/
theorem begin_run {l} {s : HS X} {a : Back ℕ ℕ} {c : Sym} (h : R ob hard ω b d l s a c) (cf : Cfg) (v : Sides) (en : Bool)
    {first : Web ℕ → Party ℕ ℕ ℕ (Bytes × Job ℕ)} {first' : Web ℕ → Party ℕ ℕ ℕ (Bytes × JobS)}
    (hf : ∀ w : Web ℕ, w.decoy = d → w.stretch.ok → T hard S ver ω l s (first w) (first' { w with decoy := zeros 32 })
      fun x y l s => x.1 = y.1 ∧ JR ob hard ω b l s x.2 y.2 ∧ y.2.v = v ∧ y.2.kind.isNone = en) :
    Run (ω := ω) (b := b) (d := d) (hard := hard) (S := S) (ver := ver) l s
      ((fun o => (o.1, { a with shop := o.2, jobs := a.jobs ++ [(v, en)] })) <$>
        a.shop.begin { cf with decoy := a.decoy } first) (c.begin cf first') := by
  simp only [Shop.begin, Sym.begin, Functor.map_map]
  refine T.run (Φ := fun x y l s => x.1 = y.1 ∧ JR ob hard ω b l s x.2 y.2 ∧ y.2.v = v ∧ y.2.kind.isNone = en) ?_ ?_
  · simp only [Cfg.web, bind_assoc, pure_bind, h.keys, h.decoy]
    exact .check _ (by simp [hd, zeros]) fun e => .need _ _ fun k _ => hf _ rfl (by simpa using (of_decide_eq_true e).1)
  · intro r r' l' s' e x p
    have g := h.mono e x
    have sd : ∀ o : Option JobS, (∀ y, o = some y → y.v = v ∧ y.kind.isNone = en) → ∀ (j : ℕ) y,
        (c.jobs ++ [o])[j]?.join = some y → (a.jobs ++ [(v, en)])[j]? = some (y.v, y.kind.isNone) := fun o ho j y m => by
      by_cases n : j < c.jobs.length
      · rw [List.getElem?_append_left n] at m
        rw [List.getElem?_append_left (h.len ▸ n), h.sides j y m]
      · rw [List.getElem?_append_right (by omega)] at m
        rw [List.getElem?_append_right (by have := h.len; omega), h.len]
        rcases k : j - c.jobs.length with _ | k <;> simp [k] at m ⊢
        exact ⟨(ho y m).1.symm, by rw [← (ho y m).2]⟩
    rcases r with _ | r <;> rcases r' with _ | r' <;> try exact p.elim
    · cases (p : _ = _)
      exact ⟨rfl, { g with
        len := by simp [h.len]
        jobs := List.rel_append g.jobs (.cons .none .nil)
        sides := sd none (by simp) }⟩
    · exact ⟨congrArg Except.ok p.1, { g with
        len := by simp [h.len]
        jobs := List.rel_append g.jobs (.cons (.some p.2.1) .nil)
        sides := sd (some r'.2) (by rintro _ ⟨⟩; exact p.2.2) }⟩

omit [Fintype O] [Nonempty O] in
theorem xOf_length (pw) : (xOf ω pw).length = num(digestBytes) := length_hashF _ (by decide) ..

/-- The requests, with the job that they open. -/
theorem go_T {l} {s : HS X} (w : Web ℕ) {r r' : Record} (hr : Fit r r') (n) (v : Sides) {pw} (hp : pw = pick b v.2)
    (i : InH ω l "input" [pw]) (kind kind') (hk : KR ob hard ω l r (pick b v.1) pw kind kind') :
    T hard S ver ω l s (start shape w (pick b v.1) (xOf ω pw) r n >>= fun o => Pure.pure (o.1, ⟨o.2, pw, kind⟩))
      (Sym.go shape { w with decoy := zeros 32 } r' n v kind')
      fun x y l s => x.1 = y.1 ∧ JR ob hard ω b l s x.2 y.2 ∧ y.2.v = v ∧ y.2.kind.isNone = kind'.isNone := by
  simp only [Sym.go, map_eq_pure_bind]
  refine (T.start shape (xOf_length pw) rfl _ hr.1 n).bind ?_
  rintro ⟨m, p⟩ ⟨_, p'⟩ l' s' e - ⟨rfl, h1, h2, q⟩
  dsimp only at h1 h2 q
  subst h1 h2
  exact .ok ⟨rfl, ⟨rfl, hp, hr, e i, q, hk.mono e⟩, rfl, rfl⟩

omit [Fintype O] [Nonempty O] in
theorem enclose_parts (k c) {s n : Bytes} (hs : s.length = 32) (hn : n.length = 32) :
    (encloseF (fn ω) k c s n).length = num(64 + digestBytes) ∧ (encloseF (fn ω) k c s n).drop 64 =
      hashF (fn ω) num(digestBytes) "envelope tag" (k :: (encloseF (fn ω) k c s n).take 64 :: c) := by
  have h64 : (n ++ maskF (fn ω) "envelope pad" [k, n] s).length = 64 := by simp [hs, hn]
  exact ⟨by rw [length_encloseF, hs, hn], by simp only [encloseF, List.take_left' h64, List.drop_left' h64]⟩

omit [Fintype O] [Nonempty O] in
theorem verdict {l : Lg O} (nb : ¬ Bad ob l) {r : Record} {tag account pw} {q : Uc.Index × Bytes} {ex}
    (i₁ : InH ω l "input" [pw]) (i₂ : InP ω l (q.1, q.2, xOf ω pw))
    (i₃ : InH ω l "rw" (rwIn hard ω r tag (xOf ω pw) (ob (val ω (q.1, q.2, xOf ω pw)))))
    (i₄ : InH ω l "envelope tag" [rwF (fn ω) hard r.stretch r.kref tag (xOf ω pw) (ob (val ω (q.1, q.2, xOf ω pw))),
      r.envelope.take 64, str "harden", account])
    (h : r.envelope = zeros num(64 + digestBytes) ∧ ex = none ∨ ∃ tag lab pw', Made ob hard ω l r tag lab account pw' ∧
      (ex = some (tag, lab) ∧ pw = pw' ∨ ex = none ∧ pw ≠ pw')) :
    hashF (fn ω) num(digestBytes) "envelope tag" [rwF (fn ω) hard r.stretch r.kref tag (xOf ω pw) (ob (val ω (q.1, q.2, xOf ω pw))),
      r.envelope.take 64, str "harden", account] = r.envelope.drop 64 ↔ ex = some (tag, enc q) := by
  rcases h with ⟨z, rfl⟩ | ⟨tag', _, pw', ⟨p, s, n, rfl, hs, hn, e, j₁, j₂, j₃, j₄⟩, h⟩
  · exact ⟨fun e => (nb (.inr (.inr ⟨_, _, i₄, e.trans (by rw [z]; rfl)⟩))).elim, by simp⟩
  · have k := (enclose_parts (ω := ω) (rwF (fn ω) hard r.stretch r.kref tag' (xOf ω pw') (ob (val ω (p.1, p.2, xOf ω pw'))))
      [str "harden", account] hs hn).2
    rw [← e] at k
    rw [k]
    constructor
    · intro h'
      have a := inH_inj ω nb i₃ j₃ (List.cons.inj (inH_inj ω nb i₄ j₄ h')).1
      simp only [rwIn, List.cons.injEq, true_and] at a
      obtain ⟨rfl, -, x, y, -⟩ := a
      cases inH_inj ω nb i₁ j₁ x
      have := inP_inj ω nb i₂ j₂ y
      obtain rfl : q = p := by simp only [Prod.mk.injEq] at this; exact Prod.ext this.1 this.2.1
      rcases h with h | h; exacts [h.1, (h.2 rfl).elim]
    · rintro rfl
      rcases h with ⟨h, rfl⟩ | h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [h.1, enc_inj h.2]
      · cases h.1

theorem enrolled_T {l} {s : HS X} {r : Record} {p' : Waiting ℕ} {v : Sides} {secret} (resp)
    (h3 : Fit r p'.record) (h4 : InH ω l "input" [pick b v.2]) (h5 : ∀ p ∈ p'.states, Has s p.1 (xOf ω (pick b v.2)))
    (h6 : secret.length = 32) :
    T hard S ver ω l s (enrolled ⟨pick b v.1, xOf ω (pick b v.2), p'.tag, r, p'.states⟩ secret resp)
      (do let lab ← agree p'.states resp; discard (Pw.lift p'.record.bytes); Pure.pure lab)
      fun bs lab l _ => SR ob hard ω b l (bs, v) (p'.record, p'.tag, lab, v) := by
  simp only [enrolled, Waiting.rw, enclose, bind_assoc, pure_bind]
  refine (T.agree _ resp h5).bind ?_
  rintro _ _ l₁ s₁ e₁ - ⟨q, rfl, iq, rfl⟩
  refine .rwL fun l₂ e₂ i₂ => .randL fun n hn => .maskL h6 fun l₃ e₃ => .hashL fun l₄ e₄ i₄ => ?_
  have eb : ∀ e, ({ r with envelope := e } : Record).bytes = (fun x => 1 :: x ++ r.handle ++ r.stretch.bytes ++ e) <$>
    put8 r.kref := fun e => by simp only [Record.bytes]; cases put8 r.kref <;> rfl
  generalize hrw : rwF (fn ω) hard r.stretch r.kref p'.tag (xOf ω (pick b v.2))
    (ob (val ω (q.1, q.2, xOf ω (pick b v.2)))) = rw at i₄ ⊢
  have m : Made ob hard ω l₄ { r with envelope := encloseF (fn ω) rw [str "harden", pick b v.1] secret n } p'.tag (enc q)
      (pick b v.1) (pick b v.2) := by
    have h64 : (n ++ maskF (fn ω) "envelope pad" [rw, n] secret).length = 64 := by simp [h6, hn]
    refine ⟨q, secret, n, rfl, h6, hn, ?_⟩
    simp only [hrw]
    exact ⟨trivial, e₄ (e₃ (e₂ (e₁ h4))), e₄ (e₃ (e₂ iq)), e₄ (e₃ i₂), by
      simpa only [encloseF, List.take_left' h64] using i₄⟩
  have rd := fun bs e => record_round (bs := bs)
    (r := { r with envelope := encloseF (fn ω) rw [str "harden", pick b v.1] secret n }) e h3.2.1 h3.2.2
    (enclose_parts _ _ h6 hn).1
  change T hard S ver ω l₄ s₁ (Pw.lift (Record.bytes { r with envelope := encloseF (fn ω) rw _ secret n })) _ _
  have e' : p'.record.bytes = _ := h3.1 ▸ eb _
  rw [e']
  rw [eb] at rd ⊢
  cases e : put8 r.kref
  · exact .err _
  · rw [e] at rd
    exact .ok ⟨rfl, _, rd _ rfl, ⟨h3.1, h3.2⟩, m⟩

theorem verified_T {l} {s : HS X} {r : Record} {p' : Waiting ℕ} {v : Sides} {rc ex stale} (resp)
    (h3 : Fit r p'.record) (h4 : InH ω l "input" [pick b v.2]) (h5 : ∀ p ∈ p'.states, Has s p.1 (xOf ω (pick b v.2)))
    (h6 : KR ob hard ω l r (pick b v.1) (pick b v.2) (.inr (rc, stale)) (some (ex, stale))) :
    T hard S ver ω l s (verified ⟨pick b v.1, xOf ω (pick b v.2), p'.tag, r, p'.states⟩ stale resp)
      (do let lab ← agree p'.states resp; Pw.check .denied (ex = some (p'.tag, lab)))
      fun o _ l _ => OR' ω b l (o, pick b v.2) (p'.record.handle, stale, v) := by
  have h6 := h6.2
  simp only [verified, Waiting.rw, disclose, bind_assoc, pure_bind]
  refine (T.agree _ resp h5).bind ?_
  rintro _ _ l₁ s₁ e₁ - ⟨q, rfl, iq, rfl⟩
  have len : r.envelope.length = num(64 + digestBytes) := by
    rcases h6 with ⟨z, -⟩ | ⟨_, _, _, ⟨_, _, _, -, hs, hn, e, -⟩, -⟩
    · simp [z, zeros]
    · rw [e]; exact (enclose_parts _ _ hs hn).1
  refine .rwL fun l₂ e₂ i₂ => ?_
  rw [decide_eq_true len, Pw.check, if_pos rfl, pure_bind]
  refine .hashL fun l₃ e₃ i₃ => .nb fun nb => ?_
  rw [← bind_pure (Pw.check Err.denied (decide (ex = _)))]
  have e₀ := List.Subset.trans e₁ (List.Subset.trans e₂ e₃)
  refine .check _ (decide_eq_decide.2 (verdict nb (e₀ h4) (e₃ (e₂ iq)) (e₃ i₂) i₃
    (h6.imp_right fun ⟨t, a, p, m, y⟩ => ⟨t, a, p, m.mono e₀, y⟩))) fun _ => ?_
  refine .maskL (by simp [len]) fun l₄ e₄ => .ok ⟨?_, rfl, by simp [len], h3.1 ▸ h3.2.1, e₄ (e₀ h4)⟩
  rw [h3.1]

theorem ask_sim {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} (h : ∀ q, σ → Comp Q' R' (R q × σ)) (q s) (f : R q → α) :
    (f <$> Comp.ask q).sim h s = (fun o => (f o.1, o.2)) <$> h q s := rfl

theorem finish_run {l} {s : HS X} {a : Back ℕ ℕ} {c : Sym} (h : R ob hard ω b d l s a c) (u j resp) :
    Run (ω := ω) (b := b) (d := d) (hard := hard) (S := S) (ver := ver) l s
      (Back.step shape b (.finish j resp) a) (Sym.step shape u (.finish j resp) c) := by
  have hj := forall₂_get h.jobs j
  have cl : ∀ {l' s'}, l ⊆ l' → Ext s s' → ∀ lg dn, R ob hard ω b d l' s'
      { a with shop := { a.shop with jobs := a.shop.jobs.set j none, log := lg, denied := dn } }
      { c with jobs := c.jobs.set j none } := fun e x _ _ =>
    { h.mono e x with
      len := by simp [h.len]
      jobs := forall₂_set (h.mono e x).jobs j .none
      sides := fun i y m => h.sides i y (by
        by_cases n : j = i
        · subst n; by_cases k : j < c.jobs.length <;> simp [k] at m
        · simpa [List.getElem?_set_ne n] using m) }
  simp only [Back.step, Shop.step, Sym.step]
  have : Option.Rel (JR ob hard ω b l s) a.shop.jobs[j]?.join c.jobs[j]?.join := by
    revert hj; generalize a.shop.jobs[j]? = x; generalize c.jobs[j]? = y
    rintro (⟨_ | _⟩ | _); exacts [.some ‹_›, .none, .none]
  have sd := h.sides j
  revert this sd
  generalize a.shop.jobs[j]?.join = x; generalize c.jobs[j]?.join = y
  rintro (@⟨⟨p, pw, k⟩, ⟨p', v, k'⟩, h1, h2, h3, h4, h5, h6⟩ | _) sd
  swap; · exact .pure ⟨rfl, rfl, h⟩
  have sd := sd _ rfl
  dsimp only at h1 h2 h3 h4 h5 h6 sd
  obtain ⟨ac, x, tg, r, st⟩ := p
  simp only [Waiting.mk.injEq, true_and] at h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
  dsimp only at h3 h6
  subst h2
  rcases k with secret | ⟨rc, stale⟩ <;> rcases k' with _ | ⟨ex, stale'⟩ <;> try exact h6.elim
  · simp only [Functor.map_map]
    refine T.run (enrolled_T resp h3 h4 h5 h6) ?_
    · rintro (_ | bs) (_ | lab) l' s' e x p <;> try exact p.elim
      · cases (p : _ = _); exact ⟨rfl, by simpa [Except.toOption] using cl e x _ _⟩
      · refine ⟨rfl, ?_⟩
        simp only [sd, Option.isNone_none]
        exact { cl e x _ _ with stored := List.rel_append (h.mono e x).stored (.cons p .nil) }
  · simp only [Functor.map_map]
    obtain rfl := h6.1
    refine T.run (verified_T resp h3 h4 h5 h6) ?_
    · rintro (_ | o) (_ | _) l' s' e x p <;> try exact p.elim
      · cases (p : _ = _); exact ⟨rfl, by simpa [Except.toOption] using cl e x _ _⟩
      · refine ⟨rfl, ?_⟩
        simp only [sd, Option.isNone_some]
        exact { cl e x [] [] with
          opened := List.rel_append (h.mono e x).opened (.cons p .nil)
          osides := by simp [h.osides, Except.toOption] }

include hd in
theorem step_run {l} {s : HS X} {a : Back ℕ ℕ} {c : Sym} (h : R ob hard ω b d l s a c) (q : Blind) (u : Bytes)
    (hu : ∀ n, c.need q = some n → u = hashF (fn ω) 32 "decoy handle" [d, pick b n]) :
    Run (ω := ω) (b := b) (d := d) (hard := hard) (S := S) (ver := ver) l s
      (Back.step shape b q a) (Sym.step shape u q c) := by
  have no : Run (ω := ω) (b := b) (d := d) (hard := hard) (S := S) (ver := ver) l s
      (Pure.pure ((.error .malformed : Except Err Bytes), a)) (Pure.pure (.error .malformed, c)) := .pure ⟨rfl, rfl, h⟩
  rcases q with ⟨pk, k⟩ | ⟨cf, ac, pw, sc⟩ | ⟨cf, i | ac, pw⟩ | ⟨cf, i⟩ | ⟨j, r⟩
  · simp only [Back.step, Shop.step, Sym.step, Functor.map_map, Run]
    have := load_erase hard S X ver pk k s
    erw [ask_sim, ask_sim, show scall hard S X ver (.oprf (.validate pk k)) (eraseH X s) = _ from this]
    refine PR.map (PR.map (Ψ := fun o o' l' => Post (hard := hard) (ω := ω) (b := b) (d := d) (o.1.1, o.1.2, o.2)
      (o'.1.1, o'.1.2, o'.2) l') (Φ := fun o o' _ => o' = Prod.map id (eraseH X) o ∧ Ext s o.2) ?_ ?_) fun _ _ _ _ => id
    · rw [← id_map (hcall ..)]
      conv => enter [6]; rw [id_map]
      exact (PR.of_bis (load_bis pk k s) l).map fun o _ _ _ ⟨e, x, _⟩ => ⟨e ▸ rfl, x⟩
    · rintro o _ l' e ⟨rfl, x⟩
      exact ⟨rfl, rfl, { h.mono e x with keys := by simp [h.keys] }⟩
  · simp only [Back.step, Sym.step]
    split_ifs with e
    · exact no
    refine begin_run hd h cf _ true fun w _ ok => ?_
    simp only [enrol, bind_assoc, pure_bind, Option.elim]
    refine .check _ (by cases b <;> simp_all [pick]) fun n => .rand fun r hr => ?_
    simp only [enrolment, bind_assoc, pure_bind]
    refine .need _ _ fun sh _ => .hashL fun l' x i => ?_
    exact go_T w (r := w.blank r) ⟨rfl, hr, ok⟩ _ (ac, pw) rfl i (.inl _) none (show _ = 32 from of_decide_eq_true n)
  · simp only [Back.step, Sym.step]
    have := forall₂_get h.stored i
    revert this; generalize a.stored[i]? = x; generalize c.stored[i]? = y
    rintro (@⟨⟨bs, ac, e⟩, ⟨r', tg, lab, _⟩, rfl, r, p, f, m⟩ | _)
    swap; · exact no
    dsimp only at p f m ⊢
    split_ifs with n₁ n₂
    · exact no
    all_goals
      refine begin_run hd h cf _ false fun w _ ok => ?_
      simp only [verify, bind_assoc, pure_bind, Option.elim, p]
      refine .hashL fun l₁ x₁ _ => T.hashL (k := fun x => start shape w _ x r 1 >>= _) fun l₂ x₂ i => ?_
      refine go_T w f 1 (ac, pw) rfl i (.inr _) _ ⟨by rw [f.1]; rfl, .inr ⟨tg, lab, _, m.mono (List.Subset.trans x₁ x₂), ?_⟩⟩
      cases b <;> simp_all [pick]
  · simp only [Back.step, Sym.step, h.unknown]
    split_ifs with n
    · exact no
    rw [hu ac (by simp only [Sym.need, if_neg n])]
    refine begin_run hd (a := { a with unknown := ac :: c.unknown }) (c := { c with unknown := ac :: c.unknown })
      { h with unknown := rfl } cf _ false fun w e ok => ?_
    simp only [verify, bind_assoc, pure_bind, Option.elim, e]
    refine .hashL fun l₁ x₁ _ => .hashL fun l₂ x₂ i => ?_
    exact go_T w (r := w.blank _) ⟨rfl, length_hashF _ (by decide) .., ok⟩ 1 (ac, pw) rfl i (.inr _) _ ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · simp only [Back.step, Sym.step, h.osides, List.getElem?_map]
    have := forall₂_get h.opened i
    revert this
    cases e : c.opened[i]? with
    | none => exact fun _ => no
    | some o =>
      intro this
      obtain ⟨⟨o', pw⟩, e', h1, h2, h3, h4, h5⟩ : ∃ x, a.shop.opened[i]? = some x ∧ OR' ω b l x o := by
        revert this; generalize a.shop.opened[i]? = x; rintro ⟨_⟩; exact ⟨_, rfl, ‹_›⟩
      refine begin_run hd h cf _ true fun w _ ok => ?_
      dsimp only at h1 h2 h3 h5
      rw [e', h1]
      simp only [Pw.need, rekey, enrolment, bind_assoc, pure_bind]
      refine .need _ _ fun sh _ => ?_
      cases st : o.2.1
      · exact .err _
      · exact go_T w (r := w.blank o.1) ⟨rfl, h4, ok⟩ _ o.2.2 h2 h5 (.inl _) none h3
  · exact finish_run h ..

end Sylvanite.Pw.Obl
