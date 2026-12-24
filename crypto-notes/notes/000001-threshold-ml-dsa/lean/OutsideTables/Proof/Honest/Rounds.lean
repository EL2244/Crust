import OutsideTables.Proof.Honest.Defs

/-! # One list, from List to its end -/
noncomputable section
namespace OutsideTables.Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal signature Valid commitment)
open MoulinTables (Name Item Position Plus Fp Result firstRank chalAt hashAt statistic offset committed)
variable {p : Profile} {Q σ τ : Type} {A : Q → Type}

/-! ## The hash -/
section Hash
variable {h : (x : Q) → σ → PMF (A x × σ)} {f : Bytes → Prog Q A Out} {H : Bytes → Out} (hf : ∀ x s, All h (f x) s fun o t => o = H x ∧ t = s)
include hf
theorem all_digest (k : PK) (m : Bytes) (s : σ) : All h (digest f k m) s fun o t => o = take 64 (H (take 64 (H k.encode) ++ m)) ∧ t = s := by
  unfold digest
  refine (hf _ s).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (hf _ _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact .pure ⟨rfl, rfl⟩
theorem all_challenge (mu : Bytes) (w : High) (s : σ) : All h (challengeOf f mu w) s fun o t =>
    o = (take 48 (H (mu ++ w1Encode w)), sampleInBall (H (take 48 (H (mu ++ w1Encode w))))) ∧ t = s := by
  unfold challengeOf
  refine (hf _ s).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (hf _ _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact .pure ⟨rfl, rfl⟩
theorem all_accepts (k : PK) (m : Bytes) (g : Sig) (s : σ) : All h (accepts f 55 k m g) s fun o t => (o ↔ Valid H k m g) ∧ t = s := by
  simp only [accepts, verify, recompute, digest, bind_assoc, pure_bind]
  iterate 4 (refine (hf _ _).bind ?_; rintro _ _ ⟨rfl, rfl⟩)
  refine .pure ⟨?_, rfl⟩
  simp only [Valid, accepts, verify, recompute, digest, pure_bind]
  exact ⟨fun x => congrArg Prog.ret (eq_true x), fun x => of_eq_true (Prog.ret.inj x)⟩
end Hash

/-! ## What a list tells -/
/-- The table only grows. -/
def Grows (T T' : Shifts p) : Prop := ∀ z y, T z = some y → T' z = some y
theorem Grows.refl (T : Shifts p) : Grows T T := fun _ _ => id
theorem Grows.trans {T T' T'' : Shifts p} (a : Grows T T') (b : Grows T' T'') : Grows T T'' := fun z y e => b z y (a z y e)
theorem grows_update {T : Shifts p} {z y} (h : ∀ y', T z = some y' → y = y') : Grows T (update T z (some y)) := fun z' y' e => by
  by_cases x : z' = z
  · subst x; rw [update_self, h y' e]
  · rwa [update_of_ne x]
section Told
variable (H : Bytes → Out) (key : Key) (I : MoulinTables.Vault p.helpers) (Y : Name → Vec 5 Fq) (help : Name → Pair) (l : Listing p) (e : Seeds p) (T : Shifts p)
/-- Position `i` has the shift `y` and the pick `π`. -/
def Drawn (i : ℕ) (y : Plus) (π : Pick) : Prop := T (e, l, i) = some y ∧ pickAt H key l i y = some π
def Refuses (i : ℕ) : Prop := ∃ y π, Drawn H key l e T i y π ∧ ¬ I.Passes key (l.at i) π.chal
def Bad : Prop := ∃ i < l.positions.length, ∃ y, T (e, l, i) = some y ∧ pickAt H key l i y = none
/-- The assembled signature. -/
def made (i : ℕ) (y : Plus) (π : Pick) : Sig := let a := l.at i
  signature key.pub π.tilde π.chal (Moulin.bucket (Moulin.offsetBy key.1.2 (a.commit + Moulin.phase (key.1.2.app (modq y.int))) π.offset))
    (Y a.attempt + modq (scale π.chal key.2.1) + modq (help a.attempt).1 + modq y.int + offset π.offset)
def Released (i done : ℕ) (r : Option Result) : Prop := ∃ y π, (∀ i' < i, Refuses H key I l e T i') ∧ Drawn H key l e T i y π ∧ i < done ∧
  done ≤ l.positions.length ∧ I.Passes key (l.at i) π.chal ∧ let g := made key Y help l i y π
  r = some ⟨i, done, g, if Valid H key.pub.pk l.msg g then some g else none⟩
def Told (r : Option Result) : Prop := r = none ∧ (Bad H key l e T ∨ ∀ i < l.positions.length, Refuses H key I l e T i) ∨
  ∃ i done, Released H key I Y help l e T i done r
variable {H key I Y help l e T} {T' : Shifts p} (g : Grows T T')
include g
theorem Drawn.grow {i y π} (h : Drawn H key l e T i y π) : Drawn H key l e T' i y π := ⟨g _ _ h.1, h.2⟩
theorem Refuses.grow {i} (h : Refuses H key I l e T i) : Refuses H key I l e T' i := let ⟨y, π, a, b⟩ := h; ⟨y, π, a.grow g, b⟩
theorem Told.grow {r} (h : Told H key I Y help l e T r) : Told H key I Y help l e T' r := by
  rcases h with ⟨a, ⟨i, hi, y, b, c⟩ | b⟩ | ⟨i, done, y, π, a, b, c⟩
  exacts [.inl ⟨a, .inl ⟨i, hi, y, g _ _ b, c⟩⟩, .inl ⟨a, .inr fun i hi => (b i hi).grow g⟩, .inr ⟨i, done, y, π, fun i' h => (a i' h).grow g, b.grow g, c⟩]
end Told
theorem Frame.refl (B : Book p) : Frame B B := ⟨rfl, rfl, rfl, rfl, fun _ => id⟩
theorem Frame.trans {B B' B'' : Book p} (a : Frame B B') (b : Frame B' B'') : Frame B B'' :=
  ⟨b.key.trans a.key, b.orders.trans a.orders, b.took.trans a.took, b.kept.trans a.kept, fun _ x => b.signed (a.signed x)⟩

/-! ## The rounds -/
variable {w : World p Q A σ τ} {hs : Hands p Q A τ} {H : Bytes → Out} {key : Key} {I : MoulinTables.Vault p.helpers} {Y : Name → Vec 5 Fq}
  {Cs : Finset p.Holder} {v : Choices p} {s₀ : Sealed p} {help : Name → Pair} {l : Listing p} {e : Seeds p} {B₀ : Book p} {T₀ : Shifts p}
variable (w B₀ T₀) in
/-- What holds at each time of a list. -/
structure Base (s : σ) : Prop where
  (inv : w.Inv s) (tidy : Tidy (w.shifts s)) (grows : Grows T₀ (w.shifts s)) (frame : Frame B₀ (w.book s))
variable (w H key I Cs l e B₀ T₀) in
/-- The state before the Answer at position `i`. -/
structure At (held : List (Plus × Pick × τ)) (i : ℕ) (s : σ) : Prop where
  base : Base w B₀ T₀ s
  phase : Phase key I Cs l e ((held.map (·.2)).map (·.1)) i B₀ (w.book s)
  along : w.Along l e (held.map (·.2)) i s
  drawn : ∀ k x, held[k]? = some x → Drawn H key l e (w.shifts s) k x.1 x.2.1
  le : i ≤ held.length ∧ held.length ≤ l.positions.length
  refused : ∀ i' < i, Refuses H key I l e (w.shifts s) i'
variable (m : Meets w hs H key I Y Cs v s₀) (hb : OfBatch v s₀ l) (rd : Ready key Cs l B₀)
include m hb rd

theorem prepare_run {held i s} (h : At w H key I Cs l e B₀ T₀ held i s) (lt : held.length < l.positions.length) :
    All w.host (hs.prepare key.pub l e held.length) s fun o t =>
      o = none ∧ Base w B₀ T₀ t ∧ Bad H key l e (w.shifts t) ∨ ∃ x, o = some x ∧ At w H key I Cs l e B₀ T₀ (held ++ [x]) i t := by
  unfold Hands.prepare
  refine (m.plus e l held.length s h.base.inv (h.base.frame.key.trans rd.key)).bind fun y t ⟨inv, bk, sh, old, al⟩ => ?_
  have g : Grows (w.shifts s) (w.shifts t) := sh ▸ grows_update old
  have base : Base w B₀ T₀ t := ⟨inv, fun e' l' i' x => by
      rw [sh] at x
      by_cases c : (e', l', i') = (e, l, held.length)
      · obtain ⟨-, rfl, rfl⟩ : e' = e ∧ l' = l ∧ i' = held.length := by simpa using c
        exact lt
      · exact h.base.tidy e' l' i' (by rwa [update_of_ne c] at x),
    h.base.grows.trans g, bk ▸ h.base.frame⟩
  have got : w.shifts t (e, l, held.length) = some y := by rw [sh, update_self]
  refine (all_digest m.hash _ _ t).bind fun mu t' ⟨e1, e2⟩ => ?_
  subst e1; subst t'
  refine (All.each (Inv := (· = t)) (out := fun j o => o = (hashAt H key (p := p.helpers) ⟨∅, l.msg, 0, []⟩ (l.at held.length) y j,
      chalAt H key (p := p.helpers) ⟨∅, l.msg, 0, []⟩ (l.at held.length) y j)) (fun j u hu => ?_) rfl).bind ?_
  · subst u; exact (all_challenge m.hash _ _ _).mono fun _ _ x => ⟨x.2, x.1⟩
  intro c t' ⟨e2, hc⟩
  subst t'
  obtain rfl : c = _ := funext hc
  dsimp only
  cases fr : firstRank (chalAt H key (p := p.helpers) ⟨∅, l.msg, 0, []⟩ (l.at held.length) y) with
  | none => exact .pure (.inl ⟨rfl, base, _, lt, y, got, by simp only [pickAt, fr, Option.map_none]⟩)
  | some j =>
    have pk : pickAt H key l held.length y = some _ := congrArg (Option.map _) fr
    have := m.ahead l e (held.map (·.2)) i B₀ t y _ hb inv rd (bk ▸ h.phase) (al _ _ _ _ h.along) (by simpa using h.le.1) (by simpa using lt)
      (by simpa using got) (by simpa using pk)
    rw [List.length_map] at this
    refine .map (this.mono fun x u ⟨inv', sh', ph, al'⟩ => .inr ⟨_, rfl, ⟨inv', sh' ▸ base.tidy, sh' ▸ base.grows, ph.1⟩,
      by simpa [Key.pub] using ph, by simpa [Key.pub] using al', fun k z hz => ?_, by simp; have := h.le; omega, fun i' hi => sh' ▸ (h.refused i' hi).grow g⟩)
    · rw [sh']
      by_cases c : k < held.length
      · exact (h.drawn k z (by rwa [List.getElem?_append_left c] at hz)).grow g
      · obtain rfl : k = held.length := by have := (List.getElem?_eq_some_iff.1 hz).1; simp at this; omega
        obtain rfl : z = _ := by simpa using hz.symm
        exact ⟨got, pk⟩

theorem fill_run (n : ℕ) {held i s} (h : At w H key I Cs l e B₀ T₀ held i s) (le : held.length + n ≤ l.positions.length) :
    All w.host (hs.fill key.pub l e n held) s fun o t => o = none ∧ Base w B₀ T₀ t ∧ Bad H key l e (w.shifts t) ∨
      ∃ held', o = some held' ∧ held'.length = held.length + n ∧ At w H key I Cs l e B₀ T₀ held' i t := by
  induction n generalizing held s with
  | zero => exact .pure (.inr ⟨_, rfl, rfl, h⟩)
  | succ n ih =>
    rw [Hands.fill]
    refine (prepare_run m hb rd h (by omega)).bind ?_
    rintro _ t (⟨rfl, b⟩ | ⟨x, rfl, a⟩)
    · exact .pure (.inl ⟨rfl, b⟩)
    · exact (ih a (by simp; omega)).mono fun o u k => k.imp_right fun ⟨z, a, b, c⟩ => ⟨z, a, by simp at b; omega, c⟩

theorem rounds_run (lead : ℕ → ℕ) (n : ℕ) {held i s} (h : At w H key I Cs l e B₀ T₀ held i s) (hn : i + n = l.positions.length) :
    All w.host (hs.rounds key.pub help l e lead n i held) s fun o t => Base w B₀ T₀ t ∧ Told H key I Y help l e (w.shifts t) o ∧
      ∀ r ∈ o, Ended Cs l r.position r.masked B₀ (w.book t) := by
  induction n generalizing held i s with
  | zero => exact .pure ⟨h.base, .inl ⟨rfl, .inr fun i' hi => h.refused i' (by omega)⟩, nofun⟩
  | succ n ih =>
    rw [Hands.rounds]
    refine (fill_run m hb rd _ h (by have := h.le; omega)).bind ?_
    rintro _ t (⟨rfl, b, c⟩ | ⟨held', rfl, len, a⟩)
    · exact .pure ⟨b, .inl ⟨rfl, .inl c⟩, nofun⟩
    have lt : i < held'.length := by have := h.le; omega
    have at' := List.getElem?_eq_getElem lt
    generalize held'[i] = z at at'
    obtain ⟨y, π, x⟩ := z
    simp only [at']
    have dr := a.drawn i _ at'
    refine (m.test l e (held'.map (·.2)) i B₀ t π x hb a.base.inv rd a.phase a.along (by simpa using a.le.2) (by simp [at'])).bind
      fun z u ⟨inv, sh, k⟩ => ?_
    split_ifs at k with pa
    · obtain ⟨rfl, en⟩ := k
      rw [List.length_map] at en
      refine (all_accepts m.hash _ _ _ u).bind fun b u' ⟨hv, e2⟩ => ?_
      subst u'
      refine .pure ⟨⟨inv, sh ▸ a.base.tidy, sh ▸ a.base.grows, en.1⟩, .inr ⟨i, held'.length, y, π, sh ▸ a.refused, sh ▸ dr, lt, a.le.2, pa, ?_⟩, ?_⟩
      · obtain rfl := propext hv; rfl
      · intro r hr; obtain rfl := Option.some.inj hr; exact en
    · obtain ⟨rfl, ph, al⟩ := k
      exact ih ⟨⟨inv, sh ▸ a.base.tidy, sh ▸ a.base.grows, ph.1⟩, ph, al, sh ▸ a.drawn, ⟨lt, a.le.2⟩, fun i' hi => by
        rw [sh]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
        exacts [a.refused i' c, ⟨y, π, dr, pa⟩]⟩ (by omega)
omit rd in
/-- One list. -/
theorem serve_run (lead : ℕ → ℕ) {s} (inv : w.Inv s) (tidy : Tidy (w.shifts s)) (rd : Ready key Cs l (w.book s)) :
    All w.host (hs.serve key.pub help l lead) s fun o t => o.list = l ∧ Base w (w.book s) (w.shifts s) t ∧ l.msg ∈ (w.book t).signed ∧
      Told H key I Y help l o.seeds (w.shifts t) o.result ∧ ∀ r ∈ o.result, Ended Cs l r.position r.masked (w.book s) (w.book t) := by
  unfold Hands.serve
  refine (m.list l s hb inv rd).bind fun e t ⟨inv', sh, sg, ph, al⟩ => .map ?_
  let B₁ : Book p := { w.book s with signed := (w.book t).signed }
  have fr : Frame (w.book s) B₁ := ⟨rfl, rfl, rfl, rfl, ph.1.signed⟩
  have fr' : Frame B₁ (w.book t) := ⟨ph.1.key, ph.1.orders, ph.1.took, ph.1.kept, fun _ => id⟩
  refine (rounds_run (B₀ := B₁) (T₀ := w.shifts s) m hb ⟨rd.key, rd.form, rd.some, rd.sets, rd.free⟩ lead _
    ⟨⟨inv', sh ▸ tidy, sh ▸ .refl _, fr'⟩, ⟨fr', ph.2⟩, al, by simp, by simp, by simp⟩ (zero_add _)).mono fun o u ⟨b, c, d⟩ =>
      ⟨rfl, ⟨b.inv, b.tidy, b.grows, fr.trans b.frame⟩, b.frame.signed sg, c, fun r hr => ⟨fr.trans (d r hr).1, (d r hr).2⟩⟩

end OutsideTables.Honest
