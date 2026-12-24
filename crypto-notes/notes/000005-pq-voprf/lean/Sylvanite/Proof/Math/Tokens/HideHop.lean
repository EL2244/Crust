import Sylvanite.Proof.Math.Tokens.HideGame
/-! `hideAdv` on the model is request privacy. -/
open ENNReal
namespace Sylvanite.Tok.Hide
open Final Final.Model Final.Scheme Client Pub Vault

variable {pd : ℕ → Bytes} {s : Prop} {k : Kind} {U : ℕ} {Leak : Type}

structure Base (s : Prop) (k : Kind) (o o' : BObj pd) : Prop where
  cfg : CfgR s o.cfg o'.cfg
  ok : ConfigOk o.cfg
  kind : o.cfg.kind = k
  mem : o'.mem = o.mem
  wallet : o'.wallet = o.wallet
  key : o'.key = o.key
  opened : o'.opened = o.opened

def OR (s : Prop) (k : Kind) (W W' : ℕ → Bytes) (o o' : BObj pd) : Prop :=
  Base s k o o' ∧ Option.Rel (fun a a' => NR s o.cfg (W o.wallet) (W' o.wallet) o.pos a o'.pos a') o.todo o'.todo

structure WS (s : Prop) (k : Kind) (w w' : BWorld pd) : Prop where
  loads : w'.loads = w.loads
  starts : w'.starts = w.starts
  wallets : ∀ i, WR (w.wallets i) (w'.wallets i)
  objs : ∀ n : ℕ, Option.Rel (OR s k w.wallets w'.wallets) w.objs[n]? w'.objs[n]?

theorem NR.inv {c : Cfg pd} {cur cur' p a p' a'} (h : NR s c cur cur' p a p' a') :
    (a' = a ∧ a.isBlind = false ∧ ∀ x, a ≠ .header x) ∨ (∃ o w o' w', a = .swapW o w ∧ a' = .swapW o' w') ∨
    ∃ xs xs' tag, a = .blind xs tag ∧ a' = .blind xs' tag ∧ SameLengths (xs.map Inp.bytes) (xs'.map Inp.bytes) ∧
      (s → xs' = xs) := by
  have calm : ∀ {a : Act}, Calm a → a = a ∧ a.isBlind = false ∧ ∀ x, a ≠ .header x := fun {a} h => by
    cases a <;> simp_all [Calm, Action.isBlind]
  cases h
  case blind h _ =>
    refine .inr (.inr ⟨_, _, _, rfl, rfl, ?_, fun x => by
      rw [h.eq, h.same x]⟩)
    simp [SameLengths, inputs, inp, Inp.bytes, Inp.token, Token.input, Function.comp_def, h.len, h.len']
  case addSwap => exact .inr (.inl ⟨_, _, _, _, rfl, rfl⟩)
  case forgetSwap => exact .inr (.inl ⟨_, _, _, _, rfl, rfl⟩)
  all_goals first | exact .inl (calm ‹_›) | exact .inl ⟨rfl, rfl, by simp⟩

theorem NR.see {c : Cfg pd} {cur cur' p a p' a'} (h : NR s c cur cur' p a p' a') :
    seeB a = seeB a' ∧ a.ends = a'.ends := by
  obtain ⟨rfl, -⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, -⟩ := h.inv <;> exact ⟨rfl, rfl⟩

theorem enter_rel {w w' : BWorld pd} (h : WS s k w w') (n) {o o' x x'} (hb : Base s k o o')
    (hx : XR s o.cfg (w.wallets o.wallet) (w'.wallets o.wallet) x x') :
    (enter seeB Cred.header w n o x).1 = (enter seeB Cred.header w' n o' x').1 ∧
      WS s k (enter seeB Cred.header w n o x).2 (enter seeB Cred.header w' n o' x').2 := by
  obtain ⟨h1, h2⟩ := hx.2.see
  refine ⟨congrArg some h1, h.loads, h.starts, h.wallets, fun m => ?_⟩
  have hm := h.objs m
  have hl : m < w.objs.length ↔ m < w'.objs.length := by
    rw [← not_le, ← not_le, ← List.getElem?_eq_none_iff, ← List.getElem?_eq_none_iff]
    generalize w.objs[m]? = a at hm; generalize w'.objs[m]? = b at hm
    cases hm <;> simp
  simp only [enter, List.getElem?_set]
  by_cases e : n = m
  · subst e
    simp only [if_true, hl]
    split
    · refine .some ⟨⟨hb.cfg, hb.ok, hb.kind, hx.1.symm, hb.wallet, hb.key, ?_⟩, ?_⟩
      · simp only [← h2, hb.opened]
      · simp only [← h2]
        split
        · exact .none
        · exact .some hx.2
    · exact .none
  · simpa only [if_neg e] using hm

theorem create_rel {w w' : BWorld pd} (h : WS s k w w') {c c'} (r : CfgR s c c') (ok : ConfigOk c) (ok' : ConfigOk c') (i) :
    (create k w c i).1 = (create k w' c' i).1 ∧ WS s k (create k w c i).2 (create k w' c' i).2 := by
  have e : c'.kind = c.kind := by rw [r.eq]
  simp only [create, ok, ok', e, true_and]
  split
  · rename_i hc
    refine ⟨rfl, h.loads, h.starts, h.wallets, fun m => ?_⟩
    have hl : w.objs.length = w'.objs.length := by
      have k : ∀ m, m < w.objs.length ↔ m < w'.objs.length := fun m => by
        have hm := h.objs m
        rw [← not_le, ← not_le, ← List.getElem?_eq_none_iff, ← List.getElem?_eq_none_iff]
        generalize w.objs[m]? = a at hm; generalize w'.objs[m]? = b at hm
        cases hm <;> simp
      have := k w.objs.length; have := k w'.objs.length; omega
    simp only [List.getElem?_append, ← hl]
    split
    · exact h.objs m
    · cases m - w.objs.length
      · exact .some ⟨⟨r, ok, hc, rfl, rfl, rfl, rfl⟩, .none⟩
      · exact .none
  · exact ⟨rfl, h⟩

theorem begin_rel {w w' : BWorld pd} (h : WS s k w w') {n op} (x now) (h0 : op ≠ 0) :
    (begin w n op x now).1 = (begin w' n op x now).1 ∧ WS s k (begin w n op x now).2 (begin w' n op x now).2 := by
  have hm := h.objs n
  unfold begin
  generalize w.objs[n]? = a at hm; generalize w'.objs[n]? = b at hm
  cases hm with
  | none => exact ⟨rfl, h⟩
  | @some o o' hm =>
    obtain ⟨hb, ht⟩ := hm
    have := enter_rel h n (o := { o with opened := [] }) (o' := { o' with opened := [] }) { hb with opened := rfl }
      (xr_start (m := o.mem) (f := x.1) (o := x.2) (now := now) hb.ok hb.cfg h0)
    simpa only [hb.mem] using this

def ResR (r r' : Res Leak) : Prop := r'.2.1 = r.2.1 ∧ r'.2.2.1 = r.2.2.1 ∧
  Option.Rel (fun l l' => All num(digestBytes) l ∧ All num(digestBytes) l' ∧ l.length = l'.length) r.2.2.2 r'.2.2.2

theorem all_chunks {b : Bytes} : All 32 (chunks b) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range.1 hi
  simp; omega

theorem WS.swap {w w' : BWorld pd} (h : WS s k w w') {i x x'} (h1 : Succ (w.wallets i) x) (h2 : Succ (w'.wallets i) x')
    (h3 : WR x.bytes x'.bytes) :
    WS s k { w with wallets := Function.update w.wallets i x.bytes }
      { w' with wallets := Function.update w'.wallets i x'.bytes } := by
  refine ⟨h.loads, h.starts, fun j => ?_, fun m => ?_⟩
  · by_cases e : j = i
    · subst e; simpa using h3
    · simpa [Function.update_of_ne e] using h.wallets j
  · have hm := h.objs m
    dsimp only
    generalize w.objs[m]? = a at hm; generalize w'.objs[m]? = b at hm
    cases hm with
    | none => exact .none
    | @some o o' hm =>
      refine .some ⟨hm.1, ?_⟩
      have ht := hm.2
      by_cases e : o.wallet = i
      · subst e
        simp only [Function.update_self]
        generalize o.todo = a at ht; generalize o'.todo = b at ht
        cases ht with
        | none => exact .none
        | some ht => exact .some (ht.next h1 h2)
      · simpa only [Function.update_of_ne e] using ht

/-- What `after` needs of the two results of `apply`. -/
structure Applied (s : Prop) (k : Kind) (a a' : Act) (x x' : BEvent × BWorld pd × BObj pd) : Prop where
  ws : WS s k x.2.1 x'.2.1
  base : Base s k x.2.2 x'.2.2
  nr : NR s x.2.2.cfg (x.2.1.wallets x.2.2.wallet) (x'.2.1.wallets x.2.2.wallet) x.2.2.pos a x'.2.2.pos a'
  er : ER (x.2.1.wallets x.2.2.wallet) (x'.2.1.wallets x.2.2.wallet) a (x.1.typed x.2.2.pos) (x'.1.typed x'.2.2.pos)

theorem NR.typed {c : Cfg pd} {cur cur' p a p' a'} (h : NR s c cur cur' p a p' a') (h1 : a ≠ .readW)
    (h2 : ∀ n, a ≠ .random n) (h3 : ∀ r, a ≠ .finalize r) (ev : BEvent) : ER cur cur' a (ev.typed p) (ev.typed p') := by
  cases h <;> first | exact (h1 rfl).elim | exact (h2 _ rfl).elim | exact .plain ev h1 h2 h3

theorem NR.fail {c : Cfg pd} {cur cur' p a p' a'} (h : NR s c cur cur' p a p' a') (e) :
    ER cur cur' a ((BEvent.failed e).typed p) ((BEvent.failed e).typed p') := by
  cases h <;> exact .failed _ _

theorem apply_calm {w w' : BWorld pd} (h : WS s k w w') {o o' a} (hb : Base s k o o') (ha : Calm a)
    (hn : NR s o.cfg (w.wallets o.wallet) (w'.wallets o.wallet) o.pos a o'.pos a) (ev f) {r r' : Res Leak}
    (hr : ResR r r') : Applied s k a a (apply U w o ev f r a.bytes) (apply U w' o' ev f r' a.bytes) := by
  have t := hn.typed (by rintro rfl; exact ha) (by rintro _ rfl; exact ha) (by rintro _ rfl; exact ha)
  have hl : WS s k { w with loads := w.loads + 1 } { w' with loads := w'.loads + 1 } :=
    ⟨congrArg (· + 1) h.loads, h.starts, h.wallets, h.objs⟩
  cases a <;> try exact ha.elim
  case read r => simp only [Action.bytes, apply, if_pos (show r ≠ 2 from ha)]; exact ⟨h, hb, hn, t _⟩
  case swap r _ _ => simp only [Action.bytes, apply, if_pos (show r ≠ 2 from ha)]; exact ⟨h, hb, hn, t _⟩
  case validate =>
    simp only [Action.bytes, apply, hr.1, hr.2.1]
    split
    · exact ⟨hl, hb, hn, t _⟩
    · exact ⟨⟨hl.1, hl.2, hl.3, hl.4⟩, { hb with key := congrArg some h.loads }, hn, t _⟩
  case load =>
    simp only [Action.bytes, apply, hr.1]
    split
    · exact ⟨hl, hb, hn, t _⟩
    · exact ⟨⟨hl.1, hl.2, hl.3, hl.4⟩, { hb with key := congrArg some h.loads }, hn, t _⟩
  all_goals exact ⟨h, hb, hn, t _⟩

theorem apply_read (hU : 2 ^ 19 ≤ U) {w w' : BWorld pd} (h : WS s k w w') {o o'} (hb : Base s k o o')
    (hn : NR s o.cfg (w.wallets o.wallet) (w'.wallets o.wallet) o.pos .readW o'.pos .readW)
    (h1 : ∀ ev : BEvent, ev.typed o.pos = ev.wallet) (h2 : ∀ ev : BEvent, ev.typed o'.pos = ev.wallet) (ev f)
    {r r' : Res Leak} : Applied s k .readW .readW (apply U w o ev f r (.read 2)) (apply U w' o' ev f r' (.read 2)) := by
  simp only [apply, ne_eq, not_true, if_false, hb.wallet]
  refine ⟨h, hb, hn, ?_⟩
  dsimp only
  split
  · exact hn.fail _
  · obtain ⟨v, v', e, e', -⟩ := h.wallets o.wallet
    have l := dec_len e; have l' := dec_len e'
    have k : ∀ b : Bytes, b.length ≤ 2 ^ 19 → (ofBytes U (some b)).wallet = .wallet b (decWallet b) := fun b hb => by
      have h1 : b.length ≤ U := hb.trans hU
      have h2 : b.length ≤ maxRecord := hb.trans (by decide)
      simp [ofBytes, Option.filter, h1, BEvent.wallet, h2]
    rw [h1, h2, k _ l, k _ l']
    exact .wallet (h.wallets _)

theorem apply_swap {w w' : BWorld pd} (h : WS s k w w') {o o' a x a' x'} (hb : Base s k o o')
    (hn : NR s o.cfg (w.wallets o.wallet) (w'.wallets o.wallet) o.pos (.swapW a x) o'.pos (.swapW a' x'))
    (hs : SwapR (w.wallets o.wallet) (w'.wallets o.wallet) a x a' x') (ev f) {r r' : Res Leak} :
    Applied s k (.swapW a x) (.swapW a' x') (apply U w o ev f r (.swap 2 a x.bytes))
      (apply U w' o' ev f r' (.swap 2 a' x'.bytes)) := by
  have hit := hs.hit (h.wallets _)
  simp only [apply, ne_eq, not_true, if_false, hb.wallet, ← hit]
  by_cases c : (decide (w.wallets o.wallet = a) && f != some false) = true
  · simp only [if_pos c]
    have e : w.wallets o.wallet = a := by simp at c; exact c.1
    have s1 := e ▸ hs.succ1
    have s2 := (hit.1 e) ▸ hs.succ2
    have hn' := hn.next s1 s2
    refine ⟨h.swap s1 s2 hs.new, hb, by simpa using hn', ?_⟩
    simp only [Function.update_self]
    exact hn'.typed (by simp) (by simp) (by simp) _
  · simp only [if_neg c]
    exact ⟨h, hb, hn, hn.typed (by simp) (by simp) (by simp) _⟩

theorem apply_rel (hU : 2 ^ 19 ≤ U) {w w' : BWorld pd} (h : WS s k w w') {o o' a a'} (hb : Base s k o o')
    (hn : NR s o.cfg (w.wallets o.wallet) (w'.wallets o.wallet) o.pos a o'.pos a') (ev f) {r r' : Res Leak}
    (hr : ResR r r') : Applied s k a a' (apply U w o ev f r a.bytes) (apply U w' o' ev f r' a'.bytes) := by
  have hn0 := hn
  generalize e : o.pos = p at hn; generalize e' : o'.pos = p' at hn
  cases hn
  case nonces =>
    refine ⟨h, hb, hn0, ?_⟩
    simp only [Action.bytes, apply, hr.1, e, e', BEvent.typed, ofBytes]
    cases r.2.1.filter (·.length ≤ U)
    · exact .failed _ _
    · simp only [Option.map, Option.getD, BEvent.nonces]
      split
      · exact .nonces all_chunks
      · exact .failed _ _
  case blind =>
    have t := hn0.typed (by simp) (by simp) (by simp)
    simp only [Action.bytes, apply, hr.1, hb.key]
    split
    · exact ⟨h, hb, hn0, t _⟩
    split
    · exact ⟨h, hb, hn0, t _⟩
    · exact ⟨⟨h.loads, congrArg (· + 1) h.starts, h.wallets, h.objs⟩,
        { hb with opened := by simp [hb.opened, h.starts], key := rfl }, hn0, t _⟩
  case finalize =>
    simp only [Action.bytes, apply, hb.opened]
    split
    · exact ⟨h, hb, hn0, hn0.fail _⟩
    · refine ⟨h, { hb with opened := rfl }, hn0, ?_⟩
      have h3 := hr.2.2
      simp only [e, e', BEvent.typed]
      generalize r.2.2.2 = y at h3; generalize r'.2.2.2 = y' at h3
      cases h3 with
      | none => exact .failed _ _
      | @some l l' h3 =>
        have a1 : ∀ y ∈ l, y.length = num(digestBytes) := h3.1
        have a2 : ∀ y ∈ l', y.length = num(digestBytes) := h3.2.1
        by_cases c : l.length ≤ U
        · have c' : l'.length ≤ U := h3.2.2 ▸ c
          rw [Option.filter_some, Option.filter_some, if_pos (by simpa using ⟨a1, c⟩), if_pos (by simpa using ⟨a2, c'⟩)]
          exact .outputs h3.1 h3.2.1 h3.2.2
        · have c' : ¬ l'.length ≤ U := h3.2.2 ▸ c
          rw [Option.filter_some, Option.filter_some, if_neg (by simp [c]), if_neg (by simp [c'])]
          exact .failed _ _
  case addRead => exact apply_read hU h hb hn0 (by simp [e, BEvent.typed]) (by simp [e', BEvent.typed]) ev f
  case forgetRead => exact apply_read hU h hb hn0 (by simp [e, BEvent.typed]) (by simp [e', BEvent.typed]) ev f
  case addSwap hs => exact apply_swap h hb hn0 hs ev f
  case forgetSwap hs => exact apply_swap h hb hn0 hs ev f
  all_goals exact apply_calm h hb ‹_› hn0 ev f hr

theorem after_rel (hU : 2 ^ 19 ≤ U) {w w' : BWorld pd} (h : WS s k w w') (n) {o o' a a'} (hb : Base s k o o')
    (hn : NR s o.cfg (w.wallets o.wallet) (w'.wallets o.wallet) o.pos a o'.pos a') (ev f) {r r' : Res Leak}
    (hr : ResR r r') : (after U w n o ev f a r).1 = (after U w' n o' ev f a' r').1 ∧
      WS s k (after U w n o ev f a r).2 (after U w' n o' ev f a' r').2 := by
  obtain ⟨h1, h2, h3, h4⟩ := apply_rel hU h hb hn ev f hr
  unfold after
  dsimp only
  rw [h2.cfg.step, h2.mem]
  exact enter_rel h1 n h2 (xr_step h2.ok h3 h4)

/-! ### The hop -/

variable {Q : Type} {R : Q → Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- Under `H`, an accepted response has `n` outputs of the length of a digest. -/
def Outs (n : ℕ) (H : ∀ q, R q) : Prop :=
  ∀ st resp l ys st', May H (S.finalize st resp) ((l, some ys), st') → ys.length = n ∧ ∀ y ∈ ys, y.length = num(digestBytes)

def Has (refs : Refs) (o : BObj pd) : Prop := ∀ i ∈ o.key, (refs.getD i none).isSome
def KI (w : BWorld pd) (refs : Refs) : Prop := refs.length = w.loads ∧ ∀ o ∈ w.objs, Has refs o

theorem Has.mono {refs more : Refs} {o : BObj pd} (h : Has refs o) : Has (refs ++ more) o := fun i hi => by
  have := h i hi
  by_cases c : i < refs.length
  · simpa [List.getD, List.getElem?_append_left c] using this
  · simp [List.getD, List.getElem?_eq_none (not_lt.1 c)] at this

theorem KI.enter {w : BWorld pd} {refs} (h : KI w refs) {o} (ho : Has refs o) (n x) :
    KI (enter seeB Cred.header w n o x).2 refs :=
  ⟨h.1, fun _ h' => (List.mem_or_eq_of_mem_set h').elim (h.2 _) fun e => e ▸ ho⟩

theorem apply_objs (w : BWorld pd) (o ev f) (r : Res Leak) (a) : (apply U w o ev f r a).2.1.objs = w.objs := by
  cases a <;> simp only [apply] <;> repeat' (first | rfl | split)

/-- The references after `ask` fit the world after `apply`. -/
def Post (U : ℕ) (w : BWorld pd) (o : BObj pd) (r : Res Leak) (a : BAction) (f : Option Bool) (refs refs' : Refs) : Prop :=
  ∀ ev, (∃ m, refs' = refs ++ m) ∧ refs'.length = (apply U w o ev f r a).2.1.loads ∧
    Has refs' (apply U w o ev f r a).2.2

theorem KI.after {w : BWorld pd} {refs refs'} (h : KI w refs) {o a f} {r : Res Leak}
    (hp : Post U w o r a.bytes f refs refs') (n ev) : KI (after U w n o ev f a r).2 refs' := by
  obtain ⟨⟨m, rfl⟩, h2, h3⟩ := hp ev
  exact KI.enter ⟨h2, fun x hx => (h.2 x (apply_objs w o ev f r _ ▸ hx)).mono⟩ h3 n _

theorem finish_outs {n H} (h : Outs S n H) (j resp) (s : S.Clients) :
    ∀ o ∈ ((S.clients ⊤ (.finish j resp) s).eval H).support, ∀ ys ∈ o.1.2, ys.length = n ∧ All num(digestBytes) ys := by
  intro o ho ys hy
  simp only [clients] at ho
  split at ho
  · rw [if_neg (by simp)] at ho
    simp only [Comp.eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨⟨l, out⟩, st⟩, h1, h2⟩ := ho
    simp at h2; subst h2
    obtain rfl : out = some ys := hy
    exact h _ _ _ _ _ h1
  · simp at ho; subst ho; cases hy

theorem resR_mask {r : Res Leak} (h : r.2.2.2 = none) : ResR r (mask k r) := ⟨rfl, rfl, by simp [mask, h]⟩

theorem ask_lift {H} (hH : Outs S k.outputs H) (b : Bool) {w : BWorld pd} {refs} (hk : refs.length = w.loads)
    {o o₀ : BObj pd} (ho : Has refs o) (h1 : o₀.key = o.key) (h2 : o₀.opened = o.opened) {a a₀ a₁ : BAction}
    (ha : (a₀ = a ∧ ∀ xs t, a ≠ .blind xs t) ∨ (∃ x y x' y', a = .swap 2 x y ∧ a₀ = .swap 2 x' y') ∨
      ∃ xs x₀ x₁ t, a = .blind xs t ∧ a₀ = .blind x₀ t ∧ a₁ = .blind x₁ t ∧ SameLengths x₀ x₁ ∧
        xs = if b then x₁ else x₀) (s : S.Clients) (f) :
    Lift (fun r r' => r.2 = r'.2.2 ∧ r.1.1 = r'.1.1 ∧ ResR r.1 (mask k r'.1) ∧ Post U w o r.1 a f refs r'.2.1) 0
      ((ask (leftBe S ⊤) o a s f a).eval H) ((ask (lrBe S b) o₀ a₁ (refs, s) f a₀).eval H) := by
  have nil : ∃ m, refs = refs ++ m := ⟨[], by simp⟩
  obtain ⟨rfl, hb⟩ | ⟨x, y, x', y', rfl, rfl⟩ | ⟨xs, x₀, x₁, t, rfl, rfl, rfl, hl, rfl⟩ := ha
  · cases a₀
    case blind => exact (hb _ _ rfl).elim
    case random =>
      simp only [ask]
      split
      · exact Lift.pure ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨nil, hk, ho⟩⟩
      simp only [Comp.eval_map, Comp.eval_coin]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨nil, hk, ho⟩⟩
    case validate | load =>
      simp only [ask, leftBe, lrBe, Comp.eval_map, PMF.map_comp]
      refine Lift.of_map _ _ _ ?_
      rintro ⟨⟨l, r⟩, s'⟩ -
      refine ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨⟨_, rfl⟩, ?_⟩⟩
      cases r
      · exact ⟨by simp [apply, hk], ho.mono⟩
      · exact ⟨by simp [apply, hk], by simp [apply, Has, ← hk]⟩
    case finalize =>
      simp only [ask, h2]
      cases e : o.opened
      · exact Lift.pure ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨nil, by simp [apply, e, hk], by simpa [apply, e] using ho⟩⟩
      · simp only [leftBe, lrBe, Comp.eval_map, PMF.map_comp]
        refine Lift.of_map _ _ _ fun c hc => ⟨rfl, rfl, ⟨rfl, rfl, ?_⟩, fun _ =>
          ⟨nil, by simp [apply, e, hk], by simpa [apply, e, Has] using ho⟩⟩
        have := finish_outs S hH _ _ _ c hc
        obtain ⟨⟨l, _ | ys⟩, s'⟩ := c
        · exact .none
        · exact .some ⟨(this ys rfl).2, by simp [All], by simp [(this ys rfl).1]⟩
    case read =>
      exact Lift.pure ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨nil, by simp only [apply]; split <;> exact hk,
        by simp only [apply]; split <;> exact ho⟩⟩
    case swap =>
      exact Lift.pure ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨nil, by simp only [apply]; repeat' (first | exact hk | split),
        by simp only [apply]; split <;> exact ho⟩⟩
    all_goals exact Lift.pure ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨nil, hk, ho⟩⟩
  · exact Lift.pure ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨nil, by simp only [apply]; repeat' (first | exact hk | split),
      by simp only [apply]; split <;> exact ho⟩⟩
  · rcases f with _ | f
    swap
    · exact Lift.pure ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨nil, hk, ho⟩⟩
    cases b <;> simp only [ask, h1, Option.isSome_none, Bool.false_eq_true, if_false] <;> cases e : o.key
    all_goals try exact Lift.pure ⟨rfl, rfl, resR_mask rfl, fun _ => ⟨nil, by simp [apply, e, hk], by simpa [apply, e] using ho⟩⟩
    all_goals
      rename_i i
      have hf : Fair refs i i x₀ x₁ := ⟨ho i e, rfl, hl⟩
      simp only [leftBe, lrBe, other, hf, not_true, if_false, Comp.eval_map, PMF.map_comp]
      exact Lift.of_map _ _ _ fun c hc => ⟨rfl, rfl, resR_mask rfl, fun _ =>
        ⟨nil, by simp [apply, e, hk], by simpa [apply, e, Has] using ho⟩⟩

def Rel (k : Kind) (b : Bool) (x : BWorld pd × S.Clients)
    (y : (((BWorld pd × BWorld pd) × Unit) × Refs) × S.Clients) : Prop :=
  x.2 = y.2 ∧ WS (b = false) k x.1 y.1.1.1.1 ∧ WS (b = true) k x.1 y.1.1.1.2 ∧ KI x.1 y.1.2

theorem Adm.pick {c₀ c₁ : Cfg pd} (h : Adm c₀ c₁) (b : Bool) : ConfigOk (if b then c₁ else c₀) ∧
    CfgR (b = false) (if b then c₁ else c₀) c₀ ∧ CfgR (b = true) (if b then c₁ else c₀) c₁ := by
  have r : ∀ {s} c, CfgR (pd := pd) s c c := fun _ => ⟨rfl, List.forall₂_same.2 fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨a₀, a₁, e, x, -⟩ := h
  cases b
  · exact ⟨a₀, r _, e, x, nofun⟩
  · exact ⟨a₁, ⟨by rw [e]; rfl, x.flip.imp fun _ _ => Eq.symm, nofun⟩, r _⟩

theorem KI.begin {w : BWorld pd} {refs} (h : KI w refs) (n op x now) : KI (begin w n op x now).2 refs := by
  unfold Hide.begin
  split
  · rename_i o e
    exact h.enter (o := { o with opened := [] }) (h.2 o (List.mem_of_getElem? e)) _ _
  · exact h

theorem KI.create {w : BWorld pd} {refs} (h : KI w refs) (c i) : KI (create k w c i).2 refs := by
  unfold Hide.create
  split
  · refine ⟨h.1, fun o ho => (List.mem_append.1 ho).elim (h.2 o) fun e => ?_⟩
    obtain rfl := List.mem_singleton.1 e
    simp [Has]
  · exact h

theorem step_lift (hU : 2 ^ 19 ≤ U) {H} (hH : Outs S k.outputs H) (b : Bool) (q : MHQ pd) (x y) (h : Rel S k b x y) :
    Lift (fun o o' => o.1 = o'.1 ∧ Rel S k b o.2 o'.2) 0
      ((realG U (leftBe S ⊤) k b q x).eval H) ((bothP S U k b q y).eval H) := by
  obtain ⟨w, s⟩ := x
  obtain ⟨⟨⟨⟨w₀, w₁⟩, ⟨⟩⟩, refs⟩, s'⟩ := y
  obtain ⟨rfl, h0, h1, hk⟩ := h
  dsimp only at h0 h1 hk
  rcases q with ⟨c, c', i⟩ | ⟨n, op, x, now⟩ | ⟨n, ev, f⟩
  · simp only [realG, bothP, bothG]
    split
    · rename_i a
      obtain ⟨ok, r0, r1⟩ := a.pick b
      exact Lift.pure ⟨(create_rel h0 r0 ok a.1 i).1, rfl, (create_rel h0 r0 ok a.1 i).2, (create_rel h1 r1 ok a.2.1 i).2,
        hk.create _ i⟩
    · exact Lift.pure ⟨rfl, rfl, h0, h1, hk⟩
  · simp only [realG, bothP, bothG]
    split
    · exact Lift.pure ⟨(begin_rel h0 x now ‹_›).1, rfl, (begin_rel h0 x now ‹_›).2, (begin_rel h1 x now ‹_›).2, hk.begin ..⟩
    · exact Lift.pure ⟨rfl, rfl, h0, h1, hk⟩
  · have m0 := h0.objs n; have m1 := h1.objs n
    simp only [realG, bothP, bothG]
    cases e : w.objs[n]? with
    | none =>
      rw [e] at m0; generalize w₀.objs[n]? = a at m0; cases m0
      exact Lift.pure ⟨rfl, rfl, h0, h1, hk⟩
    | some o =>
      rw [e] at m0 m1; generalize w₀.objs[n]? = a at m0; generalize w₁.objs[n]? = a' at m1
      cases m0; rename_i o₀ m0; cases m1; rename_i o₁ m1
      obtain ⟨b0, t0⟩ := m0
      obtain ⟨b1, t1⟩ := m1
      dsimp only
      generalize o.todo = a at t0 t1; generalize o₀.todo = a₀ at t0; generalize o₁.todo = a₁ at t1
      cases t0 with
      | none => exact Lift.pure ⟨rfl, rfl, h0, h1, hk⟩
      | @some a a₀ t0 =>
        cases t1; rename_i a₁ t1
        simp only [Comp.eval_map, PMF.map_comp]
        refine Lift.map_iff ((ask_lift (U := U) S hH b hk.1 (hk.2 o (List.mem_of_getElem? e)) b0.key b0.opened ?_ s f).mono
          ?_ le_rfl)
        · obtain ⟨rfl, hb, -⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨xs, x₀, t, rfl, rfl, l0, s0⟩ := t0.inv
          · exact .inl ⟨rfl, by cases a₀ <;> simp_all [Action.bytes, Action.isBlind]⟩
          · exact .inr (.inl ⟨_, _, _, _, rfl, rfl⟩)
          · obtain ⟨rfl, hb, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨xs', x₁, t', h, rfl, l1, s1⟩ := t1.inv
            · cases hb
            · cases h
            · cases h
              refine .inr (.inr ⟨_, _, _, _, rfl, rfl, rfl, l0.symm.trans l1, ?_⟩)
              cases b
              · rw [s0 rfl]; rfl
              · rw [s1 rfl]; rfl
        · rintro r r' ⟨e1, e2, e3, e4⟩
          have k0 := after_rel hU h0 n b0 t0 ev f e3
          have k1 := after_rel hU h1 n b1 t1 ev f e3
          exact ⟨Prod.ext e2 k0.1, e1, k0.2, k1.2, hk.after e4 n ev⟩

theorem ws_blank : WS s k (blank : BWorld pd) blank :=
  ⟨rfl, rfl, fun _ => ⟨⟨0, []⟩, ⟨0, []⟩, rfl, rfl, rfl, .rfl⟩, fun _ => .none⟩

/-- Each side of the game is that side of request privacy. -/
theorem hplain_eq {ok} (hM : M.Pointwise ok) (hH : ∀ H, ok H → Outs S k.outputs H) (hU : 2 ^ 19 ≤ U) (b : Bool)
    (A : MHAdv M Leak pd Bool) :
    S.withClients ⊤ (Prod.fst <$> wrap (hplain U k b) A blank) =
      S.withClients ⊤ (Prod.fst <$> wrap (leftRight b) (toPriv U k A) []) := by
  rw [flat_real, flat_both]
  exact Final.Cl.map_eq hM (fun _ => Rel S k b) (fun H h => step_lift S hU (hH H h) b) A
    (fun _ _ => ⟨rfl, ws_blank, ws_blank, rfl, by simp [blank]⟩) fun _ _ _ _ _ _ => rfl

/-! ### Costs -/

def MHQ.wStep : MHQ pd → ℕ | .step .. => 1 | _ => 0

theorem cost_both {v : (M.E ⊕ Q) ⊕ Cli Sides → ℕ} {a : ℕ} (h1 : ∀ q, v (.inr q) ≤ a) (q : MHQ pd) (x) :
    (both (M := M) (Leak := Leak) U k q x).Cost v (a * q.wStep) := by
  have call : ∀ q u, ((·, u) <$> call q : M.Adv (Cli Sides) (Cli.Ans Leak) (_ × Unit)).Cost v a := fun q u =>
    ((Comp.Cost.ask _).mono (h1 q)).map _
  rcases q with _ | _ | ⟨n, ev, f⟩
  · exact .pure ..
  · exact .pure ..
  simp only [both, bothG, MHQ.wStep, mul_one]
  split
  · split
    · refine Comp.Cost.map ?_ _
      rename_i a _ _ _
      cases a.bytes <;> simp only [ask]
      case random =>
        split
        · exact .pure ..
        exact (Comp.Cost.coin ..).map _
      case validate | load => exact (call _ _).map _
      case blind =>
        split
        · exact .pure ..
        split
        · exact .pure ..
        · exact (call _ _).map _
      case finalize =>
        split
        · exact .pure ..
        · exact (call _ _).map _
      all_goals exact .pure ..
    · exact .pure ..
  · exact .pure ..

theorem toPriv_hashes {n} {A : MHAdv M Leak pd Bool} (h : Hashes A n) : Hashes (toPriv U k A) n :=
  (Hashes.wrap (w := fun _ => 0) (fun q x => by
    simpa [Hashes, Calls] using cost_both (a := 0) (v := wHash M _) (fun _ => le_rfl) q x) h (Calls.zero A) _).map _

/-- At most one call of the clients for each step. -/
theorem toPriv_calls {m} {v : Cli Sides → ℕ} (hv : ∀ q, v q ≤ 1) {A : MHAdv M Leak pd Bool}
    (h' : Calls A MHQ.wStep m) : Calls (toPriv U k A) v m :=
  (Calls.wrap (fun q x => by
    simpa [Hashes, Calls] using cost_both (a := 1) (v := wCall M v) hv q x) h' _).map _

end Sylvanite.Tok.Hide
