import Sylvanite.Proof.Math.Tokens.Handles
import Sylvanite.Proof.Math.Tokens.Base64
import Sylvanite.Proof.Impl.Tokens.Sha256
/-! The machine keeps the invariant of Handles.lean: changes by others, and steps that touch no secret. -/
namespace Sylvanite.Tok.Pub
open Client Vault
variable {pd : ℕ → Bytes} {Γ Γ' : Ctx} {n wal : ℕ} {c : Config (lib pd)} {key : Option ℕ} {opened : List ℕ}
  {m : Memory} {pos : HAt pd} {a : Action ℕ ℕ HW}

/-! ### Changes that an object does not notice -/

theorem Keeps.cred (k : Keeps n Γ Γ') {x : HCred} (h : Γ.Good x) : x.map Γ'.f Γ'.g = x.map Γ.f Γ.g := by
  obtain ⟨-, h1, h2⟩ := k.good x h
  simp only [Cred.map, Inp.map, h.auth, h1, h2]

theorem Keeps.creds (k : Keeps n Γ Γ') {l : List HCred} (h : ∀ c ∈ l, Γ.Good c) :
    l.map (Cred.map Γ'.f Γ'.g) = l.map (Cred.map Γ.f Γ.g) := List.map_congr_left fun x hx => k.cred (h x hx)

theorem Keeps.wallet (k : Keeps n Γ Γ') {x : HW} (h : ∀ c ∈ x.held, Γ.Good c) : x.map Γ'.f Γ'.g = x.map Γ.f Γ.g := by
  simp only [Wallet.map, k.creds h]

theorem Keeps.enc (k : Keeps n Γ Γ') {x : HW} (h : ∀ c ∈ x.held, Γ.Good c) : Γ'.enc x = Γ.enc x := by
  simp only [Ctx.enc, k.wallet h]

theorem prefix_get {α} {l l' : List α} (h : l <+: l') {i : ℕ} {x} (e : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

theorem Keeps.keyInv (k : Keeps n Γ Γ') (h : Γ.KeyInv m key) : Γ'.KeyInv m key := fun hm =>
  let ⟨i, h1, h2, h3⟩ := h hm; ⟨i, h1, prefix_get k.vrefs h2, k.refs h3⟩

theorem Keeps.got (k : Keeps n Γ Γ') {l} (h : Γ.Got n l) : Γ'.Got n l :=
  ⟨h.1, fun x hx => ⟨(k.good x (h.2 x hx).1).1, (k.own _ (h.2 x hx).2).1⟩⟩

theorem Keeps.swap (k : Keeps n Γ Γ') {old new found got} (h : Γ.Swap wal old new found got) :
    Γ'.Swap wal old new found got :=
  ⟨⟨h.old_ok.top, h.old_ok.len, h.old_ok.zero, fun x hx => (k.good x (h.old_ok.good x hx)).1⟩,
    k.snap _ _ h.snap, h.pos, h.up, h.len, h.sub⟩

theorem Keeps.batch (k : Keeps n Γ Γ') {p e ns i} (h : Γ.Batch n c p e ns i opened) :
    Γ'.Batch n c p e ns i opened :=
  ⟨h.len, h.nodup, fun x hx => (k.own x (h.own x hx)).1, k.refs h.ref, fun x hx => (k.good _ (h.signed x hx)).1,
    fun x hx => (k.own x (h.own x (List.mem_of_mem_drop hx))).2.1.trans (h.fresh x hx), h.count,
    fun t j e => let ⟨al, h1⟩ := h.sess t j e; ⟨al, prefix_get k.sess h1⟩, h.na⟩

theorem Ctx.Swap.good {old new found got} (h : Γ.Swap wal old new found got) (hg : ∀ x ∈ got, Γ.Good x) :
    ∀ x ∈ found ++ new.held, Γ.Good x := fun x hx =>
  (List.mem_append.1 (h.sub.subset hx)).elim (h.old_ok.good x) (hg x)

theorem Keeps.nonces (k : Keeps n Γ Γ') {p e ns i} (h : Γ.Batch n c p e ns i opened) :
    ns.map Γ'.f = ns.map Γ.f ∧ ∀ t, (ns.take t).map Γ'.g = (ns.take t).map Γ.g :=
  ⟨List.map_congr_left fun x hx => (k.own x (h.own x hx)).2.2.1, fun _ =>
    List.map_congr_left fun x hx => (k.own x (h.own x (List.mem_of_mem_take hx))).2.2.2⟩

theorem Ext.map {N A W N' A' W'} {a : Action N A W} (h : Ext a) (f f' : N → N') (g g' : A → A') (e e' : W → W') :
    a.map f' g' e' = a.map f g e := by cases a <;> first | rfl | exact h.elim

theorem Keeps.swapW (k : Keeps n Γ Γ') {old new found got} (h : Γ.Swap wal old new found got)
    (hg : ∀ x ∈ got, Γ.Good x) :
    (Action.swapW old new).map Γ'.f Γ'.g Γ'.enc = (Action.swapW old new).map Γ.f Γ.g Γ.enc := by
  simp only [Action.map, k.enc h.old_ok.good, k.wallet fun x hx => h.good hg x (List.mem_append_right _ hx)]

theorem Keeps.endMap (k : Keeps n Γ Γ') {e : End ℕ ℕ} (h : ∀ x, e = .show x → Γ.Got n [x]) :
    e.map Γ'.f Γ'.g = e.map Γ.f Γ.g := by
  cases e with
  | «show» x => simp only [End.map, k.cred ((h x rfl).2 x (by simp)).1]
  | _ => rfl

theorem Keeps.loc (k : Keeps n Γ Γ') {x : HNext pd} (h : Γ.Loc n wal c key opened x) :
    Γ'.Loc n wal c key opened x ∧ Γ'.real x = Γ.real x := by
  obtain ⟨m, pos, a⟩ := x
  obtain ⟨hk, h⟩ := h
  suffices Γ'.AtOk n wal c opened m a pos ∧ pos.map Γ'.f Γ'.g = pos.map Γ.f Γ.g ∧
      a.map Γ'.f Γ'.g Γ'.enc = a.map Γ.f Γ.g Γ.enc from
    ⟨⟨k.keyInv hk, this.1⟩, by simp only [Ctx.real, map_mk, this.2.1, this.2.2]⟩
  cases pos <;> dsimp only [Ctx.AtOk] at h ⊢
  case idle =>
    refine ⟨⟨h.1, fun x e => k.got (h.2 x e)⟩, rfl, ?_⟩
    cases a
    case header x => simp only [Action.map, k.cred ((h.2 x rfl).2 x (by simp)).1]
    all_goals first | rfl | cases h.1
  case takeRead | addRead | forgetRead | nonces =>
    first
      | (obtain ⟨rfl, h⟩ := h; exact ⟨⟨rfl, h⟩, rfl, rfl⟩)
      | (obtain ⟨rfl, h⟩ := h; exact ⟨⟨rfl, k.got h⟩, by simp only [At.map, k.creds fun x hx => (h.2 x hx).1], rfl⟩)
      | (subst h; exact ⟨rfl, rfl, rfl⟩)
  case takeSwap x =>
    obtain ⟨old, new, rfl, hs⟩ := h
    exact ⟨⟨old, new, rfl, k.swap hs⟩, by simp only [At.map, k.cred (hs.good (by simp) x (by simp))], k.swapW hs (by simp)⟩
  case keyOld => obtain ⟨⟨d, rfl | rfl⟩, h⟩ := h; exacts [⟨⟨⟨d, .inl rfl⟩, h⟩, rfl, rfl⟩, ⟨⟨⟨d, .inr rfl⟩, h⟩, rfl, rfl⟩]
  case keyNew => obtain ⟨⟨d, rfl⟩, h⟩ := h; exact ⟨⟨⟨d, rfl⟩, h⟩, rfl, rfl⟩
  case blind =>
    obtain ⟨rfl, h1, h2, h3, hb, h4⟩ := h
    refine ⟨⟨rfl, h1, h2, h3, k.batch hb, h4⟩, ?_, ?_⟩
    · simp only [At.map, (k.nonces hb).1]
    · simp only [Action.map, ← inputs_map, (k.nonces hb).1]
  case post =>
    obtain ⟨h1, h2, hb⟩ := h
    exact ⟨⟨h1, h2, k.batch hb⟩, by simp only [At.map, (k.nonces hb).1], h1.map ..⟩
  case finalize =>
    obtain ⟨⟨r, rfl⟩, h2, rfl, hb⟩ := h
    exact ⟨⟨⟨r, rfl⟩, h2, rfl, k.batch hb⟩, by simp only [At.map, (k.nonces hb).1, (k.nonces hb).2], rfl⟩
  case addSwap =>
    obtain ⟨⟨old, new, rfl, hs⟩, h⟩ := h
    exact ⟨⟨⟨old, new, rfl, k.swap hs⟩, k.got h⟩, by simp only [At.map, k.creds fun x hx => (h.2 x hx).1],
      k.swapW hs fun x hx => (h.2 x hx).1⟩
  case refundRead | refundSwap =>
    exact ⟨⟨h.1, fun x e => k.got (h.2 x e)⟩, by simp only [At.map, k.endMap h.2], h.1.map ..⟩
  case forgetSwap =>
    obtain ⟨old, new, rfl, hs⟩ := h
    exact ⟨⟨old, new, rfl, k.swap hs⟩, rfl, k.swapW hs (by simp)⟩
  all_goals exact ⟨h, rfl, h.1.map ..⟩

/-! ### The parts of a step -/

theorem loc_stop (h : Γ.KeyInv m key) (e) : Γ.Loc n wal c key opened (stop m e) := ⟨h, rfl, nofun⟩

theorem loc_finish (h : Γ.KeyInv m key) {e : End ℕ ℕ} (he : ∀ x, e = .show x → Γ.Got n [x]) :
    Γ.Loc n wal c key opened (finish m e) := by
  cases e with
  | «show» x => exact ⟨h, rfl, fun y e => by cases e; exact he _ rfl⟩
  | count => exact ⟨h, rfl, nofun⟩
  | fail => exact loc_stop h _

theorem loc_refund (h : Γ.KeyInv m key) (t) {e : End ℕ ℕ} (he : ∀ x, e = .show x → Γ.Got n [x]) :
    Γ.Loc n wal c key opened (refund m t e) := ⟨h, show (3 : ℕ) ≠ 2 by decide, he⟩

theorem loc_ite {P : Prop} [Decidable P] {x y : HNext pd} (hx : P → Γ.Loc n wal c key opened x)
    (hy : ¬ P → Γ.Loc n wal c key opened y) : Γ.Loc n wal c key opened (if P then x else y) := by
  split
  exacts [hx ‹_›, hy ‹_›]

theorem loc_retry {t} {x y : HNext pd} (hx : Γ.Loc n wal c key opened x) (hy : Γ.Loc n wal c key opened y) :
    Γ.Loc n wal c key opened (retry t x y) := loc_ite (fun _ => hx) fun _ => hy

theorem loc_orStop {α} (h : Γ.KeyInv m key) {x : Except Err α} {k : α → HNext pd}
    (hk : ∀ y, Γ.Loc n wal c key opened (k y)) : Γ.Loc n wal c key opened (orStop m x k) := by
  cases x
  exacts [loc_stop h _, hk _]

theorem loc_orRefund {α} (h : Γ.KeyInv m key) {t} {x : Except Err α} {k : α → HNext pd}
    (hk : ∀ y, Γ.Loc n wal c key opened (k y)) : Γ.Loc n wal c key opened (orRefund m t x k) := by
  cases x
  exacts [loc_refund h _ nofun, hk _]

theorem loc_haveKey (h : Γ.KeyInv m key) {p e} (hp : PlanOk p) (hl : m.loaded = e.key) (he : Fine e) :
    Γ.Loc n wal c key [] (haveKey m p e) :=
  ⟨h, by simp [haveKey, Ext], hp, rfl, hl, he⟩

theorem key_ne_nil {e : Entry} (h : Dir.entryOk e = true) : e.key ≠ [] := by
  intro e0
  unfold Dir.entryOk at h
  split at h <;> simp [e0] at h

theorem loc_needKey (h : Γ.KeyInv m key) {p} (hp : PlanOk p) (hn : ∀ e, p.key = some e → e.na < 2 ^ 64) :
    Γ.Loc n wal c key [] (needKey c m p) := by
  unfold needKey
  split
  · exact loc_stop h _
  · rename_i e he
    exact loc_ite (fun _ => loc_stop h _) fun h1 => loc_ite (fun h2 => loc_haveKey h hp h2.2 ⟨h2.1, hn e he⟩)
      fun _ => ⟨fun x => absurd rfl x, by simp [Ext], hp, rfl, rfl, key_ne_nil (not_not.1 h1).1, hn e he⟩

theorem loc_listed (h : Γ.KeyInv m key) {g} (hp : PlanOk g) (o w t) : Γ.Loc n wal c key [] (listed c m g o w t) := by
  unfold listed
  split
  · exact loc_stop h _
  split
  · exact loc_stop h _
  · exact ⟨h, by simp [Ext], hp, rfl, fun _ e => (lasting_na ‹_› e).1⟩

theorem loc_keyGet {p e o} (hp : PlanOk p) (hl : m.loaded = []) (he : Fine e) :
    Γ.Loc n wal c key [] (keyGet c m p e o) := ⟨fun x => absurd hl x, trivial, hp, rfl, hl, he⟩

theorem loc_start (hc : ConfigOk c) (h : Γ.KeyInv m key) (op field origin now) :
    Γ.Loc n wal c key [] (Client.start c m op field origin now) := by
  unfold Client.start
  refine loc_ite (fun _ => ⟨h, rfl⟩) fun _ => loc_ite (fun _ => ?_) fun _ =>
    loc_ite (fun _ => ⟨h, by simp [Ext], ⟨(plan_ok hc ..).1, (plan_ok hc ..).2, plan_till ..⟩, rfl⟩) fun _ => loc_stop h _
  split
  · exact loc_stop h _
  · exact loc_ite (fun _ => loc_stop h _) fun _ => ⟨h, rfl, ⟨(plan_ok hc ..).1, (plan_ok hc ..).2, plan_till ..⟩, rfl⟩

/-! ### Steps -/

/-- The positions that read events as they come and expect no outputs. -/
def Simple {L N A} : At L N A → Prop
  | .takeRead .. | .addRead .. | .forgetRead | .nonces .. | .finalize .. => False
  | _ => True

theorem step_outputs {L : Lib} {N A W} (c : Config L) (m) {p : At L N A} (h : Simple p) (l) :
    step c m p (.outputs l : Event N A W) = step c m p (.failed .malformed) := by
  cases p <;> first | rfl | exact h.elim

theorem step_simple (h : Simple pos) (ev : BEvent) (f g : ℕ → Bytes) (e : HW → Bytes) :
    step c m (pos.map f g) (ev.typed (pos.map f g)) = (step c m pos (lift ev)).map f g e := by
  have h1 : ev.typed (pos.map f g) = ev.plain := by cases pos <;> first | rfl | exact h.elim
  have h2 : Simple (pos.map f g) := by cases pos <;> exact h
  rw [map_step, h1]
  cases ev <;> first | rfl | exact step_outputs c m h2 _

theorem loc_ext' (hc : ConfigOk c) (h : Γ.Loc n wal c key opened (m, pos, a)) (ha : Ext a) (ev : HEvent) :
    Simple pos ∧ Γ.Loc n wal c key opened (step c m pos ev) := by
  have _ := hc
  obtain ⟨hk, h⟩ := h
  dsimp only at hk
  cases pos <;> dsimp only [Ctx.AtOk] at h <;> simp only [step, Simple, true_and]
  case idle => exact loc_stop hk _
  case dueRead => exact loc_orStop hk fun _ => loc_ite (fun _ => ⟨hk, rfl, nofun⟩) fun _ => ⟨hk, trivial, h.2⟩
  case list => obtain ⟨-, hp, rfl⟩ := h; exact loc_orStop hk fun _ => loc_listed hk hp ..
  case dueSwap =>
    obtain ⟨-, hp, rfl, hn⟩ := h
    exact loc_orStop hk fun _ => loc_ite (fun _ => loc_needKey hk hp hn) fun _ => loc_stop hk _
  case keyRead =>
    obtain ⟨-, hp, rfl, hl, he⟩ := h
    exact loc_orStop hk fun _ => loc_ite (fun _ => loc_keyGet hp hl he) fun _ =>
      loc_ite (fun _ => ⟨hk, trivial, hp, rfl, hl, he⟩) fun _ => ⟨hk, ⟨_, .inl rfl⟩, hp, rfl, hl, he⟩
  case keyCheck =>
    obtain ⟨-, hp, rfl, hl, he⟩ := h
    exact loc_orStop hk fun _ => loc_ite (fun _ => ⟨hk, ⟨_, .inr rfl⟩, hp, rfl, hl, he⟩) fun _ => loc_keyGet hp hl he
  case keyGet => exact loc_orStop hk fun _ => ⟨hk, ⟨_, rfl⟩, h.2⟩
  case keySeal => exact loc_orStop hk fun _ => ⟨hk, by simp [Ext], h.2⟩
  case keySwap => obtain ⟨-, hp, rfl, hl, he⟩ := h; exact loc_orStop hk fun _ => loc_haveKey hk hp hl he
  case beginRead =>
    exact loc_orStop hk fun _ => loc_ite (fun _ => loc_stop hk _) fun _ => ⟨hk, by simp [Ext], h.2⟩
  case beginSwap =>
    exact loc_orStop hk fun _ => loc_ite (fun _ => ⟨hk, rfl, h.2⟩) fun _ =>
      loc_retry ⟨hk, by simp [Ext], h.2⟩ (loc_stop hk _)
  case post => exact loc_orRefund hk fun _ => ⟨hk, ⟨_, rfl⟩, h.2.1, by simp, h.2.2⟩
  case refundRead => split; exacts [loc_finish hk h.2, ⟨hk, by simp [Ext], h.2⟩]
  case refundSwap => split; exacts [loc_retry ⟨hk, by simp [Ext], h.2⟩ (loc_finish hk h.2), loc_finish hk h.2]
  case keyOld => obtain ⟨⟨_, rfl | rfl⟩, -⟩ := h <;> exact ha.elim
  all_goals
    exfalso
    first
      | (obtain ⟨rfl, -⟩ := h; exact ha)
      | (obtain ⟨⟨_, _, rfl, -⟩, -⟩ := h; exact ha)
      | (obtain ⟨_, _, rfl, -⟩ := h; exact ha)

/-- An action of the adversary's. -/
theorem loc_ext (hc : ConfigOk c) (h : Γ.Loc n wal c key opened (m, pos, a)) (ha : Ext a) (ev : BEvent) :
    Γ.Loc n wal c key opened (step c m pos (lift ev)) ∧
      step c m (pos.map Γ.f Γ.g) (ev.typed (pos.map Γ.f Γ.g)) = Γ.real (step c m pos (lift ev)) :=
  ⟨(loc_ext' hc h ha _).2, step_simple (loc_ext' hc h ha (lift ev)).1 ev ..⟩

/-- Any action may fail. The key held may have changed if none was marked as loaded, and the sessions if they are no
longer needed. -/
theorem loc_failed (hc : ConfigOk c) (h : Γ.Loc n wal c key opened (m, pos, a)) (ha : a.ends = false) (e : Err)
    {key' opened'} (hk : Γ'.KeyInv m key') (ho : ¬ a.isBlind → ¬ a.isFinalize → opened' = opened)
    (hs : ∀ t x u, (pos = .refundRead t (.show x) u ∨ pos = .refundSwap t (.show x) u) → Γ'.Got n [x]) :
    Γ'.Loc n wal c key' opened' (step c m pos (.failed e)) := by
  have _ := hc
  have _ := ha
  obtain ⟨-, h⟩ := h
  cases pos
  case keyOld =>
    obtain ⟨⟨d, hd⟩, hp, rfl, hl, he⟩ := h
    obtain rfl : opened' = [] := ho (by rcases hd with rfl | rfl <;> simp [Action.isBlind])
      (by rcases hd with rfl | rfl <;> simp [Action.isFinalize])
    exact loc_keyGet hp hl he
  case refundRead => exact loc_finish hk fun x e => hs _ x _ (.inl (by rw [e]))
  case refundSwap => exact loc_finish hk fun x e => hs _ x _ (.inr (by rw [e]))
  all_goals first | exact loc_stop hk _ | exact loc_refund hk _ nofun

theorem loc_miss (hc : ConfigOk c) {old new} (h : Γ.Loc n wal c key opened (m, pos, .swapW old new)) :
    Γ.Loc n wal c key opened (step c m pos (.flag false)) := by
  have _ := hc
  obtain ⟨hk, h⟩ := h
  dsimp only at hk
  cases pos <;> dsimp only [Ctx.AtOk] at h
  case takeSwap | forgetSwap => exact loc_stop hk _
  case addSwap => exact loc_refund hk _ nofun
  all_goals simp [Ext, Action.ends] at h

/-- A key has been validated or loaded. -/
theorem loc_key (hc : ConfigOk c) {ref d} (ha : a = .validate ref d ∨ a = .load ref d)
    (h : Γ.Loc n wal c key opened (m, pos, a)) {k} (h1 : Γ'.v.refs[k]? = some (some ref)) (h2 : ref ∈ Γ'.refs)
    (ev : BEvent) : m.loaded = [] ∧ Γ'.Loc n wal c (some k) opened (step c m pos (lift ev)) ∧
      ∀ f g : ℕ → Bytes, ∀ e, step c m (pos.map f g) (ev.typed (pos.map f g)) = (step c m pos (lift ev)).map f g e := by
  have _ := hc
  obtain ⟨-, h⟩ := h
  have new : Γ'.KeyInv { m with loaded := ref } (some k) := fun _ => ⟨k, rfl, h1, h2⟩
  cases pos <;> dsimp only [Ctx.AtOk] at h
  case keyOld p e o =>
    obtain ⟨⟨d', hd⟩, hp, rfl, hl, he⟩ := h
    obtain rfl : ref = e.key := by rcases ha with rfl | rfl <;> rcases hd with hd | hd <;> cases hd <;> rfl
    refine ⟨hl, ?_, fun f g e => step_simple (by trivial) ev f g e⟩
    simp only [step]
    split
    exacts [loc_haveKey new hp rfl he, loc_haveKey new hp rfl he, loc_keyGet hp hl he]
  case keyNew p e o pk =>
    obtain ⟨⟨d', hd⟩, hp, rfl, hl, he⟩ := h
    obtain rfl : ref = e.key := by rcases ha with rfl | rfl <;> cases hd; rfl
    refine ⟨hl, ?_, fun f g e => step_simple (by trivial) ev f g e⟩
    exact loc_orStop (fun x => absurd hl x) fun _ => loc_ite (fun _ => ⟨new, trivial, hp, rfl, rfl, he⟩)
      fun _ => ⟨new, by simp [Ext], hp, rfl, rfl, he⟩
  all_goals rcases ha with rfl | rfl <;> simp [Ext, Action.ends] at h

/-! ### Headers -/

theorem extText_inj {x y : Bytes} (h : extText x = extText y) : x = y := by
  have ne : ∀ z, paramText "extensions" z ≠ [] := fun z => by simp [paramText, ascii]
  unfold extText at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact absurd h.symm (ne _)
  · exact absurd h (ne _)
  · simp only [paramText, List.append_assoc, List.append_cancel_left_eq, List.append_cancel_right_eq] at h
    exact b64_injective h

theorem headerOf_inj {t t' : Token} {x y : Bytes} (h : t.WF) (h' : t'.WF) (e : headerOf t x = headerOf t' y) :
    t = t' ∧ x = y := by
  simp only [headerOf, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [length_b64, length_b64, h.length_enc, h'.length_enc])
  exact ⟨Token.enc_inj h h' (b64_injective e1), extText_inj (List.append_cancel_left e2)⟩

theorem Ctx.Good.wf (ok : Γ.Ok) {x : HCred} (h : Γ.Good x) : (x.map Γ.f Γ.g).pair.1.WF := by
  obtain ⟨ref, -, -, hr⟩ := h.recs
  exact ⟨h.kind, ok.f _ h.lt, h.digest, by show x.inp.keyId.length = 32; rw [← hr, Impl.Tok.length_sha256],
    by show (Γ.g x.auth).length = num(digestBytes); rw [h.auth, h.out]⟩

theorem alike_iff (ok : Γ.Ok) {x x' : HCred} (h : Γ.Good x) (h' : Γ.Good x') (refs) :
    Alike refs (x.map Γ.f Γ.g).header (x'.map Γ.f Γ.g).header ↔ AlikeH refs x x' := by
  constructor
  · rintro ⟨t, t', ext, e, e', w, w', r⟩
    obtain ⟨rfl, e1⟩ := headerOf_inj (h.wf ok) w e
    obtain ⟨rfl, e2⟩ := headerOf_inj (h'.wf ok) w' e'
    exact ⟨e1.trans e2.symm, r⟩
  · rintro ⟨e, r⟩
    exact ⟨_, _, x.ext, rfl, e ▸ rfl, h.wf ok, h'.wf ok, r⟩

end Sylvanite.Tok.Pub
