import Sylvanite.Proof.Math.Tokens.System
/-! No token is shown more often than it was made, and a write of a wallet raises its version unless that is `top`. -/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type} [DecidableEq (Cred N A)]
set_option linter.unusedSectionVars false

/-- The tokens that only this object holds. -/
def At.own : At L N A → List (Cred N A)
  | .addRead _ got | .addSwap _ got => got
  | .refundRead _ (.show x) _ | .refundSwap _ (.show x) _ => [x]
  | _ => []

def Action.shows : Action N A W → List (Cred N A) | .header x => [x] | _ => []

def newVersion (w : Option (Wallet N A)) : ℕ := w.elim 0 fun w => min (w.version + 1) top

/-- How the pending action belongs to the position. -/
def Link (dec : W → Option (Wallet N A)) : At L N A → Action N A W → Prop
  | .takeRead .., a | .addRead .., a | .forgetRead, a => a = .readW
  | .takeSwap f, a => ∃ old w new, a = .swapW old new ∧ dec old = some w ∧ ∀ y, [f].count y + new.held.count y ≤ w.held.count y
  | .addSwap _ got, a => ∃ old w new, a = .swapW old new ∧ dec old = some w ∧
      ∀ y, new.held.count y ≤ w.held.count y + got.count y
  | .forgetSwap, a => ∃ old v, a = .swapW old ⟨v, []⟩
  | _, a => ∀ o n, a ≠ .swapW o n

/-- A step that touches no token. -/
def Calm (dec : W → Option (Wallet N A)) (x : Next L N A W) : Prop :=
  Link dec x.2.1 x.2.2 ∧ x.2.1.own = [] ∧ x.2.2.shows = [] ∧ ∀ o n, x.2.2 ≠ .swapW o n

variable {dec : W → Option (Wallet N A)}

@[simp] theorem calm_stop (m e) : Calm dec (stop m e : Next L N A W) := by simp [Calm, stop, Link, At.own, Action.shows]
@[simp] theorem calm_ite (c : Prop) [Decidable c] (a b : Next L N A W) :
    Calm dec (if c then a else b) ↔ (c → Calm dec a) ∧ (¬ c → Calm dec b) := by split <;> simp [*]
@[simp] theorem calm_haveKey (m p e) : Calm dec (haveKey m p e : Next L N A W) := by
  simp [haveKey, Calm, Link, At.own, Action.shows]
@[simp] theorem calm_needKey (c : Config L) (m p) : Calm dec (needKey c m p : Next L N A W) := by
  unfold needKey; split
  · simp
  · simp only [calm_ite, calm_stop, calm_haveKey]; simp [Calm, Link, At.own, Action.shows]
@[simp] theorem calm_listed (c : Config L) (m q a b t) : Calm dec (listed c m q a b t : Next L N A W) := by
  unfold listed; (repeat' split) <;> simp [stop, Calm, Link, At.own, Action.shows]
@[simp] theorem calm_keyGet (c : Config L) (m p e o) : Calm dec (keyGet c m p e o : Next L N A W) := by
  simp [keyGet, Calm, Link, At.own, Action.shows]
@[simp] theorem calm_refund (m t e) : Calm dec (refund m t (.fail e) : Next L N A W) := by
  simp [refund, Calm, Link, At.own, Action.shows]
theorem calm_orStop {α} (m) (x : Except Err α) (k : α → Next L N A W) (h : ∀ a, Calm dec (k a)) :
    Calm dec (orStop m x k) := by cases x <;> simp [orStop, h]
theorem calm_orRefund {α} (m t) (x : Except Err α) (k : α → Next L N A W) (h : ∀ a, Calm dec (k a)) :
    Calm dec (orRefund m t x k) := by cases x <;> simp [orRefund, h]
theorem calm_start (c : Config L) (m op field origin now) :
    Calm dec (start c m op field origin now : Next L N A W) := by
  unfold start; (repeat' split) <;> simp [stop, Calm, Link, At.own, Action.shows]

theorem pick_count (k p y) (l : List (Cred N A)) :
    (pick k p l).1.toList.count y + (pick k p l).2.count y ≤ l.count y := by
  induction l with
  | nil => simp [pick]
  | cons x xs ih =>
    have := (List.filter_sublist (p := fun y => decide (p.Live k y)) (l := xs)).count_le y
    unfold pick; split
    · simp only [List.count_cons]; omega
    · split
      · simp only [Option.toList_some, List.count_cons, List.count_nil]; omega
      · simp only [List.count_cons]; omega

def held (dec : W → Option (Wallet N A)) (w : W) : List (Cred N A) := ((dec w).map Wallet.held).getD []

def madeBy : Event N A W → At L N A → List (Cred N A)
  | .outputs _, .addRead _ got => got
  | _, _ => []

theorem put_wallet (s : Store W) (k r b) : (s.put k r b).wallet = s.wallet := by unfold Store.put; split <;> rfl

theorem Answers.wallet {k s a ev s'} (h : Answers dec k s a ev s') :
    s'.wallet = s.wallet ∨ ∃ new w, a = .swapW (s.wallet k) new ∧ s'.wallet = Function.update s.wallet k w ∧
      ∀ x ∈ dec w, x = new := by
  cases h with
  | swapW new w ev h1 h2 => exact .inr ⟨_, _, rfl, rfl, h2⟩
  | swap => exact .inl (put_wallet ..)
  | _ => exact .inl rfl

theorem Answers.readW' {k s ev s'} (h : Answers dec k s .readW ev s') :
    s' = s ∧ (ev = .wallet (s.wallet k) (dec (s.wallet k)) ∨ ∃ e, ev = .failed e) := by
  cases h with
  | fail => exact ⟨rfl, .inr ⟨_, rfl⟩⟩
  | readW => exact ⟨rfl, .inl rfl⟩
  | other _ _ _ _ h => exact (h rfl).elim

theorem Answers.swapW' {k s old new ev s'} (h : Answers dec k s (.swapW old new) ev s') :
    s' = s ∧ (ev = .flag false ∨ ∃ e, ev = .failed e) ∨
    old = s.wallet k ∧ (∀ y, (held dec (s'.wallet k)).count y ≤ new.held.count y) ∧
      (ev = .flag true ∨ ∃ e, ev = .failed e) := by
  cases h with
  | fail => exact .inl ⟨rfl, .inr ⟨_, rfl⟩⟩
  | missW => exact .inl ⟨rfl, .inl rfl⟩
  | other _ _ _ _ _ h => exact (h _ _ rfl).elim
  | swapW _ w _ h1 h2 =>
    refine .inr ⟨rfl, fun y => ?_, h1⟩
    simp only [Store.putW, Function.update_self, held]
    cases e : dec w with
    | none => simp
    | some x => simp [h2 x e]

theorem held_eq {w x} (h : dec w = some x) : held dec w = x.held := by simp [held, h]

/-- Tokens are neither copied nor invented. A write replaces the wallet as it is stored, with a version from
`newVersion` to `top`. -/
def Keeps (dec : W → Option (Wallet N A)) (k : ℕ) (s s' : Store W) (own : List (Cred N A)) (ev : Event N A W)
    (x : Next L N A W) : Prop :=
  Link dec x.2.1 x.2.2 ∧ (∀ y, x.2.2.shows.count y + (held dec (s'.wallet k)).count y + x.2.1.own.count y ≤
    (held dec (s.wallet k)).count y + own.count y + (madeBy ev x.2.1).count y) ∧
  ∀ o n, x.2.2 = .swapW o n → s' = s ∧ o = s.wallet k ∧ newVersion (dec o) ≤ n.version ∧ n.version ≤ top

theorem Calm.keeps {k s s' own ev} {x : Next L N A W} (h : Calm dec x)
    (e : ∀ y, (held dec (s'.wallet k)).count y ≤ (held dec (s.wallet k)).count y + own.count y) :
    Keeps dec k s s' own ev x := by
  refine ⟨h.1, fun y => ?_, fun o n e => (h.2.2.2 o n e).elim⟩
  have := e y
  rw [h.2.1, h.2.2.1]; simp only [List.count_nil]; omega

def End.own : End N A → List (Cred N A) | .show x => [x] | _ => []

theorem own_read (t) (e : End N A) (n) : (At.refundRead t e n : At L N A).own = e.own := by cases e <;> rfl
theorem own_swap (t) (e : End N A) (n) : (At.refundSwap t e n : At L N A).own = e.own := by cases e <;> rfl

theorem keeps_finish {k s s' m ev} (e : End N A) (h : s'.wallet = s.wallet) :
    Keeps dec k s s' e.own ev (finish m e : Next L N A W) := by
  cases e <;> simp [Keeps, finish, stop, Link, At.own, Action.shows, End.own, h]
  intro y; omega

theorem wallet_of_ok {o : W} {d : Option (Wallet N A)} {x} (h : (Event.wallet o d).toWallet = .ok x) :
    x.1 = o ∧ d = some x.2 ∧ x.2.version < top := by
  cases d with
  | none => cases h
  | some w => simp only [Event.toWallet] at h; split at h <;> cases h; exact ⟨rfl, rfl, by assumption⟩

theorem step_keeps (c : Config L) (m) {k s s' a act ev} (hl : Link dec a act) (h : Answers dec k s act ev s') :
    Keeps dec k s s' a.own ev (step c m a ev) := by
  have same : (∀ o n, act ≠ .swapW o n) → s'.wallet = s.wallet := fun hn =>
    h.wallet.elim id fun ⟨_, _, e, _⟩ => (hn _ _ e).elim
  have calm : (∀ o n, act ≠ .swapW o n) → Calm dec (step c m a ev) → Keeps dec k s s' a.own ev (step c m a ev) :=
    fun hn hc => hc.keeps fun y => by rw [same hn]; omega
  cases a
  case takeRead p =>
    cases hl
    obtain ⟨rfl, rfl | ⟨e, rfl⟩⟩ := h.readW'
    · simp only [step]
      cases e : (Event.wallet (s'.wallet k) (dec (s'.wallet k))).toWallet with
      | error => exact (calm_stop ..).keeps fun y => by omega
      | ok x =>
        obtain ⟨h1, h2, h3⟩ := wallet_of_ok e
        obtain ⟨o, w⟩ := x
        cases h1
        simp only [orStop]
        have pc := fun y => pick_count (c.kind.value) p y w.held
        cases q : (pick c.kind.value p w.held).1
        · exact (calm_stop ..).keeps fun y => by omega
        rw [q] at pc
        refine ⟨⟨_, w, _, rfl, h2, pc⟩, by simp [Action.shows, At.own], ?_⟩
        rintro _ _ ⟨⟩
        exact ⟨rfl, rfl, by simp only [h2, newVersion, Option.elim]; dsimp only at h3; omega, h3⟩
    · exact (calm_stop ..).keeps fun y => by omega
  case addRead p got =>
    cases hl
    obtain ⟨rfl, rfl | ⟨e, rfl⟩⟩ := h.readW'
    · simp only [step]
      cases e : (Event.wallet (s'.wallet k) (dec (s'.wallet k))).toWallet with
      | error => exact (calm_refund ..).keeps fun y => by omega
      | ok x =>
        obtain ⟨h1, h2, h3⟩ := wallet_of_ok e
        obtain ⟨o, w⟩ := x
        cases h1
        simp only [orRefund]
        refine ⟨⟨_, w, _, rfl, h2, fun y => ?_⟩, by simp [Action.shows, At.own], ?_⟩
        · unfold add
          generalize _ - maxHeld = j
          exact (((List.drop_sublist j _).count_le y).trans_eq List.count_append).trans
            (Nat.add_le_add_right (List.filter_sublist.count_le y) _)
        · rintro _ _ ⟨⟩
          exact ⟨rfl, rfl, by simp only [h2, newVersion, Option.elim]; dsimp only at h3; omega, h3⟩
    · exact (calm_refund ..).keeps fun y => by omega
  case forgetRead =>
    cases hl
    obtain ⟨rfl, rfl | ⟨e, rfl⟩⟩ := h.readW'
    · refine ⟨⟨_, _, rfl⟩, by simp [step, Action.shows, At.own], ?_⟩
      rintro _ _ ⟨⟩
      refine ⟨rfl, rfl, le_rfl, ?_⟩
      cases dec _ <;> simp
    · exact (calm_stop ..).keeps fun y => by omega
  case takeSwap f =>
    obtain ⟨old, w, new, rfl, hd, hc⟩ := hl
    obtain ⟨rfl, rfl | ⟨e, rfl⟩⟩ | ⟨rfl, h1, h2⟩ := h.swapW'
    · exact (calm_stop ..).keeps fun y => by omega
    · exact (calm_stop ..).keeps fun y => by omega
    · have h3 : ∀ y, [f].count y + (held dec (s'.wallet k)).count y ≤ (held dec (s.wallet k)).count y :=
        fun y => by have := hc y; have := h1 y; rw [held_eq hd]; omega
      obtain rfl | ⟨e, rfl⟩ := h2
      · refine ⟨by simp [step, Event.toFlag, orStop, finish, Link], fun y => ?_,
          by simp [step, Event.toFlag, orStop, finish]⟩
        have := h3 y
        simp only [step, Event.toFlag, orStop, finish, if_true, Action.shows, At.own, List.count_nil] at this ⊢
        omega
      · exact (calm_stop ..).keeps fun y => by have := h3 y; omega
  case addSwap p got =>
    obtain ⟨old, w, new, rfl, hd, hc⟩ := hl
    obtain ⟨rfl, rfl | ⟨e, rfl⟩⟩ | ⟨rfl, h1, h2⟩ := h.swapW'
    · exact (calm_refund ..).keeps fun y => by omega
    · exact (calm_refund ..).keeps fun y => by omega
    · have h4 : ∀ y, (held dec (s'.wallet k)).count y ≤ (held dec (s.wallet k)).count y + got.count y :=
        fun y => by have := hc y; have := h1 y; rw [held_eq hd]; omega
      obtain rfl | ⟨e, rfl⟩ := h2
      · exact Calm.keeps (by simp [step, Event.toFlag, orRefund, refund, Calm, Link, At.own, Action.shows]) h4
      · exact (calm_refund ..).keeps h4
  case forgetSwap =>
    obtain ⟨old, v, rfl⟩ := hl
    refine Calm.keeps (calm_orStop _ _ _ fun b => ?_) fun y => ?_
    · simp only [retry, calm_ite, calm_stop]; simp [Calm, Link, At.own, Action.shows]
    · obtain ⟨rfl, _⟩ | ⟨_, h1, _⟩ := h.swapW'
      · omega
      · have := h1 y; simp only [List.count_nil] at this; omega
  case refundRead t e n =>
    rw [own_read]; simp only [step]; split
    · exact keeps_finish e (same hl)
    · exact ⟨by simp [Link], fun y => by simp [own_swap, Action.shows, same hl], by simp⟩
  case refundSwap t e n =>
    rw [own_swap]; simp only [step, retry]; split
    · split
      · exact ⟨by simp [Link], fun y => by simp [own_read, Action.shows, same hl], by simp⟩
      · exact keeps_finish e (same hl)
    · exact keeps_finish e (same hl)
  case finalize p e ns as parts i =>
    simp only [step]; split
    · split
      · exact (calm_stop ..).keeps fun y => by rw [same hl]; omega
      · split
        · exact Calm.keeps (by simp [Calm, Link, At.own, Action.shows]) fun y => by rw [same hl]; omega
        · exact ⟨rfl, fun y => by simp [Action.shows, At.own, madeBy, same hl], by simp⟩
    · exact (calm_stop ..).keeps fun y => by rw [same hl]; omega
  case idle => exact calm hl (calm_stop ..)
  case keyOld => refine calm hl ?_; simp only [step]; split <;> simp
  case nonces =>
    refine calm hl ?_; simp only [step]; split
    · simp only [calm_ite, calm_refund]; simp [Calm, Link, At.own, Action.shows]
    · simp
  case post => exact calm hl (calm_orRefund _ _ _ _ fun _ => by simp [Calm, Link, At.own, Action.shows])
  all_goals
    refine calm hl (calm_orStop _ _ _ fun _ => ?_)
    try simp only [retry, blinded, calm_ite, calm_stop, calm_listed, calm_needKey, calm_keyGet, calm_haveKey]
  all_goals simp [Calm, Link, At.own, Action.shows]

open Finset in
/-- The invariant: shown, stored and held tokens together are at most those made. -/
theorem once_inv {c : ℕ → Config L} {w : World L N A W} (h : w.Reach c dec) :
    (∀ i, Link dec (w.obj i).pos (w.obj i).act) ∧ ∀ y (K I : Finset ℕ), w.shown.count y +
      ∑ k ∈ K, (held dec (w.store.wallet k)).count y + ∑ i ∈ I, (w.obj i).pos.own.count y ≤ w.made.count y := by
  -- One move of object `i`, which may change wallet `k`.
  have key : ∀ (w : World L N A W) i mv s k (a b : List (Cred N A)),
      ((∀ i, Link dec (w.obj i).pos (w.obj i).act) ∧ ∀ y (K I : Finset ℕ), w.shown.count y +
        ∑ k ∈ K, (held dec (w.store.wallet k)).count y + ∑ i ∈ I, (w.obj i).pos.own.count y ≤ w.made.count y) →
      (w.play c i mv s).shown = a ++ w.shown → (w.play c i mv s).made = b ++ w.made →
      (∀ k' ≠ k, s.wallet k' = w.store.wallet k') →
      Link dec ((w.obj i).move (c i) mv).pos ((w.obj i).move (c i) mv).act →
      (∀ y, a.count y + (held dec (s.wallet k)).count y + ((w.obj i).move (c i) mv).pos.own.count y ≤
        (held dec (w.store.wallet k)).count y + (w.obj i).pos.own.count y + b.count y) →
      (∀ j, Link dec ((w.play c i mv s).obj j).pos ((w.play c i mv s).obj j).act) ∧ ∀ y (K I : Finset ℕ),
        (w.play c i mv s).shown.count y + ∑ k ∈ K, (held dec ((w.play c i mv s).store.wallet k)).count y +
        ∑ j ∈ I, ((w.play c i mv s).obj j).pos.own.count y ≤ (w.play c i mv s).made.count y := by
    intro w i mv s k a b ih e1 e2 e3 e4 e5
    refine ⟨fun j => ?_, fun y K I => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa [World.play] using e4
      · simpa [World.play, hj] using ih.1 j
    · have h1 := ih.2 y (insert k K) (insert i I)
      have h2 := e5 y
      have a1 : ∑ k ∈ K, (held dec ((w.play c i mv s).store.wallet k)).count y ≤
          (held dec (s.wallet k)).count y + ∑ k ∈ K.erase k, (held dec (w.store.wallet k)).count y := by
        refine (sum_le_sum_of_subset (subset_insert k K)).trans (le_of_eq ?_)
        rw [← add_sum_erase _ _ (mem_insert_self k K), erase_insert_eq_erase]
        exact congrArg _ (sum_congr rfl fun j hj => by simp [World.play, e3 j (ne_of_mem_erase hj)])
      have a2 : ∑ j ∈ I, ((w.play c i mv s).obj j).pos.own.count y ≤
          ((w.obj i).move (c i) mv).pos.own.count y + ∑ j ∈ I.erase i, (w.obj j).pos.own.count y := by
        refine (sum_le_sum_of_subset (subset_insert i I)).trans (le_of_eq ?_)
        rw [← add_sum_erase _ _ (mem_insert_self i I), erase_insert_eq_erase]
        congr 1
        · simp [World.play]
        · exact sum_congr rfl fun j hj => by simp [World.play, ne_of_mem_erase hj]
      rw [← add_sum_erase _ _ (mem_insert_self k K), ← add_sum_erase _ _ (mem_insert_self i I),
        erase_insert_eq_erase, erase_insert_eq_erase] at h1
      rw [e1, e2, List.count_append, List.count_append]
      omega
  have shown : ∀ (w : World L N A W) i mv s,
      (w.play c i mv s).shown = ((w.obj i).move (c i) mv).act.shows ++ w.shown := by
    intro w i mv s
    simp only [World.shown, World.play, List.filterMap_cons]
    cases ((w.obj i).move (c i) mv).act <;> rfl
  induction h with
  | init s hs =>
    refine ⟨fun i => by simp [Link], fun y K I => ?_⟩
    have : ∀ k, held dec (s.wallet k) = [] := fun k => by
      cases e : dec (s.wallet k) with
      | none => simp [held, e]
      | some x => rw [held_eq e, hs k x e]
    simp [World.shown, this, At.own]
  | @begin w i op field origin now _ ih =>
    have hc := calm_start (dec := dec) (c i) (w.obj i).mem op field origin now
    refine key w i _ _ 0 _ [] ih (shown ..) rfl (fun _ _ => rfl) hc.1 fun y => ?_
    simp only [Obj.move, hc.2.1, hc.2.2.1, List.count_nil]; omega
  | @got w k₀ i ev s _ ha ih =>
    have hk := step_keeps (c i) (w.obj i).mem (ih.1 i) ha
    refine key w i _ _ k₀ _ (madeBy ev (step (c i) (w.obj i).mem (w.obj i).pos ev).2.1) ih (shown ..)
      ?_ (fun k hk => ?_) hk.1 hk.2.1
    · simp only [World.made, World.play, List.flatMap_cons, Obj.move]
      congr 1
      cases ev <;> try rfl
      cases (step (c i) (w.obj i).mem (w.obj i).pos (.outputs _)).2.1 <;> rfl
    · obtain e | ⟨_, _, _, e, _⟩ := ha.wallet <;> simp [e, hk]

/-- Over all wallets at once. -/
theorem showOnce_sum {c : ℕ → Config L} {w : World L N A W} (h : w.Reach c dec) (x) (K : Finset ℕ) :
    w.shown.count x + ∑ k ∈ K, (held dec (w.store.wallet k)).count x ≤ w.made.count x := by
  simpa using (once_inv h).2 x K ∅

end Sylvanite.Tok.Client
