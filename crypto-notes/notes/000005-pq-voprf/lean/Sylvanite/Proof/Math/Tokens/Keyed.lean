import Sylvanite.Proof.Math.Tokens.Lib
/-! Which key a client holds, and to which key its sessions and authenticators belong. -/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type}

/-- `K r`: the object holds the key `r`. `ses j r`: session `j` runs under `r`. `U t r`: a list selected `r` for tokens that end
at `t`. `Pa t y`: `y` comes from a session under such a key. -/
structure Keys (A : Type) where
  K : Bytes → Prop
  ses : ℕ → Bytes → Prop
  U : ℕ → Bytes → Prop
  Pa : ℕ → A → Prop

/-- The key of a refill was selected for the end of its tokens. -/
def Sel (U : ℕ → Bytes → Prop) : At L N A → Prop
  | .dueSwap p => ∀ e ∈ p.key, U p.till e.key
  | .keyRead p e | .keyCheck p e _ | .keyOld p e _ | .keyGet p e _ | .keyNew p e .. | .keySeal p e .. | .keySwap p e
  | .beginRead p e _ | .beginSwap p e _ | .nonces p e | .blind p e .. | .post p e _ | .finalize p e .. => U p.till e.key
  | _ => True

theorem Sel.mono {U U'} {pos : At L N A} (h : Sel U pos) (k : ∀ t r, U t r → U' t r) : Sel U' pos := by
  cases pos <;> first | exact k _ _ h | exact fun e x => k _ _ (h e x) | trivial

theorem sel_start {U} {c : Config L} {m op f og now} : Sel U (start c m op f og now : Next L N A W).2.1 := by
  simp only [start, stop]
  repeat' split
  all_goals trivial

theorem sel_step {U} {c : Config L} {m} {pos : At L N A} {ev : Event N A W} (h : Sel U pos) (n : ∀ p x y, pos ≠ .list p x y) :
    Sel U (step c m pos ev).2.1 := by
  have fin (e : End N A) : Sel U (finish m e : Next L N A W).2.1 := by cases e <;> trivial
  cases pos <;> simp only [step, orStop, orRefund, retry, refund, keyGet, haveKey, blinded, needKey, stop]
  case list => exact (n _ _ _ rfl).elim
  case takeRead =>
    split
    · trivial
    · generalize (pick c.kind.value _ _).1 = y; cases y <;> trivial
  all_goals
    repeat' split
    all_goals first | exact h | trivial | exact fin _ | exact h _ ‹_›

namespace Keys
variable (κ : Keys A)

def Cr (x : Cred N A) : Prop := κ.Pa x.ends x.auth

def Act : Action N A W → Prop
  | .read r | .swap r .. => r = 0 ∨ r = 1 ∨ r = 3
  | .swapW _ new => ∀ x ∈ new.held, κ.Cr x
  | .header x => κ.Cr x
  | _ => True

def Other : Action N A W → Prop
  | .validate .. | .load .. | .seal _ | .check .. | .blind .. | .finalize _ => False
  | _ => True

def Pos (c : Config L) (m : Memory) (o : List ℕ) (a : Action N A W) : At L N A → Prop
  | .idle | .forgetRead | .forgetSwap | .takeRead _ => Other a
  | .dueRead _ | .dueSwap _ => Other a ∧ o = []
  | .list .. => Other a ∧ o = [] ∧ a = .list
  | .takeSwap x => Other a ∧ κ.Cr x
  | .keyRead _ e | .keyGet _ e _ => Other a ∧ o = [] ∧ m.loaded = [] ∧ e.key ≠ []
  | .keyOld _ e _ | .keyNew _ e .. => (∃ d, a = .validate e.key d ∨ a = .load e.key d) ∧ o = [] ∧ m.loaded = [] ∧ e.key ≠ []
  | .keyCheck _ e _ => (c.sealed = true ∧ ∃ t u, a = .check t u) ∧ o = [] ∧ m.loaded = [] ∧ e.key ≠ []
  | .keySeal _ e .. => (c.sealed = true ∧ ∃ t, a = .seal t) ∧ o = [] ∧ m.loaded = e.key ∧ e.key ≠ []
  | .keySwap _ e | .beginRead _ e _ | .beginSwap _ e _ | .nonces _ e => Other a ∧ o = [] ∧ m.loaded = e.key ∧ e.key ≠ []
  | .blind p e ns reqs => a = .blind (inputs c p e ns reqs.length) p.ext ∧ m.loaded = e.key ∧ e.key ≠ [] ∧
      o.length = reqs.length ∧ ∀ j ∈ o, κ.ses j e.key
  | .post _ e _ => Other a ∧ ∀ j ∈ o, κ.ses j e.key
  | .finalize p e _ as .. => (∃ r, a = .finalize r) ∧ (∀ j ∈ o, κ.ses j e.key) ∧ ∀ y ∈ as, κ.Pa p.till y
  | .addRead _ got | .addSwap _ got => Other a ∧ ∀ x ∈ got, κ.Cr x
  | .refundRead _ e _ | .refundSwap _ e _ => Other a ∧ ∀ x, e = .show x → κ.Cr x

def Ok (c : Config L) (o : List ℕ) (x : Next L N A W) : Prop :=
  (x.1.loaded ≠ [] → κ.K x.1.loaded) ∧ κ.Act x.2.2 ∧ κ.Pos c x.1 o x.2.2 x.2.1

variable {κ} {κ' : Keys A} {c : Config L} {m : Memory} {o o' : List ℕ}

theorem Ok.mono {x : Next L N A W} (h : κ.Ok c o x) (k : x.1.loaded ≠ [] → κ.K x.1.loaded → κ'.K x.1.loaded)
    (s : ∀ j r, κ.ses j r → κ'.ses j r) (p : ∀ i y, κ.Pa i y → κ'.Pa i y) : κ'.Ok c o x := by
  obtain ⟨m, pos, a⟩ := x
  refine ⟨fun n => k n (h.1 n), ?_, ?_⟩
  · have := h.2.1
    cases a <;> first | exact this | exact p _ _ this | exact fun x hx => p _ _ (this x hx)
  · have := h.2.2
    cases pos <;> dsimp only [Pos, Cr] at this ⊢ <;> first | exact this | grind

abbrev Holds (κ : Keys A) (m : Memory) : Prop := m.loaded ≠ [] → κ.K m.loaded

theorem ok_stop (h : κ.Holds m) (e) : κ.Ok c o (stop m e : Next L N A W) := ⟨h, trivial, trivial⟩
theorem ok_ite {p : Prop} [Decidable p] {a b : Next L N A W} (ha : p → κ.Ok c o a) (hb : ¬ p → κ.Ok c o b) :
    κ.Ok c o (if p then a else b) := by split; exacts [ha ‹_›, hb ‹_›]
theorem ok_retry {n} {a b : Next L N A W} (ha : κ.Ok c o a) (hb : κ.Ok c o b) : κ.Ok c o (retry n a b) :=
  ok_ite (fun _ => ha) fun _ => hb
theorem ok_finish (h : κ.Holds m) {e : End N A} (t : ∀ x, e = .show x → κ.Cr x) :
    κ.Ok c o (finish m e : Next L N A W) := by
  cases e; exacts [⟨h, t _ rfl, trivial⟩, ⟨h, trivial, trivial⟩, ok_stop h _]
theorem ok_refund (h : κ.Holds m) (t) {e : End N A} (x : ∀ x, e = .show x → κ.Cr x) :
    κ.Ok c o (refund m t e : Next L N A W) := ⟨h, by simp [refund, Act], trivial, x⟩
theorem ok_orStop {α} (h : κ.Holds m) {x : Except Err α} {k : α → Next L N A W} (hk : ∀ a, x = .ok a → κ.Ok c o (k a)) :
    κ.Ok c o (orStop m x k) := by cases x; exacts [ok_stop h _, hk _ rfl]
theorem ok_orRefund {α} (h : κ.Holds m) {t} {x : Except Err α} {k : α → Next L N A W}
    (hk : ∀ a, x = .ok a → κ.Ok c o (k a)) : κ.Ok c o (orRefund m t x k) := by
  cases x; exacts [ok_refund h _ nofun, hk _ rfl]
theorem ok_haveKey (h : κ.Holds m) (p) {e : Entry} (l : m.loaded = e.key) (n : e.key ≠ []) :
    κ.Ok c [] (haveKey m p e : Next L N A W) :=
  ⟨h, by simp [Act, haveKey], trivial, rfl, l, n⟩

variable (hL : ∀ e, L.entryOk e = true → e.key ≠ [])
include hL

theorem ok_needKey (h : κ.Holds m) (p) : κ.Ok c [] (needKey c m p : Next L N A W) := by
  unfold needKey; split
  · exact ok_stop h _
  · exact ok_ite (fun _ => ok_stop h _) fun y => ok_ite (fun x => ok_haveKey h _ x.2 x.1)
      fun _ => ⟨fun x => absurd rfl x, by simp [Act], trivial, rfl, rfl, hL _ (not_not.1 y).1⟩

omit hL in
theorem ok_start (h : κ.Holds m) (op f og now) : κ.Ok c [] (start c m op f og now : Next L N A W) := by
  unfold start
  refine ok_ite (fun _ => ⟨h, trivial, trivial⟩) fun _ => ok_ite (fun _ => ?_) fun _ =>
    ok_ite (fun _ => ⟨h, by simp [Act], trivial, rfl⟩) fun _ => ok_stop h _
  split
  · exact ok_stop h _
  · exact ok_ite (fun _ => ok_stop h _) fun _ => ⟨h, trivial, trivial⟩

omit hL in
theorem mem_add {x : Cred N A} {a b} (h : x ∈ add a b) : x ∈ a ∨ x ∈ b := by
  unfold add at h; generalize _ - maxHeld = n at h; exact List.mem_append.1 (List.mem_of_mem_drop h)

omit hL in
theorem pick_sub (k p) (l : List (Cred N A)) : (∀ x ∈ (pick k p l).1, x ∈ l) ∧ ∀ x ∈ (pick k p l).2, x ∈ l := by
  induction l with
  | nil => simp [pick]
  | cons y l ih => simp only [pick]; split_ifs <;> grind

/-- What the event and the new keys and sessions must satisfy. -/
structure Fed (κ κ' : Keys A) (o o' : List ℕ) (a : Action N A W) (ev : Event N A W) : Prop where
  ses : ∀ j r, κ.ses j r → κ'.ses j r
  pa : ∀ i y, κ.Pa i y → κ'.Pa i y
  key : (∀ r d, a ≠ .validate r d ∧ a ≠ .load r d) → ∀ r, κ.K r → κ'.K r
  valid : ∀ r d, a = .validate r d ∨ a = .load r d → (∃ e, ev = .failed e) ∨ κ'.K r
  wallet : ∀ old w, ev = .wallet old (some w) → ∀ x ∈ w.held, κ'.Cr x
  blind : ∀ xs t b, a = .blind xs t → ev = .bytes b → ∃ j, o' = o ++ [j] ∧ ∀ r, κ.K r → κ'.ses j r
  fin : ∀ r, a = .finalize r → o' ⊆ o ∧ ∀ l, ev = .outputs l → ∀ e t, (∀ j ∈ o, κ.ses j e) → κ.U t e → ∀ y ∈ l, κ'.Pa t y
  same : (∀ xs t, a ≠ .blind xs t) → (∀ r, a ≠ .finalize r) → o' = o

theorem ok_step {pos : At L N A} {a : Action N A W} {ev} (h : κ.Ok c o (m, pos, a)) (u : Sel κ.U pos) (f : Fed κ κ' o o' a ev) :
    κ'.Ok c o' (step c m pos ev) := by
  obtain ⟨hk, -, h⟩ := h
  dsimp only at hk h
  have other : Other a → κ'.Holds m ∧ o' = o := fun x =>
    ⟨fun n => f.key (fun _ _ => ⟨by rintro rfl; exact x, by rintro rfl; exact x⟩) _ (hk n), f.same (by rintro _ _ rfl; exact x) (by rintro _ rfl; exact x)⟩
  have tok : ∀ {x : Cred N A}, κ.Cr x → κ'.Cr x := f.pa _ _
  have wal : ∀ {old w}, ev.toWallet = .ok (old, w) → ∀ x ∈ w.held, κ'.Cr x := fun {old w} e => by
    rcases ev with _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;> simp only [Event.toWallet, reduceCtorEq] at e
    split at e <;> cases e
    exact f.wallet _ _ rfl
  cases pos <;> dsimp only [Pos] at h <;> simp only [step]
  case idle => exact ok_stop (other h).1 _
  case keyOld =>
    obtain ⟨⟨d, ha⟩, rfl, hl, he⟩ := h
    obtain rfl := f.same (by rcases ha with rfl | rfl <;> nofun) (by rcases ha with rfl | rfl <;> nofun)
    split
    · exact ok_haveKey (fun _ => (f.valid _ _ ha).resolve_left nofun) _ rfl he
    · exact ok_haveKey (fun _ => (f.valid _ _ ha).resolve_left nofun) _ rfl he
    · exact ⟨fun x => absurd hl x, trivial, trivial, rfl, hl, he⟩
  case keyNew =>
    obtain ⟨⟨d, ha⟩, rfl, hl, he⟩ := h
    obtain rfl := f.same (by rcases ha with rfl | rfl <;> nofun) (by rcases ha with rfl | rfl <;> nofun)
    refine ok_orStop (fun x => absurd hl x) fun _ e => ?_
    have k := (f.valid _ _ ha).resolve_left (by rintro ⟨_, rfl⟩; cases e)
    exact ok_ite (fun s => ⟨fun _ => k, trivial, ⟨s, _, rfl⟩, rfl, rfl, he⟩)
      fun _ => ⟨fun _ => k, by simp [Act], trivial, rfl, rfl, he⟩
  case keyCheck =>
    obtain ⟨⟨-, _, _, rfl⟩, rfl, hl, he⟩ := h
    obtain rfl := f.same nofun nofun
    have k : κ'.Holds m := fun x => absurd hl x
    exact ok_orStop k fun _ _ => ok_ite (fun _ => ⟨k, trivial, ⟨_, .inr rfl⟩, rfl, hl, he⟩) fun _ => ⟨k, trivial, trivial, rfl, hl, he⟩
  case keySeal =>
    obtain ⟨⟨-, _, rfl⟩, rfl, hl, he⟩ := h
    obtain rfl := f.same nofun nofun
    have k : κ'.Holds m := fun n => f.key (fun _ _ => ⟨nofun, nofun⟩) _ (hk n)
    exact ok_orStop k fun _ _ => ⟨k, by simp [Act], trivial, rfl, hl, he⟩
  case blind =>
    obtain ⟨rfl, hl, he, ln, hs⟩ := h
    have k : κ'.Holds m := fun n => f.key (fun _ _ => ⟨nofun, nofun⟩) _ (hk n)
    refine ok_orStop k fun b e => ?_
    obtain rfl : ev = .bytes b := by
      cases ev <;> simp only [Event.toBytes, reduceCtorEq] at e
      split at e <;> cases e; rfl
    obtain ⟨j, rfl, hj⟩ := f.blind _ _ _ rfl rfl
    have s : ∀ i ∈ o ++ [j], κ'.ses i _ := fun i hi => (List.mem_append.1 hi).elim (fun x => f.ses _ _ (hs i x))
      fun x => List.mem_singleton.1 x ▸ hj _ (hl ▸ hk (hl ▸ he))
    exact ok_ite (fun _ => ⟨k, trivial, rfl, hl, he, by simp [ln], s⟩) fun _ => ⟨k, trivial, trivial, s⟩
  case finalize =>
    obtain ⟨⟨r, rfl⟩, hs, ha⟩ := h
    have k : κ'.Holds m := fun n => f.key (fun _ _ => ⟨nofun, nofun⟩) _ (hk n)
    obtain ⟨sub, out⟩ := f.fin _ rfl
    split
    · have all := fun y (hy : y ∈ _ ++ _) => (List.mem_append.1 hy).elim (fun x => f.pa _ _ (ha y x)) (out _ rfl _ _ hs u y)
      refine ok_ite (fun _ => ok_stop k _) fun _ => ok_ite
        (fun _ => ⟨k, trivial, ⟨_, rfl⟩, fun j x => f.ses _ _ (hs j (sub x)), all⟩) fun _ => ⟨k, trivial, trivial, ?_⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [signed, List.getElem_zipWith]
      exact all _ (List.getElem_mem _)
    · exact ok_stop k _
  case forgetRead =>
    split; exacts [⟨(other h).1, nofun, trivial⟩, ok_stop (other h).1 _]
  case forgetSwap =>
    have k := (other h).1
    exact ok_orStop k fun _ _ => ok_ite (fun _ => ⟨k, trivial, trivial⟩) fun _ => ok_stop k _
  case takeRead =>
    have k := (other h).1
    refine ok_orStop k fun ⟨_, w⟩ e => ?_
    dsimp only
    rcases q : (pick c.kind.value _ w.held).1 with _ | y
    · exact ok_stop k _
    · exact ⟨k, fun x hx => wal e x ((pick_sub ..).2 x hx), trivial, wal e y ((pick_sub ..).1 y q)⟩
  all_goals obtain ⟨k, rfl⟩ := other h.1
  case dueRead =>
    exact ok_orStop k fun _ _ => ok_ite (fun _ => ⟨k, trivial, trivial⟩) fun _ => ⟨k, trivial, trivial, h.2, rfl⟩
  case list =>
    refine ok_orStop k fun _ _ => ?_
    unfold listed; split
    · exact ok_stop k _
    · split; exacts [ok_stop k _, ⟨k, by simp [Act], trivial, h.2.1⟩]
  case dueSwap =>
    obtain rfl := h.2
    exact ok_orStop k fun _ _ => ok_ite (fun _ => ok_needKey hL k _) fun _ => ok_stop k _
  case takeSwap =>
    exact ok_orStop k fun _ _ => ok_ite (fun _ => ok_finish (e := .show _) k (by rintro _ ⟨⟩; exact tok h.2)) fun _ => ok_stop k _
  case keyRead =>
    refine ok_orStop k fun _ _ => ok_ite (fun _ => ⟨k, trivial, trivial, h.2⟩) fun _ => ?_
    exact ok_ite (fun s => ⟨k, trivial, ⟨s, _, _, rfl⟩, h.2⟩) fun _ => ⟨k, trivial, ⟨_, .inl rfl⟩, h.2⟩
  case keyGet => exact ok_orStop k fun _ _ => ⟨k, trivial, ⟨_, .inl rfl⟩, h.2⟩
  case keySwap => obtain ⟨-, rfl, hl, he⟩ := h; exact ok_orStop k fun _ _ => ok_haveKey k _ hl he
  case beginRead =>
    exact ok_orStop k fun _ _ => ok_ite (fun _ => ok_stop k _) fun _ => ⟨k, by simp [Act], trivial, h.2⟩
  case beginSwap =>
    exact ok_orStop k fun _ _ => ok_ite (fun _ => ⟨k, trivial, trivial, h.2⟩) fun _ =>
      ok_retry ⟨k, by simp [Act], trivial, h.2⟩ (ok_stop k _)
  case nonces =>
    obtain ⟨-, rfl, hl, he⟩ := h
    split
    · exact ok_ite (fun _ => ⟨k, trivial, rfl, hl, he, rfl, nofun⟩) fun _ => ok_refund k _ nofun
    · exact ok_refund k _ nofun
  case post =>
    exact ok_orRefund k fun _ _ => ⟨k, trivial, ⟨_, rfl⟩, fun j x => f.ses _ _ (h.2 j x), nofun⟩
  case addRead p got =>
    refine ok_orRefund k fun ⟨_, w⟩ e => ?_
    have t : ∀ x ∈ add (others c.kind.value p w.held) got, κ'.Cr x := fun x hx => by
      rcases mem_add hx with y | y
      exacts [wal e x (List.mem_of_mem_filter y), tok (h.2 x y)]
    dsimp only
    generalize add _ _ = z at t ⊢
    exact ⟨k, t, trivial, fun x hx => tok (h.2 x hx)⟩
  case addSwap p got =>
    exact ok_orRefund k fun _ _ => ok_refund k _ fun x e => by split at e <;> cases e
  case refundRead =>
    split; exacts [ok_finish k fun x e => tok (h.2 x e), ⟨k, by simp [Act], trivial, fun x e => tok (h.2 x e)⟩]
  case refundSwap =>
    have := fun x e => tok (h.2 x e)
    split; exacts [ok_retry ⟨k, by simp [Act], trivial, this⟩ (ok_finish k this), ok_finish k this]

end Keys
end Sylvanite.Tok.Client
