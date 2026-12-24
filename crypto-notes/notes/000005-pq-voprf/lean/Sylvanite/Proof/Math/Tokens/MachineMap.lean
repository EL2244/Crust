import Sylvanite.Proof.Math.Tokens.Machine
/-! The machine commutes with any renaming of nonces, authenticators and stored wallets. -/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W N' A' W' : Type} (f : N → N') (g : A → A') (h : W → W')

@[simp] theorem map_stop (m e) : (stop m e : Next L N A W).map f g h = stop m e := rfl
@[simp] theorem map_finish (m) (e : End N A) : (finish m e : Next L N A W).map f g h = finish m (e.map f g) := by
  cases e <;> rfl
@[simp] theorem map_refund (m t) (e : End N A) :
    (refund m t e : Next L N A W).map f g h = refund m t (e.map f g) := rfl
@[simp] theorem map_ite (c : Prop) [Decidable c] (a b : Next L N A W) :
    Next.map f g h (if c then a else b) = if c then a.map f g h else b.map f g h := by split <;> rfl
@[simp] theorem map_mk (m) (a : At L N A) (b : Action N A W) :
    Next.map f g h (m, a, b) = (m, a.map f g, b.map f g h) := rfl
@[simp] theorem map_retry (n) (a b : Next L N A W) :
    (retry n a b).map f g h = retry n (a.map f g h) (b.map f g h) := by simp [retry]
@[simp] theorem map_haveKey (m p e) : (haveKey m p e : Next L N A W).map f g h = haveKey m p e := by
  simp [haveKey, At.map, Action.map]
@[simp] theorem map_needKey (c : Config L) (m p) : (needKey c m p : Next L N A W).map f g h = needKey c m p := by
  unfold needKey; split <;> simp [At.map, Action.map]
@[simp] theorem map_listed (c : Config L) (m q a b t) :
    (listed c m q a b t : Next L N A W).map f g h = listed c m q a b t := by
  unfold listed; (repeat' split) <;> rfl
@[simp] theorem map_keyGet (c : Config L) (m p e o) : (keyGet c m p e o : Next L N A W).map f g h = keyGet c m p e o := rfl

theorem map_start (c : Config L) (m op field origin now) :
    (start c m op field origin now : Next L N A W).map f g h = start c m op field origin now := by
  unfold start; (repeat' split) <;> rfl

@[simp] theorem err_map (ev : Event N A W) : (ev.map f g h).err = ev.err := by cases ev <;> rfl
@[simp] theorem toBytes_map (n) (ev : Event N A W) : (ev.map f g h).toBytes n = ev.toBytes n := by cases ev <;> rfl
@[simp] theorem toFlag_map (ev : Event N A W) : (ev.map f g h).toFlag = ev.toFlag := by cases ev <;> rfl
@[simp] theorem toTimes_map (ev : Event N A W) : (ev.map f g h).toTimes L = ev.toTimes L := by
  simp [Event.toTimes]
theorem toWallet_map (ev : Event N A W) :
    (ev.map f g h).toWallet = ev.toWallet.map (Prod.map h (Wallet.map f g)) := by
  rcases ev with _ | ⟨o, _ | w⟩ | _ | _ | _ | _ | _ <;> try rfl
  simp only [Event.map, Option.map, Event.toWallet, Wallet.map]; split <;> rfl
@[simp] theorem responses_map (c : Config L) (ev : Event N A W) : responses c (ev.map f g h) = responses c ev := by
  cases ev <;> rfl

theorem pick_map (k p) (l : List (Cred N A)) :
    pick k p (l.map (Cred.map f g)) = ((pick k p l).1.map (Cred.map f g), (pick k p l).2.map (Cred.map f g)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h1 : ∀ y : Cred N A, p.Live k (y.map f g) ↔ p.Live k y := fun _ => Iff.rfl
    have h2 : p.Takes (x.map f g) ↔ p.Takes x := Iff.rfl
    simp only [List.map_cons, pick, h1, h2, ih]
    split_ifs <;> simp [List.filter_map, Function.comp_def, h1]

theorem inputs_map (c : Config L) (p e) (ns : List N) (i) :
    inputs c p e (ns.map f) i = (inputs c p e ns i).map (Inp.map f) := by
  simp [inputs, List.map_take, List.map_drop, Function.comp_def, inp, Inp.map]

theorem signed_map (c : Config L) (p e) (ns : List N) (as : List A) :
    signed c p e (ns.map f) (as.map g) = (signed c p e ns as).map (Cred.map f g) := by
  simp [signed, List.zipWith_map, List.map_zipWith, Cred.map, inp, Inp.map]

theorem add_map (a b : List (Cred N A)) :
    add (a.map (Cred.map f g)) (b.map (Cred.map f g)) = (add a b).map (Cred.map f g) := by
  simp only [add, ← List.map_append, List.map_drop, List.length_map]

theorem others_map (k p) (l : List (Cred N A)) :
    others k p (l.map (Cred.map f g)) = (others k p l).map (Cred.map f g) := by
  simp only [others, List.filter_map]; rfl

theorem map_orStop {α} (m) (x : Except Err α) (k : α → Next L N A W) :
    (orStop m x k).map f g h = orStop m x fun a => (k a).map f g h := by cases x <;> rfl
theorem map_orRefund {α} (m t) (x : Except Err α) (k : α → Next L N A W) :
    (orRefund m t x k).map f g h = orRefund m t x fun a => (k a).map f g h := by cases x <;> rfl

theorem map_step (c : Config L) (m) (a : At L N A) (ev : Event N A W) :
    (step c m a ev).map f g h = step c m (a.map f g) (ev.map f g h) := by
  cases a
  case takeRead p =>
    simp only [step, At.map, toWallet_map]
    rcases ev.toWallet with _ | ⟨o, w⟩
    · rfl
    simp only [orStop, Except.map, Prod.map, Wallet.map, pick_map]
    cases (pick c.kind.value p w.held).1 <;> rfl
  case addRead p got =>
    simp only [step, At.map, toWallet_map]
    cases ev.toWallet <;> simp [orRefund, Except.map, At.map, Action.map, Wallet.map, End.map, ← add_map, others_map]
  case takeSwap x => simp [step, At.map, map_orStop, End.map]
  case addSwap p got =>
    simp only [step, At.map, map_orRefund, toFlag_map, map_refund, List.length_map]
    congr; funext ok; cases ok <;> rfl
  case refundRead t e n => simp only [step, At.map, toTimes_map]; split <;> simp [At.map, Action.map]
  case refundSwap t e n => rcases ev with _ | _ | _ | (_ | _) | _ | _ | _ <;> simp [step, At.map, Event.map, Action.map]
  case keyOld p e o => rcases ev with _ | _ | _ | (_ | _) | _ | _ | _ <;> simp [step, At.map, Event.map]
  case forgetRead =>
    rcases ev with _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;> simp [step, At.map, Event.map, Action.map, Wallet.map, Event.err]
  case nonces => cases ev <;> simp [step, At.map, Event.map, Event.err, Action.map, End.map, inputs_map]
  case finalize =>
    cases ev <;> simp [step, At.map, Event.map, Event.err, Action.map, ← signed_map]
  case blind => simp [step, At.map, map_orStop, blinded, Action.map, inputs_map]
  all_goals simp [step, At.map, map_orStop, map_orRefund, Action.map]

end Sylvanite.Tok.Client
