import MoulinUnaided.Proof.WireKeys.Lone
import MoulinUnaided.Witness.Main
/-! # The goal can be reached on real messages

The relay of `WireRelay` runs a key generation of parties 0 and 1, of which party 1 is corrupt, and then bets that `t₁ = 0`. The chances
are shown to be positive along one path, on which the key and all masks are 0. No two honest parties share a key on this
path, so the three games agree on it. `Witness/Exchanges` shows that an exchanged key can be used. -/
noncomputable section
namespace MoulinUnaided.Controls.Wire
open Classical Function Common Common.Channels Common.Threshold Suite Finset WireKeys
open Moulin Moulin.IdealSigner

/-- A short `z` with no hints. -/
def bet (key : Key) (msg : Bytes) : Prog Oracle Oracle.Answer (Forgery τ) := do
  let A ← call (Oracle.expandA key.1); let mu ← digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg
  let y ← call (Oracle.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com 0⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
def forger (f : Functions) (msg : Bytes) : Adversary (Real (protocol caps) (suite f)) (Forgery τ) := fun _ => do
  let o ← (keygen (f := f)).run
  (bet (o.getD default).1 msg).via fun z => call (Move.oracle (S := Real (protocol caps) (suite f)) z)
/-- The same moves, with no call of the exchange. -/
def silent {Z Z' α : Type} {R : Z → Type} {R' : Z' → Type} (p : Prog Z R α) : Prog (Z ⊕ Z') (Two R R') α := p.via fun x => .ask (.inl x) .ret
/-- **The goal is no empty event on real messages**, under ideal keys, keys on slots fixed ahead, and keys exchanged as the game goes. -/
def Forges : Prop := ∀ f msg, 0 < wireForgery f caps {1, 3} (forger f msg) ∧
  ∀ (K₀ X : Type) [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots),
    (∀ (F₀ : K₀ → Half κ σ X → Octets 32) slot, 0 < keyedForgery f caps {1, 3} F₀ slot fun w => silent (forger f msg w)) ∧
    ∀ party F₀, 0 < Exchanges.forgeryOnKeys (X := X) (κ := κ) (σ := σ) f caps {1, 3} party F₀ fun w => silent (forger f msg w)

variable {f : Functions} {msg : Bytes} {α β : Type}
theorem wire_pos : 0 < wireForgery f caps {1, 3} (forger f msg) := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine Witness.mem_lazy (g := Witness.table) (fun z => by cases z <;> exact Witness.mem_unif _) ?_ _ nofun
  obtain ⟨κ, e, h⟩ := mix_keygen (g := Witness.table) (at_start (f := f) 0) rfl
  obtain ⟨⟨o, c⟩, m⟩ := (κ Witness.keying0).support_nonempty
  obtain ⟨rfl, l, T, z, -, -, -, A⟩ := h _ Witness.zero_keying _ m
  have ok : Stores true true Witness.table 0 Witness.keying0 := stores (msg := []) (x' := default) (b := default) Witness.zero_key Witness.zero_keying
    ⟨by show Kept (testBits 0) (maskedImage 0 0 0); rw [Witness.bits_zero, Witness.image_zero]; exact ⟨rfl, fun _ => by simp [q]⟩,
      by simp [Short, tr, Witness.keying0]⟩
  rw [if_pos ok] at A
  generalize key Witness.table 0 Witness.keying0 = k at A m
  have mem : (some (k, dqOf 0 (conv Witness.keying0).1), c) ∈ (law Witness.table keygen (start f 0)).support :=
    e ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, Witness.zero_keying, m⟩
  have few {P : ℕ → Prop} {d} (h : ∀ j, P j → bad j) : ¬ 2 ≤ #(@filter _ P d (com 0).parties) := not_le.2 (bears (e := id) good0 h).1
  have dishonest {x j} (p : ¬ (wired (model caps)).Honest c.log x j) : bad j := by_contra fun b => p ⟨party.2 trivial, fun q => b (A.corrupt ▸ (party.1 q).1)⟩
  have stay {new} : ¬ (wired (model caps)).Agreed c.log true ⟨k, com 0⟩ new := fun ⟨_, a⟩ => few (fun j p => p.elim (fun p => by
    obtain ⟨n, p⟩ := party.1 p; simpa using (A.started ..).1 p) dishonest) a
  have prot : (wired (model caps)).Protects c.log true ⟨k, com 0⟩ := by
    refine ⟨.inr ⟨0, by simp [com], party.2 ⟨0, _, (A.started ..).2 List.mem_cons_self, (A.noted ..).2 List.mem_cons_self⟩⟩, fun x r => ?_⟩
    obtain rfl : x = ⟨k, com 0⟩ := by induction r with
      | first => rfl
      | next _ a ih => exact absurd a (ih ▸ stay)
    exact bears (e := id) good0 fun _ => dishonest
  have new : (wired (model caps)).New c.log c.log.Answered true 4 ⟨⟨k, com 0⟩, msg, Witness.sig0 0⟩ := fun x l => by
    obtain rfl : x = ⟨k, com 0⟩ := by induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd a (ih ▸ stay)
    rintro ⟨r, -, en, -⟩
    exact few (fun j p => p.elim (fun ⟨y, p⟩ => by obtain ⟨n, -, p⟩ := party.1 p; simpa using (A.noted ..).1 p) dishonest) en
  have ver : fixed Witness.table ((Real (protocol caps) (suite f)).verify () k msg (Witness.sig0 0)) = .pure True :=
    (Hop.fixed_eval Witness.table (p := (Real (protocol caps) (suite f)).verify () k msg (Witness.sig0 0)) fun _ _ _ _ _ => trivial).trans
      (congrArg _ (eq_true ((Hop.eval_bind Witness.table (call (Oracle.expandA _)) _).mpr (Witness.accepts_table msg Witness.table (call <| Oracle.hash ·) (fun _ => rfl) _ 0))))
  refine Witness.mem_bind 0 Witness.zero_key (Witness.mem_then (⟨⟨k, com 0⟩, msg, Witness.sig0 0⟩, c) ?_
    (Witness.mem_then True (Witness.mem_then True (ver ▸ Witness.mem_pure _) (Witness.mem_true ⟨trivial, prot⟩)) (Witness.mem_true ⟨trivial, new⟩)))
  show _ ∈ (fixed _ (Prog.serve _ (_ >>= _) (start f 0))).support
  rw [serve_seq]
  exact Witness.mem_then _ mem (Witness.mem_pure _)
theorem tame (w) : (forger f msg w).Calls (¬ Tame ·) 0 := by
  let T {α : Type} (p : Net f α) : Prop := p.run.Calls (¬ Tame ·) 0
  have one (x) (h : Tame x) : (call x : Prog (Move (Real (protocol caps) (suite f))) Move.Reply _).Calls (¬ Tame ·) 0 :=
    .call_zero (o := (¬ Tame ·)) (by simpa using h) 0
  have bind {α β : Type} {p : Net f α} {k : α → Net f β} (h : T p) (h' : ∀ a, T (k a)) : T (p >>= k) :=
    Prog.Calls.bind_le (b := 0) h (fun o => by cases o; exacts [trivial, h' _]) le_rfl
  have g (n x e) (h : Tame (.step 0 n (x.map id (·, e)))) : T (go 0 n x e) := bind (one _ h) fun _ => trivial
  have r {n x e p h} (t : Tame (.step 0 n (x.map id (·, e)))) : T (round 0 n x e p h) := bind (g _ _ _ t) fun _ => by dsimp only; split <;> trivial
  have v {n x L h} {k : _ → Net f (Key × Vec 5 ℤ)} (hk : ∀ e h, Near e → T (k (e, h))) : T (vow 0 n x ⟨0, gen, none, L⟩ h >>= k) := by
    rw [vow, LawfulMonad.bind_assoc]
    refine bind (g _ _ _ ⟨rfl, trivial⟩) fun y => ?_
    split
    swap; · trivial
    simp only [LawfulMonad.bind_assoc]
    refine bind (one _ trivial) fun _ => bind (g _ _ _ ⟨rfl, rfl, rfl⟩) fun y => ?_
    split
    exacts [hk _ _ ⟨rfl, rfl⟩, trivial]
  refine .bind (a := 0) (b := 0) ?_ fun _ => .via (k := 0) (o := fun _ => false) (fun z => one (.oracle z) trivial) (.none _ 0)
  refine bind (bind (Prog.Calls.bind (one (.ideal ..) trivial) fun _ => .pure _ 0) fun _ => trivial) fun _ => ?_
  rw [keying_eq, LawfulMonad.bind_assoc]
  refine bind (r ⟨rfl, rfl⟩) fun _ => ?_
  simp only [rest, LawfulMonad.bind_assoc]
  exact bind (r ⟨rfl, trivial⟩) fun _ => v fun e _ ne => bind (r ⟨rfl, ne⟩) fun _ => bind trivial fun _ => v fun e _ ne =>
    bind (g _ _ _ ⟨rfl, ne⟩) fun _ => trivial
section
variable {τ : Types} [LinearOrder τ.Id] {O K₀ X σ' Z : Type} {RO : O → Type} {RZ : Z → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  {κ : Capsule K₀} {σ : Slots}
def strip (D : Prog (Opened O Γ) (OpenedAns RO Γ) α) : Prog O RO α := D.via fun | .inl y => call y | .inr _ => pure (0, 0, default)
omit [LinearOrder τ.Id] in
theorem lone_serve {D : Prog (Opened O Γ) (OpenedAns RO Γ) α} (c : D.Calls Sum.isRight 0) {h : (y : Opened O Γ) → σ' → Prog Z RZ (OpenedAns RO Γ y × σ')}
    {g : (y : O) → Prog Z RZ (RO y)} (e : ∀ y s, h (.inl y) s = (·, s) <$> g y) (s) : D.serve h s = (·, s) <$> (strip D).via g := by
  induction D generalizing s with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (c b) s)
  | ask y k ih =>
    cases y with
    | inr => exact absurd c.1 (Nat.not_succ_le_zero 0)
    | inl y =>
      show h _ s >>= _ = _ <$> (g y >>= _)
      rw [e, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih r (c.2 r) s)
theorem serve_up {S S' : Type} {Z' : Type} {RZ' : Z' → Type} {Q : Type} {R : Q → Type} {h : (x : Q) → S → Prog Z RZ (R x × S)} {h' : (x : Q) → S' → Prog Z' RZ' (R x × S')}
    {l : (y : Z) → Prog Z' RZ' (RZ y)} {u : S → S'} (e : ∀ x s, h' x (u s) = (fun r => (r.1, u r.2)) <$> (h x s).via l) (p : Prog Q R α) (s) :
    p.serve h' (u s) = (fun r => (r.1, u r.2)) <$> (p.serve h s).via l := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β d k ih => simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, e, bind_map_left, via_bind, _root_.map_bind, ih]
theorem keyed_silent (M : Model P.onBoard) (C win) (A : Adversary (Real P Γ) α) :
    openKeyed (κ := κ) (σ := σ) (X := X) M C win (fun w => silent (A w)) = (openGame M C win A).via WireKeys.lift := by
  show ((_ <$> P.setup.via WireKeys.oraW) >>= _) >>= _ = Prog.via _ (((_ <$> P.setup.via oraL) >>= _) >>= _)
  rw [bind_map_left, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, via_bind, WireKeys.via_lift]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  dsimp only
  rw [silent, via_via, serve_via, serve_via, via_bind, show (⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩ : Config (WireKeys.WideS P Γ κ σ X)) =
    WireKeys.up ⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩ by simp only [WireKeys.up, WireKeys.upLog, List.map_map]; rfl]
  refine (congrArg (· >>= _) (serve_up (u := WireKeys.up) (l := WireKeys.lift) (h := fun x g => (carry x).serve (wired M).answer g) (fun x g =>
    (congrArg (Prog.serve _ · _) (bind_pure (m := Prog _ _) _)).trans (WireKeys.move_up M x g)) _ _)).trans ?_
  rw [bind_map_left]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  show (win _ (plain (WireKeys.upLog u.2.log))).via WireKeys.oraW = ((win _ (plain u.2.log)).via oraL).via _
  rw [WireKeys.plain_up, WireKeys.via_lift]
theorem started_silent (M : Model P.onBoard) (C win) (A : Adversary (Real P Γ) α) :
    Exchanges.leftOpen (κ := κ) (σ := σ) (X := X) M C win (fun w => silent (A w)) = (openGame M C win A).via Exchanges.lift := by
  show ((_ <$> P.setup.via Exchanges.oraW) >>= _) >>= _ = Prog.via _ (((_ <$> P.setup.via oraL) >>= _) >>= _)
  rw [bind_map_left, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, via_bind, Exchanges.via_lift]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  dsimp only
  rw [silent, via_via, serve_via, serve_via, via_bind, show (⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩ : Config (Exchanges.WideS P Γ κ σ X)) =
    Exchanges.up ⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩ by simp only [Exchanges.up, Exchanges.upLog, List.map_map]; rfl]
  refine (congrArg (· >>= _) (serve_up (u := Exchanges.up) (l := Exchanges.lift) (h := fun x g => (carry x).serve (wired M).answer g) (fun x g =>
    (congrArg (Prog.serve _ · _) (bind_pure (m := Prog _ _) _)).trans (Exchanges.move_up M x g)) _ _)).trans ?_
  rw [bind_map_left]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  show (win _ (plain (Exchanges.upLog u.2.log))).via Exchanges.oraW = ((win _ (plain u.2.log)).via oraL).via _
  rw [Exchanges.plain_up, Exchanges.via_lift]
omit [LinearOrder τ.Id] in
theorem real_lone {Y : Type} [AddCommGroup Y] (F₀ : K₀ → Half κ σ X → Y) (E : Env O RO) {N : Network κ σ O RO X Y} {p : Prog O RO Prop}
    (e : ∀ ek, N ek = p.via fun y => .ask (.inl y) .ret) : E.Pr (realKeys F₀ N) = E.Pr p := by
  refine .trans (congrArg E.Pr (congrArg (sample drawAll >>= ·) (funext fun w => ?_))) ((Prog.Same.sample_const drawAll p).pr E)
  dsimp only; rw [e, via_via]; exact via_self p
end
theorem forges : Forges := fun f msg => by
  let win := onLog ((model caps).unanswered 4) ((fun _ => .init, (.empty, 0), .init _) : _ × (scheme caps).Shared)
  have c := open_lone (win := win) (tame (f := f) (msg := msg))
  have w : wireForgery f caps {1, 3} (forger f msg) = (Env.random Oracle.law).Pr (strip (τ := τ) (openGame (model caps) {1, 3} win (forger f msg))) := by
    have : (wired (model caps)).adv (.random Oracle.law) {1, 3} (LogGoal.onWire (Γ := suite f) win) (forger f msg) = wireForgery f caps {1, 3} (forger f msg) :=
      congrArg ((wired (model caps)).adv _ _ · _) (funext₂ fun a g => (via_self _).trans (by
        simp only [win, Model.unanswered, Model.forged, onLog, valid_eq, new_eq, answered_eq]))
    rw [← this, show (wired (model caps)).adv _ _ (LogGoal.onWire win) _ = _ from glueKeys (τ := τ) (model caps) _ _ win _, toPrf, serve_via,
      lone_serve (τ := τ) c (g := call) fun _ _ => bind_pure (m := Prog _ _) _, Functor.map_map, id_map', via_self]
  refine ⟨wire_pos, fun K₀ X _ _ _ κ σ => ⟨fun F₀ slot => ?_, fun party F₀ => ?_⟩⟩
  · refine (wire_pos.trans_eq w).trans_eq (real_lone F₀ _ fun ek => ?_).symm
    show Prod.fst <$> Prog.serve _ (openKeyed (τ := τ) _ _ win _) _ = _
    rw [keyed_silent (τ := τ), serve_via, lone_serve (τ := τ) c (g := fun y => .ask (.inl y) .ret) fun _ _ => rfl, Functor.map_map, id_map']
  · refine (wire_pos.trans_eq w).trans_eq (real_lone F₀ _ fun ek => ?_).symm
    show _ <$> Prog.serve _ (Exchanges.leftOpen (τ := τ) _ _ win _) _ = _
    rw [started_silent (τ := τ), serve_via, lone_serve (τ := τ) c (g := fun y => .ask (.inl y) .ret) fun _ _ => rfl, Functor.map_map]
    simp only [not_false_eq_true, and_true, id_map']
end MoulinUnaided.Controls.Wire
