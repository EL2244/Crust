import Sylvanite.Proof.Impl.Tokens.HostedMean
import Sylvanite.Proof.Impl.Tokens.HostedHide
import Sylvanite.Proof.Impl.Tokens.ServedSuites
/-! The claims of Spec/Tokens/Shipped.lean. -/
open Aeneas Aeneas.Std ENNReal sylvanite_core
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Served Final Final.Model Final.Scheme Code Served Engine

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c p)) (id : U8) (k : Kind) (x : Numbers)
  {M : Model Bytes (Bridge.RB Bytes Block)} (X : M.Slices)

variable [Nonempty (Fin (C.suite (proofs C.hashes c p)).P.m)] {D id k x X}

omit [Nonempty (Fin (C.suite (proofs C.hashes c p)).P.m)] in
theorem built_mean (o : OnHost D id) (h : ∀ O, Hashing O) {ι} [Fintype ι] [DecidableEq ι] (own : ℕ → ι)
    (l : Gate.Limits) (slack) (h₁ : 3000 + 2 * slack ≤ l.skew) (b) (A : M.Adv Timed (Timed.Ans (Option Bool)) Bool) :
    mean (fun O => letI := h O; hosted (M := X.slice O) l slack Impl.Scheme.plain id own k b A true) =
      freePlay (D.spec.mapLeak noAttempt) M (realTokens k ⊤ b (Whole.armed MacRom.roMac own l
        (fronted slack id MacRom.roMac D.lazySpec.shorten k A))) :=
  o.2 M X h ι own l slack h₁ k b A

omit [Nonempty (Fin (C.suite (proofs C.hashes c p)).P.m)] in
theorem serversShip (s : OnPlain D id) {bound}
    (g : ∀ home B n, Within B (·.2.calls) (fun _ => []) n → bound home B n fun W =>
      (D.spec.mapLeak noAttempt).real (won (D.spec.mapLeak noAttempt) k home B W) true) :
    ServersShip D id k X bound := fun tw hs home _ A w =>
  (funext (s _ X tw hs k home A)).symm ▸ g home _ _ (served_within _ w)

omit [Nonempty (Fin (C.suite (proofs C.hashes c p)).P.m)] in
theorem clientsShip (o : OnHost D id) {ε δ μ}
    (u : Ungated (freePlay (D.spec.mapLeak noAttempt) M) (D.spec.mapLeak noAttempt) k (2 ^ 14) ε δ)
    (t : MacTerms (D.spec.mapLeak noAttempt) M k MacRom.roMac μ) : ClientsShip D id k X ε δ μ := by
  intro h ι _ _ own l slack A n m s T h₁ h₂ a b c r n' game hT bound S B
  have one : ∀ key y, (MacRom.roMac key y).QBound 1 := fun _ _ => (Comp.Cost.ask _).map _
  have a' := fronted_hashes (slack := slack) (code := id) (k := k)
    (fun key y => (one key y).mono (by norm_num)) o.1 a (b.mono_weight fun q => by cases q.1 <;> rfl)
  have b' := fronted_calls (slack := slack) (code := id) (mac := MacRom.roMac)
    (short := D.lazySpec.shorten) (k := k) (u := UQ.steps) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) b
  have c' := fronted_calls (slack := slack) (code := id) (mac := MacRom.roMac)
    (short := D.lazySpec.shorten) (k := k) (u := UQ.shows) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) c
  simp only [game, built_mean o h own l slack h₁]
  obtain ⟨u₁, u₂⟩ := u.tokens _ one ι own l _ _ m s T h₂ a' b' c' hT
  have z d := (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => t ι own l d j _ _ m a' b').trans_eq
    (nsmul_eq_mul ..)
  exact ⟨fun d hm => (u₁ d hm).trans (add_le_add le_rfl (z d)),
    u₂.trans ((add_le_add le_rfl (add_le_add (z false) (z true))).trans_eq (by simp only [bound, n', r]; rw [Finset.card_univ]; ring))⟩

omit [Nonempty (Fin (C.suite (proofs C.hashes c p)).P.m)] in
theorem hidesShip (o : OnHost D id) {ε δ μ}
    (u : Ungated (freePlay (D.spec.mapLeak noAttempt) M) (D.spec.mapLeak noAttempt) k (2 ^ 14) ε δ)
    (t : MacTerms (D.spec.mapLeak noAttempt) M k MacRom.roMac μ) : HidesShip id k X ε μ := by
  intro h ι _ _ own l slack A n m T h₁ a b n' game hT
  have one : ∀ key y, (MacRom.roMac key y).QBound 1 := fun _ _ => (Comp.Cost.ask _).map _
  obtain ⟨a', b'⟩ := frontedH_bound slack id k (fun key y => (one key y).mono (by norm_num)) o.1 a b
  simp only [game, built_mean o h own l slack h₁, fronted_side]
  have z d := (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ =>
    t ι own l false j _ _ m (onSide_hashes d a') (onSide_steps d b')).trans_eq (nsmul_eq_mul ..)
  refine (u.hide _ one ι own l _ _ m T a' b' hT).trans ?_
  rw [Fintype.sum_bool]
  exact (add_le_add le_rfl (add_le_add (z true) (z false))).trans_eq (by simp only [n']; rw [Finset.card_univ]; ring)

theorem ships (o : OnHost D id) (s : OnPlain D id)
    (h : Tok.Classical D noAttempt k x ((D.spec.mapLeak noAttempt).play D.good Rom)
      (freePlay (D.spec.mapLeak noAttempt) Rom)) : Ships D id k x :=
  ⟨clientsShip o h.whole h.mac, hidesShip o h.whole h.mac, serversShip s fun home _ _ w =>
    ⟨h.once home _, fun T a b => (h.forge home _ _ T w a).1 b⟩⟩

theorem qships (o : OnHost D id) (s : OnPlain D id) {Y w}
    (h : Tok.Quantal D noAttempt k x (D.qplay noAttempt Y) (freePlay (D.spec.mapLeak noAttempt) (Qrom Y)) w) :
    QShips D id k x Y w :=
  ⟨clientsShip o h.whole h.mac, hidesShip o h.whole h.mac, serversShip s fun home _ _ _ => h.once home _⟩

end Sylvanite.Impl.Tok
