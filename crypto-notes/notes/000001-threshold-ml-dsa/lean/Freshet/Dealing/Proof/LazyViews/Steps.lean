import Freshet.Dealing.Proof.LazyViews.Procs
import Freshet.Dealing.Statement.Joined
/-! # The steps of the coupling of the lazy game with the views game under `toViews`

Each move of the adversary, from related states with a lazy state that is not bad, gives equal replies and related states,
or a bad lazy state (`MoveStep`). The draws of rows, keys and nonces at the start of a request are steps of their own.
The relation holds for all sessions at once, so a request is coupled in its own session. A bad state stays bad
(`Stays`), each vouch comes from a key of some session (`Sources`), and at the end a forgery with an honest vouch from a
session is a win of the views game (`Finish`). -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {α : Type}

/-- A bad lazy state, or equal replies and related states. -/
def Good (κ : Fin G.U) (x y : α) (σ : Joint G) : Prop := Bad σ.L ∨ (x = y ∧ Rel κ σ)

variable (G)
/-- **Rows and locks.** -/
def SessionStep : Prop := ∀ a κ (σ : Joint G), Rel κ σ → ¬ RowsBad σ.L.s →
  Both a σ (ensureSession κ) (ensureSessionV κ) fun _ _ σ' => Rel κ σ' ∧ Kept σ σ' ∧ SessReady κ σ'
/-- **Keys.** -/
def KeysStep : Prop := ∀ a κ (σ : Joint G), Rel κ σ →
  Both a σ (ensureKeysAll κ a) (ensureKeyed a κ) fun _ _ σ' => Rel κ σ' ∧ Kept σ σ' ∧ KeysReady κ σ'
/-- **Keys, then nonces.** -/
def NoncesStep : Prop := ∀ a κ (σ : Joint G), Rel κ σ →
  Both a σ (do ensureKeysAll κ a; ensureNoncesAll κ a) (ensureTabled a κ) fun _ _ σ' =>
    Rel κ σ' ∧ Kept σ σ' ∧ NoncesReady κ σ'
variable {G}
/-- **A request to an honest process.** -/
def AskStep (x : Ask G) : Prop := ∀ a κ l (σ : Joint G), l ∉ G.C → Rel κ σ → ¬ Bad σ.L →
  Both a σ (lazyAct κ a l x) (simAct a κ l x) (Good κ)
/-- **A move of the adversary.** -/
def MoveStep (x : Move G) : Prop := ∀ κ a sk (σ : Joint G), Rel κ σ → ¬ Bad σ.L →
  Both a σ (lHost a sk x) (simHost a sk x) (Good κ)
/-- Honest party `l` holds a key in session `κ` whose vouch is the string `m`. -/
def VouchedIn (a : Rho × Mat) (s : State G) (κ : Fin G.U) (l : Party G) (m : Bytes) : Prop :=
  ∃ k t, ∃ tab : Dig, (s.proc κ l).keys k = some t ∧ m = G.str (PK.of a t) (List.ofFn tab ++ G.terms κ k)
/-- Each string that a party vouched for comes from a key that it holds in some session. -/
def Sourced (a : Rho × Mat) (s : State G) : Prop := ∀ l m, (l, m) ∈ s.vouched → ∃ κ, VouchedIn a s κ l m
variable (G)
/-- **Vouches keep their source**, whatever the oracles answer. -/
def Sources : Prop := ∀ a sk (x : Move G) (L : LState G), Sourced a L.s →
  Leaves (fun r => Sourced a r.2.s) (lHost a sk x L)
/-- **A bad state stays bad**, whatever the oracles answer. -/
def Stays : Prop := ∀ a sk (x : Move G) (L : LState G), Bad L → Leaves (fun r => Bad r.2) (lHost a sk x L)
/-- **The end.** From related states, the tests of a forgery with an honest vouch from session `κ` pass in the lazy
game at most as often as those of the views game pass for the finalization that the reduction outputs. -/
def Finish : Prop := ∀ κ a pub (F : Forgery G) (σ : Joint G), Rel κ σ →
  mean (lawWith roL (passes a pub F) σ.TL)
      (fun r => ind ((⟨a, pub, F, r.1, σ.L.s⟩ : Ending G).Forged ∧ ∃ n, F.who n ∉ G.C ∧
        VouchedIn a σ.L.s κ (F.who n) (G.str F.pk F.terms))) ≤
    mean (lawWith roV (Views.valid a σ.VS (forgeryAt κ F)) σ.TV)
      fun r => ind (r.1 ∧ Views.fewFinal σ.VS (Names.named κ F.M))
variable {G}

/-! ## The draws at the start of a request -/
section Ready
variable {a : Rho × Mat} {κ : Fin G.U} {σ : Joint G} {β : Type} {p : LM G α} {q : SM G β} {Q : α → β → Joint G → Prop}
theorem ready_session (hs : SessionStep G) (h : Rel κ σ) (hb : ¬ Bad σ.L)
    (k : ∀ σ', Rel κ σ' → SessReady κ σ' → Both a σ' p q Q) :
    Both a σ (do ensureSession κ; p) (do ensureSessionV κ; q) Q :=
  (hs a κ σ h fun e => hb (.inl e)).bind fun _ _ σ' r => k σ' r.1 r.2.2
theorem ready_keys (hs : SessionStep G) (hk : KeysStep G) (h : Rel κ σ) (hb : ¬ Bad σ.L)
    (k : ∀ σ', Rel κ σ' → SessReady κ σ' → KeysReady κ σ' → Both a σ' p q Q) :
    Both a σ (do ensureSession κ; ensureKeysAll κ a; p) (do ensureSessionV κ; ensureKeyed a κ; q) Q :=
  ready_session hs h hb fun σ' r1 r2 => (hk a κ σ' r1).bind fun _ _ σ'' r => k σ'' r.1 (r2.kept r.2.1) r.2.2
theorem ready_nonces (hs : SessionStep G) (hn : NoncesStep G) (h : Rel κ σ) (hb : ¬ Bad σ.L)
    (k : ∀ σ', Rel κ σ' → SessReady κ σ' → NoncesReady κ σ' → Both a σ' p q Q) :
    Both a σ (do ensureSession κ; ensureKeysAll κ a; ensureNoncesAll κ a; p) (do ensureSessionV κ; ensureTabled a κ; q) Q :=
  ready_session hs h hb fun σ' r1 r2 => by
    have := (hn a κ σ' r1).bind (f := fun _ => p) (g := fun _ => q) fun _ _ σ'' r => k σ'' r.1 (r2.kept r.2.1) r.2.2
    rwa [LawfulMonad.bind_assoc] at this
end Ready
/-- A request is a move. -/
theorem moveStep_ask {κ : Fin G.U} {l : Party G} {x : Ask G} (h : AskStep x) : MoveStep (.ask κ l x) := by
  intro τ a sk σ r hb
  by_cases hl : l ∈ G.C
  · have e1 : lHost a sk (.ask κ l x) = (pure none : LM G _) := by funext st; simp only [lHost, if_pos hl]; rfl
    have e2 : simHost a sk (.ask κ l x) = (pure none : SM G _) := by funext st; simp only [simHost, if_pos hl]; rfl
    rw [e1, e2]; exact Both.pure (.inr ⟨rfl, r⟩)
  · have e1 : lHost a sk (.ask κ l x) = lazyAct κ a l x := by funext st; simp only [lHost, if_neg hl]; rfl
    have e2 : simHost a sk (.ask κ l x) = simAct a κ l x := by funext st; simp only [simHost, if_neg hl]; rfl
    rw [e1, e2]
    exact (h a κ l σ hl (r.centre κ) hb).mono fun _ _ _ e => e.imp id fun e => ⟨e.1, e.2.centre τ⟩
end Freshet.Dealing.LazyViews
