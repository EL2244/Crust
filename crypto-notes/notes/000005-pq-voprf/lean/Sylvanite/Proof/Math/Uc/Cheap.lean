import Sylvanite.Proof.Math.Uc.SimCost
import Sylvanite.Proof.Math.Uc.QInst
import Sylvanite.Spec.Uc.Claims
import Sylvanite.Spec.Uc.Frugal
import Sylvanite.Spec.Uc.JkxSim
/-! The calls of the simulators are bounded, and they hash no string of another protocol on their own. -/
namespace Sylvanite.Final.Uc
open Model Bridge Nizk
open Sylvanite.Comp hiding pure

section
variable {Q A O F Leak α : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F}
  {bytes : O → Bytes} {out : Q → Prop}

variable (P out) in
structure OffShape : Prop where
  parties : OffAll out S
  start : ∀ k t l, Off out (C.start k t l)
  finish : ∀ st r, Off out (C.finish st r)
  permit : ∀ r t n, Off out (P.permit r t n)
  verdict : ∀ r t n m b, Off out (P.verdict r t n m b)
  symbol : ∀ k r t x, Off out (P.symbol k r t x)
  extract : ∀ L pk ck, Off out (P.extract L pk ck)

open Classical in
theorem on_lift {c : Comp Q (fun _ => A) α} {n} (hc : c.Cost (fun q => if out q then 1 else 0) n) :
    (Shape.lift bytes c).Cost (wOn out) n := by
  unfold Shape.lift alone
  rw [subst_subst]
  exact hc.subst fun _ => Cost.ask ..

omit [Fintype O] [Nonempty O] in
theorem OffShape.answer (h : OffShape P out) (q : SimQ) (s) : Off out (P.answer q s) := by
  cases q with
  | key src => exact (h.parties.key ..).map _
  | corrupt i => exact ((h.parties.srv _).1 _).map _
  | upkeep i => exact ((h.parties.srv _).2.1 _).map _
  | accept i t r => exact (Off.map ((h.parties.srv _).2.2.1 ..) _).map _
  | respond => exact .pure _
  | permit i t n => exact (Off.onKey fun _ _ => (h.permit ..).map _).map _
  | verdict i t n m b => exact (Off.onKey fun _ _ => (h.verdict ..).map _).map _
  | load l => exact (h.parties.clients (lim := ⊤) ..).map _
  | start j k t l =>
    unfold Shape.answer; dsimp only; split
    exacts [.pure _, (h.start ..).map _]
  | finish j r =>
    unfold Shape.answer; dsimp only; split
    exacts [.pure _, (h.finish ..).map _]

omit [Fintype O] [Nonempty O] in
theorem OffShape.keyFor (h : OffShape P out) (keys ref L) : Off out (P.keyFor keys ref L) := by
  unfold Shape.keyFor; split
  · exact .pure _
  refine Off.map ?_ _
  unfold Shape.foreign; split
  · exact .pure _
  refine Off.bind (Shape.cost_logged (h.parties.validate ..) _) fun o => ?_
  obtain ⟨⟨_, _ | ck⟩, L⟩ := o
  exacts [.pure _, Shape.cost_logged (h.extract ..) _]

open Classical in
theorem OffShape.hashCall (o : OffShape P out) {p : Q → Prop} (hp : ∀ b, p b → out b) (q s) :
    (P.hashCall bytes q s).Cost (wOn p) (if p q then 1 else 0) := by
  have off : ∀ {β} {c : Comp Q (fun _ => A) β}, Off out c → (Shape.lift bytes c).Cost (wOn p) 0 := fun h =>
    on_lift (Cost.mono_weight (fun b => by by_cases e : p b <;> simp [e, hp]) h)
  refine (on_lift (Shape.cost_logged (Cost.ask q) s.2)).bind' (fun a => ?_) (m := 0) le_rfl
  dsimp only; split; swap; exact .pure ..
  refine (off (o.keyFor ..)).bind' (fun ⟨⟨i, k⟩, L⟩ => ?_) (m := 0) le_rfl
  dsimp only; split; swap; exact .pure ..
  refine (off (o.symbol ..)).bind' (fun c => ?_) (m := 0) le_rfl
  split; swap; exact .pure ..
  refine Cost.map ?_ _
  unfold Shape.value; split
  · split
    exacts [.pure .., (Cost.ask ..).map _]
  · exact (Cost.ask ..).map _

theorem Setting.cheap {U : Aux P} {free a b c d e v x} (h : Setting U bytes free a b c d e v x)
    (o : OffShape P out) : (P.simulator bytes).Cheap out (1 + (b + x + v)) (SimQ.cost a b c d e v) :=
  ⟨fun q s => ⟨(h.cost_hash q s).1, (h.cost_hash q s).2, (o.hashCall (fun _ => id) q s).mono (by split_ifs <;> omega),
      (o.hashCall (fun _ => And.left) q s).mono (by simp)⟩,
    fun q s => ⟨(h.cost_call q s).1, (h.cost_call q s).2, (on_lift (Shape.cost_logged (o.answer q s.1) s.2)).map _⟩⟩
end

theorem Simulator.Cheap.mapLeak {Q R O Leak Leak'} {M : Model Q R} {W : World Q R O} {X : Simulator M W Leak}
    {out κ price} (h : X.Cheap out κ price) (f : Leak → Leak') : (X.mapLeak f).Cheap out κ price :=
  ⟨h.1, fun q s => ⟨(h.2 q s).1.map _, (h.2 q s).2.1.map _, (h.2 q s).2.2.map _⟩⟩

theorem Simulator.Cheap.mono {Q R O Leak} {M : Model Q R} {W : World Q R O} {X : Simulator M W Leak}
    {out κ κ' price} (h : X.Cheap out κ price) (e : κ ≤ κ') : X.Cheap out κ' price :=
  ⟨fun q s => ⟨(h.1 q s).1.mono e, (h.1 q s).2⟩, h.2⟩

namespace Jkx
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} {M : Model Q R} {W : World Q R O}
  {X : Uc.Simulator M W Leak} {v lim tag len} {w : Act W → ℕ}

theorem cost_run {w₀} (hr : ∀ q s, (relay q s).Cost w (w₀ q)) {q n} (h : ∀ t, (X.step q t).Cost w₀ n) (s) :
    (run X q s).Cost w n := ((h s.1).sim hr s.2).map _

/-- An activation makes the calls of `X` that are listed, and sends at most three messages, none for a value. -/
theorem cost_react {p : SimQ → ℕ} {a b} (hX : ∀ q s, (run X (.inr q) s).Cost w (p q)) (h₁ : ∀ q, p q ≤ a)
    (h₂ : ∀ l j k t n, p (.load l) + p (.start j k t n) ≤ a) (h₃ : ∀ i t r, p (.accept i t r) + p (.respond i t r) ≤ a)
    (hw : ∀ c, wValue (W := W) (.cmd c) = 0 → w (.cmd c) ≤ b) (m s) : (react S X v lim tag len m s).Cost w (a + 3 * b) := by
  have hs : ∀ c, wValue (W := W) (.cmd c) = 0 → (send (W := W) c).Cost w b := fun c e => (Cost.ask _).mono (hw c e)
  obtain ⟨P, t, f, c⟩ := s
  rcases m with _ | _ | _ | _ | (_ | ⟨n, pk⟩ | ⟨n, req⟩ | ⟨n, resp⟩) <;> simp only [react]
  · exact (hX ..).bind' (fun _ => .pure _ 0) ((h₁ _).trans (by omega))
  · exact ((hX ..).map _).mono ((h₁ _).trans (by omega))
  · exact .pure ..
  · exact .pure ..
  · exact ((hX ..).map _).mono ((h₁ _).trans (by omega))
  · split; swap; · exact .pure ..
    refine (hX ..).bind' (m := a + 3 * b - p (.load (.full pk none))) (fun ⟨⟨l, r⟩, t, f, c⟩ => ?_)
      (by have := h₁ (.load (.full pk none)); omega)
    dsimp only; split; swap; · exact .pure ..
    refine (hX ..).bind' (m := b) (fun ⟨⟨l, r⟩, t, f, c⟩ => ?_) (by
      have := h₂ (.full pk none) f.sessions.length (P.count + 1 - 1) tag [len]; omega)
    dsimp only; split; swap; · exact .pure ..
    exact (hs _ rfl).map _
  · split_ifs; · exact .pure ..
    refine (hX ..).bind' (m := b + p (.respond 0 tag req)) (fun ⟨⟨l, ok⟩, t, f, c⟩ => ?_) (by have := h₃ 0 tag req; omega)
    dsimp only; split_ifs; · exact .pure ..
    exact (hs _ rfl).bind fun _ => (hX ..).bind (m := 0) fun _ => .pure ..
  · split; swap; · exact .pure ..
    split; · exact .pure ..
    split; · exact .pure ..
    refine (hX ..).bind' (m := 3 * b) (fun ⟨⟨l, o⟩, t, f, c⟩ => ?_) (Nat.add_le_add_right (h₁ _) _)
    dsimp only; split; · exact .pure ..
    refine Cost.map ?_ _
    unfold deliver; split_ifs
    · exact ((hs _ rfl).bind fun _ => ((hs _ rfl).map _).bind fun _ => (hs _ rfl).map _).mono (by omega)
    · exact ((hs _ rfl).map _).mono (by omega)

theorem cost_relay {w₀ : (W.M.E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ} {a b} (hw : ∀ c, w (.cmd c) ≤ a * wValue (W := W) (.cmd c) + b)
    (he : ∀ L e, w (.effect L e) = 0) (hh : ∀ q, w (.hash q) ≤ w₀ (.inl (.inr (.inl q))))
    (hp : ∀ p, a + 3 * b ≤ w₀ (.inl (.inr (.inr p)))) (ht : ∀ t, a + 3 * b ≤ w₀ (.inr t)) (q s) :
    (relay q s).Cost w (w₀ q) := by
  have hs : ∀ c, (send (W := W) c).Cost w (a * wValue (W := W) (.cmd c) + b) := fun c => (Cost.ask _).mono (hw c)
  obtain ⟨f, c⟩ := s
  rcases q with (e | q | p) | ⟨i, t, x⟩ <;> simp only [relay]
  · exact ((Cost.ask _).map _).mono (by simp [he])
  · exact ((Cost.ask _).map _).mono (hh q)
  · split_ifs; · exact .pure ..
    exact ((hs _).map _).mono (le_trans (by simp only [wValue]; omega) (hp p))
  · split; · exact .pure ..
    split_ifs
    · exact ((hs _).map _).mono (le_trans (by simp only [wValue]; omega) (ht _))
    · exact ((hs _).bind fun _ => (hs _).bind fun _ => (hs _).map _).mono (le_trans (by simp only [wValue]; omega) (ht _))

theorem cheap {out κ price c} (h : X.Cheap out κ price) (h₁ : ∀ q, price q ≤ c)
    (h₂ : ∀ l j k t n, price (.load l) + price (.start j k t n) ≤ c)
    (h₃ : ∀ i t r, price (.accept i t r) + price (.respond i t r) ≤ c) : (simulator S X v lim tag len).Cheap out κ c := by
  have rH : ∀ q s, (relay (W := W) q s).Cost wHash (wQ q) :=
    cost_relay (a := 0) (b := 0) (fun _ => Nat.zero_le _) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl
  have rO : ∀ p q s, (relay (W := W) q s).Cost (wOn p) (Uc.wOn p q) := fun p =>
    cost_relay (a := 0) (b := 0) (fun _ => Nat.zero_le _) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl
  have rV : ∀ q s, (relay (W := W) q s).Cost wValue (wP q) :=
    cost_relay (a := 1) (b := 0) (fun _ => by simp) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl
  have rC : ∀ q s, (relay (W := W) q s).Cost wCmd (3 * wP q) :=
    cost_relay (a := 0) (b := 1) (fun _ => by simp [wCmd]) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl
  have none : ∀ {w : Act W → ℕ} {b}, (∀ q s, (run X (.inr q) s).Cost w 0) → (∀ c, wValue (W := W) (.cmd c) = 0 → w (.cmd c) ≤ b) →
      ∀ m s, (react S X v lim tag len m s).Cost w (0 + 3 * b) := fun hX hw =>
    cost_react (p := fun _ => 0) hX (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) hw
  exact ⟨fun q s => ⟨(cost_run rH (fun t => (h.1 q t).1) _).map _, (cost_run rV (fun t => (h.1 q t).2.1) _).map _,
      (cost_run rC (fun t => (h.1 q t).2.1.smul 3) _).map _, (cost_run (rO _) (fun t => (h.1 q t).2.2.1) _).map _,
      (cost_run (rO _) (fun t => (h.1 q t).2.2.2) _).map _⟩,
    fun m s => ⟨cost_react (b := 0) (fun q => cost_run rH fun t => (h.2 q t).1) h₁ h₂ h₃ (fun _ _ => le_rfl) m s,
      none (b := 0) (fun q => cost_run rV fun t => (h.2 q t).2.1) (fun _ e => e.le) m s,
      none (b := 1) (fun q => cost_run rC fun t => (h.2 q t).2.1.smul 3) (fun _ _ => le_rfl) m s,
      none (b := 0) (fun q => cost_run (rO _) fun t => (h.2 q t).2.2) (fun _ _ => le_rfl) m s⟩⟩

end Jkx

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}

theorem Std.offShape (s : Std T) :
    OffShape (shape (X := T.X₀) T.W id T.L₀ (finder T.W T.β) (lazyRead T.β)) (outside C) where
  parties := s.offAll
  start a b d := s.off (p := (clientSim T.W T.Good).start a b d) (by
    dsimp only [clientSim]; split
    swap; · exact .pure ..
    split_ifs
    exacts [.pure .., (free_liftR _).map _])
  finish st r := s.off (p := (clientSim T.W T.Good).finish st r) (by
    rcases st with _ | ⟨kid, t, ct, z⟩
    · exact .pure ..
    dsimp only [clientSim]; split
    exacts [.pure .., (free_liftR _).map _])
  permit a b d := s.off (p := (lastT T.W T.Good).permit a b d) (by
    dsimp only [lastT]; split
    swap; · exact .pure ..
    split_ifs
    exacts [.pure .., (free_liftR _).map _])
  verdict _ _ _ _ _ := s.off (.pure ..)
  symbol _ _ _ _ := s.off (free_liftR _)
  extract _ _ _ := s.off (free_liftR _)

end Sylvanite.Final.Uc
