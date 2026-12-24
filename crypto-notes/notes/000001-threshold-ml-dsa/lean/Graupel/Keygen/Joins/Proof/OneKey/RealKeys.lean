import Graupel.Keygen.Joins.Proof.OneKey.Steps
/-! # The network does not read the keys in the state of the later game -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Classical Function Common Common.Channels Whole MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open MoulinUnaided.Joined (serve_calls via_calls serve_hosts)
open Moulin.Engine (Top Crs)
open Program (rules)

section
variable {Q Q' σ τ β : Type} {R : Q → Type} {R' : Q' → Type}
theorem serve_alike (φ : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, (h' x (φ s)).Same ((fun r => (r.1, φ r.2)) <$> h x s)) (p : Prog Q R β) (s : σ) :
    (p.serve h' (φ s)).Same ((fun r => (r.1, φ r.2)) <$> p.serve h s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact .refl _
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind]
    exact .right _ fun b => ih b s
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    refine ((e x s).left _).trans ?_
    rw [bind_map_left]
    exact .right _ fun r => ih r.1 r.2
end
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α β K₀ P Z : Type} {κ : Capsule K₀}
  {σ : Slots} {F : Opener κ σ P J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ) [AddCommGroup Key]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) {H : K₀ → P × Fin σ.U × κ.CT → Key} (w : Drawn κ σ)
variable (J κ σ) in
abbrev Gate := (Crossed.Side J.plan → Option (Crossed.Held κ σ)) × Prop
/-- The real answers below the gate, for a PRF f on labels. -/
def answers (f : K₀ → Z × Fin σ.U × κ.CT → Key) : (y : (Outer J ⊕ Channels.Public κ σ Z) ⊕ Crossed.Use J.plan κ σ) →
    Prog (Outer J) Outer.Ans (Two (Two Outer.Ans (Exchanged κ σ Z)) (fun _ => Broad) y)
  | .inl (.inl y) => call y
  | .inl (.inr y) => pure (opens f w y)
  | .inr ((s, b), p, stored, x) => pure (Crossed.stream J.prf J.flat (‹AddCommGroup Key›.add
      (OnKem.half party G (w.2 p.slot).2 (.inr (.inr (J.plan.origin s, b, p.both))))
      (OnKem.half party G (κ.decaps (w.1 p.host).2 (p.from !b)) (.inr (.inr (J.plan.origin s, !b, p.both))))) s stored x)
variable (loads F Q H) in
/-- All that lies below the network, as one host. -/
def floor (f : K₀ → Z × Fin σ.U × κ.CT → Key) (y : (Own.Later J loads (real F H) Q).Z ⊕ Crossed.Asks J.plan κ σ Z ⊕ EngineWire.Read (Program.setup T N C R))
    (t : Gate J κ σ) : Prog (Outer J) Outer.Ans
      (Two (Own.Later J loads (real F H) Q).V (Two (Crossed.Asks.Ans J.plan κ σ Z Key) fun _ => Wide.Ans J.engine) y × Gate J κ σ) :=
  ((Own.outward y).serve (Crossed.gate party) t).via (answers party G w f)
theorem gated_named (f : K₀ → Z × Fin σ.U × κ.CT → Key)
    (p : Named.Open (Own.Later J loads (real F H) Q) J.engine (Crossed.Asks.Ans J.plan κ σ Z Key) Prop) :
    (Crossed.gated party (named p)).via (answers party G w f) =
      (fun r => r.1 ∧ ¬ r.2.2) <$> p.serve (floor loads F Q party G H w f) (fun _ => none, False) := by
  have e : named p = p.via Own.outward := congrArg p.via (funext fun | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr (.inl _) | .inr (.inr _) => rfl)
  rw [e, Crossed.gated, via_map, serve_via, via_serve]; rfl
abbrev one (k : K₀) (x : Sender J κ × Fin σ.U × κ.CT) : Key := OnKem.half party G k (.inr (.inl x))
variable (H) in
abbrev two (k : K₀) (x : (Sender J κ ⊕ P) × Fin σ.U × κ.CT) : Key := joint party G H k (.inr (.inl x))
theorem floor_left (z t) : floor loads F Q party G H w (one party G) (.inl z) t = floor loads F Q party G H w (two party G H) (.inl z) t := by
  rcases z with z | y | y
  · rfl
  · simp only [floor, Own.outward, Prog.serve, Crossed.gate]
    split <;> rfl
  · rfl
theorem floor_read (y t) : floor loads F Q party G H w (one party G) (.inr (.inr y)) t = floor loads F Q party G H w (two party G H) (.inr (.inr y)) t := by
  simp only [floor, Own.outward, Prog.serve, Crossed.gate]
  split <;> rfl
theorem left_serve (p : Prog (Own.Later J loads (real F H) Q).Z (Own.Later J loads (real F H) Q).V β) (t) :
    (p.via fun y => .ask (.inl y) .ret).serve (floor loads F Q party G H w (one party G)) t =
      (p.via fun y => .ask (.inl y) .ret).serve (floor loads F Q party G H w (two party G H)) t := by
  rw [serve_via, serve_via]
  exact congrArg (p.serve · t) (funext₂ fun y t => (serve_call ..).trans ((floor_left party G w y t).trans (serve_call ..).symm))

/-! ## A map on the states of the later game -/
section
variable {Λ : Tools} {F : After Λ.Hist α} (ψ : F.S → F.S)
variable (F) in
abbrev Rounds := (Λ.Name × Option Λ.Name × F.S) × List (Λ.Name × Sitting Λ)
def rekeyed (u : Rounds F) : Rounds F := ((u.1.1, u.1.2.1, ψ u.1.2.2), u.2)
variable (hψ : ∀ y g, F.store y (ψ g) = ψ (F.store y g))
include hψ
omit [AddCommGroup Key]
attribute [local irreducible] stake Seat.step in
theorem sit_keyed (x) (y : Sitting Λ) (g : F.S) : sit Λ T N C loads F (.inr x) y (ψ g) =
    (fun r => (r.1, r.2.1, ψ r.2.2)) <$> sit Λ T N C loads F (.inr x) y g := by
  have e : front Λ T N C loads F (.inr x) (y.1.1, y.1.2, ψ g) =
      (fun r => (r.1, r.2.1, r.2.2.1, ψ r.2.2.2)) <$> front Λ T N C loads F (.inr x) (y.1.1, y.1.2, g) := by
    rcases x with z | z | ⟨i, o⟩
    · rfl
    · rfl
    simp only [front]
    by_cases m : i ∉ honest N C
    · rw [if_pos m, if_pos m]; rfl
    rw [if_neg m, if_neg m, Functor.map_map]
    refine congrArg (· <$> _) (funext fun r => ?_)
    obtain ⟨_, _ | _, _⟩ := r
    exacts [rfl, by simp only [Option.elim, hψ]]
  simp only [sit, wire, e, serve_map, Functor.map_map]
theorem answer_keyed (y) (h : ∀ x, y ≠ .later x) (u : Rounds F) : (many Λ T N C loads F Q).answer y (rekeyed ψ u) =
    (fun r => (r.1, rekeyed ψ r.2)) <$> (many Λ T N C loads F Q).answer y u := by
  obtain ⟨⟨m, o, g⟩, l⟩ := u
  rcases y with z | s | ⟨s, x⟩ | x
  · rfl
  · rfl
  swap; · exact absurd rfl (h x)
  rcases e : l.lookup s with _ | y <;> simp only [rekeyed, e]
  · rfl
  by_cases f : x.Fits s
  swap; · rw [if_neg f, if_neg f]; rfl
  rcases x with x | x
  · exact f.elim
  rw [if_pos f, if_pos f, sit_keyed ψ hψ]
  refine (Functor.map_map ..).trans (Eq.trans (congrArg (· <$> _) (funext fun r => ?_)) (Functor.map_map ..).symm)
  by_cases c : (∀ o' ∈ o, o' = s) ∧ ∃ i, (r.2.1.1.1 i).round = 32
  · erw [if_pos c, if_pos c]
  · erw [if_neg c, if_neg c]
omit hψ in
theorem enter_keyed (h) (u : Rounds F) : (many Λ T N C loads F Q).enter h (rekeyed ψ u) = rekeyed ψ <$> (many Λ T N C loads F Q).enter h u := by
  by_cases c : u.2.length < Q ∧ u.2.lookup u.1.1 = none
  · dsimp only; erw [if_pos c, if_pos c]; rfl
  · dsimp only; erw [if_neg c, if_neg c]; rfl
end
section
variable {F : After J.late.Hist α} (ψ : F.S → F.S)
def keyed (k : (Own.Later J loads F Q).σ) : (Own.Later J loads F Q).σ := (rekeyed ψ k.1, k.2)
variable (hψ : ∀ y g, F.store y (ψ g) = ψ (F.store y g))
include hψ
omit [AddCommGroup Key]
theorem around_keyed (x : Top (face J loads F Q)) (h : ∀ y, x = .base y → ∃ z, y = .inl z ∧ ∀ v, z ≠ .later v) (k : (Own.Later J loads F Q).σ) :
    (Own.Later J loads F Q).around x (keyed ψ k) = (fun r => (r.1, keyed ψ r.2)) <$> (Own.Later J loads F Q).around x k := by
  rcases x with y | _ | ⟨v, e⟩
  · obtain ⟨z, rfl, nz⟩ := h y rfl
    show _ <$> (many J.late T N C loads F Q).answer z (rekeyed ψ k.1) = _ <$> _ <$> (many J.late T N C loads F Q).answer z k.1
    rw [answer_keyed ψ hψ z nz]
    erw [Functor.map_map, Functor.map_map]; rfl
  · rfl
  · by_cases c : e.t.old = Finset.univ
    · refine (if_pos c).trans (Eq.trans ?_ (congrArg (_ <$> ·) (if_pos c)).symm)
      show _ <$> _ <$> (many J.late T N C loads F Q).enter _ (rekeyed ψ k.1) = _ <$> _ <$> _ <$> (many J.late T N C loads F Q).enter _ k.1
      rw [enter_keyed]; rfl
    · have no (k) : (Own.Later J loads F Q).around (.enter v e) k = pure (none, k) := if_neg c
      rw [no, no]; rfl
omit hψ in
attribute [local irreducible] Named.lines in
theorem host_later {X : Type} {RX : X → Type} (s : Crs (Program.setup T N C R)) (y v) (k : (Own.Later J loads F Q).σ) (p) :
    Own.host (RX := RX) J loads F Q L n s (.inl (.inl (.base (.inl (.later y))))) ((v, k), p) =
      (fun r => (some r.1, (v, ((k.1.1.1, k.1.1.2.1, r.2), k.1.2), k.2), p)) <$>
        (F.answer y k.1.1.2.2).via fun z => .ask (.inl (.inl (.inl (.inl z)))) .ret := by
  show _ <$> _ <$> (Named.lines (F := face J loads F Q) J.wider (rules T N C R n) L s (.inl (.base (.inl (.later y)))) v).serve _ k = _
  rw [Active.lines_base (F := face J loads F Q) (x := .inl (.later y)) _ _ _ _ rfl]
  show _ <$> _ <$> (Prog.via _ (_ <$> _ <$> Prog.via _ (F.answer y k.1.1.2.2)) >>= _) = _
  erw [via_map, via_map, via_via]
  simp only [Prog.serve, Functor.map_map]
  erw [bind_pure_comp, Functor.map_map, Functor.map_map, Functor.map_map]; rfl
end
variable (F H) in
def onKeys (g : (real F H).S) : (real F H).S := (g.1, w)
attribute [local irreducible] Named.lines real in
theorem net_same (hψ : ∀ y g, (real F H).store y (onKeys F H w g) = onKeys F H w ((real F H).store y g))
    (s : Crs (Program.setup T N C R)) (x) (h : ∀ v, x ≠ .inl (.base (.inl (.later v)))) (v) (k : (Own.Later J loads (real F H) Q).σ) (t) :
    ((Named.host J.wider (rules T N C R n) L s (Own.Later J loads (real F H) Q) (.inl x) (v, keyed (onKeys F H w) k)).serve
      (floor loads F Q party G H w (one party G)) t).Same ((fun r => ((r.1.1, r.1.2.1, keyed (onKeys F H w) r.1.2.2), r.2)) <$>
      (Named.host J.wider (rules T N C R n) L s (Own.Later J loads (real F H) Q) (.inl x) (v, k)).serve (floor loads F Q party G H w (two party G H)) t) := by
  let mark : Top (face J loads (real F H) Q) → Bool | .base (.inl (.later _)) | .base (.inr _) => true | _ => false
  have c : Law.Calls (Sum.elim mark fun _ => false) (Named.lines J.wider (rules T N C R n) L s x v) 0 := by
    by_cases b : ∃ y, x = .inl (.base y)
    · obtain ⟨y | y, rfl⟩ := b
      · rw [Active.lines_base (F := face J loads (real F H) Q) (x := .inl y) _ _ _ _ rfl]
        rcases y with _ | _ | _ | y
        iterate 3 exact ⟨le_rfl, fun _ => trivial⟩
        exact absurd rfl (h y)
      · rw [Links.Split.lines_inner (F := face J loads (real F H) Q) (x := .inr y) _ _ _ _ nofun]; trivial
    · exact Active.calls_lines _ L _ s (fun _ _ => rfl) (fun _ _ => rfl) (fun y e => b ⟨y, e⟩) _
  rw [Named.host, Named.host, serve_map, serve_map, serve_serve_pair, serve_serve_pair, Functor.map_map, Functor.map_map, Functor.map_map]
  refine ((serve_hosts (B := fun _ => True) (φ := fun z : (Own.Later J loads (real F H) Q).σ × Gate J κ σ => (keyed (onKeys F H w) z.1, z.2))
    (fun _ _ _ _ => Apart.leaves_all _ fun _ => trivial) ?_ _ c (k, t) trivial).map _).trans (.of_eq (Functor.map_map ..))
  rintro (y | y) ⟨k, t⟩ m -
  · simp only [Named.atop]
    rw [around_keyed _ hψ y, via_map, serve_map, left_serve, Functor.map_map, Functor.map_map]
    rintro (z | z) rfl
    · exact ⟨z, rfl, by rintro _ rfl; cases m⟩
    · cases m
  · simp only [Named.atop, Prog.serve, floor_read, Prog.map_eq, Prog.bind_assoc, Prog.bind]
end Graupel.Keygen.Links.Joins.OneKey
