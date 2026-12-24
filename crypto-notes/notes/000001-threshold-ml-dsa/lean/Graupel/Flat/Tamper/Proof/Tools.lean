import Graupel.Flat.Tamper.Proof.Plan
open Common.Hop
/-! # Layers that move their state and then send the change below: composition and counts -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common
open Graupel.Proof
open Graupel.Tamper (Named late wider Only only_weigh play_abs mm mb bm)
open Graupel.IdealKeygen (drawn relayed apart run_relayed drawn_abs)
variable {I Q α I' Q' α' I₀ I'' Q'' α'' D D' D₀ τ ρ ρ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (o : Q → Bool) (o' : Q' → Bool) (no : (x : Q) → R x)
  (no' : (x : Q') → R' x) (lost : α') (lost' : α'') {c : ℕ → ℕ} (pr : L.Profile o o' c)
  (move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (D' × L.σ)) (only : ∀ d s, Only o' (move d s))
  (move' : D' → L'.σ → Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) (Bool × L'.σ))
/-- Both layers as one layer that takes the change. -/
abbrev joined := late (L.comp L') o no lost' fun d s => (move d s.1).serve (L'.inner L.V) s.2 >>= fun r =>
  (fun u => (u.1, r.1.2, u.2)) <$> right (move' r.1.1 r.2)
include pr only in
theorem sending_host (x s) : ((sending L o no lost move).comp (late L' o' no' lost' move')).host x (apart L L' s) =
    (fun r => (r.1, apart L L' r.2)) <$> (joined L L' o no lost' move move').host x s := by
  obtain ⟨b, s, t⟩ := s
  rcases x with x | d
  · by_cases h : b.isSome ∨ o x
    · have few : b.isSome ∨ Only o' (L.host x s) := h.imp_right fun hx =>
        let ⟨f, e, w⟩ := pr x s hx; e ▸ (only_weigh (w 0)).map _
      have e := Graupel.Tamper.host_live (wider L D') o no lost (fun d s => (move d s).via Graupel.Tamper.widen >>= fun y =>
        (fun _ => (true, y.2)) <$> call (Sum.inl (Sum.inr y.1))) x (b.map fun _ => true, s) (by simpa using h)
      refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans ((congrArg _ ((Common.serve_map ..).trans
        (congrArg _ (Graupel.Tamper.serve_widen L' o' no' lost' move' _ b few t)))).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
      refine ((mm ..).trans (mm ..)).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
    · have e := Graupel.Tamper.host_refused (wider L D') o no lost (fun d s => (move d s).via Graupel.Tamper.widen >>= fun y =>
        (fun _ => (true, y.2)) <$> call (Sum.inl (Sum.inr y.1))) x (b.map fun _ => true, s) (by simpa using h)
      refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans (Eq.symm ?_)
      exact congrArg (_ <$> ·) (if_neg h)
  · cases b
    swap; · rfl
    refine Eq.trans ?_ ((mm ..).trans (mb ..)).symm
    refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans ?_)
    refine (congrArg (_ <$> ·) ((Law.serve_bind ..).trans ((congrArg (· >>= _)
      (Graupel.Tamper.serve_widen L' o' no' lost' move' _ none (.inr (only d s)) t)).trans (bm ..)))).trans ((mb ..).trans ?_)
    refine bind_congr fun r => (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans ?_)
    refine (congrArg (_ <$> ·) ((congrArg (· >>= _) (right_map ..)).trans (bm ..))).trans ((mb ..).trans ?_)
    exact Eq.symm ((mm ..).trans rfl)
theorem sending_last (a s) : ((sending L o no lost move).comp (late L' o' no' lost' move')).last a (apart L L' s) =
    (joined L L' o no lost' move move').last a s := by
  obtain ⟨b, s, t⟩ := s
  cases b
  · rfl
  refine (congrArg (· >>= _) ((Common.serve_map ..).trans (congrArg _
    (Graupel.Tamper.serve_widen L' o' no' lost' move' _ (some _) (.inl rfl) _)))).trans ?_
  refine Eq.trans ?_ (mb ..).symm
  exact (congrArg (· >>= _) (mm ..)).trans ((bm ..).trans (bind_congr fun r => right_map ..))
include pr only in
/-- A layer that sends the change on, above a layer that takes it, is one layer that takes it. -/
theorem run_sending (first : ∀ i, Only o' (L.first i)) (A) :
    (late L' o' no' lost' move').run ((sending L o no lost move).run A) = (joined L L' o no lost' move move').run A := by
  rw [← composes]
  refine funext fun i => congrArg (aside _) (play_abs (apart L L') ?_ (sending_host L L' o o' no no' lost lost' pr move only move')
    (sending_last L L' o o' no no' lost lost' move move') A)
  refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_) ((mm ..).trans (mb ..)).symm))
  refine (congrArg _ ((Common.serve_map ..).trans (congrArg _
    (Graupel.Tamper.serve_widen L' o' no' lost' move' _ none (.inr (first _)) _)))).trans ?_
  refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
variable {L o o' no lost move} in
theorem profile_sending (h : L.Profile o o' c) : (sending L o no lost move).Profile (onBelow o) (onBelow o') c :=
  Graupel.Tamper.profile_late fun x s hx => let ⟨f, e, u⟩ := h x s hx
    ⟨f.via Graupel.Tamper.widen, (congrArg (Prog.via Graupel.Tamper.widen) e).trans (Common.via_map ..),
      fun j => Graupel.Tamper.weigh_widen (u j)⟩
include pr only in
/-- The same below a choice: the upper layer relays the choice, and the lower one takes it. -/
theorem run_both [Nonempty ρ'] (no₁ : (x : Q ⊕ D) → Named R D x) (no₂ : (x : Q' ⊕ D') → Named R' D' x)
    (start : ∀ i, Only o' (L.first i)) (ends : ∀ a s, Only o' (L.last a s)) (shown : I → I) (up : ρ' → ρ)
    (store : ρ' → L.σ → L.σ) (first : I₀ → Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) (I' × τ × L'.σ))
    (choose : D₀ → τ → L'.σ → Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) (ρ' × L'.σ)) (A) :
    (drawn (late L' o' no' lost' move') (onBelow o') no₂ (fun i => (fun y => (y.1, y.2.1, none, y.2.2)) <$> first i)
      fun x t s => (fun r => (r.1, s.1, r.2)) <$> choose x t s.2).run
      ((relayed (sending L o no lost move) (onBelow o) no₁ shown up fun r s => (s.1, store r s.2)).run A) =
    (drawn (joined L L' o no lost' move move') (onBelow o) no₁
      (fun i => right (first i) >>= fun y => (fun r => (shown r.1.1, y.2.1, none, r.1.2, r.2)) <$>
        (L.first y.1).serve (L'.inner L.V) y.2.2)
      fun x t s => (fun u => (up u.1, s.1, store u.1 s.2.1, u.2)) <$> right (choose x t s.2.2)).run A := by
  have wide {β : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) β} (h : Only o' p) :
      Only (onBelow o') (p.via (Graupel.Tamper.widen (D' := D'))) := by
    induction p with
    | ret a => trivial
    | draw q f ih => exact fun b => ih b (h b)
    | ask y f ih => rcases y with x | z; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, fun r => ih r (h r)]
  refine (run_relayed _ _ (onBelow o) (onBelow o') no₁ no₂ (profile_sending pr) (fun i => (wide (start i)).map _)
    (fun a s => ?_) _ _ _ _ _ A).trans (drawn_abs (apart L L') (sending_host L L' o o' no no' lost lost' pr move only move')
      (sending_last L L' o o' no no' lost lost' move move') (fun i => ?_) (fun d t s => ?_) A)
  · obtain ⟨_ | b, s⟩ := s
    exacts [trivial, (wide (ends a s)).map _]
  · refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_) (mb ..).symm))
    refine (congrArg _ ((Common.serve_map ..).trans (congrArg _
      (Graupel.Tamper.serve_widen L' o' _ lost' _ _ none (.inr (start _)) _)))).trans ?_
    refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
  · obtain ⟨b, s, u⟩ := s
    refine (congrArg _ (right_map ..)).trans ((mm ..).trans (Eq.symm ((mm ..).trans ?_)))
    rfl
end Graupel.Flat.Tamper
