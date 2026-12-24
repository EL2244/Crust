import Glaze.Game.Quantum.Proof.Pool.TiedDefs
/-! # The flag stays up -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (leaves_bind leaves_bind' leaves_map leaves_map' leaves_pure)
section
variable {Q' σ : Type} {R' : Q' → Type} {E : α → Prop}
theorem leaves_via (h : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R α} (hp : Leaves E p) : Leaves E (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_bind fun r => ih r (hp r)
theorem leaves_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Leaves (I ·.2) (h x s)) (p : Prog Q R α) {s : σ}
    (hs : I s) : Leaves (I ·.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_bind' (hh x s hs) fun r hr => ih r.1 hr
theorem leaves_imp {E' : α → Prop} {p : Prog Q R α} (hp : Leaves E p) (e : ∀ a, E a → E' a) : Leaves E' p := by
  induction p with
  | ret a => exact e a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_foldlM {ι : Type} {f : σ → ι → Prog Q R σ} {I : σ → Prop} (hf : ∀ s i, I s → Leaves I (f s i)) (l : List ι) {s : σ} (hs : I s) :
    Leaves I (l.foldlM f s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih => rw [List.foldlM_cons]; exact leaves_bind' (hf s i hs) fun t ht => ih ht
end
namespace Bureau
/-- Keys, private cells and honest commitments are the same, and a flag that was up is up. -/
structure Even (s t : Bureau Γ) : Prop where
  (K : t.K = s.K) (salts : t.salts = s.salts) (pairs : t.pairs = s.pairs) (masks : t.masks = s.masks) (made : t.made = s.made) (bad : s.bad → t.bad)
theorem Even.refl (s : Bureau Γ) : Even s s := ⟨rfl, rfl, rfl, rfl, rfl, id⟩
theorem Even.trans {s t u : Bureau Γ} (a : Even s t) (b : Even t u) : Even s u :=
  ⟨b.K.trans a.K, b.salts.trans a.salts, b.pairs.trans a.pairs, b.masks.trans a.masks, b.made.trans a.made, b.bad ∘ a.bad⟩
variable (level : ℕ) (s : Bureau Γ)
theorem even_hold (kind id S cms) : Leaves (Even s) (s.hold (V := V) level kind id S cms) := by
  unfold hold; split_ifs
  · refine leaves_foldlM (fun t l ht => leaves_map' (leaves_via _ ?_)) _ (.refl s)
    unfold Lists.find; split_ifs
    · exact ht.trans ⟨rfl, rfl, rfl, rfl, rfl, fun b => b⟩
    · exact leaves_map fun _ => ht.trans ⟨rfl, rfl, rfl, rfl, rfl, fun b => b⟩
  · exact .refl s
theorem even_fill (zs) : Leaves (Even s) (s.fill (V := V) level zs) := by
  unfold fill; split_ifs
  · refine leaves_foldlM (fun t z ht => ?_) _ (.refl s)
    split_ifs
    · exact leaves_map fun _ => ht.trans ⟨rfl, rfl, rfl, rfl, rfl, id⟩
    · exact ht
  · exact .refl s
theorem even_draw (z under) : Leaves (Even s) (s.draw (V := V) level z under) := by
  unfold draw; split_ifs
  · exact leaves_bind fun _ => leaves_imp (even_fill level _ _) fun _ e => ⟨e.K, e.salts, e.pairs, e.masks, e.made, fun b => e.bad (.inl b)⟩
  · exact leaves_bind fun _ => leaves_imp (even_fill level _ _) fun _ e => ⟨e.K, e.salts, e.pairs, e.masks, e.made, fun b => e.bad (.inl b)⟩
  · exact .refl s
theorem even_tosses (u tr id) : Leaves (Even s) (s.tosses (V := V) level u tr id) := by
  refine leaves_foldlM (fun t i ht => ?_) _ (.refl s)
  generalize (Bind.bind _ _ : Option _) = o
  rcases o with _ | ⟨p, x⟩
  · exact ht
  · exact leaves_imp (even_draw level t _ _) fun _ => ht.trans
theorem even_checks (u id) : Leaves (Even s) (s.checks (V := V) level u id) := by
  refine leaves_foldlM (fun t i ht => ?_) _ (.refl s)
  generalize (Bind.bind _ _ : Option _) = o
  rcases o with _ | ⟨p, x⟩
  · exact ht
  · exact leaves_bind' (even_draw level t _ _) fun _ e => leaves_imp (even_fill level _ _) fun _ => (ht.trans e).trans
end Bureau
namespace Kit
variable (κ : Kit V Γ R) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
theorem leaves_raise {E : α → Prop} {p : Work V Γ α} (hp : Leaves E p) : Leaves E (κ.raise p) := leaves_via _ hp
theorem hold_keeps {s : Bureau Γ} (h : s.bad) (kind id S cms) : Leaves (·.bad) (κ.raise (s.hold 6 kind id S cms)) :=
  κ.leaves_raise (leaves_imp (s.even_hold 6 kind id S cms) fun _ e => e.bad h)
theorem tosses_keeps {s : Bureau Γ} (h : s.bad) (u tr id) : Leaves (·.bad) (κ.raise (s.tosses 6 u tr id)) :=
  κ.leaves_raise (leaves_imp (s.even_tosses 6 u tr id) fun _ e => e.bad h)
theorem checks_keeps {s : Bureau Γ} (h : s.bad) (u id) : Leaves (·.bad) (κ.raise (s.checks 6 u id)) :=
  κ.leaves_raise (leaves_imp (s.even_checks 6 u id) fun _ e => e.bad h)
theorem pad_keeps {s : Bureau Γ} (h : s.bad) (a b z) {β : Type} (e : ∀ k, (z k : Ora₂ Γ).Ans = β) : Leaves (·.2.bad) (κ.pad C s a b z e) := by
  unfold pad; split_ifs with c
  · exact leaves_map fun _ => h
  · refine κ.leaves_raise ?_
    rw [Bureau.pad, if_neg fun x => c x.2]; exact leaves_map fun _ => h
theorem serve_keeps (σ : Ext) (x) (s : Bureau Γ) (h : s.bad) : Leaves (·.2.bad) (κ.serve C σ x s) := by
  rcases x with ⟨id, a, b, n⟩ | (z | z | ⟨a, b⟩ | ⟨a, b, ct, n⟩ | ⟨id, v, a, b⟩ | ⟨id, a, b, n⟩) | (z | ⟨l, x⟩ | l | _) | (z | _ | _) <;>
    simp only [serve]
  case inr.inl.mask =>
    split_ifs with c
    · exact leaves_map fun _ => h
    · refine κ.leaves_raise ?_
      simp only [Bureau.serve]
      split_ifs <;> first | exact h | exact leaves_map fun _ => h
  all_goals first
    | (split_ifs; exacts [h, κ.pad_keeps C h _ _ _ _])
    | exact leaves_map fun _ => Or.inl h
    | exact κ.leaves_raise (leaves_map fun _ => h)
    | exact κ.leaves_raise (leaves_map fun _ => Or.inl h)
    | exact κ.leaves_raise (leaves_pure h)
theorem through_keeps (σ : Ext) (x) (s : Under Γ) (h : s.2.2.bad) : Leaves (·.2.2.2.bad) (κ.through C Qa Qr σ x s) :=
  leaves_map' (leaves_serve (I := Bureau.bad) (κ.serve_keeps C σ) _ h)
theorem middle_keeps (x) (s : Under Γ) (h : s.2.2.bad) : Leaves (·.2.2.2.bad) (κ.middle C Qa Qr x s) := by
  rcases x with x | y
  · have t (σ c) (b : Bureau Γ) (e : b.bad) := κ.through_keeps C Qa Qr σ x (s.1, c, b) e
    cases x
    case ora₂ z => exact leaves_map fun _ => h
    case pool i tr id x =>
      simp only [middle]
      cases s.1.seats i id
      · exact h
      · cases x <;> simp only [Option.elim_some] <;> (try split_ifs) <;> try exact h
        · exact leaves_bind' (κ.hold_keeps h ..) fun _ e => leaves_bind' (κ.hold_keeps e ..) fun _ e =>
            leaves_bind' (t _ _ _ e) fun _ e => leaves_map' (κ.tosses_keeps e ..)
        · exact t _ _ _ h
        · exact leaves_bind' (t _ _ _ h) fun _ e => leaves_map' (κ.checks_keeps e ..)
        · exact leaves_bind fun _ => t _ _ _ h
        · exact leaves_bind' (κ.hold_keeps h ..) fun _ e => t _ _ _ e
        · exact t _ _ _ h
    all_goals exact t _ _ _ h
  · exact leaves_map fun _ => h
theorem world_keeps (u : Setup Γ) (x) (s : (κ.world C Qa Qs Qr u).σ) (h : s.2.2.2.bad) :
    Leaves (·.2.2.2.2.bad) ((κ.world C Qa Qs Qr u).host x s) := by
  rcases x with x | z
  · exact leaves_map' (leaves_serve (I := fun s : Under Γ => s.2.2.bad) (κ.middle_keeps C Qa Qr) _ h)
  · exact leaves_map fun _ => h
theorem world_fin (u : Setup Γ) (f) (s : (κ.world C Qa Qs Qr u).σ) (h : s.2.2.2.bad) : Leaves (¬ id ·) ((κ.world C Qa Qs Qr u).last f s) :=
  leaves_map fun _ e => e.2 h
end Kit
end Glaze.Game.Quantum.Pool
