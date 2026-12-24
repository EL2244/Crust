import Graupel.Flat.Proof.Plan.Lower
import Graupel.Proof.SignCoreBare
import Graupel.Proof.SignCoreEarly
/-! # Flat Graupel: the calls of an attempt one by one, and what code gives on fixed oracles -/
open Common.Hop
noncomputable section
namespace Graupel.Flat.Signer.Swap
open Classical Function Common Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Held Cover Yields Valid ballsOf yields_digest yields_verify short)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood
variable {Q' Z I X α β β' γ ρ δ δ' ε σ κ : Type} {R : Q' → Type} {V : Z → Type}

/-! ## The rules, call by call -/
def Ready (C : Caps) (x : Fix) (t : Tries β δ) (b : β) : Prop :=
  t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧ (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries
def Refused (C : Caps) (t : Tries β δ) : Use → Prop
  | .fix x => ∀ b, ¬ Ready C x t b
  | .opens τ .. => ∀ d, t.stage τ ≠ .fixed d
  | .tell τ r => r.Formed → ∀ μ d, t.stage τ ≠ .opened μ d
  | .close x => ∀ μ d, t.stage x.τ ≠ .told μ d
def grown (t : Tries β δ) (s : σ) : Option (ρ × List β × σ) → Option ρ × Tries β δ × σ
  | some r => (some r.1, { t with blocks := t.blocks ++ r.2.1 }, r.2.2)
  | none => (none, t, s)
def fixedAt (t : Tries β δ) (x : Fix) (d : δ) : Tries β δ := { t.put x.τ (.fixed d) with used := (x.no, x.k) :: t.used }
def toldAt (t : Tries β δ) (τ : Name) (μ : Bytes) (y : Option (Fin P4 × δ)) : Tries β δ :=
  t.put τ (y.elim .over fun y => .told μ y.2)
def closedAt (t : Tries β δ) (τ : Name) (μ : Bytes) (free : Prop) : Tries β δ :=
  { t.put τ .over with freed := if free then μ :: t.freed else t.freed }
section
variable (c : Code R V β γ ρ δ σ) (C : Caps) (pk : PK) {t : Tries β δ} (s : σ)
theorem serve_ora (z : Z) : c.serve C pk (.ora z) (t, s) = (fun r => (r.1, t, r.2)) <$> c.ora z s := rfl
theorem serve_more (x : γ) : c.serve C pk (.more x) (t, s) = grown t s <$> c.more x t.blocks.length s :=
  congrArg (· <$> _) (funext fun r => by cases r <;> rfl)
theorem serve_refused {u : Use} (h : Refused C t u) : c.serve C pk (.use u) (t, s) = pure (none, t, s) := by
  rcases u with x | ⟨τ, m, W⟩ | ⟨τ, r⟩ | x <;> rw [Code.serve] <;> split <;> try rfl
  · next b e e' => exact if_neg fun u => h b ⟨e, e', u⟩
  · next d e => exact (h d e).elim
  · next μ d e => exact if_neg fun u => h u μ d e
  · next μ d e => exact (h μ d e).elim
theorem serve_fix {x : Fix} {b : β} (h : Ready C x t b) :
    c.serve C pk (.use (.fix x)) (t, s) = (fun r => (some r.1, fixedAt t x r.2, s)) <$> c.fixes x b s := by
  rw [Code.serve, h.1, h.2.1]; exact if_pos h.2.2
theorem serve_opens {τ d} (h : t.stage τ = .fixed d) (m W) : c.serve C pk (.use (.opens τ m W)) (t, s) =
    digest (c.hash s) pk m >>= fun μ => (fun r => (some r.1, t.put τ (.opened μ r.2.1), r.2.2)) <$> c.opens d μ W s := by
  rw [Code.serve, h]
theorem serve_tell {τ μ d r} (h : t.stage τ = .opened μ d) (f : r.Formed) : c.serve C pk (.use (.tell τ r)) (t, s) =
    (fun y => (y.map (·.1), toldAt t τ μ y, s)) <$> c.tells d r s := by
  rw [Code.serve, h]; exact if_pos f
theorem serve_close {x : Close} {μ d} (h : t.stage x.τ = .told μ d) : c.serve C pk (.use (.close x)) (t, s) =
    (fun r => (some r.1, closedAt t x.τ μ (c.frees x d), r.2)) <$> c.closes x d s := by
  rw [Code.serve, h]; rfl
end
/-- Two stages of one kind, whose data are related. -/
inductive Both (A B D : δ → δ' → Prop) : Stage δ → Stage δ' → Prop
  | new : Both A B D .new .new
  | fixed {d d'} : A d d' → Both A B D (.fixed d) (.fixed d')
  | opened (μ) {d d'} : B d d' → Both A B D (.opened μ d) (.opened μ d')
  | told (μ) {d d'} : D d d' → Both A B D (.told μ d) (.told μ d')
  | over : Both A B D .over .over
section
variable {A B D A' B' D' : δ → δ' → Prop} {a : Stage δ} {a' : Stage δ'}
theorem Both.mono (h : Both A B D a a') (hA : ∀ d d', A d d' → A' d d') (hB : ∀ d d', B d d' → B' d d')
    (hD : ∀ d d', D d d' → D' d d') : Both A' B' D' a a' := by
  cases h
  exacts [.new, .fixed (hA _ _ ‹_›), .opened _ (hB _ _ ‹_›), .told _ (hD _ _ ‹_›), .over]
theorem Both.new_iff (h : Both A B D a a') : a = .new ↔ a' = .new := by cases h <;> simp
theorem Both.of_fixed (h : Both A B D a a') {d} (e : a = .fixed d) : ∃ d', a' = .fixed d' ∧ A d d' := by
  subst e; cases h; exact ⟨_, rfl, ‹_›⟩
theorem Both.of_opened (h : Both A B D a a') {μ d} (e : a = .opened μ d) : ∃ d', a' = .opened μ d' ∧ B d d' := by
  subst e; cases h; exact ⟨_, rfl, ‹_›⟩
theorem Both.of_told (h : Both A B D a a') {μ d} (e : a = .told μ d) : ∃ d', a' = .told μ d' ∧ D d d' := by
  subst e; cases h; exact ⟨_, rfl, ‹_›⟩
theorem Both.update {f : Name → Stage δ} {f' : Name → Stage δ'} (τ) (h : ∀ τ', τ' ≠ τ → Both A B D (f τ') (f' τ'))
    (u : Both A B D a a') (τ') : Both A B D (update f τ a τ') (update f' τ a' τ') := by
  by_cases e : τ' = τ
  · subst e; simpa using u
  · simpa [update_of_ne e] using h τ' e
variable {C : Caps} {t : Tries β δ} {t' : Tries β' δ'} (hb : t.blocks.length = t'.blocks.length) (hu : t.used = t'.used)
include hb hu
theorem Ready.across {x : Fix} {b} (hs : Both A B D (t.stage x.τ) (t'.stage x.τ)) (r : Ready C x t b) :
    ∃ b', Ready C x t' b' :=
  ⟨_, List.getElem?_eq_getElem (hb ▸ (List.getElem?_eq_some_iff.1 r.1).1), hs.new_iff.1 r.2.1, hu ▸ r.2.2⟩
theorem Refused.across {A B D : Name → δ → δ' → Prop} (hs : ∀ τ, Both (A τ) (B τ) (D τ) (t.stage τ) (t'.stage τ)) {u : Use}
    (h : Refused C t u) : Refused C t' u := by
  rcases u with x | ⟨τ, m, W⟩ | ⟨τ, r⟩ | x
  · exact fun b r => h _ ⟨List.getElem?_eq_getElem (hb ▸ (List.getElem?_eq_some_iff.1 r.1).1),
      (hs _).new_iff.2 r.2.1, hu ▸ r.2.2⟩
  · intro d e; have := hs τ; rw [e] at this
    generalize e' : t.stage τ = a at this; cases this; exact h _ e'
  · intro f μ d e; have := hs τ; rw [e] at this
    generalize e' : t.stage τ = a at this; cases this; exact h f _ _ e'
  · intro μ d e; have := hs x.τ; rw [e] at this
    generalize e' : t.stage x.τ = a at this; cases this; exact h _ _ e'
end
/-- A call of an attempt is refused, or it meets the stage that it needs. -/
theorem use_cases (C : Caps) (t : Tries β δ) (u : Use) : Refused C t u ∨ (∃ x b, u = .fix x ∧ Ready C x t b) ∨
    (∃ τ m W d, u = .opens τ m W ∧ t.stage τ = .fixed d) ∨ (∃ τ r μ d, u = .tell τ r ∧ r.Formed ∧ t.stage τ = .opened μ d) ∨
    ∃ x μ d, u = .close x ∧ t.stage x.τ = .told μ d := by
  refine (Classical.em _).imp_right fun h => ?_
  rcases u with x | ⟨τ, m, W⟩ | ⟨τ, r⟩ | x <;> simp only [Refused, not_forall, not_not, ne_eq] at h
  · obtain ⟨b, h⟩ := h; exact .inl ⟨x, b, rfl, h⟩
  · obtain ⟨d, h⟩ := h; exact .inr (.inl ⟨τ, m, W, d, rfl, h⟩)
  · obtain ⟨f, μ, d, h⟩ := h; exact .inr (.inr (.inl ⟨τ, r, μ, d, rfl, f, h⟩))
  · obtain ⟨μ, d, h⟩ := h; exact .inr (.inr (.inr ⟨x, μ, d, rfl, h⟩))

/-! ## Values on fixed oracles -/
def seen (g : (z : Inner) → z.Ans) (set : Cover) (y : Bytes) : Out := (set y).getD (g (.inl (.H y)))
/-- The pick among 16 values, where v gives the values of H. -/
def pickOf (v : Bytes → Out) (o : Fin 16 → Out) : Option Pick :=
  (firstGood (ballsOf v o)).map fun j => (short (o j), ballsOf v o j)
/-- What an attempt keeps after the pick c. -/
def heldOf (k : Holder) (d : Try) (c : Pick) : Held :=
  (c.1, ⟨0, (rejectionTest d.block d.k c.2 k.s k.Γ).1, (rejectionTest d.block d.k c.2 k.s k.Γ).2⟩,
    modq (d.y.1 + scale c.2 k.s.1))
def forgesOf (v : Bytes → Out) (pk : PK) (o : Output) (freed : List Bytes) : Bool :=
  o.elim false fun f => decide (Valid v pk f ∧ muOf v pk f.1 ∉ freed)
section
variable {ev : Prog Q' R ε → X}
theorem yields_read {up : (z : Inner) → Prog Q' R z.Ans} {g : (z : Inner) → z.Ans}
    (h : ∀ z, Yields ev (up z) (g z)) (set y) : Yields ev (read up set y) (seen g set y) := by
  unfold read seen; cases set y; exacts [h _, .pure _]
variable {hash : Bytes → Prog Q' R Out} {v : Bytes → Out} (h : ∀ y, Yields ev (hash y) (v y))
include h
theorem yields_firstPick (o) : Yields ev (firstPick hash o) (pickOf v o) :=
  (Yields.each fun _ => (h _).map _).bind (.pure _)
theorem yields_pick (A μ w) : Yields ev (pick hash A μ w) (pickOf v fun j => v (rankedPoints A μ w j)) :=
  (Yields.each fun _ => h _).bind (yields_firstPick h _)
theorem yields_picked (k d o) : Yields ev (picked k hash d o) ((pickOf v o).map (heldOf k d)) := (yields_firstPick h o).map _
theorem yields_forges (pk freed o) : Yields ev (forges pk hash freed o) (forgesOf v pk o freed) := by
  cases o; exacts [.pure _, (yields_verify h _ _ _).bind ((yields_digest h _ _).bind (.pure _))]
end
theorem fixed_read (g : (z : Inner) → z.Ans) (set y) :
    Yields (fixed g : Prog Inner Inner.Ans ε → _) (read call set y) (seen g set y) := yields_read (Yields.call g) set y
instance : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance

/-! ## Whole runs -/
theorem serve_hosting (C : Caps) (code : κ → Code R V β γ ρ δ σ) (key : κ → PK) (k : κ)
    (p : Prog (Call Z γ) (Call.Reply V ρ) α) (s : Tries β δ × σ) :
    p.serve (hosting C code key) (k, s) = (fun r => (r.1, k, r.2)) <$> p.serve ((code k).serve C (key k)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (bind_map_left (m := Prog Q' R) ..).trans (Eq.trans ?_ (_root_.map_bind (m := Prog Q' R) ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The caller p against the code c, with the test for a forgery. -/
def run (c : Code R V β γ ρ δ σ) (C : Caps) (pk : PK) (p : Prog (Call Z γ) (Call.Reply V ρ) Output) (s : σ) : Prog Q' R Bool :=
  p.serve (c.serve C pk) (.start, s) >>= fun r => c.forges pk r.1 r.2
def worth (C : Caps) (code : Holder → InCode β σ) (s : σ) (B : Given → Prog (Call Inner (Fin 8)) InReply Output)
    (k : Holder) : ℝ≥0∞ := lazy Inner.dist (run (code k) C k.pk (B k.toGiven) s) (fun _ => none) true
theorem tried_eq (C : Caps) (code : Holder → InCode β σ) (s : σ) (B) :
    (tried C code s).chance B = (avg holders (worth C code s B)).toReal := by
  rw [tried, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => congrArg (lazy _ · _ true) ?_)))
  exact (congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..)
theorem worth_le_one (C : Caps) (code : Holder → InCode β σ) (s B k) : worth C code s B k ≤ 1 := PMF.coe_le_one _ _
end Graupel.Flat.Signer.Swap
