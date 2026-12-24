import Graupel.Flat.Proof.Plan.Lower
import Graupel.Proof.Release.EndAll
/-! # Flat Graupel: the rules of the ideal signer, case by case -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps)
variable {Q Q' Z α β γ ρ δ σ κ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

def Ready (C : Caps) (x : Fix) (t : Tries β δ) (b : β) : Prop :=
  t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧ (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries
def grown (t : Tries β δ) (s : σ) : Option (ρ × List β × σ) → Option ρ × Tries β δ × σ
  | some r => (some r.1, { t with blocks := t.blocks ++ r.2.1 }, r.2.2)
  | none => (none, t, s)
def fixedAt (t : Tries β δ) (x : Fix) (d : δ) : Tries β δ := { t.put x.τ (.fixed d) with used := (x.no, x.k) :: t.used }
def toldOf (μ : Bytes) (y : Option (Fin P4 × δ)) : Stage δ := y.elim .over fun y => .told μ y.2
def closedAt (t : Tries β δ) (τ : Name) (μ : Bytes) (p : Prop) : Tries β δ :=
  { t.put τ .over with freed := if p then μ :: t.freed else t.freed }
def Refused (C : Caps) (t : Tries β δ) : Use → Prop
  | .fix x => ∀ b, ¬ Ready C x t b
  | .opens τ _ _ => ∀ d, t.stage τ ≠ .fixed d
  | .tell τ r => ∀ μ d, t.stage τ = .opened μ d → ¬ r.Formed
  | .close x => ∀ μ d, t.stage x.τ ≠ .told μ d
/-- The seven ways in which a call is answered. -/
inductive View (C : Caps) (t : Tries β δ) : Call Z γ → Prop
  | ora (z) : View C t (.ora z)
  | more (x) : View C t (.more x)
  | fix (x b) (h : Ready C x t b) : View C t (.use (.fix x))
  | opens (τ msg W d) (h : t.stage τ = .fixed d) : View C t (.use (.opens τ msg W))
  | tell (τ r μ d) (h : t.stage τ = .opened μ d) (f : r.Formed) : View C t (.use (.tell τ r))
  | close (x μ d) (h : t.stage x.τ = .told μ d) : View C t (.use (.close x))
  | refused (u) (h : Refused C t u) : View C t (.use u)
theorem view (C : Caps) (t : Tries β δ) (x : Call Z γ) : View C t x := by
  rcases x with z | x | u
  exacts [.ora z, .more x, by
    by_cases h : Refused C t u
    · exact .refused u h
    rcases u with x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x <;> simp only [Refused, not_forall, not_not, ne_eq] at h
    · obtain ⟨b, h⟩ := h; exact .fix x b h
    · obtain ⟨d, h⟩ := h; exact .opens τ msg W d h
    · obtain ⟨μ, d, h, f⟩ := h; exact .tell τ r μ d h f
    · obtain ⟨μ, d, h⟩ := h; exact .close x μ d h]
section
variable (c : Code R V β γ ρ δ σ) (C : Caps) (pk : PK) {t : Tries β δ} (s : σ)
theorem serve_ora (z : Z) : c.serve C pk (.ora z) (t, s) = (fun r => (r.1, t, r.2)) <$> c.ora z s := rfl
theorem serve_more (x : γ) : c.serve C pk (.more x) (t, s) = grown t s <$> c.more x t.blocks.length s :=
  congrArg (· <$> _) (funext fun r => by cases r <;> rfl)
theorem serve_fix {x b} (h : Ready C x t b) : c.serve C pk (.use (.fix x)) (t, s) =
    (fun r => (some r.1, fixedAt t x r.2, s)) <$> c.fixes x b s := by
  rw [Code.serve, h.1, h.2.1]; exact if_pos h.2.2
theorem serve_opens {τ d} (h : t.stage τ = .fixed d) (msg W) : c.serve C pk (.use (.opens τ msg W)) (t, s) =
    digest (c.hash s) pk msg >>= fun μ => (fun r => (some r.1, t.put τ (.opened μ r.2.1), r.2.2)) <$> c.opens d μ W s := by
  rw [Code.serve, h]
theorem serve_tell {τ μ d} {r : Report} (h : t.stage τ = .opened μ d) (f : r.Formed) : c.serve C pk (.use (.tell τ r)) (t, s) =
    (fun y => (y.map (·.1), t.put τ (toldOf μ y), s)) <$> c.tells d r s := by
  rw [Code.serve, h]; exact if_pos f
theorem serve_close {x : Close} {μ d} (h : t.stage x.τ = .told μ d) : c.serve C pk (.use (.close x)) (t, s) =
    (fun r => (some r.1, closedAt t x.τ μ (c.frees x d), r.2)) <$> c.closes x d s := by
  rw [Code.serve, h]; rfl
theorem serve_refused {u} (h : Refused C t u) : c.serve C pk (.use u) (t, s) = pure (none, t, s) := by
  rcases u with x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x <;> rw [Code.serve] <;> split
  · next b e e' => exact if_neg fun u => h b ⟨e, e', u⟩
  · rfl
  · next d e => exact (h d e).elim
  · rfl
  · next μ d e => exact if_neg (h μ d e)
  · rfl
  · next μ d e => exact (h μ d e).elim
  · rfl
end
theorem put_self (t : Tries β δ) (τ a) : (t.put τ a).stage τ = a := update_self ..
theorem put_ne (t : Tries β δ) {τ τ'} (n : τ' ≠ τ) (a) : (t.put τ a).stage τ' = t.stage τ' := update_of_ne n ..

theorem all_names : ∃ s : Finset Name, ∀ τ, τ ∈ s := ⟨(Fintype.ofFinite Name).elems, (Fintype.ofFinite Name).complete⟩
def names : Finset Name := all_names.choose
theorem mem_names (τ : Name) : τ ∈ names := all_names.choose_spec τ
/-- A sum of weights over the stages of all attempts. -/
def load (w : Stage δ → ℕ) (t : Tries β δ) : ℕ := ∑ τ ∈ names, w (t.stage τ)
theorem load_put (w : Stage δ → ℕ) (t : Tries β δ) (τ a) : load w (t.put τ a) + w (t.stage τ) = load w t + w a := by
  unfold load
  rw [← Finset.add_sum_erase _ _ (mem_names τ), ← Finset.add_sum_erase _ (fun τ => w (t.stage τ)) (mem_names τ),
    put_self, Finset.sum_congr rfl fun τ' h => congrArg w (put_ne t (Finset.ne_of_mem_erase h) a)]
  omega
theorem load_start (w : Stage δ → ℕ) (h : w .new = 0) : load w (Tries.start : Tries β δ) = 0 :=
  Finset.sum_eq_zero fun _ _ => h

theorem serve_hosting (C : Caps) (code : κ → Code R V β γ ρ δ σ) (key : κ → PK) (k : κ)
    (p : Prog (Call Z γ) (Call.Reply V ρ) α) (s : Tries β δ × σ) :
    p.serve (hosting C code key) (k, s) = (fun r => (r.1, k, r.2)) <$> p.serve ((code k).serve C (key k)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (bind_map_left (m := Prog Q R) ..).trans (Eq.trans ?_ (_root_.map_bind (m := Prog Q R) ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-- The code with each call sent along r. -/
def routed (r : (x : Q) → Prog Q' R' (R x)) (c : Code R V β γ ρ δ σ) : Code R' V β γ ρ δ σ where
  ora z s := (c.ora z s).via r
  hash s y := (c.hash s y).via r
  more x n s := (c.more x n s).via r
  fixes x b s := (c.fixes x b s).via r
  opens d μ W s := (c.opens d μ W s).via r
  tells d y s := (c.tells d y s).via r
  closes x d s := (c.closes x d s).via r
  frees := c.frees
theorem via_code (r : (x : Q) → Prog Q' R' (R x)) (c : Code R V β γ ρ δ σ) (C pk x) (s : Tries β δ × σ) :
    (c.serve C pk x s).via r = (routed r c).serve C pk x s := by
  obtain ⟨t, s⟩ := s
  cases view C t x with
  | ora z => exact Hop.via_map ..
  | more x => rw [serve_more, serve_more]; exact Hop.via_map ..
  | fix x b h => rw [serve_fix _ _ _ _ h, serve_fix _ _ _ _ h]; exact Hop.via_map ..
  | opens τ msg W d h =>
    rw [serve_opens _ _ _ _ h, serve_opens _ _ _ _ h]
    simp only [digest, Hop.via_bind, Hop.via_map, Hop.via_pure, routed]
  | tell τ y μ d h f => rw [serve_tell _ _ _ _ h f, serve_tell _ _ _ _ h f]; exact Hop.via_map ..
  | close x μ d h => rw [serve_close _ _ _ _ h, serve_close _ _ _ _ h]; exact Hop.via_map ..
  | refused u h => rw [serve_refused _ _ _ _ h, serve_refused _ _ _ _ h]; rfl
end Graupel.Flat.Signer.End
