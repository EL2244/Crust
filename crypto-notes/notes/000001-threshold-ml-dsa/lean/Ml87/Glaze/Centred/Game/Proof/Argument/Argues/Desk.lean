import Ml87.Glaze.Centred.Game.Proof.Argument.Argues.Real
-- A copy of `Glaze.Centred.Game.Proof.Argument.Argues.Desk` at the constants of ML-DSA-87.
/-! # The distributions that the simulator and the board give -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {α β σ Q : Type} {R : Q → Type}
attribute [local irreducible] HashTree.grow each work

/-- The distribution of a program with no call. -/
def shut (p : Closed α) : PMF α := fixed (V := Nothing) (fun e => e.elim) p
theorem shut_bind (p : Closed α) (f : α → Closed β) : shut (p >>= f) = (shut p).bind fun a => shut (f a) := fixed_bind ..
theorem shut_map (f : α → β) (p : Closed α) : shut (f <$> p) = (shut p).map f := fixed_map ..
theorem shut_pure (a : α) : shut (pure a) = .pure a := rfl
theorem shut_sample (p : PMF α) : shut (sample p) = p := fixed_sample ..
theorem shut_eq (p : Closed α) : shut p = (lawWith (fun x (_ : Unit) => x.elim) p ()).map Prod.fst := by
  induction p with
  | ret a => exact (PMF.pure_map Prod.fst (a, ())).symm
  | draw l k ih => simp only [lawWith, PMF.map_bind, ← ih]; rfl
  | ask x k ih => exact x.elim
theorem pure_map' (f : α → β) (a : α) : PMF.map f (pure a) = pure (f a) := PMF.pure_map f a
def written : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → Table₃ Γ → PMF (Two Ora₃.Ans (fun _ => Unit) y × Table₃ Γ)
  | .inl z, T => drawn z T
  | .inr z, T => .pure ((), update T z.1 (some z.2))
variable (H : (x : Q) → σ → PMF (R x × σ)) (s : σ) (d : Desk Γ)
theorem law_on (p : Pen Γ α) (T) : lawWith H (p.on T) s = (lawWith written p T).map (·, s) := by
  rw [Pen.on, lawWith_serve, ← lawWith_abs (h := written) (fun T => (T, s)), PMF.map_comp]; · rfl
  rintro (z | z) T
  · simp only [written, drawn, Env.random]
    cases T z <;> simp only [Option.elim_none, Option.elim_some, lawWith_map, lawWith_sample, lawWith_pure, PMF.map_comp, PMF.pure_map] <;> rfl
  · simp only [written, lawWith_pure, PMF.pure_map]
theorem shut_pen (p : Pen Γ α) : shut (d.pen p) = (lawWith written p d.table).map fun r => (r.1, { d with table := r.2 }) := by
  rw [shut_eq, Desk.pen, lawWith_map, law_on, PMF.map_comp, PMF.map_comp]; rfl
theorem law_pen (p : Pen Γ α) : lawWith H (d.pen p) s = (shut (d.pen p)).map (·, s) := by
  rw [shut_pen, Desk.pen, lawWith_map, law_on, PMF.map_comp, PMF.map_comp]; rfl
theorem law_made (r B) : lawWith H (d.made r B) s = (shut (d.made r B)).map (·, s) := by
  simp only [Desk.made, lawWith_map, law_pen, shut_map, PMF.map_comp]; rfl
theorem law_look (r B) : lawWith H (d.look r B) s = (shut (d.look r B)).map (·, s) := by
  unfold Desk.look; cases d.found r
  · simp only [Option.elim_none, lawWith_map, law_pen, shut_map, PMF.map_comp]; rfl
  · exact (PMF.pure_map (·, s) _).symm
theorem law_opening (id i c) : lawWith H (d.opening id i c) s = (shut (d.opening id i c)).map (·, s) := by
  unfold Desk.opening; cases d.faked (id, i)
  · exact (PMF.pure_map (·, s) _).symm
  · exact law_pen ..
variable {d}
theorem leaves_seq {p : Prog Q R α} {f : α → Prog Q R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem mem_pen {p : Pen Γ α} {P : α → Prop} (h : Leaves P p) {r} (hr : r ∈ (shut (d.pen p)).support) : P r.1 ∧ r.2.faked = d.faked := by
  rw [shut_pen] at hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨lawWith_leaves h _ x hx, rfl⟩
theorem pen_faked {p : Pen Γ α} {r} (hr : r ∈ (shut (d.pen p)).support) : r.2.faked = d.faked :=
  (mem_pen (P := fun _ => True) (by simpa using leaves_seq (p := p) (f := pure) fun _ => trivial) hr).2
theorem mem_made {r B d'} (h : d' ∈ (shut (d.made r B)).support) :
    ∃ m, d'.faked = update d.faked (r.1, r.2.1) (some m) ∧ m.tree.top = r.2.2 ∧ m.B = B ∧ ∀ b < B.blocks, m.block b ≠ none := by
  rw [Desk.made, shut_map] at h
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  refine ⟨x.1, rfl, (mem_pen (P := fun m => m.tree.top = r.2.2 ∧ m.B = B ∧ ∀ b < B.blocks, m.block b ≠ none) ?_ hx).1⟩
  exact leaves_seq fun _ => leaves_seq fun _ => leaves_seq fun _ => leaves_seq fun _ => leaves_seq fun _ =>
    ⟨rfl, rfl, fun b hb => by simp [hb]⟩
theorem look_faked {r B x} (h : x ∈ (shut (d.look r B)).support) : x.2.faked = d.faked := by
  unfold Desk.look at h
  cases e : d.found r <;> rw [e] at h
  · rw [Option.elim_none, shut_map] at h
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact pen_faked (r := x) hx
  · cases (PMF.mem_support_pure_iff ..).1 h; rfl
theorem mem_opening {id i c m x} (e : d.faked (id, i) = some m) (hb : m.block (c.1 / m.B.K) ≠ none)
    (h : x ∈ (shut (d.opening id i c)).support) : x.1.isSome ∧ x.2.faked = d.faked := by
  rw [Desk.opening, e] at h
  refine mem_pen (P := (·.isSome)) ?_ h
  obtain ⟨⟨leaves, f⟩, e⟩ := Option.ne_none_iff_exists'.1 hb
  simp only [Faked.prove, e, Option.elim_some]
  repeat refine leaves_seq fun _ => ?_
  rfl

/-! ## The board -/
/-- The coins of `z` beside the board `b`. -/
def merge (z b : Ideal Γ) : Ideal Γ := { b with coins := z.coins }
def bindAs (b : Ideal Γ) (r : Root Γ) (v : Option (Option (Party Γ.ρ) × (ℕ → Option Leaf))) : Ideal Γ :=
  { b with bound := update b.bound r ((b.bound r).or (some v)) }
variable (C : Finset (Party Γ.ρ))
def proveAs (c : Option (Party Γ.ρ)) (r : Root Γ) (s : FullClaim Γ) (radius : ℤ) (z : Ideal Γ) : Bool × Ideal Γ :=
  let ok := ∃ e, z.bound r = some (some (c, e)) ∧ ((∃ x ∈ e s.n, x.Proves s radius) ∨ c = none ∧ r.2.1 ∉ C)
  (ok, if ok then { z with proved := update z.proved (r, s.shown) (some radius) } else z)
theorem ideal_prove (c r s radius z) : ideal₂ (· ∈ C) c (.prove r s radius) z = .pure (proveAs C c r s radius z) := rfl
theorem prove_merge (c r s radius z b) :
    proveAs C c r s radius (merge z b) = ((proveAs C c r s radius b).1, merge z (proveAs C c r s radius b).2) := by
  by_cases h : ∃ e, b.bound r = some (some (c, e)) ∧ ((∃ x ∈ e s.n, x.Proves s radius) ∨ c = none ∧ r.2.1 ∉ C) <;>
    simp only [proveAs, merge, h, if_true, if_false]
theorem prove_other (c r s radius b) {y} (h : y.1 ≠ r) : (proveAs C c r s radius b).2.proved y = b.proved y := by
  simp only [proveAs]; split
  · exact update_of_ne (show y ≠ (r, s.shown) from fun e => h (congrArg Prod.fst e)) ..
  · rfl
theorem coins_merge (c) (x : Ask₃ Γ) (z b) :
    ideal₂ (· ∈ C) c x.1 (merge z b) = (ideal₂ (· ∈ C) c x.1 z).map fun r => (r.1, merge r.2 b) := by
  obtain ⟨x, hx⟩ := x
  cases x <;> try cases hx
  · simp only [ideal₂, merge, pure_map']; congr 2; split_ifs with h; exacts [if_pos h, if_neg h]
  · simp only [ideal₂, merge]
    split
    · split
      · exact Eq.trans (by congr 1; funext u; rw [pure_map']) (PMF.map_bind ..).symm
      · rw [pure_map']
    · rw [pure_map']
variable (n : Noted Γ) (d) (b : Ideal Γ)
theorem board_commit (id i B e) : shut (boarding C n (.commit id i B e) (d, b)) = (Common.unif Dig).bind fun root =>
    (shut (d.made (id, i, root) B)).map fun d' =>
      (root, d', bindAs b (id, i, root) (some (some i, fun m => if m < B.size then some (e m) else none))) := by
  simp only [boarding, shut_bind, shut_sample, ideal₂, Option.elim_some, PMF.bind_map, shut_pure]; rfl
theorem board_accept (r B) : shut (boarding C n (.accept r B) (d, b)) =
    (shut (d.look r B)).map fun x => ((), x.2, bindAs b r (some (none, x.1))) := by
  simp only [boarding, shut_bind, shut_sample, ideal₂, shut_pure]
  congr 1; funext x; exact PMF.pure_bind ..
theorem board_prove (id i s r) : shut (boarding C n (.prove id i s r) (d, b)) =
    let y := proveAs C (some i) (id, i, (d.faked (id, i)).elim 0 (·.tree.top)) s r b
    (if y.1 then shut (d.opening id i s.shown) else .pure (none, d)).map fun x => (x.1, x.2, y.2) := by
  simp only [boarding, shut_bind, shut_sample, ideal_prove, PMF.pure_bind]
  split
  · rw [shut_bind]; rfl
  · rw [PMF.pure_map]; rfl
theorem board_verify (r s o) : shut (boarding C n (.verify r s o) (d, b)) =
    (shut (d.pen (reading (o.check r ((n.size r.1).getD 0) s.shown)))).map fun x =>
      let b' := (proveAs C none r s (radiusFor ((x.2.found r).getD fun _ => none) s) b).2
      if x.1 then (decide (b'.proved (r, s.shown) ≠ none), x.2, b') else (false, x.2, b) := by
  simp only [boarding, shut_bind]
  congr 1; funext x
  by_cases h : x.1
  · simp only [h, if_true, shut_bind, shut_sample, ideal_prove, PMF.pure_bind, shut_map, Function.comp]; exact PMF.pure_map ..
  · simp only [h, if_false, Function.comp]; rfl

end Glaze.Game.Argument.Host
