import Common.Tools.Calls
import Glaze.Finer.Game.Proof.Generated.WireSealsGuardsOrder
-- A copy of `Glaze.Game.Proof.Generated.WireSealsGuards` for cells of 11 bits and more signers.
/-! # Calls come in order, and the cap is not reached -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Guard
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {test : Pair → Prop} {n : Numbers} {Qr : ℕ} {z : Stock π R₀}
  {i : Party Γ.ρ} {run : ℕ} {d d' : Desk π test} {P : Name Γ → Prop} {α : Type}
variable {G : Views Γ} {S : Finset (Name Γ)} {z' : Stock π R₀} {t : Tabs Γ}

theorem desk_safe (x) (sane : Sane C z d) (c : ¬ d.clash) (h : Ord R₀ C G d) :
    ∃ G', G ⊆ G' ∧ Safe (· ∈ pairs G') (desk C n Qr 0 z x d) fun y => Ord R₀ C G' y.2 := by
  have reg (r) : Ord R₀ C G { d with register := r } := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
  have seen (r) : Ord R₀ C G { d with seen := r } := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
  have own (c x) : Only (Uses (· ∈ pairs G)) (register (· ∈ C) c x d.register : OnChan Γ _) := by
    cases x <;> first | trivial | exact Only.ite (Only.map fun _ => trivial) (Only.map fun _ => trivial)
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨G, Subset.refl _, Safe.map (.any (only_ask (y := .hash y)) fun _ => h)⟩
  · refine ⟨G, Subset.refl _, ?_⟩
    cases y <;> simp only [desk, show ¬ 2 ≤ 0 by omega, false_and, if_false]
    · exact Safe.map (.any (by exact Only.call trivial) fun _ => h)
    · exact Safe.map (.any (by exact Only.call trivial) fun _ => h)
    · generalize (if _ ∈ C then _ else _ : Party Γ.ρ × Party Γ.ρ) = p
      split
      · exact (Safe.any (only_mixed _ _) fun _ => trivial).bind fun _ _ => Safe.map (.any (by exact Only.call trivial) fun _ => seen _)
      · exact Safe.map (.any (by exact Only.call trivial) fun _ => seen _)
  · simp only [desk]
    split_ifs with a
    · obtain ⟨G', s, w⟩ := working_safe sane c h a
      exact ⟨G', s, Safe.map (w.mono fun _ h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩)⟩
    · exact ⟨G, Subset.refl _, .pure h⟩
  · exact ⟨G, Subset.refl _, .pure h⟩
  · refine ⟨G, Subset.refl _, ?_⟩
    simp only [desk]
    split_ifs
    · cases x <;> first | exact Safe.map (.any (own _ _) fun _ => reg _) | skip
      dsimp only; split_ifs
      · rename_i a y _
        refine Safe.map ((ideal_still c (.coins a y) (by simp)).mono ?_)
        rintro r ⟨⟨b, o, e, -⟩, odd, sg⟩
        refine ⟨fun o => h.odd (odd o), ?_, h.3, ?_, ?_, fun i hi v b m => ?_, ?_, ?_⟩
        all_goals first | (rw [Prod.map_snd, id, e]; first | exact h.2 | exact h.4 | exact h.5 | exact h.7 | exact h.8) | skip
        rw [Prod.map_snd, id, sg] at m; rw [Prod.map_snd, id, e]; exact h.6 i hi v b m
      · exact Safe.map (.any (own _ _) fun _ => reg _)
    · exact .pure h

theorem read_names (t : Tabs Γ) (y) : ∀ r ∈ (t.read y).support, r.2.names = t.names := fun r m => by
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl
theorem low_same {y} (u : Uses (· ∈ S) y) (l : #S ≤ cap Γ R₀) (s : t.names ⊆ S) :
    low C 0 z' y t = low C 1 z' y t ∧ ∀ r ∈ (low C 1 z' y t).support, r.2.names ⊆ S := by
  have key (k) (h : k < 2) (t : Tabs Γ) (x s) : t.keyAt C k z' x s = t.read (point C z' x s) := if_neg (by omega)
  cases y with
  | hash y => exact ⟨rfl, fun r m => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact s⟩
  | pub y => exact ⟨rfl, fun r m => read_names t y r m ▸ s⟩
  | key x k =>
    simp only [low]
    by_cases c : x.2.1 ∉ C ∧ x.2.2 ∉ C
    · rw [if_pos c, if_pos c]; exact ⟨rfl, fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact s⟩
    · rw [if_neg c, if_neg c, key 0 (by omega), key 1 (by omega)]; exact ⟨rfl, fun r m => read_names t (point C z' x k) r m ▸ s⟩
  | hid x j =>
    have nf : ¬ (x ∉ t.names ∧ cap Γ R₀ ≤ #t.names) := fun ⟨a, b⟩ =>
      (card_lt_card ((ssubset_iff_of_subset s).2 ⟨x, u, a⟩)).not_ge (l.trans b)
    simp only [low, key 0 (by omega), key 1 (by omega), nf, and_false, show ¬ 3 ≤ 0 by omega, show ¬ 3 ≤ 1 by omega, or_self, if_false, true_and,
      not_false_eq_true, and_true]
    split_ifs
    · intro r m; cases (PMF.mem_support_pure_iff ..).1 m; exact s
    all_goals
      intro r m
      obtain ⟨a, ha, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      have : r.2.names = a.2.names := by
        cases j; exacts [read_names a.2 (.mask a.1 x.1 x.2.1 x.2.2) r m, read_names a.2 (.pad a.1 _) r m]
      rw [this, read_names _ (point C z' x 0) a ha]
    exacts [insert_subset u s, s]
theorem lawWith_same {p : OnChan Γ α} (u : Only (Uses (· ∈ S)) p) (l : #S ≤ cap Γ R₀) (s : t.names ⊆ S) :
    lawWith (low C 0 z') p t = lawWith (low C 1 z') p t ∧ ∀ r ∈ (lawWith (low C 1 z') p t).support, r.2.names ⊆ S := by
  induction p generalizing t with
  | ret a => exact ⟨rfl, fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact s⟩
  | draw q k ih =>
    exact ⟨congrArg q.bind (funext fun b => (ih b (u b) s).1), fun r m => by
      obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (ih b (u b) s).2 r m⟩
  | ask x k ih =>
    obtain ⟨e, g⟩ := low_same (C := C) (z' := z') u.1 l s
    refine ⟨?_, fun r m => ?_⟩
    · simp only [lawWith, e]
      exact ext_mean fun φ => by
        rw [mean_bind, mean_bind]; exact le_antisymm (mean_mono _ fun a m => by rw [(ih a.1 (u.2 _) (g a m)).1]) (mean_mono _ fun a m => by rw [(ih a.1 (u.2 _) (g a m)).1])
    · obtain ⟨a, ha, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (ih a.1 (u.2 _) (g a ha)).2 r m

theorem serve_le (keeps : Keeps) {f f' : α × Desk π test → OnChan Γ Prop} (zero : ∀ r, r.2.clash → Leaves Not (f r))
    (last : ∀ r (t : Tabs Γ) S, ¬ r.2.odd → #S ≤ cap Γ R₀ → t.names ⊆ S → mean (lawWith (low C 0 z') (f r) t) (fun r => ind r.1) ≤ mean (lawWith (low C 1 z') (f' r) t) fun r => ind r.1)
    (p : Prog (Move (scheme₆ π test)) Move.Reply α) (sane : Sane C z d) (h : d.clash ∨ ∃ G, Ord R₀ C G d ∧ t.names ⊆ pairs G) :
    mean (lawWith (low C 0 z') (p.serve (desk C n Qr 0 z) d >>= f) t) (fun r => ind r.1) ≤
      mean (lawWith (low C 1 z') (p.serve (desk C n Qr 0 z) d >>= f') t) fun r => ind r.1 := by
  have stop {p : Prog (Move (scheme₆ π test)) Move.Reply α} {d : Desk π test} {t : Tabs Γ} {e} (c : d.clash) :
      mean (lawWith (low C 0 z') (p.serve (desk C n Qr 0 z) d >>= f) t) (fun r => ind r.1) ≤ e :=
    (mean_le _ fun r m => (ind_neg (lawWith_leaves (lv_bind (serve_clash C n Qr 0 z _ c) zero) t r m)).le).trans zero_le
  induction p using Prog.induction_do generalizing d t with
  | hp a =>
    by_cases c : d.clash; · exact stop c
    obtain ⟨G, h, s⟩ := h.resolve_left c
    exact last _ t _ h.odd h.card s
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc, mean_lawWith_sample_seq]
    exact mean_mono _ fun b _ => ih b sane h
  | hc x k ih =>
    by_cases c : d.clash; · exact stop c
    obtain ⟨G, h, s⟩ := h.resolve_left c
    obtain ⟨G', sub, o, l⟩ := desk_safe (n := n) (Qr := Qr) x sane c h
    obtain ⟨r₀, m₀⟩ := (lawWith (low C 1 z') (desk C n Qr 0 z x d) t).support_nonempty
    obtain ⟨e, g⟩ := lawWith_same (C := C) (z' := z') o (lawWith_leaves l t r₀ m₀).card (s.trans (pairs_mono sub))
    simp only [serve_seq, serve_call, bind_assoc]
    rw [mean_lawWith_seq, mean_lawWith_seq, e]
    exact mean_mono _ fun r m => ih r.1.1 (lawWith_leaves ((keeps Γ π test R₀ C n Qr z).2 x d sane) t r m) (.inr ⟨G', lawWith_leaves l t r m, g r m⟩)

theorem only_via {Q : Type} {R : Q → Type} {g : (x : Q) → OnChan Γ (R x)} (h : ∀ x, Only (Uses P) (g x)) (p : Prog Q R α) : Only (Uses P) (p.via g) := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask x k ih => exact Only.bind (h x) ih
theorem only_accepts (k M σ) : Only (Uses P) (accepts (fun b => ask (.hash (.inl (.inl b)))) 55 k M σ : OnChan Γ Prop) := by
  have := only_via (P := P) (g := fun b : Bytes => (ask (.hash (.inl (.inl b))) : OnChan Γ Out)) (fun _ => Only.call trivial) (accepts call 55 k M σ)
  rw [via_accepts'] at this
  simpa only [via_call] using this

end Guard
open Common Guard Plant.Order in
theorem guards_of (keeps : Keeps) : Guards := fun Γ π test C n Qr R R₀ A _ _ => by
  refine mean_mono _ fun z _ => mean_mono _ fun u _ => serve_le keeps ?_ ?_ _ (keeps Γ π test R₀ C n Qr z).1 (.inr ⟨∅, ?_, by simp⟩)
  · rintro ⟨⟨x, s, M, σ⟩, d⟩ c
    exact lv_seq _ fun _ h => h.2 c
  · rintro ⟨⟨x, s, M, σ⟩, d⟩ t S o l n
    dsimp only
    rw [mean_lawWith_seq, mean_lawWith_seq, (lawWith_same (only_accepts ..) l n).1]
    refine mean_mono _ fun r _ => ?_
    rw [mean_lawWith_pure, mean_lawWith_pure]
    exact ind_mono fun h => ⟨h.1, h.2, o⟩
  · refine ⟨id, by simp, by simp, fun i _ run r m => ?_, fun _ _ _ h => absurd rfl h, fun _ _ _ _ m => m.elim, ⟨∅, fun _ h => absurd rfl h, by simp⟩, fun _ => Nat.zero_le _⟩
    cases m

end Glaze.Game.Generated.Seal
