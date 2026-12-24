import Ogive.Proof.Three.RowsLaw
import Ogive.Proof.Three.Base
import Ogive.Proof.Three.TidyGrow
/-! # The tables that have shown, as functions of the cell of their digest -/
noncomputable section
namespace Ogive.Three.Proof.RowsStep
open Classical Function Common Common.Hop Three.Front
open Finset hiding image
variable {Γ : Setting}
section
variable (G : Vals Γ) (A : Mat) (r : Γ.Party → Pair) (x₀ : Option Pair) (P : Pool Γ) (pid : Hash) (z : Dig Γ)
/-- The true values o, the pieces of the verdict bits, and the streams, of all groups. -/
def trueO (c : Fin 3) : Counts Γ := Hop.eval G (realO A P pid r x₀ z.kit z.places c)
def trueB (c : Fin 3) : Fin 64 → Γ.ρ.Circle → ZMod 2 := Hop.eval G (staged z.places fun m _ => piece pid P.S P.more.named (z.kit + m) c)
def streams (c : Fin 3) : Masks Γ := Hop.eval G (stream pid P.S c (.stage z.d))
/-- The tables of the place q. -/
def tab (q : Fin 3) (x : Bundle Γ) : Tables Γ := tables z.places.length q (trueO G A r x₀ P pid z) (trueB G P pid z) (merge P.S (streams G P pid z) x)
variable {G A r x₀ P pid z}
theorem tables_congr {s p} {o o' : Fin 3 → Counts Γ} {b b' x x'} (h : ∀ c, c ≠ p + 1 → o c = o' c ∧ b c = b' c ∧ x c = x' c) : tables s p o b x = tables s p o' b' x' := by
  obtain ⟨a₁, a₂, a₃⟩ := h p (fin3 p).1.symm; obtain ⟨b₁, b₂, b₃⟩ := h (p + 2) (fin3 p).2.2.1
  simp only [tables, a₁, a₂, a₃, b₁, b₂, b₃]
theorem eval_own {α : Type} [Zero α] {p c : Fin 3} (h : c ≠ p + 1) (f : Fin 3 → Three.Code Γ α) : Hop.eval G (own p f) c = Hop.eval G (f c) := by
  rw [own, eval_each]; exact congrArg _ (if_neg h)
theorem tab_seat {β : Books Γ} {i i' P'} (h : β.seat i pid = some P) (h' : β.seat i' pid = some P') : tab G A r x₀ P' pid z = tab G A r x₀ P pid z := by
  obtain ⟨P₀, k, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨P₁, k', rfl⟩ := Option.map_eq_some_iff.1 h'
  obtain rfl : P₀ = P₁ := Option.some.inj (k.symm.trans k'); rfl
theorem tab_known {q : Fin 3} (h : P.S q = Γ.u) (x x') : tab G A r x₀ P pid z q x = tab G A r x₀ P pid z q x' :=
  tables_congr fun _ e => ⟨rfl, rfl, (if_neg (known_own h e)).trans (if_neg (known_own h e)).symm⟩
theorem realTables_mixed (g : Table Γ) (w) (x : Hash × Hash → Bundle Γ) : Hop.eval (seen .late A (mixed g x) w) (realTables P pid z (ownO (seen .late A g w) A P pid r x₀ z)) =
    tab (seen .late A g w) A r x₀ P pid z P.p (x (pid, z.d)) := by
  simp only [realTables, eval_bind, eval_pure, seen_mixed g x (only_pieces un_kits)]
  refine tables_congr fun c e => ⟨eval_own e _, eval_own e _, (eval_own e _).trans ?_⟩
  unfold merge; split_ifs with k
  exacts [by rw [seen_stream_hidden _ _ _ _ k, hidden_late]; rfl, seen_mixed g x (only_stream (un_stage k))]
theorem eval_closing {β : Books Γ} {i d₁} (hp : P.S P.p ≠ Γ.u) (Y : Fin 3 → Scored Γ)
    (hY : ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (β.stages (P.S q, d₁))[(β.stages (i, d₁)).length]? = some (Y q)) (T : Tables Γ) :
    Hop.eval G (closing A β i P pid r x₀ d₁ z T) = mend z.places.length (firstBit z.places.length fun m => ∑ c, trueB G P pid z c m (∑ c, trueO G A r x₀ P pid z c m + Γ.ρ.lo))
      (∑ q, share q (trueO G A r x₀ P pid z) (if q = P.p then T else if P.S q = Γ.u then tab G A r x₀ P pid z q 0 else (Y q).T)) T := by
  have eo (c) : Hop.eval G (realO A P pid r x₀ z.kit z.places c) = trueO G A r x₀ P pid z c := rfl
  have eb (c) : Hop.eval G (staged z.places fun m _ => piece pid P.S P.more.named (z.kit + m) c) = trueB G P pid z c := rfl
  simp only [closing, others, eval_bind, eval_pure, eval_each, eo, eb]
  have key {a b : Word} (h : a = b) (f) : mend z.places.length f a T = mend z.places.length f b T := by rw [h]
  refine key (sum_congr rfl fun q _ => congrArg (share q _) ?_) _
  by_cases u : P.S q = Γ.u
  · have ne : q ≠ P.p := fun k => hp (k ▸ u)
    simp only [u, ne, if_true, if_false]
    simp only [eval_bind, eval_pure]
    exact tables_congr fun c e => ⟨rfl, eval_own e _, (eval_own e _).trans (if_neg (known_own u e)).symm⟩
  · refine (congrArg (Hop.eval G) (if_neg u)).trans ((eval_pure ..).trans ?_)
    by_cases k : q = P.p
    exacts [(if_pos k).trans (if_pos k).symm, (if_neg k).trans (Eq.trans (by rw [hY q k u]; rfl) ((if_neg k).trans (if_neg u)).symm)]
end
variable (g : Table Γ)
/-- The tables T have shown, as the value of f on the cell b. -/
def Shown (s : All Γ) (b : Hash × Hash) (f : Bundle Γ → Tables Γ) (T : Tables Γ) : Prop := ∃ k i d₁ l P, ∃ t : ℕ, ∃ z y, s.2.2.1.key = some k ∧
  s.2.2.1.at i d₁ = some (l, P) ∧ (s.2.2.2.1.digs (i, d₁))[t]? = some z ∧ (s.2.2.1.stages (i, d₁))[t]? = some y ∧ b = (l.pid, z.d) ∧
  f = tab (seen .late s.1.2 g s.2.2.2.2) s.1.2 k.1 s.2.1 P l.pid z P.p ∧ T = y.T
/-- The law of each cell fits what has shown, and all shifts that keep this keep the law. -/
def Post (s : All Γ) (μ : (z : Dug) → PMF (Dug.Ans Γ z)) : Prop := ∀ b, Steady (X := Bundle Γ) (fun k => ∀ f T, Shown g s b f T → ∀ x, f (x + k) = f x) (μ (.inr b)) ∧
  ∀ x ∈ (μ (.inr b)).support, ∀ f T, Shown g s b f T → f x = T
variable {g} {s s' : All Γ}
theorem tab_keeps (t : Tidy tabled s.2.2.1 s.2.2.2.1) (k : Keeps s s') {i d₁ l P r} {n : ℕ} {z y} (h : s.2.2.1.at i d₁ = some (l, P))
    (hz : (s.2.2.2.1.digs (i, d₁))[n]? = some z) (hy : (s.2.2.1.stages (i, d₁))[n]? = some y) :
    tab (seen .late s'.1.2 g s'.2.2.2.2) s'.1.2 r s'.2.1 P l.pid z = tab (seen .late s.1.2 g s.2.2.2.2) s.1.2 r s.2.1 P l.pid z := by
  have hl := (at_iff.1 h).1
  have pools (a) (ha : a ∈ z.places) : (s.2.2.1.pools a.2.1.pid).isSome := by
    rw [((t.digests (by decide)).dig _ n y z hy hz).2.2.1] at ha
    obtain ⟨_, -, -, -, -, -, -, -, -, -, all⟩ := t.lists.lists i d₁ l hl
    obtain ⟨-, P', m, -⟩ := all _ (List.mem_of_getElem? ((t.lists.stage i d₁ l n y hl hy).2.2.2.2.2.2.1 a ha).2.2)
    rw [Option.mem_def.1 m]; rfl
  rw [k.1, k.2.1]; funext q x
  have o : trueO (seen .late s.1.2 g s'.2.2.2.2) s.1.2 r s.2.1 P l.pid z = trueO (seen .late s.1.2 g s.2.2.2.2) s.1.2 r s.2.1 P l.pid z :=
    funext fun c => k.seen (only_realO (fun _ _ => trivial) (settled_draws pools)) ..
  have b : trueB (seen .late s.1.2 g s'.2.2.2.2) P l.pid z = trueB (seen .late s.1.2 g s.2.2.2.2) P l.pid z := funext fun c => k.seen (only_bits settled_kitted) ..
  have c : streams (seen .late s.1.2 g s'.2.2.2.2) P l.pid z = streams (seen .late s.1.2 g s.2.2.2.2) P l.pid z :=
    funext fun c => k.seen (only_stream (x := .stage z.d) ⟨trivial, fun _ => trivial⟩) ..
  rw [tab, tab, o, b, c]
/-- A step that notes no Score shows no tables. -/
theorem shown_iff (t : Tidy tabled s.2.2.1 s.2.2.2.1) (k : Keeps s s') (gr : Grows s.2.2.1 s.2.2.2.1 s'.2.2.1 s'.2.2.2.1) (st : s'.2.2.1.stages = s.2.2.1.stages)
    (dg : s'.2.2.2.1.digs = s.2.2.2.1.digs) {b f T} : Shown g s' b f T ↔ Shown g s b f T := by
  have up {i d₁ l P} (h : s.2.2.1.at i d₁ = some (l, P)) : s'.2.2.1.at i d₁ = some (l, P) := at_iff.2 ⟨gr.lists _ _ (at_iff.1 h).1, seat_ext gr.pools (at_iff.1 h).2⟩
  refine ⟨fun ⟨key, i, d₁, l, P, n, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ?_, fun ⟨key, i, d₁, l, P, n, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ =>
    ⟨key, i, d₁, l, P, n, z, y, gr.key _ h₁, up h₂, dg ▸ h₃, st ▸ h₄, h₅, h₆.trans (congrFun (tab_keeps t k h₂ h₃ h₄).symm _), h₇⟩⟩
  rw [dg] at h₃; rw [st] at h₄
  obtain ⟨l', hl⟩ : ∃ l', s.2.2.1.lists (i, d₁) = some l' := Option.ne_none_iff_exists'.1 fun c => by rw [(t.lists.empty _ c).1] at h₄; cases h₄
  obtain ⟨P₀, m, -⟩ := t.lists.lists i d₁ l' hl
  obtain ⟨P', hP⟩ := seat_of (Option.mem_def.1 m) i
  have h := at_iff.2 ⟨hl, hP⟩
  obtain ⟨rfl, rfl⟩ : l' = l ∧ P' = P := Prod.mk.inj (Option.some.inj ((up h).symm.trans h₂))
  obtain ⟨key', hk⟩ := Option.isSome_iff_exists.1 (t.blocks.pools _ _ m).2.1
  obtain rfl : key' = key := Option.some.inj ((gr.key _ hk).symm.trans h₁)
  exact ⟨key', i, d₁, l', P', n, z, y, hk, h, h₃, h₄, h₅, h₆.trans (congrFun (tab_keeps t k h h₃ h₄) _), h₇⟩
theorem next_same {v a x₀} {β β' : Books Γ} {e e' x r} (h : Next v a x₀ β e x r β' e') (hx : ¬ isScore x) (f : e'.Fine) : β'.stages = β.stages ∧ e'.digs = e.digs := by
  cases h <;> first | exact ⟨rfl, rfl⟩ | exact (hx trivial).elim | contradiction
end Ogive.Three.Proof.RowsStep
