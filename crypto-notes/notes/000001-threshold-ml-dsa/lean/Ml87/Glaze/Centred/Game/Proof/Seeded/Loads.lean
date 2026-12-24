import Ml87.Glaze.Centred.Game.Statement.Seeded
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Glaze.Centred.Game.Proof.Seeded.Loads` at the constants of ML-DSA-87.
/-! # Load reads the dealt key from the seeds, and the loss in numbers -/
noncomputable section
namespace Glaze.Game.Seeding
open Common hiding Vec
open Classical Function
open Finset hiding image
variable {ρ : Row} {α β ι : Type} {T : Tab (Ora₄.Ans (ρ := ρ))}

/-- `T'` keeps the values of `T`. -/
def Keeps (T T' : Tab (Ora₄.Ans (ρ := ρ))) : Prop := ∀ z v, T z = some v → T' z = some v
theorem keeps_run (p : Code₄ ρ α) {r} (hr : r ∈ (lawWith (ro Ora₄.law) p T).support) : Keeps T r.2 := fun z v e =>
  lawWith_inv (Inv := fun T => T z = some v) (fun x s h r hr => by
    obtain ⟨a, b⟩ := mem_ro _ hr
    rw [a]; by_cases c : z = x
    · subst c; rw [update_self, b v h]
    · rwa [update_of_ne c]) p e r hr
theorem holds_call (z : Ora₄ ρ) {r} (hr : r ∈ (lawWith (ro Ora₄.law) (ora₄ z) T).support) : r.2 z = some r.1 := by
  rw [ora₄, lawWith_call] at hr; rw [(mem_ro _ hr).1, update_self]
theorem holds_every [Fintype ι] {f : ι → Code₄ ρ β} (Q : ι → β → Tab (Ora₄.Ans (ρ := ρ)) → Prop)
    (mono : ∀ i b T T', Keeps T T' → Q i b T → Q i b T') (h : ∀ i T, ∀ r ∈ (lawWith (ro Ora₄.law) (f i) T).support, Q i r.1 r.2)
    {r} (hr : r ∈ (lawWith (ro Ora₄.law) (every f) T).support) (i : ι) : Q i (r.1 i) r.2 := by
  have all (n) (e : Fin n → ι) (T) : ∀ r ∈ (lawWith (ro Ora₄.law) (each n fun k => f (e k)) T).support, ∀ k, Q (e k) (r.1 k) r.2 := by
    induction n generalizing T with
    | zero => exact fun _ _ k => k.elim0
    | succ n ih =>
      intro r hr k
      obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      cases k using Fin.cases with
      | zero => have k := keeps_run _ hy; exact mono _ _ _ _ k (h _ _ x hx)
      | succ k => exact ih (fun k => e k.succ) _ y hy k
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  simpa using all _ _ T x hx (Fintype.equivFin ι i)
theorem read_every [Fintype ι] {f : ι → Code₄ ρ β} {v : ι → β} (h : ∀ i, lawWith (ro Ora₄.law) (f i) T = .pure (v i, T)) :
    lawWith (ro Ora₄.law) (every f) T = .pure (v, T) := by
  have all (n) (e : Fin n → ι) : lawWith (ro Ora₄.law) (each n fun k => f (e k)) T = .pure (fun k => v (e k), T) := by
    induction n with
    | zero => exact congrArg PMF.pure (Prod.ext (funext fun k => k.elim0) rfl)
    | succ n ih =>
      rw [each_succ, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih fun k => e k.succ, PMF.pure_bind]
      exact congrArg PMF.pure (Prod.ext (funext fun k => by cases k using Fin.cases <;> rfl) rfl)
  rw [every, lawWith_map, all, PMF.pure_map]
  exact congrArg PMF.pure (Prod.ext (funext fun i => by simp) rfl)
theorem read_call {z : Ora₄ ρ} {v} (h : T z = some v) : lawWith (ro Ora₄.law) (ora₄ z) T = .pure (v, T) := by
  rw [ora₄, lawWith_call, ro_some _ h]

/-- The table holds the key and the noise of group `G`, whose pieces sum to `t` and whose estimate is `e`. -/
def Group (s : PieceSet ρ → B32) (G : Finset (Party ρ)) (t e : Pair) (T : Tab (Ora₄.Ans (ρ := ρ))) : Prop :=
  if ρ.noise G = none then e = 0 else G ≠ ∅ → ∃ key ζ, T (.noiseKey G (common s G)) = some key ∧ T (.noise key G) = some ζ ∧ e = t + ζ
/-- The table holds all values of the deal `d` under the seeds `s`. -/
def Holds (d : Deal ρ) (s : PieceSet ρ → B32) (T : Tab (Ora₄.Ans (ρ := ρ))) : Prop :=
  (∀ U, T (.piece (s U) U) = some (d.piece U)) ∧ ∀ G, Group s G (∑ U with Disjoint U.1 G, d.piece U) (d.estimate G) T
theorem Group.mono {s G} {t e : Pair} {T T' : Tab (Ora₄.Ans (ρ := ρ))} (k : Keeps T T') (h : Group s G t e T) : Group s G t e T' := by
  unfold Group at *; split
  · next c => rwa [if_pos c] at h
  · next c => rw [if_neg c] at h; exact fun z => let ⟨key, ζ, a, b, c⟩ := h z; ⟨key, ζ, k _ _ a, k _ _ b, c⟩
theorem holds_group (x : Expanded ρ) (t : Pair) (G) (T : Tab Ora₄.Ans) : ∀ y ∈ (lawWith (ro Ora₄.law) (if ρ.noise G = none then pure 0 else do
      let key ← if G = ∅ then pure x.2.1 else ora₄ (.noiseKey G (common x.1 G))
      (t + ·) <$> ora₄ (.noise key G)) T).support, Group x.1 G t y.1 y.2 := by
  intro y hy
  unfold Group; split
  · next c => simp only [if_pos c, mem_lawWith_pure] at hy; rw [hy]
  · next c =>
    intro z
    simp only [if_neg c, if_neg z, mem_lawWith_seq, mem_lawWith_map] at hy
    obtain ⟨k, hk, ζ, hζ, rfl⟩ := hy
    have a := keeps_run _ hζ _ _ (holds_call _ hk)
    have b := holds_call _ hζ
    exact ⟨k.1, ζ.1, a, b, rfl⟩
theorem holds_groups (x : Expanded ρ) (t : Finset (Party ρ) → Pair) {e} (he : e ∈ (lawWith (ro Ora₄.law) (every fun G =>
    if ρ.noise G = none then pure 0 else do
      let key ← if G = ∅ then pure x.2.1 else ora₄ (.noiseKey G (common x.1 G))
      (t G + ·) <$> ora₄ (.noise key G)) T).support) : ∀ G, Group x.1 G (t G) (e.1 G) e.2 := by
  have group := fun G => holds_group x (t G) G
  exact holds_every (fun G v T => Group x.1 G (t G) v T) (fun _ _ _ _ k h => h.mono k) group he
theorem holds_dealing {r} (hr : r ∈ (lawWith (ro Ora₄.law) (dealing ρ false) T).support) : Holds r.1.1 r.1.2.1 r.2 := by
  simp only [dealing, Bool.false_eq_true, if_false, mem_lawWith_seq, mem_lawWith_pure] at hr
  obtain ⟨m, -, x, -, s, hs, e, he, rfl⟩ := hr
  have k := keeps_run _ he
  have one (U T r) := holds_call (T := T) (r := r) (.piece (x.1.1 U) U)
  have a := holds_every (fun U v T => T (.piece (x.1.1 U) U) = some v) (fun _ _ _ _ k => k _ _) one hs
  have b := holds_groups (T := s.2) x.1 (fun G : Finset (Party ρ) => ∑ U with Disjoint U.1 G, s.1 U) (e := e)
  have c := b he
  exact ⟨fun U => k _ _ (a U), c⟩
theorem Holds.load {d : Deal ρ} {s} (h : Holds d s T) (i : Party ρ) :
    lawWith (ro Ora₄.law) (load i (common s {i}) (d.estimate ∅)) T = .pure (d.heldBy i, T) := by
  rw [Game.load, lawWith_seq, read_every (v := (d.heldBy i).piece) fun U => ?_, PMF.pure_bind, lawWith_seq,
    read_every (v := (d.heldBy i).estimate) fun G => ?_, PMF.pure_bind]
  · rfl
  · by_cases z : G = ∅
    · simp only [Deal.heldBy, z, or_true, if_true]; rfl
    have g := h.2 G
    by_cases m : i ∈ G
    swap
    · simp only [Deal.heldBy, z, m, or_self, if_false, not_false_eq_true, true_or, if_true]; rfl
    by_cases c : ρ.noise G = none
    · rw [Group, if_pos c] at g
      simp only [Deal.heldBy, z, m, c, g, or_true, if_true, if_false, ite_self]; rfl
    rw [Group, if_neg c] at g
    obtain ⟨key, ζ, a, b, e⟩ := g z
    have out (U : PieceSet ρ) (o : Disjoint U.1 G) : i ∉ U.1 := fun c => disjoint_left.1 o c m
    rw [if_neg z, if_neg (by simp [m, c]), show (fun U => if Disjoint U.1 G then common s {i} U else none) = common s G from
      funext fun U => by unfold common; split; exacts [if_pos (by simpa using out U ‹_›), rfl],
      lawWith_seq, read_call a, PMF.pure_bind, lawWith_map, read_call b, PMF.pure_map]
    simp only [Deal.heldBy, m, true_or, if_true, e]
    rw [sum_congr rfl fun U o => if_neg (out U (mem_filter.1 o).2)]
  · by_cases c : i ∈ U.1
    · simp only [common, Deal.heldBy, disjoint_singleton_right, c, not_true, if_false, if_true]; rfl
    · simp only [common, Deal.heldBy, disjoint_singleton_right, c, not_false_eq_true, if_false, if_true]; exact read_call (h.1 U)
theorem holds_first {p : Code₄ ρ α} {P : α → Prop} {Q : α → Tab (Ora₄.Ans (ρ := ρ)) → Prop}
    (h : ∀ T, ∀ r ∈ (lawWith (ro Ora₄.law) p T).support, Q r.1 r.2) (D : ℕ) :
    ∀ y ∈ (lawWith (ro Ora₄.law) (firstSome ((fun r => if P r then some r else none) <$> p) D) T).support, ∀ x ∈ y.1, Q x y.2 := by
  induction D generalizing T with
  | zero => intro y hy x hx; rw [mem_lawWith_pure.1 hy] at hx; cases hx
  | succ D ih =>
    intro y hy
    simp only [firstSome_succ, mem_lawWith_seq, mem_lawWith_map] at hy
    obtain ⟨_, ⟨a, ha, rfl⟩, hy⟩ := hy
    by_cases c : P a.1
    · simp only [if_pos c, Option.elim_some] at hy
      rw [mem_lawWith_pure.1 hy]; rintro _ ⟨⟩; exact h _ a ha
    · simp only [if_neg c, Option.elim_none] at hy
      exact ih y hy
theorem of_random {p : Code₄ ρ α} {a : α} (h : a ∈ ((Env.random Ora₄.law).law p).support) :
    ∃ T, (a, T) ∈ (lawWith (ro Ora₄.law) p fun _ => none).support := by
  rw [Env.law_random, lazy_eq_lawWith, PMF.mem_support_map_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r.2, hr⟩
theorem loads : Loads := by
  intro Γ D i r hr ne
  obtain ⟨T, hr⟩ := of_random hr
  simp only [setup₄, mem_lawWith_seq, mem_lawWith_pure, Prod.mk.injEq] at hr
  obtain ⟨_, ⟨y, hy, A, hA, rfl⟩, d, hd, rfl, -⟩ := hr
  rcases e : y.1 with _ | x
  · refine (ne ?_).elim
    simp only [e, Option.getD_none, Deal.secret, Pi.zero_apply, sum_const_zero, sub_zero]
    simpa using image_sub A.1 0 0
  · have h := holds_first (Q := fun x T => Holds x.1 x.2.1 T) (fun _ _ => holds_dealing) D y hy x e
    have k := keeps_run _ hA
    have := Holds.load ⟨fun U => k _ _ (h.1 U), fun G => (h.2 G).mono k⟩ i
    simp only [e, Option.getD_some, handed, Bool.false_eq_true, if_false] at hd ⊢
    rw [this, PMF.mem_support_pure_iff] at hd
    rw [hd]; rfl
theorem seedFigure : SeedFigure := by
  intro n N hN r₁ r₂
  have a : (1 - 1 / n.R) ^ 256 ≤ (2⁻¹ : ℝ) ^ 256 := pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one (by linarith)]; exact r₁)
    (by have := one_div_le_one_div_of_le (by linarith) r₂; linarith) _
  have b : (2 : ℝ) ^ (N + 2) ≤ 2 ^ 27 := pow_le_pow_right₀ one_le_two (by omega)
  have c (x : ℝ) (e : n.R * (n.q + (256 : ℕ) * 2 ^ (N + 2)) + 1 ≤ n.R * (n.q * x)) : seedLoss n 256 N ≤ n.R * (n.q * x) / 2 ^ 256 :=
    calc seedLoss n 256 N ≤ (n.R * (n.q + (256 : ℕ) * 2 ^ (N + 2)) + 1) / 2 ^ 256 := by rw [seedLoss, add_div, one_div (2 ^ 256), ← inv_pow]; gcongr
      _ ≤ _ := by gcongr
  refine ⟨fun hq => (c (2 ^ 10) ?_).trans_eq (by ring), fun hq => (c (2 ^ 8) ?_).trans_eq (by ring)⟩
  · have : (2 : ℝ) ^ 26 ≤ n.q := by exact_mod_cast hq
    push_cast; nlinarith
  · have : (2 : ℝ) ^ 28 ≤ n.q := by exact_mod_cast hq
    push_cast; nlinarith

end Glaze.Game.Seeding
