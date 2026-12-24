import ExactSeeds.Specified.Proof.LateShape
/-! Known streams under labels of other steps may be read from the pages as they stood when the keys were named. -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Proof.Later
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Proof SeedEngine.Specified.Streaming
open SeedEngine.Proof.Pages (dom card_update filled)
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β : Type} (U : G.KeyName → S.Other → G.Dg → Prop)

/-- A read of pages stands under a name in D. -/
def Fair (D : Set G.Dg) : S.Act → Prop
  | .read a x => (S.reach (.inr x)).keys ≠ 0 → ∃ rid ∈ D, U a x rid
  | _ => True
/-- On each path pages are read under names in D or names that starts have given since, and the result meets P. -/
def Named : S.Holder α → Set G.Dg → (α → Set G.Dg → Prop) → Prop
  | .ret a, D, P => P a D
  | .draw _ f, D, P => ∀ b, Named (f b) D P
  | .ask c f, D, P => Fair U D c ∧ ∀ a, Named (f a) (grow D c a) P

namespace Named
variable {U} {p : S.Holder α} {D : Set G.Dg} {P P' : α → Set G.Dg → Prop}
theorem mono (h : Named U p D P) (i : ∀ a D', D ⊆ D' → P a D' → P' a D') : Named U p D P' := by
  induction p generalizing D with
  | ret a => exact i _ _ Set.Subset.rfl h
  | draw d k ih => exact fun b => ih b (h b) i
  | ask x k ih => exact ⟨h.1, fun a => ih a (h.2 a) fun b D' e => i b D' ((subset_grow D x a).trans e)⟩
theorem bind {f : α → S.Holder β} {P' : β → Set G.Dg → Prop} (h : Named U p D P)
    (hf : ∀ a D', D ⊆ D' → P a D' → Named U (f a) D' P') : Named U (p >>= f) D P' := by
  induction p generalizing D with
  | ret a => exact hf _ _ Set.Subset.rfl h
  | draw d k ih => exact fun b => ih b (h b) hf
  | ask x k ih => exact ⟨h.1, fun a => ih a (h.2 a) fun b D' e => hf b D' ((subset_grow D x a).trans e)⟩
theorem map {f : α → β} {P' : β → Set G.Dg → Prop} (h : Named U p D P) (hf : ∀ a D', D ⊆ D' → P a D' → P' (f a) D') :
    Named U (f <$> p) D P' := h.bind hf
theorem Fair.mono {D D' : Set G.Dg} (e : D ⊆ D') {c : S.Act} (h : Fair U D c) : Fair U D' c := by
  cases c <;> first | trivial | exact fun k => let ⟨r, a, b⟩ := h k; ⟨r, e a, b⟩
/-- A program whose calls are fair for the names at its start. -/
theorem of_leaves {E : α → Prop} (h : p.Calls (fun c => ¬ Fair U D c) 0) (l : Common.Leaves E p) {D' : Set G.Dg} (e : D ⊆ D') :
    Named U p D' fun a D'' => E a ∧ D' ⊆ D'' := by
  induction p generalizing D' with
  | ret a => exact ⟨l, Set.Subset.rfl⟩
  | draw d k ih => exact fun b => ih b (h b) (l b) e
  | ask x k ih =>
    have f : Fair U D x := by simpa using h.1
    exact ⟨Fair.mono e f, fun a => (ih a ((h.2 a).mono (Nat.sub_le ..)) (l a) (e.trans (subset_grow _ x a))).mono
      fun _ _ _ q => ⟨q.1, (subset_grow _ x a).trans q.2⟩⟩
theorem and_leaves {E : α → Prop} (h : Named U p D P) (l : Common.Leaves E p) : Named U p D fun a D' => P a D' ∧ E a := by
  induction p generalizing D with
  | ret a => exact ⟨h, l⟩
  | draw d k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih => exact ⟨h.1, fun a => ih a (h.2 a) (l a)⟩
/-- A host that keeps an invariant. -/
theorem serve {Q σ : Type} {R : Q → Type} {k : (c : Q) → σ → S.Holder (R c × σ)} {Inv : Set G.Dg → σ → Prop}
    (hk : ∀ c s D, Inv D s → Named U (k c s) D fun r D' => Inv D' r.2) (q : Prog Q R α) {s : σ} (i : Inv D s) :
    Named U (q.serve k s) D fun _ _ => True := by
  induction q generalizing s D with
  | ret a => trivial
  | draw d f ih => exact fun b => ih b i
  | ask x f ih => exact (hk x s D i).bind fun r _ _ j => ih r.1 j
end Named

variable (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn) (g : S.long.Streams)
variable (S) in
/-- The state of layer and parties, the table of the plain hash, and the keys of first coins that were asked. -/
abbrev State := ((Notes S × G.Real) × Tab (Hash.Ans G)) × (G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg))
/-- The host with keys of first coins drawn when they are asked. -/
def host (now : Bool) : (c : S.Act) → State S → PMF (c.Ans × State S) :=
  hopsLazy point fun d => under (ro (Hash.law G)) (comp X I C F g now d)
/-- The names so far stand in the table, and the tables leave room for n calls among N. -/
def Room (N n : ℕ) (D : Set G.Dg) (u : State S) : Prop := D ⊆ hopsNames u.1.2 ∧ #(hopsNames u.1.2) + n ≤ N ∧ #(dom u.2) + n ≤ N
/-- The potential of a state. -/
def worth (L N n : ℕ) (u : State S) : ℝ≥0∞ := pot F U (each Y L N) n u.1.1.1.2.1.1 u.1.1.1.2.2 u.1.2 u.2

variable {U X I C F g} {most w N n : ℕ} {D : Set G.Dg}

attribute [-instance] instDecidableEqProd in
/-- One call from a state that is not bad. -/
theorem step (hm : Few U most w) (c : S.Act) (u : State S) (good : ¬ Bad F U u.1.1.1.2.1.1 u.1.1.1.2.2 u.1.2 u.2)
    (room : Room N n D u) (hn : (marked c).toNat ≤ n) (ht : typed c = false) (ok : Fair U D c) :
    host X I C F g true c u = host X I C F g false c u ∧
    mean (host X I C F g false c u) (fun r => worth U F (most * w) N (n - (marked c).toNat) r.2) ≤ worth U F (most * w) N n u ∧
    ∀ r ∈ (host X I C F g false c u).support, Room N (n - (marked c).toNat) (grow D c r.1) r.2 := by
  obtain ⟨⟨s, T⟩, Td⟩ := u
  obtain ⟨sub, names, asked⟩ := room
  dsimp only at good sub names asked
  cases hc : point c with
  | some i =>
    obtain ⟨w', gr, e, he, se⟩ := shape_point X I C F g hc ht s
    have hst (now : Bool) : host X I C F g now c ((s, T), Td) = ((Td i).elim (unif _) PMF.pure).bind fun κ =>
        (ro (Hash.law G) (.coin i.1 false i.2) T).map fun r => ((e κ r.1).1, ((e κ r.1).2, r.2), update Td i (some κ)) := by
      simp only [host, hopsLazy, hc, under, he, lawWith_map, lawWith_call, PMF.map_comp]
      rfl
    rw [w'] at hn ⊢
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hn)
    rw [hst, hst]
    refine ⟨rfl, ?_, fun r hr => ?_⟩
    · simp only [mean_bind, mean_map, worth, (se _ _).1, (se _ _).2, Bool.toNat_true, Nat.add_sub_cancel]
      cases hi : Td i with
      | none => exact pot_point hm good hi names asked
      | some κ =>
        obtain ⟨a, t, l⟩ := (by_contra fun c => good (.inl c) : hopsLaid s.1.2.1.1 T Td) i κ hi
        simp only [Option.elim_some, mean_pure, ro_some _ t, l]
        rw [← hi, update_eq_self]
        exact pot_mono (Nat.le_succ m)
    · obtain ⟨κ, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have a := hops_names_card hy (w := 0) nofun
      have b := card_update Td i κ
      refine ⟨?_, ?_, ?_⟩ <;> dsimp only
      · rw [gr, hops_names_step hy]; exact sub
      all_goals simp only [Bool.toNat_true, Nat.add_sub_cancel]; omega
  | none =>
    have hst (now : Bool) : host X I C F g now c ((s, T), Td) =
        (lawWith (ro (Hash.law G)) (comp X I C F g now (Classical.arbitrary _) c s) T).map fun r => (r.1.1, (r.1.2, r.2), Td) := by
      simp only [host, hopsLazy, hc, under, PMF.map_comp]
      rfl
    rw [hst, hst]
    rcases shape_other X I C F g hc ht s with ⟨p, he, cnt, se, gr⟩ | ⟨k, rfl⟩ | ⟨a, x, rfl⟩
    · simp only [he]
      refine ⟨trivial, ?_, fun r hr => ?_⟩
      · rw [mean_map]
        refine le_trans (mean_mono _ fun r hr => ?_) (pot_prog cnt hn)
        have a := lawWith_leaves se T r hr
        simp only [worth, a.1, a.2, le_refl]
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        have a := (names_prog cnt y hy).2
        exact ⟨gr D T sub y hy, by dsimp only; omega, by dsimp only; omega⟩
    · simp only [comp, lay, layer, serve_map, serve_call, engine, map_pure, lawWith_pure, PMF.pure_map, mean_pure,
        PMF.mem_support_pure_iff]
      exact ⟨trivial, pot_fix good k, fun r hr => hr ▸ ⟨sub, names, asked⟩⟩
    · simp only [comp, lay, serve_pure, map_pure, lawWith_pure, PMF.pure_map, mean_pure, PMF.mem_support_pure_iff]
      refine ⟨?_, le_rfl, fun r hr => hr ▸ ⟨sub, names, asked⟩⟩
      obtain ⟨⟨s₁, s₂, _ | k⟩, e⟩ := s
      · rfl
      · simp only [Option.elim_some, if_true, Bool.false_eq_true, if_false, Option.map_some, Option.getD_some]
        rw [read_same C g good fun q => let ⟨rid, m, v⟩ := ok q; ⟨rid, sub m, v⟩]

theorem run (hm : Few U most w) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) {p : S.Holder α} (hn : p.Calls marked n) (ht : p.Calls typed 0)
    {P} (named : Named U p D P) {u : State S} (room : Room N n D u) :
    mean (lawWith (host X I C F g true) p u) (fun r => φ r.1) ≤
      mean (lawWith (host X I C F g false) p u) (fun r => φ r.1) + worth U F (most * w) N n u := by
  induction p generalizing n D u with
  | ret a => exact le_self_add
  | draw l f ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hn b) (ht b) (named b) room
  | ask c f ih =>
    by_cases good : Bad F U u.1.1.1.2.1.1 u.1.1.1.2.2 u.1.2 u.2
    · exact (mean_le_one _ fun _ => hφ _).trans (le_add_left (le_add_right (le_add_right (ind_pos good).ge)))
    obtain ⟨same, pt, next⟩ := step (X := X) (I := I) (C := C) (g := g) hm c u good room hn.1 (by simpa using ht.1) named.1
    simp only [lawWith, mean_bind]
    rw [same]
    refine (mean_mono _ fun r hr => ih r.1 (hn.2 r.1) ((ht.2 r.1).mono (Nat.sub_le ..)) (named.2 r.1) (next r hr)).trans ?_
    rw [mean_add]
    exact add_le_add_right pt _

variable (X I C F) in
/-- The plain engine behind this layer. -/
def world (now : Bool) (A : S.Holder Prop) : ℝ≥0∞ := mean (unif (Lots Y × S.long.Streams)) fun x =>
  (real X).law (Prod.fst <$> A.serve (lay X I C F x.2 now x.1.1)
    ((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (x.1.2, fun _ => none), none)) True

theorem world_eq (now : Bool) (A : S.Holder Prop) : world X I C F now A =
    mean (unif Y.Book) fun τ => mean (unif S.long.Streams) fun g => mean (unif G.Table) fun t =>
      mean (lawWith (host X I C F g now) A (((((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (τ, fun _ => none), none), .first t),
        fun _ => none), fun _ => none)) fun r => ind r.1 := by
  simp only [world, mean_unif_prod]
  rw [mean_comm]
  refine mean_congr _ fun τ _ => ?_
  rw [mean_comm]
  refine mean_congr _ fun g _ => ?_
  have one (d) : (real X).law (Prod.fst <$> A.serve (lay X I C F g now d)
      ((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (τ, fun _ => none), none)) True = mean (unif G.Table) fun t =>
      mean (lawWith (under (ro (Hash.law G)) (comp X I C F g now d)) A
        ((((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (τ, fun _ => none), none), .first t), fun _ => none)) fun r => ind r.1 := by
    refine (Env.law_true _ _).trans ((mean_bind _ _ _).trans (mean_congr _ fun t _ => ?_))
    refine (mean_map ..).trans ((mean_pure ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)))
    have a := lawWith_abs (h := under (under (ro (Hash.law G)) (engine X)) (lay X I C F g now d))
      (h' := under (ro (Hash.law G)) (comp X I C F g now d)) (fun u => ((u.1, u.2.1), u.2.2)) (fun c u => by
        simp only [under, comp, lawWith_map, lawWith_serve, PMF.map_comp]
        rfl) A (((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (τ, fun _ => none), none), .first t, fun _ => none)
    exact ((congrArg (mean · fun r => ind r.1) a).symm.trans (mean_map ..)).symm
  simp only [one]
  rw [mean_comm]
  refine mean_congr _ fun t _ => hopsLazy_eq (h := fun d => under (ro (Hash.law G)) (comp X I C F g now d))
    (fun c s d d' e => ?_) ind A _ fun _ => none
  unfold under
  rw [comp_local X I C F g now c s.1 d d' e]

/-- The two worlds lie near. -/
theorem near (hm : Few U most w) {A : S.Holder Prop} (hn : A.Calls marked N) (ht : A.Calls typed 0) {P} (named : Named U A ∅ P) :
    world X I C F true A ≤ world X I C F false A + .ofReal ((((Y.first.keys + most * w) * N : ℕ) : ℝ) ^ 2 / Fintype.card G.Dg) := by
  rw [world_eq, world_eq, ← mean_add_const]
  refine mean_mono _ fun τ _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun g _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun t _ => (run (N := N) hm ind_le_one hn ht named ⟨Set.empty_subset _, by simp [hopsNames], by simp [dom]⟩).trans
    (add_le_add_right ?_ _)
  have none : hopsMoved τ (none : Option (S.short.Named × Y.Book)) = ∅ := by simp [hopsMoved]
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  simp only [worth, pot, none, sum_empty, mul_zero, add_zero]
  rw [ind_neg fun c => c.elim (fun c => c nofun) fun ⟨_, _, _, a, _⟩ => notMem_empty _ (none ▸ a), zero_add,
    ENNReal.ofReal_div_of_pos d, ← Nat.cast_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, each,
    ← mul_assoc, ← Nat.cast_mul]
  gcongr
  calc _ = Y.first.keys * ((Y.first.keys + most * w) * N * N) := by ring
    _ ≤ (Y.first.keys + most * w) * ((Y.first.keys + most * w) * N * N) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ = _ := by ring

theorem behind_eq (A : S.Holder Prop) : behind X I C F (real X) A True = world X I C F true A := by
  rw [world, mean_unif_prod]
  simp only [lay_true]
  exact (PMF.bind_apply _ _ _).trans (congrArg (mean (unif (Lots Y))) (funext fun ω => PMF.bind_apply _ _ _))
end ExactSeeds.Joined.Specified.Proof.Later
