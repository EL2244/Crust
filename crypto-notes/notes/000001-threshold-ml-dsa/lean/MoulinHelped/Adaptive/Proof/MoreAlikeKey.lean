import MoulinHelped.Adaptive.Proof.MoreLagDefs
/-! # The steps of one key of the ideal signer, quiet or on the bare key -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call fixed_sample)
variable {G : Setup} {g : Oracles} {l l' l₁ l₁' : List KeyState} {τ : Calls} {S Sp : ℕ → Fin 4 → Prop} {α : Type}

/-! ## One key -/
theorem lookup_map {β γ : Type} (L : List (ℕ × β)) (F : ℕ × β → γ) (no : ℕ) :
    (L.map fun b => (b.1, F b)).lookup no = (L.lookup no).map fun v => F (no, v) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    obtain ⟨n, v⟩ := b
    by_cases e : no = n
    · subst e; simp
    · simp [List.lookup_cons, beq_false_of_ne e, ih]
theorem get_bare (k : KeyState) (b : ℕ) (i : Fin 4) : (bareKey k).tries.get b i = (k.tries.get b i).map fun T => { T with stage := .made } := by
  simp only [Attempts.get, bareKey, lookup_map]
  cases k.tries.blocks.lookup b <;> rfl
theorem get_of_mem {t : Attempts} {b : ℕ × (Fin 4 → Attempt)} (h : b ∈ t.blocks) (i : Fin 4) : ∃ T, t.get b.1 i = some T := by
  have : (t.blocks.lookup b.1).isSome := List.lookup_isSome_iff.2 ⟨b, h, beq_self_eq_true _⟩
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 this
  exact ⟨v i, by rw [Attempts.get, e]; rfl⟩
theorem bare_staged {k : KeyState} {b : ℕ} {i : Fin 4} {T : Attempt} (h : k.tries.get b i = some T) (x : Moulin.Proof.Box.Stage) (mus : List Bytes) :
    bareKey { k with tries := { k.tries.put b i { T with stage := x } with mus := mus } } = bareKey k := by
  have get (b' i') : Attempts.get { k.tries.put b i { T with stage := x } with mus := mus } b' i' =
      if b' = b ∧ i' = i then some { T with stage := x } else k.tries.get b' i' := by
    have := @tries_get_put ⟨fun _ => False⟩ k.tries b b' i i' { T with stage := x }
    rw [h] at this; exact this
  simp only [bareKey, get]
  congr 2
  simp only [Attempts.put, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  have one : (if c.1 = b then (b, update c.2 i { T with stage := x }) else c).1 = c.1 := by split_ifs with e; exacts [e.symm, rfl]
  simp only [Function.comp, one]
  congr 1; funext i'
  obtain ⟨T', hT'⟩ := get_of_mem hc i'
  by_cases e : c.1 = b ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e
    simp only [and_self, if_true, h, Option.getD_some]
  · simp only [if_neg e, hT', Option.getD_some]
/-- A call on an attempt reads the attempt and the number of spent attempts alone. -/
theorem use_quiet {r : Row} {s : Pair} {pk : PK} {u : IdealSigner.Use} {b m : ℕ} {i : Fin 4} (e : spot u = some (b, i, m)) (o : Option Attempt) (n : ℕ) :
    ∃ res : Option (u.Value × Attempt × List Bytes), (∀ y ∈ res, ∃ T x, o = some T ∧ y.2.1 = { T with stage := x }) ∧
      ∀ t : Attempts, t.get b i = o → t.mus.length = n → fixed g (IdealSigner.use G.caps (fun y => call (Ora.h y)) r s pk u t) =
        PMF.pure (res.map fun y => (y.1, { t.put b i y.2.1 with mus := y.2.2 ++ t.mus })) := by
  rcases o with _ | ⟨x, gn, gr, a, d, y, st⟩
  · refine ⟨none, nofun, fun t hT _ => ?_⟩
    cases u <;> simp only [spot, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
      simp only [IdealSigner.use, hT, fixed_pure] <;> rfl
  cases u <;> simp only [spot, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e
  · rename_i msg W
    cases st
    case made =>
      by_cases room : n < G.caps.opens
      · let mu := Up.Table.mu g pk msg; let w := Common.image pk.A y
        refine ⟨some (w, ⟨x, gn, gr, a, d, y, .opened mu w (Up.Table.pick g r pk.A mu (enc' 14 (w + W)))⟩, [mu]),
          fun _ h => by cases h; exact ⟨_, _, rfl, rfl⟩, fun t hT hn => ?_⟩
        simp only [IdealSigner.use, hT, hn, room, if_true, fixed_bind]
        rw [show fixed g (digest (fun y => call (Ora.h y)) pk msg) = PMF.pure mu from rfl, PMF.pure_bind,
          show fixed g (pickOffset r (fun y => call (Ora.h y)) pk.A _ _) = _ from Up.fixed_steer g _ _ _ _, PMF.pure_bind, fixed_pure]
        rfl
      · exact ⟨none, nofun, fun t hT hn => by simp only [IdealSigner.use, hT, hn, room, if_false, fixed_pure]; rfl⟩
    all_goals exact ⟨none, nofun, fun t hT hn => by simp only [IdealSigner.use, hT, fixed_pure]; rfl⟩
  · rename_i c
    cases st
    case opened mu w p =>
      exact ⟨some (_, ⟨x, gn, gr, a, d, y, .gated mu w p c (logRatio r x s c + gn + gr)⟩, []), fun _ h => by cases h; exact ⟨_, _, rfl, rfl⟩,
        fun t hT hn => by simp only [IdealSigner.use, hT, fixed_pure]; rfl⟩
    all_goals exact ⟨none, nofun, fun t hT hn => by simp only [IdealSigner.use, hT, fixed_pure]; rfl⟩
  · cases st
    case gated mu w p c v =>
      cases p with
      | none => exact ⟨none, nofun, fun t hT hn => by simp only [IdealSigner.use, hT, fixed_pure]; rfl⟩
      | some p =>
        by_cases e : p.c = c
        · exact ⟨some (_, ⟨x, gn, gr, a, d, y, .done⟩, []), fun _ h => by cases h; exact ⟨_, _, rfl, rfl⟩,
            fun t hT hn => by simp only [IdealSigner.use, hT, fixed_pure, if_pos e]; rfl⟩
        · exact ⟨none, nofun, fun t hT hn => by simp only [IdealSigner.use, hT, fixed_pure, if_neg e]; rfl⟩
    all_goals exact ⟨none, nofun, fun t hT hn => by simp only [IdealSigner.use, hT, fixed_pure]; rfl⟩
/-- The steps that do not act on attempts leave them as they are. -/
theorem step_tries {x : IdealSigner.Step} (ne : ∀ u, x ≠ .use u) (k : KeyState) (t : Attempts) :
    IdealSigner.step G.caps x { k with tries := t } = Option.map (fun r => (r.1, { r.2 with tries := t })) <$> IdealSigner.step G.caps x k := by
  cases x
  case use u => exact absurd rfl (ne u)
  case mask =>
    simp only [IdealSigner.step]
    split_ifs <;> rfl
  case seed =>
    simp only [IdealSigner.step]
    split <;> rfl
  case sums =>
    simp only [IdealSigner.step]
    split <;> rfl
  case publish =>
    simp only [IdealSigner.step]
    split <;> rfl
/-- The key after a step on its bare form k₁, with the stages and μ of k. -/
def restore (k k₁ : KeyState) : KeyState := { k₁ with tries := ⟨k.tries.blocks ++ k₁.tries.blocks.drop k.tries.blocks.length, k.tries.mus⟩ }
theorem bare_length (k : KeyState) : (bareKey k).tries.blocks.length = k.tries.blocks.length := List.length_map _
theorem bare_lookup (k : KeyState) (b : ℕ) : (bareKey k).tries.blocks.lookup b = none ↔ k.tries.blocks.lookup b = none := by
  simp only [bareKey, lookup_map, Option.map_eq_none_iff]
theorem step_loud {x : IdealSigner.Step} (loud : ∀ u, x = .use u → spot u = none) (k : KeyState) :
    fixed g (IdealSigner.step G.caps x k) = (fixed g (IdealSigner.step G.caps x (bareKey k))).map (Option.map fun r => (r.1, restore k r.2)) ∧
    ∀ r, some r ∈ (fixed g (IdealSigner.step G.caps x (bareKey k))).support → bareKey (restore k r.2) = r.2 := by
  by_cases ne : ∀ u, x ≠ .use u
  · have e := step_tries (G := G) ne k (bareKey k).tries
    change IdealSigner.step G.caps x (bareKey k) = _ at e
    have e' := step_tries (G := G) ne k k.tries
    change IdealSigner.step G.caps x k = _ at e'
    have back (r : KeyState) : restore k { r with tries := (bareKey k).tries } = { r with tries := k.tries } := by
      simp only [restore, ← bare_length k, List.drop_length, List.append_nil]
    refine ⟨?_, fun r m => ?_⟩
    · rw [e, fixed_map, PMF.map_comp]
      conv_lhs => rw [e', fixed_map]
      congr 1; funext o; cases o
      · rfl
      · simp only [Function.comp, Option.map_some, back]
    · rw [e, fixed_map, PMF.mem_support_map_iff] at m
      obtain ⟨o, -, m⟩ := m
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 m
      rw [back]; rfl
  obtain ⟨u, rfl⟩ : ∃ u, x = .use u := by simpa using ne
  cases u
  case block no a =>
    simp only [IdealSigner.step, show (bareKey k).live = k.live from rfl]
    rcases hl : k.live with _ | ⟨pk, T⟩
    · exact ⟨by simp only [fixed_pure, PMF.pure_map]; rfl, fun r m => by simp [fixed_pure] at m⟩
    simp only [IdealSigner.use, bare_lookup, bare_length]
    split_ifs with c
    swap
    · exact ⟨by simp only [map_pure, fixed_pure, PMF.pure_map]; rfl, fun r m => by simp [fixed_pure] at m⟩
    simp only [fixed_map, fixed_bind, fixed_pure, PMF.map_bind, PMF.pure_map, Option.map_some]
    refine ⟨?_, fun r m => ?_⟩
    · simp only [restore, ← bare_length k, List.drop_left]
      rfl
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at m
      obtain ⟨u, -, d, -, rfl⟩ := m
      simp only [restore, ← bare_length k, List.drop_left]
      simp only [bareKey, List.map_append, List.map_cons, List.map_nil, Attempts.get, List.lookup_append, c.1, List.lookup_cons_self, Option.none_or,
        Option.map_some, Option.getD_some]
      congr 3
      refine List.map_congr_left fun b hb => ?_
      obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨b, hb, beq_self_eq_true _⟩)
      simp only [e, Option.some_or]
  all_goals cases loud _ rfl
theorem step_quiet {u : IdealSigner.Use} {b m : ℕ} {i : Fin 4} (e : spot u = some (b, i, m)) (k : KeyState) :
    ∃ res : Option (u.Value × Attempt × List Bytes), (∀ y ∈ res, ∃ T x, k.tries.get b i = some T ∧ y.2.1 = { T with stage := x }) ∧
      ∀ mus : List Bytes, mus.length = k.tries.mus.length → fixed g (IdealSigner.step G.caps (.use u) { k with tries := ⟨k.tries.blocks, mus⟩ }) =
        PMF.pure (res.map fun y => (y.1, { k with tries := { k.tries.put b i y.2.1 with mus := y.2.2 ++ mus } })) := by
  rcases hl : k.live with _ | ⟨pk, T⟩
  · exact ⟨none, nofun, fun mus _ => by simp only [IdealSigner.step, fixed_pure]; rfl⟩
  obtain ⟨res, h, run⟩ := use_quiet (G := G) (g := g) (r := k.cls.row) (s := k.s) (pk := pk) e (k.tries.get b i) k.tries.mus.length
  refine ⟨res, h, fun mus len => ?_⟩
  simp only [IdealSigner.step, fixed_map, run ⟨k.tries.blocks, mus⟩ rfl len, PMF.pure_map, Option.map_map]
  rfl
end MoulinHelped.Adaptive.More
