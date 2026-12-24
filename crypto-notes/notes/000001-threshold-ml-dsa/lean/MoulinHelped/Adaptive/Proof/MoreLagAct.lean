import MoulinHelped.Adaptive.Proof.MoreLagDefs
/-! # One call on an attempt, as a function -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {l l' l₁ l₁' : List KeyState} {τ : Calls} {S Sp : ℕ → Fin 4 → Prop} {α : Type}
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call fixed_sample)
variable {key b m : ℕ} {i : Fin 4} {u : IdealSigner.Use} {y : Try} {x : Box.Stage} {mu : Option Bytes}

variable (g) in
/-- What a call gives on an attempt: the reply, the next stage, and the μ that it spends. -/
def act : (u : IdealSigner.Use) → Try → Option (u.Value × Box.Stage × Option Bytes)
  | .commit _ _ m W, y => match y.2.2.2.stage with
    | .made => let w := Common.image y.2.2.1.A y.2.2.2.y; let mu := Up.Table.mu g y.2.2.1 m
      some (w, .opened mu w (Up.Table.pick g y.1 y.2.2.1.A mu (enc' 14 (w + W))), some mu)
    | _ => none
  | .test _ _ c, y => match y.2.2.2.stage with
    | .opened mu w p => let v : Moulin.Fp := logRatio y.1 y.2.2.2.x y.2.1 c + y.2.2.2.gn + y.2.2.2.gr; some (v, .gated mu w p c v, none)
    | _ => none
  | .release .., y => match y.2.2.2.stage with
    | .gated _ _ (some p) c v => if p.c = c then
        some (if Accepts y.1 v y.2.2.2.gr then some (modq (y.2.2.2.y.1 + scale c y.2.1.1)) else none, .done, none) else none
    | _ => none
  | .block .., _ => none
/-- The key after it. -/
def putKey (b : ℕ) (i : Fin 4) (x : Box.Stage) (mu : Option Bytes) (k : KeyState) : KeyState := (k.tries.get b i).elim k fun T =>
  { k with tries := ⟨(k.tries.put b i { T with stage := x }).blocks, mu.toList ++ k.tries.mus⟩ }
/-- The state after it. -/
def putAt (l : List KeyState) (key b : ℕ) (i : Fin 4) (x : Box.Stage) (mu : Option Bytes) : List KeyState := l.modify key (putKey b i x mu)
/-- The call commits an attempt. -/
def Commits : IdealSigner.Use → Prop | .commit .. => True | _ => False
variable (G) in
/-- The cap on attempts refuses the call. -/
def Full (l : List KeyState) (key : ℕ) (u : IdealSigner.Use) : Prop := Commits u ∧ G.maxAttempts ≤ (musAt l key).length

theorem use_act {r : Row} {s : Pair} {pk : PK} {t : Attempts} (e : spot u = some (b, i, m)) :
    fixed g (IdealSigner.use G.caps (fun y => call (Ora.h y)) r s pk u t) =
      PMF.pure (if Commits u ∧ G.maxAttempts ≤ t.mus.length then none else (t.get b i).bind fun T => (act g u (r, s, pk, T)).map fun v =>
        (v.1, ⟨(t.put b i { T with stage := v.2.1 }).blocks, v.2.2.toList ++ t.mus⟩)) := by
  rcases hT : t.get b i with _ | ⟨x, gn, gr, a, d, y, st⟩
  · cases u <;> simp only [spot, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
      simp only [IdealSigner.use, hT, fixed_pure, Option.bind_none, ite_self] <;> rfl
  cases u <;> simp only [spot, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e
  · cases st
    case made =>
      simp only [IdealSigner.use, hT, Commits, true_and]
      by_cases room : t.mus.length < G.maxAttempts
      · rw [if_pos (show t.mus.length < G.caps.opens from room), if_neg (not_le.2 room)]
        simp only [fixed_bind]
        rw [show fixed g (digest (fun y => call (Ora.h y)) pk _) = PMF.pure (Up.Table.mu g pk _) from rfl, PMF.pure_bind,
          show fixed g (pickOffset r (fun y => call (Ora.h y)) pk.A _ _) = _ from Up.fixed_steer g _ _ _ _, PMF.pure_bind]
        rfl
      · rw [if_neg (show ¬ t.mus.length < G.caps.opens from room), if_pos (not_lt.1 room)]; rfl
    all_goals simp only [IdealSigner.use, hT, fixed_pure, Option.bind_some, act, Option.map_none, ite_self]
  · cases st <;> simp only [IdealSigner.use, hT, fixed_pure, Option.bind_some, act, Commits, false_and, if_false] <;> rfl
  · cases st
    case gated mu w p c v =>
      cases p <;> simp only [IdealSigner.use, hT, fixed_pure, Option.bind_some, act, Commits, false_and, if_false]
      · rfl
      · split_ifs <;> rfl
    all_goals simp only [IdealSigner.use, hT, fixed_pure, Option.bind_some, act, Commits, false_and, if_false]; rfl
theorem box_act (e : spot u = some (b, i, m)) : box G g (.under key (.use u)) l = PMF.pure (if Full G l key u then (none, l) else
    ((tryAt l key b i).bind (act g u)).elim (none, l) fun v => (some v.1, putAt l key b i v.2.1 v.2.2)) := by
  rcases hk : l[key]? with _ | k
  · simp only [box, IdealSigner.answer, hk, tryAt, Option.bind_none, Option.elim_none, ite_self]; rfl
  rcases hl : k.live with _ | ⟨pk, T₀⟩
  · simp only [box, IdealSigner.answer, hk, tryAt, IdealSigner.step, hl, Option.bind_none, Option.bind_some, Option.elim_none, ite_self]; rfl
  simp only [box, IdealSigner.answer, hk, tryAt, IdealSigner.step, hl, Option.bind_some, fixed_map, Full, musAt, Option.elim_some]
  rw [use_act e, PMF.pure_map, PMF.pure_map]
  congr 1
  split_ifs
  · rfl
  rcases hT : k.tries.get b i with _ | T
  · rfl
  simp only [Option.bind_some, Option.map_some]
  rcases act g u (k.cls.row, k.s, pk, T) with _ | v
  · rfl
  · simp only [Option.map_some, Option.elim_some, putAt, List.modify_eq_set_getElem?, hk, Option.map_eq_map, Option.getD_some, putKey, hT, hl]
theorem act_facts {v} (h : act g u y = some v) : v.2.1 ≠ .made ∧ (v.2.2.isSome ↔ y.2.2.2.stage = .made) ∧ (v.2.2.isSome ↔ Commits u) := by
  obtain ⟨r, s, pk, x, gn, gr, a, d, y, st⟩ := y
  cases u <;> cases st <;> simp only [act, reduceCtorEq, Option.some.injEq] at h
  · subst h; simp [Commits]
  · subst h; simp [Commits]
  · rename_i p _ _
    cases p <;> simp only [reduceCtorEq] at h
    split_ifs at h <;> cases h <;> simp [Commits]
theorem tryAt_some : tryAt l key b i = some y ↔ ∃ k T₀, l[key]? = some k ∧ k.live = some (y.2.2.1, T₀) ∧ k.tries.get b i = some y.2.2.2 ∧
    y.1 = k.cls.row ∧ y.2.1 = k.s := by
  simp only [tryAt, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, hk, ⟨pk, T₀⟩, hl, T, hT, rfl⟩; exact ⟨k, T₀, hk, hl, hT, rfl, rfl⟩
  · obtain ⟨r, s, pk, T⟩ := y
    rintro ⟨k, T₀, hk, hl, hT, e, e'⟩
    dsimp only at e e' hl hT
    exact ⟨k, hk, _, hl, T, hT, by rw [e, e']⟩
theorem putAt_get (key' : ℕ) : (putAt l key b i x mu)[key']? = l[key']?.map fun k => if key = key' then putKey b i x mu k else k := by
  simp only [putAt, List.getElem?_modify]; split_ifs <;> simp
theorem tryAt_put (h : tryAt l key b i = some y) (key' b' : ℕ) (i' : Fin 4) : tryAt (putAt l key b i x mu) key' b' i' =
    if key' = key ∧ b' = b ∧ i' = i then some (y.1, y.2.1, y.2.2.1, { y.2.2.2 with stage := x }) else tryAt l key' b' i' := by
  obtain ⟨k, T₀, hk, hl, hT, e, e'⟩ := tryAt_some.1 h
  by_cases q : key' = key
  swap
  · rw [if_neg fun z => q z.1, tryAt, putAt_get, tryAt]
    simp only [if_neg (Ne.symm q), Option.map_id']
  subst q
  have get := @tries_get_put ⟨fun _ => False⟩ k.tries b b' i i' { y.2.2.2 with stage := x }
  rw [hT] at get
  simp only [tryAt, putAt_get, hk, if_true, Option.map_some, Option.bind_some, putKey, hT, Option.elim_some, hl, true_and]
  rw [show Attempts.get ⟨(k.tries.put b i { y.2.2.2 with stage := x }).blocks, mu.toList ++ k.tries.mus⟩ b' i' = _ from get]
  split_ifs
  · rw [e, e']; rfl
  · rfl
theorem musAt_put (h : tryAt l key b i = some y) (key' : ℕ) : musAt (putAt l key b i x mu) key' =
    if key' = key then mu.toList ++ musAt l key else musAt l key' := by
  obtain ⟨k, T₀, hk, hl, hT, -⟩ := tryAt_some.1 h
  split_ifs with q
  · subst q; simp only [musAt, putAt_get, hk, if_true, Option.map_some, Option.elim_some, putKey, hT]
  · simp only [musAt, putAt_get, if_neg (Ne.symm q), Option.map_id']
theorem bareKey_put (k : KeyState) : bareKey (putKey b i x mu k) = bareKey k := by
  rcases hT : k.tries.get b i with _ | T
  · simp only [putKey, hT, Option.elim_none]
  simp only [putKey, hT, Option.elim_some, bareKey]
  congr 2
  conv_lhs => rw [Attempts.put, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  have e : (if c.1 = b then (b, update c.2 i { T with stage := x }) else c).1 = c.1 := by split_ifs with q; exacts [q.symm, rfl]
  simp only [Function.comp, e, Prod.mk.injEq, true_and]
  funext i'
  have get := @tries_get_put ⟨fun _ => False⟩ k.tries b c.1 i i' { T with stage := x }
  rw [hT] at get
  erw [get]
  obtain ⟨T', hT'⟩ : ∃ T', k.tries.get c.1 i' = some T' := by
    have : (k.tries.blocks.lookup c.1).isSome := List.lookup_isSome_iff.2 ⟨c, hc, beq_self_eq_true _⟩
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 this
    exact ⟨f i', by rw [Attempts.get, hf]; rfl⟩
  by_cases q : c.1 = b ∧ i' = i
  · rw [if_pos q, q.1, q.2, hT]; rfl
  · rw [if_neg q, hT']; rfl
theorem bare_put : bare (putAt l key b i x mu) = bare l := by
  refine List.ext_getElem? fun n => ?_
  simp only [bare, List.getElem?_map, putAt_get, Option.map_map]
  congr 1; funext k
  simp only [Function.comp]; split_ifs; exacts [bareKey_put k, rfl]
end MoulinHelped.Adaptive.More
