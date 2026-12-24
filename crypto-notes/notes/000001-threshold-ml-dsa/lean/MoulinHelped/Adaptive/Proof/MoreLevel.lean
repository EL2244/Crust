import MoulinHelped.Adaptive.Static.Proof.Simulation.Box
import MoulinHelped.Adaptive.Proof.MoreHidden
/-! # One call of the ideal signer and the levels of attempts -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call fixed_sample)

theorem goes_each {C κ β : Type} {A : C → Type} {B : (c : C) → κ → PMF (A c × κ)} {I : κ → Prop} {U : κ → κ → Prop} (refl : ∀ l, U l l)
    (trans : ∀ a b c, U a b → U b c → U a c) : ∀ (n : ℕ) (f : Fin n → Prog C A β) (Q : Fin n → β → κ → κ → Prop),
    (∀ i l τ a l', I l → Goes B (f i) l τ a l' → I l' ∧ U l l' ∧ Q i a l l') → ∀ l τ v l', I l → Goes B (each n f) l τ v l' →
    I l' ∧ U l l' ∧ ∀ i, ∃ la lb, U l la ∧ U lb l' ∧ Q i (v i) la lb
  | 0, _, _, _, l, _, _, _, h, go => by
    obtain ⟨-, -, rfl⟩ := goes_pure.1 go
    exact ⟨h, refl _, fun i => i.elim0⟩
  | n + 1, f, Q, st, l, τ, v, l', h, go => by
    simp only [each] at go
    obtain ⟨τ₁, τ₂, a, l₁, -, g₁, go⟩ := goes_bind.1 go
    obtain ⟨τ₃, τ₄, u, l₂, -, g₂, go⟩ := goes_bind.1 go
    obtain ⟨-, rfl, rfl⟩ := goes_pure.1 go
    obtain ⟨h₁, u₁, q₁⟩ := st 0 _ _ _ _ h g₁
    obtain ⟨h₂, u₂, q₂⟩ := goes_each refl trans n _ (fun i => Q i.succ) (fun i => st i.succ) _ _ _ _ h₁ g₂
    refine ⟨h₂, trans _ _ _ u₁ u₂, fun i => ?_⟩
    refine Fin.cases ⟨l, l₁, refl _, u₂, q₁⟩ (fun i => ?_) i
    obtain ⟨la, lb, x, y, q⟩ := q₂ i
    exact ⟨la, lb, trans _ _ _ u₁ x, y, q⟩

variable (G) in
/-- The level of a stage, when m attempts are spent. -/
def stageLevel (m : ℕ) : Moulin.Proof.Box.Stage → ℕ
  | .made => if m < G.maxAttempts then 0 else 3
  | .opened .. => 1
  | .gated _ _ (some p) c _ => if p.c = c then 2 else 3
  | _ => 3
variable (G) in
/-- The level of attempt i of block b. -/
def tryLevel (t : Attempts) (b : ℕ) (i : Fin 4) : ℕ := ((t.get b i).map fun T => stageLevel G t.mus.length T.stage).getD 3
variable (G) in
/-- The same under a key. -/
def levelAt (l : List KeyState) (key b : ℕ) (i : Fin 4) : ℕ := l[key]?.elim 3 fun k => tryLevel G k.tries b i
theorem level_eq (l : List KeyState) (key no τ : ℕ) : level G l key no τ = if 32 ≤ τ then 3 else levelAt G l key (8 * no + τ / 4) (.ofNat 4 τ) := by
  unfold level levelAt tryLevel
  congr 1
  cases l[key]? <;> rfl
theorem stageLevel_mono {m m' : ℕ} (h : m ≤ m') (x : Moulin.Proof.Box.Stage) : stageLevel G m x ≤ stageLevel G m' x := by
  unfold stageLevel
  split <;> first | exact le_rfl | (split_ifs <;> omega)
theorem stageLevel_le (m : ℕ) (x : Moulin.Proof.Box.Stage) : stageLevel G m x ≤ 3 := by
  unfold stageLevel
  split <;> first | omega | (split_ifs <;> omega)
variable {t t' : Attempts} {b : ℕ} {i : Fin 4} {T : Attempt}
theorem tryLevel_of (h : t.get b i = some T) : tryLevel G t b i = stageLevel G t.mus.length T.stage := by rw [tryLevel, h]; rfl
theorem tryLevel_none (h : t.get b i = none) : tryLevel G t b i = 3 := by rw [tryLevel, h]; rfl
theorem tryLevel_put (h : t.get b i = some T) (x : Moulin.Proof.Box.Stage) (mus : List Bytes) (le : t.mus.length ≤ mus.length)
    (up : stageLevel G t.mus.length T.stage ≤ stageLevel G mus.length x) : let t' : Attempts := { t.put b i { T with stage := x } with mus := mus }
    tryLevel G t' b i = stageLevel G mus.length x ∧ ∀ b' i', tryLevel G t b' i' ≤ tryLevel G t' b' i' := by
  intro t'
  have get (b' i') : t'.get b' i' = if b' = b ∧ i' = i then some { T with stage := x } else t.get b' i' := by
    have := @tries_get_put ⟨fun _ => False⟩ t b b' i i' { T with stage := x }
    rw [h] at this; exact this
  refine ⟨by rw [tryLevel, get, if_pos ⟨rfl, rfl⟩]; rfl, fun b' i' => ?_⟩
  by_cases e : b' = b ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e
    rw [tryLevel_of h, tryLevel, get, if_pos ⟨rfl, rfl⟩]; exact up
  · rw [tryLevel, tryLevel, get, if_neg e]
    cases t.get b' i' with
    | none => exact le_rfl
    | some T => exact stageLevel_mono le _
/-- The attempt that a call moves, with the level at which it can. -/
def spot : IdealSigner.Use → Option (ℕ × Fin 4 × ℕ)
  | .block .. => none | .commit b i _ _ => some (b, i, 0) | .test b i _ => some (b, i, 1) | .release b i => some (b, i, 2)
theorem use_spot {r : Row} {k : Pair} {pk : PK} {u : IdealSigner.Use} {m : ℕ} (e : spot u = some (b, i, m)) {o}
    (h : o ∈ (fixed g (IdealSigner.use G.caps (fun y => call (Ora.h y)) r k pk u t)).support) :
    o.elim (tryLevel G t b i ≠ m) fun y => tryLevel G t b i = m ∧ m < tryLevel G y.2 b i ∧ ∀ b' i', tryLevel G t b' i' ≤ tryLevel G y.2 b' i' := by
  rcases hT : t.get b i with _ | T
  · cases u <;> simp only [spot, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
      simp only [IdealSigner.use, hT, fixed_pure, PMF.mem_support_pure_iff] at h <;> subst h <;> simp [tryLevel_none hT]
  have lv := tryLevel_of (G := G) hT
  obtain ⟨x, gn, gr, a, d, y, st⟩ := T
  cases u <;> simp only [spot, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e
  · cases st
    case made =>
      simp only [IdealSigner.use, hT] at h
      by_cases room : t.mus.length < G.maxAttempts
      · rw [if_pos (show t.mus.length < G.caps.opens from room)] at h
        simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
        obtain ⟨mu, -, p, -, rfl⟩ := h
        have := tryLevel_put (G := G) hT (.opened mu (Common.image pk.A y) p) (mu :: t.mus) (by simp) (by simp [stageLevel, room])
        exact ⟨by simp [lv, stageLevel, room], this.1 ▸ Nat.zero_lt_one, this.2⟩
      · rw [if_neg (show ¬ t.mus.length < G.caps.opens from room)] at h
        simp only [fixed_pure, PMF.mem_support_pure_iff] at h
        subst h; simp [lv, stageLevel, room]
    all_goals
      simp only [IdealSigner.use, hT, fixed_pure, PMF.mem_support_pure_iff] at h
      subst h; simp only [Option.elim, lv, stageLevel]
      first | omega | (split <;> first | omega | (split_ifs <;> omega) | simp_all)
  · cases st
    case opened mu w p =>
      simp only [IdealSigner.use, hT, fixed_pure, PMF.mem_support_pure_iff] at h
      subst h
      rename_i c
      have two (v) : 2 ≤ stageLevel G t.mus.length (.gated mu w p c v) := by
        cases p <;> simp only [stageLevel] <;> first | omega | (split_ifs <;> omega)
      have := fun v => tryLevel_put (G := G) hT (.gated mu w p c v) t.mus le_rfl (Nat.le_of_succ_le (two v))
      exact ⟨lv, (two _).trans_eq (this _).1.symm, (this _).2⟩
    all_goals
      simp only [IdealSigner.use, hT, fixed_pure, PMF.mem_support_pure_iff] at h
      subst h; simp only [Option.elim, lv, stageLevel]
      first | omega | (split_ifs <;> omega) | (split <;> first | omega | (split_ifs <;> omega) | simp_all)
  · cases st
    case gated mu w p c v =>
      cases p with
      | none =>
        simp only [IdealSigner.use, hT, fixed_pure, PMF.mem_support_pure_iff] at h
        subst h; simp [lv, stageLevel]
      | some p =>
        simp only [IdealSigner.use, hT, fixed_pure, PMF.mem_support_pure_iff] at h
        subst h
        by_cases e : p.c = c
        · have := tryLevel_put (G := G) hT .done t.mus le_rfl (stageLevel_le _ _)
          rw [if_pos e]
          exact ⟨by simp [lv, stageLevel, e], this.1 ▸ Nat.lt_succ_self 2, this.2⟩
        · rw [if_neg e]; simp [lv, stageLevel, e]
    all_goals
      simp only [IdealSigner.use, hT, fixed_pure, PMF.mem_support_pure_iff] at h
      subst h; simp only [Option.elim, lv, stageLevel]
      first | omega | (split_ifs <;> omega)
theorem use_block {r : Row} {k : Pair} {pk : PK} {a y}
    (h : some y ∈ (fixed g (IdealSigner.use G.caps (fun y => call (Ora.h y)) r k pk (.block b a) t)).support) (b' : ℕ) (ne : b' ≠ b) (i : Fin 4) :
    tryLevel G y.2 b' i = tryLevel G t b' i := by
  simp only [IdealSigner.use] at h
  split_ifs at h
  · simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at h
    obtain ⟨u, -, d, -, rfl⟩ := h
    simp only [tryLevel, Attempts.get, List.lookup_append, List.lookup_cons, beq_false_of_ne ne, List.lookup_nil, Option.or_none]
  · simp [fixed_pure] at h
/-- What holds of each key. -/
def Good (k : KeyState) : Prop := (k.live.isSome → k.shown.isSome) ∧ (k.live = none → k.tries.blocks = [])
theorem step_good {x : IdealSigner.Step} {k : KeyState} {y} (good : Good k) (h : some y ∈ (fixed g (IdealSigner.step G.caps x k)).support) :
    Good y.2 ∧ ((∀ u, x ≠ .use u) → y.2.tries = k.tries) := by
  cases x
  case use u =>
    simp only [IdealSigner.step] at h
    rcases e : k.live with _ | ⟨pk, T⟩
    · simp [e, fixed_pure] at h
    · simp only [e, fixed_map, PMF.mem_support_map_iff] at h
      obtain ⟨o, -, h⟩ := h
      obtain ⟨r, rfl, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨⟨fun _ => good.1 (by simp [e]), fun n => by simp at n⟩, fun n => absurd rfl (n u)⟩
  case publish =>
    simp only [IdealSigner.step] at h
    split at h
    · rename_i sh
      simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at h
      obtain ⟨A, -, qm, -, rfl⟩ := h
      refine ⟨⟨fun _ => rfl, fun _ => good.2 ?_⟩, fun _ => rfl⟩
      rcases e : k.live with _ | v
      · rfl
      · have := good.1 (by simp [e]); simp [sh] at this
    · simp [fixed_pure] at h
  case mask =>
    simp only [IdealSigner.step] at h
    split_ifs at h
    · simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at h
      obtain ⟨A, -, rfl⟩ := h
      exact ⟨good, fun _ => rfl⟩
    · simp [fixed_pure] at h
  case seed =>
    simp only [IdealSigner.step] at h
    split at h
    · simp only [fixed_map, PMF.mem_support_map_iff, Option.some.injEq] at h
      obtain ⟨A, -, rfl⟩ := h
      exact ⟨good, fun _ => rfl⟩
    · simp [fixed_pure] at h
  case sums =>
    simp only [IdealSigner.step] at h
    split at h
    · simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at h
      obtain ⟨A, -, B, -, rfl⟩ := h
      exact ⟨good, fun _ => rfl⟩
    · simp [fixed_pure] at h
theorem step_use {u : IdealSigner.Use} {k : KeyState} {o} (h : o ∈ (fixed g (IdealSigner.step G.caps (.use u) k)).support) :
    k.live = none ∧ o = none ∨ ∃ pk T o', k.live = some (pk, T) ∧ o = o'.map (fun r => (r.1, { k with tries := r.2 })) ∧
      o' ∈ (fixed g (IdealSigner.use G.caps (fun y => call (Ora.h y)) k.cls.row k.s pk u k.tries)).support := by
  simp only [IdealSigner.step] at h
  rcases e : k.live with _ | ⟨pk, T⟩
  · simp only [e, fixed_pure, PMF.mem_support_pure_iff] at h; exact .inl ⟨rfl, h⟩
  · simp only [e, fixed_map, PMF.mem_support_map_iff] at h
    obtain ⟨o', m, h⟩ := h
    exact .inr ⟨pk, T, o', rfl, by rw [← h, ← e], m⟩
theorem goes_under {key : ℕ} {x : IdealSigner.Step} {o} (h : Goes (box G g) (under key x) l τ o l₁) :
    l[key]? = none ∧ o = none ∧ l₁ = l ∨ ∃ k y, l[key]? = some k ∧ y ∈ (fixed g (IdealSigner.step G.caps x k)).support ∧
      o = y.map (·.1) ∧ l₁ = y.elim l fun r => l.set key r.2 := by
  have m := (goes_call.1 h).2
  simp only [box, IdealSigner.answer] at m
  rcases e : l[key]? with _ | k
  · simp only [e, fixed_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at m; exact .inl ⟨rfl, m⟩
  · simp only [e, fixed_map, PMF.mem_support_map_iff] at m
    obtain ⟨y, m, h⟩ := m
    refine .inr ⟨k, y, rfl, m, ?_⟩
    cases y <;> cases h <;> exact ⟨rfl, rfl⟩
variable (G) in
/-- The attempts of blocks below m do not go back. -/
def Climbs (m : ℕ∞) (l l' : List KeyState) : Prop := ∀ key (b : ℕ) i, b < m → levelAt G l key b i ≤ levelAt G l' key b i
theorem Climbs.refl {m} (l : List KeyState) : Climbs G m l l := fun _ _ _ _ => le_rfl
theorem Climbs.trans {m} (a b c : List KeyState) (h : Climbs G m a b) (h' : Climbs G m b c) : Climbs G m a c :=
  fun k x i lt => (h k x i lt).trans (h' k x i lt)
theorem Climbs.rises {m : ℕ∞} {k : ℕ} (h : Climbs G m l l₁) (le : ((8 * k : ℕ) : ℕ∞) ≤ m) : Rises G k l l₁ := fun key no lt τ => by
  rw [level_eq, level_eq]
  split_ifs with e
  · exact le_rfl
  · exact h _ _ _ (lt_of_lt_of_le (Nat.cast_lt.2 (by omega)) le)
theorem levelAt_set {key : ℕ} {k k' : KeyState} (e : l[key]? = some k) (key' b i) :
    levelAt G (l.set key k') key' b i = if key' = key then tryLevel G k'.tries b i else levelAt G l key' b i := by
  unfold levelAt
  split_ifs with h
  · subst h; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1]; rfl
  · rw [List.getElem?_set_ne (Ne.symm h)]
theorem climbs_set {m : ℕ∞} {key : ℕ} {k k' : KeyState} (e : l[key]? = some k)
    (h : ∀ (b : ℕ) i, b < m → tryLevel G k.tries b i ≤ tryLevel G k'.tries b i) : Climbs G m l (l.set key k') := fun key' b i lt => by
  rw [levelAt_set e]
  split_ifs with q
  · subst q; rw [levelAt, e]; exact h b i lt
  · exact le_rfl
theorem signer_under {key : ℕ} {x : IdealSigner.Step} {o} (sg : Signer l) (h : Goes (box G g) (under key x) l τ o l₁) : Signer l₁ := by
  rcases goes_under h with ⟨-, -, rfl⟩ | ⟨k, _ | y, e, m, -, rfl⟩
  · exact sg
  · exact sg
  · intro k' hk
    rcases List.mem_or_eq_of_mem_set hk with q | rfl
    · exact sg _ q
    · exact (step_good (sg k (List.mem_of_getElem? e)) m).1
/-- A call that is not on attempts moves no attempt. -/
theorem climbs_other {key : ℕ} {x : IdealSigner.Step} {o m} (sg : Signer l) (h : Goes (box G g) (under key x) l τ o l₁) (ne : ∀ u, x ≠ .use u) :
    Climbs G m l l₁ := by
  rcases goes_under h with ⟨-, -, rfl⟩ | ⟨k, _ | y, e, q, -, rfl⟩
  · exact .refl _
  · exact .refl _
  · exact climbs_set e fun b i _ => by rw [(step_good (sg k (List.mem_of_getElem? e)) q).2 ne]
theorem climbs_block {key : ℕ} {a o} {m : ℕ∞} (h : Goes (box G g) (under key (.use (.block b a))) l τ o l₁) (le : m ≤ b) : Climbs G m l l₁ := by
  rcases goes_under h with ⟨-, -, rfl⟩ | ⟨k, y, e, q, -, rfl⟩
  · exact .refl _
  · rcases step_use q with ⟨-, rfl⟩ | ⟨pk, T, _ | r, -, rfl, q'⟩
    · exact .refl _
    · exact .refl _
    · exact climbs_set e fun b' i lt => (use_block q' b' (Nat.cast_lt.1 (lt.trans_le le)).ne i).ge
theorem goes_key {c o m} (sg : Signer l) (h : Goes (box G g) (call (IdealSigner.Call.key c)) l τ o l₁) : Signer l₁ ∧ Climbs G m l l₁ := by
  have q := (goes_call.1 h).2
  simp only [box, IdealSigner.answer] at q
  split_ifs at q
  · simp only [fixed_map, PMF.mem_support_map_iff, Prod.mk.injEq] at q
    obtain ⟨s, -, -, rfl⟩ := q
    refine ⟨fun k hk => ?_, fun key b i _ => ?_⟩
    · rcases List.mem_append.1 hk with q | q
      · exact sg k q
      · rw [List.mem_singleton.1 q]; exact ⟨nofun, fun _ => rfl⟩
    · unfold levelAt
      rcases lt_trichotomy key l.length with q | rfl | q
      · rw [List.getElem?_append_left q]
      · simp [tryLevel, Attempts.get]
      · rw [List.getElem?_eq_none q.le, List.getElem?_eq_none (by simp; omega)]
  · simp only [fixed_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at q
    obtain ⟨-, rfl⟩ := q
    exact ⟨sg, .refl _⟩
/-- A call on an attempt is answered at its level alone, and leaves the attempt above that level. -/
theorem goes_spot {key m : ℕ} {u : IdealSigner.Use} {o} (sg : Signer l) (e : spot u = some (b, i, m)) (small : m < 3)
    (h : Goes (box G g) (under key (.use u)) l τ o l₁) :
    Climbs G ⊤ l l₁ ∧ (o.isSome → levelAt G l key b i = m) ∧ (m ≤ levelAt G l key b i → m < levelAt G l₁ key b i) := by
  rcases goes_under h with ⟨n, rfl, rfl⟩ | ⟨k, y, hk, q, rfl, rfl⟩
  · exact ⟨.refl _, nofun, fun _ => by rwa [levelAt, n]⟩
  have lv : levelAt G l key b i = tryLevel G k.tries b i := by rw [levelAt, hk]; rfl
  rcases step_use q with ⟨dead, rfl⟩ | ⟨pk, T, _ | r, -, rfl, q'⟩
  · refine ⟨.refl _, nofun, fun _ => ?_⟩
    show m < levelAt G l key b i
    rwa [lv, tryLevel_none (by simp [Attempts.get, (sg k (List.mem_of_getElem? hk)).2 dead])]
  · exact ⟨.refl _, nofun, fun le => lt_of_le_of_ne le fun z => (show _ ≠ m from use_spot e q') (lv.symm.trans z.symm)⟩
  · obtain ⟨a1, a2, a3⟩ := use_spot e q'
    refine ⟨climbs_set hk fun b i _ => a3 b i, fun _ => lv.trans a1, fun _ => ?_⟩
    show m < levelAt G (l.set key _) key b i
    rwa [levelAt_set hk, if_pos rfl]
end MoulinHelped.Adaptive.More
