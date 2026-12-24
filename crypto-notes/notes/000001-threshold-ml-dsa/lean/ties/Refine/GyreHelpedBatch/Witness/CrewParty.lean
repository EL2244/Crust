import Refine.GyreHelpedBatch.Witness.CrewOracle
import Refine.GyreHelpedBatch.Witness.Service
import Refine.GyreHelpedBatch.Main.KeyJoin
import GyreHelped.Engine.Witness.RunTape
/-! # Two helpers through key generation, step by step -/
set_option maxRecDepth 100000
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.Crew
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open Polynomial hiding ofFn
open List (ofFn)
open gyre_helped.wire (Abort)
open Pair (pair delivery)
open KeyJoin

/-- One holder and two helpers, none of them corrupt. -/
abbrev duo : Committee := ⟨1, 1, 2, 0, 1, 1, false⟩
def crew : Crew duo := ⟨by simp [Committee.Valid], fun _ => List.replicate 32 0, fun _ => List.replicate 64 0, fun _ => List.replicate 32 0,
  fun _ p => List.replicate 1568 (.ofNat 256 p)⟩
abbrev mem (a : Fin 2) : Member := crew.member a
variable (O : Oracles)
def next (a : Fin 2) (y : Party duo) (b : Bytes) : Party duo := (Party.round O flat (mem a) y b).2
def Sealing (a : Fin 2) (y : Party duo) (s : ℕ) (v : List Fq) : Prop :=
  y.phase = .middle ∧ Party.seals (mem a) y = s ∧ ∃ x k, Party.node O (mem a) y a = .sealed x k ∧ x.map (·.1) = v
/-- Each sealed list in the messages `b` is the one that its author has sealed. -/
def Safe (y : Fin 2 → Party duo) (b : Fin 2 → Bytes) : Prop := ∀ a s v L t, Sealing O a (y a) s v →
  readDelivery (fun _ => v.length) (b a) = some (L, t) → ∀ e, Sealing O e (y e) s (L e)
inductive Walk : (Fin 2 → Party duo) → (Fin 2 → List Bytes) → (Fin 2 → Party duo) → Prop
  | nil (y) : Walk y (fun _ => []) y
  | cons {y b y' l z} : (∀ a, next O a (y a) (b a) = y' a) → Safe O y b → Walk y' l z → Walk y (fun a => b a :: l a) z
variable {O} {y y' z : Fin 2 → Party duo} {l l' : Fin 2 → List Bytes}
theorem Walk.append (h : Walk O y l y') (h' : Walk O y' l' z) : Walk O y (fun a => l a ++ l' a) z := by
  induction h with
  | nil => exact h'
  | cons e s _ ih => exact .cons e s (ih h')
theorem Walk.ends (h : Walk O y l z) (a) : (l a).foldl (next O a) (y a) = z a := by
  induction h with
  | nil => rfl
  | cons e _ _ ih => rw [List.foldl_cons, e, ih]
theorem Walk.at (h : Walk O y l z) {a m b} (p : m ++ [b] <+: l a) : ∃ (k : Fin 2 → List Bytes) (c : Fin 2 → Bytes), k a = m ∧ c a = b ∧
    (∀ e, k e <+: l e) ∧ Safe O (fun e => (k e).foldl (next O e) (y e)) c := by
  induction h generalizing m with
  | nil => simp at p
  | @cons y c y' l z e s _ ih =>
    cases m with
    | nil => exact ⟨fun _ => [], c, rfl, (List.cons_prefix_cons.1 p).1.symm, fun _ => List.nil_prefix, s⟩
    | cons x m =>
      obtain ⟨rfl, p'⟩ := List.cons_prefix_cons.1 p
      obtain ⟨k, d, rfl, rfl, h1, h2⟩ := ih p'
      exact ⟨fun e => c e :: k e, d, rfl, rfl, fun e => List.cons_prefix_cons.2 ⟨rfl, h1 e⟩, by simpa only [List.foldl_cons, e] using h2⟩
theorem safe_phase {b} (h : ∀ a, (y a).phase ≠ .middle) : Safe O y b := fun a _ _ _ _ s => absurd s.1 (h a)
theorem safe_node {b} (h : ∀ a x k, Party.node O (mem a) (y a) a ≠ .sealed x k) : Safe O y b := fun a _ _ _ _ ⟨_, _, x, k, e, _⟩ => absurd e (h a x k)
def sealMsg (v : List Fq) : Bytes := routed (M := 2) (fun _ => v) fun _ => List.replicate 32 0
theorem read_seal (v : List Fq) (hv : v.length ≤ 2 ^ 26) : readDelivery (M := 2) (fun _ => v.length) (sealMsg v) = some (fun _ => v, fun _ => List.replicate 32 0) :=
  Relay.readDelivery_routed (fun _ => v) _ fun _ => ⟨hv, List.length_replicate⟩
theorem safe_seal {s v} (hv : v.length ≤ 2 ^ 26) (h : ∀ a, Sealing O a (y a) s v) : Safe O y fun _ => sealMsg v := by
  rintro a s' v' L t ⟨-, rfl, x, k, e, rfl⟩ r c
  obtain ⟨-, rfl, x', k', e', rfl⟩ := h a
  obtain rfl := (Plan.sealed.inj (e.symm.trans e')).1
  rw [read_seal _ hv] at r
  cases r
  exact h c
/-- A batch takes both helpers on. -/
theorem feed {α : Type} {p : Fin 2 → Part pair α} {T x₀ k x₁} (t : Trail O p T x₀ k x₁) (hk : k ≠ []) (ps : x₁.stage = .passed)
    (set : Fin 2 → Helper pair → Party duo) (ph : ∀ a x, (set a x).phase ≠ .middle)
    (more : ∀ a x b r x', x.round O (p a) b = (.ok r, x') → x'.stage ≠ .passed → next O a (set a x) b = set a x')
    (last : ∀ a x b r, x.round O (p a) b = (.ok r, x₁) → next O a (set a x) b = z a) : Walk O (set · x₀) (fun _ => k) z := by
  induction t with
  | nil => exact absurd rfl hk
  | @cons x b x' k x₁ r _ t ih =>
    cases t with
    | nil => exact .cons (fun a => let ⟨_, e⟩ := r a; last a _ _ _ e) (safe_phase fun a => ph a _) (.nil _)
    | cons r' s' t' =>
      refine .cons (fun a => let ⟨_, e⟩ := r a; more a _ _ _ _ e fun c => ?_) (safe_phase fun a => ph a _) (ih (by simp) ps last)
      obtain ⟨_, e'⟩ := r' a
      simp [Helper.round, c] at e'

variable {τ γ ms} {a : Fin 2} {x : Party duo}
theorem helps_next {b q} (hp : x.phase = .deals ∨ x.phase = .circuit ∨ x.phase = .middle ∨ x.phase = .products ∨ x.phase = .final)
    (e : Party.helps O (mem a) x a b = .ok q) : next O a x b = q.2 := by
  unfold next Party.round
  rcases hp with hp | hp | hp | hp | hp <;> simp only [hp, dif_pos (show (mem a).me < (mem a).c.M from a.2)] <;> erw [e]
theorem mid_next {b x₁ r x'} (hp : x.phase = .middle) (e : Party.hear O (mem a) x a b = .ok x₁)
    (e' : Party.speak O (mem a) (Party.toss O (mem a) x₁ a) a = .ok (r, x')) : next O a x b = x' :=
  helps_next (.inr (.inr (.inl hp))) (q := (r, x')) (by rw [Party.helps, hp]; simp only [e, Except.bind, e'])
theorem fit_same (v : List (Fq × ℕ)) : Party.Fit (mem a) v fun _ => v.map (·.1) := fun i _ => ⟨C ((v.map (·.1)).getD i 0), by simp, fun _ _ => eval_C⟩
theorem heard_list {v k} (n : Party.node O (mem a) x a = .list v k) (hv : v.length < 2 ^ 32) : Party.hear O (mem a) x a (listMsg (v.map (·.1))) =
    .ok (Party.after (mem a) (Party.absorb O (mem a) x (listMsg (v.map (·.1)))) [.listed (consts v)]) := by
  have := read_list (v.map (·.1)) (by rwa [List.length_map])
  rw [List.length_map] at this
  generalize listMsg _ = b at this ⊢
  rw [Party.hear, n]
  dsimp only
  rw [this]
  dsimp only
  rw [if_neg (not_not.2 rfl), if_pos (fit_same v)]
  rfl
theorem seal_zero (i j s d b) : Party.mac (oracles τ γ ms) (mem a) x i j s d b = List.replicate 32 0 := by
  simp only [Party.mac, oracles, if_neg (show label "seal" ≠ label "keygen-batch" by decide)]
  exact List.ofFn_const 32 0
theorem unsealed_same (s : ℕ) (v : List Fq) (hv : v.length ≤ 2 ^ 26) : Party.unsealed (oracles τ γ ms) (mem a) x a s v (sealMsg v) =
    .ok (fun _ => v, Party.absorb (oracles τ γ ms) (mem a) x ((ofFn fun _ : Fin 2 => v).flatMap three)) := by
  rw [Party.unsealed, read_seal v hv]
  exact if_pos ⟨rfl, fun _ _ => (seal_zero ..).symm⟩
theorem heard_sealed {v k} (n : Party.node (oracles τ γ ms) (mem a) x a = .sealed v k) (hv : v.length ≤ 2 ^ 26) :
    Party.hear (oracles τ γ ms) (mem a) x a (sealMsg (v.map (·.1))) = .ok (sealedAs (oracles τ γ ms) (mem a) x v.length fun _ => v.map (·.1)) := by
  rw [Party.hear, n]
  simp only [unsealed_same _ _ (by rwa [List.length_map] : (v.map (·.1)).length ≤ _), Except.bind]
  exact if_pos (fit_same v)
theorem at_consts {n : ℕ} (f : Fin n → Fq) : Key.atZero n (consts ((ofFn f).map (·, 0))) = f := _root_.funext fun i => by
  rw [Key.atZero, consts_get _ (by simp)]; simp
theorem comb_zero (N M n d l : ℕ) (δ : Ext Fq) : (zeroForms Fq N M n d).shareComb δ = 0 ∧ (zeroForms Fq N M n d).levelComb l δ = 0 := by
  have fl : Key.flat (0 : Fin N → Fin n → Fin d → Fq) = 0 := _root_.funext fun u => by unfold Key.flat; split_ifs <;> rfl
  have z : combine (∑ _i : Fin M, (0 : Ext Fq)) (Key.flat (0 : Fin N → Fin n → Fin d → Fq)) (N * n * d) δ = 0 := by
    rw [fl]; funext k; simp [combine, Ext.scale]
  exact ⟨z, z⟩
/-- What the steps between the batches keep. -/
def Keeps (x x' : Party duo) : Prop := x'.one = x.one ∧ x'.runKey = x.runKey ∧ x'.got = x.got
theorem listed_keeps {y : Party duo} (h : y.phase = .middle ∧ Party.seals (mem a) y = 0 ∧ Keeps x y) (b ps) :
    let y' : Party duo := Party.after (mem a) (Party.absorb O (mem a) y b) [.listed ps]; y'.phase = .middle ∧ Party.seals (mem a) y' = 0 ∧ Keeps x y' :=
  ⟨h.1, (seals_after (w := mem a) _).trans h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
theorem sealed_keeps {y : Party duo} (n L) : let y' : Party duo := sealedAs O (mem a) y n L
    (Keeps x y → Keeps x y') ∧ y'.phase = y.phase ∧ (Party.seals (mem a) y = 0 → Party.seals (mem a) y' = 1 ∧
      y'.rho = Key.rhoOf (Key.atZero 32 (polysOf 2 n L))) ∧ (Party.seals (mem a) y = 1 → y'.rho = y.rho) := by
  unfold sealedAs
  dsimp only
  split_ifs with c
  · exact ⟨id, rfl, fun _ => ⟨(seals_after (w := mem a) (y := Party.absorb O (mem a) y _) _).trans (congrArg (· + 1) c), rfl⟩, fun e => by omega⟩
  · exact ⟨id, rfl, fun e => absurd e c, fun _ => rfl⟩
theorem middle {o : Key.Out1 Fq} {rho : Rho} {A} (hρ : o.rho = fun b => ((rho b).val : Fq)) (hA : expand rho = some A) (hp : x.phase = .middle)
    (s0 : Party.seals (mem a) x = 0) (n : Party.node (oracles τ γ ms) (mem a) x a = tailC (mem a) a o (zeroForms _ _ _ _ _) 0) :
    ∃ x₂ x₃ x₄ x₅ x₆ : Party duo, ∃ b₁ b₃, (next (oracles τ γ ms) a x b₁ = x₂ ∧ next (oracles τ γ ms) a x₂ (sealMsg []) = x₃ ∧ next (oracles τ γ ms) a x₃ b₃ = x₄ ∧
      next (oracles τ γ ms) a x₄ (sealMsg (ofFn o.rho)) = x₅ ∧ next (oracles τ γ ms) a x₅ (sealMsg (ofFn (Gyre.Circuit.matAct A o.s1 + o.s2))) = { x₆ with
        phase := .products
        two := ((Helper.new _).round (oracles τ γ ms) (Party.second (oracles τ γ ms) (mem a) x₆ a) (Party.second (oracles τ γ ms) (mem a) x₆ a).task).2 }) ∧
      ((∀ v k, Party.node (oracles τ γ ms) (mem a) x₂ a ≠ .sealed v k) ∧ ∀ v k, Party.node (oracles τ γ ms) (mem a) x₃ a ≠ .sealed v k) ∧
      Sealing (oracles τ γ ms) a x₄ 0 (ofFn o.rho) ∧ Sealing (oracles τ γ ms) a x₅ 1 (ofFn (Gyre.Circuit.matAct A o.s1 + o.s2)) ∧ Keeps x x₆ ∧ x₆.rho = rho := by
  have tl : (ofFn (Gyre.Circuit.matAct A o.s1 + o.s2)).length = 1536 := List.length_ofFn
  generalize ht : ofFn (Gyre.Circuit.matAct A o.s1 + o.s2) = tv at tl ⊢
  have e₁ := heard_list n (by simp)
  generalize listMsg _ = b₁ at e₁
  generalize hy₁ : Party.after (mem a) (Party.absorb (oracles τ γ ms) (mem a) x b₁) _ = y₁ at e₁
  have n₁ : Party.node (oracles τ γ ms) (mem a) y₁ a = .coin .form fun δ => .echo (tailF (mem a) a o (zeroForms _ _ _ _ _) 0 δ) := by
    rw [← hy₁, Party.absorb, node_next (w := mem a) x, n, tailC, Plan.after_list_listed, if_pos (consts_length _)]
  obtain ⟨δ, t₁⟩ : ∃ δ, Party.toss (oracles τ γ ms) (mem a) y₁ a = Party.after (mem a) y₁ [.coin δ] := by
    unfold Party.toss
    rw [n₁, show y₁.view = x.view ++ [_] by rw [← hy₁]; rfl, List.getLast?_concat]
    exact ⟨_, rfl⟩
  generalize hy₂ : Party.after (mem a) y₁ [.coin δ] = y₂ at t₁
  have n₂ : Party.node (oracles τ γ ms) (mem a) y₂ a = .echo (tailF (mem a) a o (zeroForms _ _ _ _ _) 0 δ) := by rw [← hy₂, node_next (w := mem a) y₁ y₁.dg, n₁]; rfl
  have p₂ : y₂.phase = .middle ∧ Party.seals (mem a) y₂ = 0 ∧ Keeps x y₂ := by
    rw [← hy₂, seals_after (w := mem a), ← hy₁, seals_after (w := mem a)]; exact ⟨hp, s0, rfl, rfl, rfl⟩
  have e₂ := unsealed_same (τ := τ) (γ := γ) (ms := ms) (a := a) (x := y₂) 4 [] (by simp)
  generalize hy₃ : Party.after (mem a) (Party.absorb (oracles τ γ ms) (mem a) y₂ ((ofFn fun _ : Fin 2 => ([] : List Fq)).flatMap three)) [.echoed] = y₃
  have n₃ : Party.node (oracles τ γ ms) (mem a) y₃ a = tailF (mem a) a o (zeroForms _ _ _ _ _) 0 δ := by rw [← hy₃, Party.absorb, node_next (w := mem a) y₂, n₂]; rfl
  have p₃ : y₃.phase = .middle ∧ Party.seals (mem a) y₃ = 0 ∧ Keeps x y₃ := by rw [← hy₃, seals_after (w := mem a)]; exact p₂
  have e₃ := heard_list n₃ (by simp)
  generalize listMsg _ = b₃ at e₃
  generalize hy₄ : Party.after (mem a) (Party.absorb (oracles τ γ ms) (mem a) y₃ b₃) _ = y₄ at e₃
  have n₄ : Party.node (oracles τ γ ms) (mem a) y₄ a = tailR (mem a) a o (zeroForms _ _ _ _ _) 0 := by
    rw [← hy₄, Party.absorb, node_next (w := mem a) y₃, n₃, tailF, Plan.after_list_listed, if_pos (consts_length _), if_pos]
    rw [List.flatMap_singleton, (comb_zero _ _ _ _ 0 δ).1, (comb_zero ..).2]
    refine laneTest_zero _ fun Q hQ => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ
    rw [show (fun _ : Fin 2 => _) = fun _ => (0 : Fq) from _root_.funext fun _ => getD_zero (fun u hu => ?_) i, through_const, C_0]
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map, List.mem_ofFn] at hu
    rcases hu with ⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩ <;> rfl
  have p₄ : y₄.phase = .middle ∧ Party.seals (mem a) y₄ = 0 ∧ Keeps x y₄ := hy₄ ▸ listed_keeps p₃ _ _
  have back (f : List Fq) : (f.map (·, (mem a).c.h)).map (fun u : Fq × ℕ => u.1) = f := by rw [List.map_map]; exact List.map_id _
  have e₄ := heard_sealed n₄ (by simp)
  have er : Key.rhoOf (Key.atZero 32 (consts ((ofFn o.rho).map (·, 0)))) = rho := by
    rw [at_consts, hρ]; exact Key.generates.2.1 (0, 0, rho)
  generalize hy₅ : sealedAs (oracles τ γ ms) (mem a) y₄ _ _ = y₅ at e₄
  have n₅ : Party.node (oracles τ γ ms) (mem a) y₅ a = tailT (mem a) a o (zeroForms _ _ _ _ _) 0 rho := by
    rw [← hy₅, sealedAs_node (w := mem a), n₄, tailR, Plan.after_sealed_sealed, if_pos (polys_length ..)]
    refine (if_pos fun b => ?_).trans (congrArg _ er)
    refine (congrArg (fun f : Fin 32 → Fq => (f b).val) (at_consts o.rho)).trans_lt ?_
    rw [hρ, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (rho b).2
  have p₅ : y₅.phase = .middle ∧ y₅.rho = rho ∧ Party.seals (mem a) y₅ = 1 ∧ Keeps x y₅ := by
    obtain ⟨k1, k2, k3, -⟩ := hy₅ ▸ sealed_keeps (O := (oracles τ γ ms)) (a := a) (x := x) (y := y₄) _ _
    exact ⟨k2.trans p₄.1, (k3 p₄.2.1).2.trans er, (k3 p₄.2.1).1, k1 p₄.2.2⟩
  rw [tailT, hA, Option.getD_some, ht] at n₅
  have e₅ := heard_sealed n₅ (by rw [List.length_map, tl]; norm_num)
  generalize hy₆ : sealedAs (oracles τ γ ms) (mem a) y₅ _ _ = y₆ at e₅
  obtain ⟨c, c', k, n₆⟩ : ∃ c c' k, Party.node (oracles τ γ ms) (mem a) y₆ a = .deal c c' k := by
    rw [← hy₆, sealedAs_node (w := mem a), n₅, Plan.after_sealed_sealed, if_pos (polys_length ..), tailB, batch, if_neg (by norm_num)]
    exact ⟨_, _, _, rfl⟩
  have p₆ : Keeps x y₆ ∧ y₆.rho = rho := by
    obtain ⟨k1, -, -, k4⟩ := hy₆ ▸ sealed_keeps (O := (oracles τ γ ms)) (a := a) (x := x) (y := y₅) _ _
    exact ⟨k1 p₅.2.2.2, (k4 p₅.2.2.1).trans p₅.2.1⟩
  rw [back] at e₄ e₅
  refine ⟨y₂, y₃, y₄, y₅, y₆, b₁, b₃, ⟨mid_next hp e₁ (by rw [t₁, Party.speak]; simp only [n₂]; rfl),
    mid_next p₂.1 (x₁ := y₃) (by rw [Party.hear, n₂]; simp only [e₂, Except.map, hy₃])
      (by rw [toss_same (w := mem a) (fun _ _ e => by cases n₃.symm.trans e), Party.speak]; simp only [n₃, tailF]; rfl),
    mid_next p₃.1 e₃ (by rw [toss_same (w := mem a) (fun _ _ e => by cases n₄.symm.trans e), Party.speak]; simp only [n₄, tailR, p₄.2.1]; rfl),
    mid_next p₄.1 e₄ (by
      rw [toss_same (w := mem a) (fun _ _ e => by cases n₅.symm.trans e), Party.speak]
      simp only [n₅]
      exact if_neg fun h => by rw [p₅.2.1, hA] at h; cases h.2),
    mid_next p₅.1 e₅ (by
      rw [toss_same (w := mem a) (fun _ _ e => by cases n₆.symm.trans e), Party.speak]
      simp only [n₆, Party.relay, Helper.round, Helper.new, if_true, Except.bind]; rfl)⟩,
    ⟨fun _ _ e => (by cases n₂.symm.trans e), fun _ _ e => (by cases n₃.symm.trans e)⟩, ⟨p₄.1, p₄.2.1, _, _, n₄, back _⟩,
    ⟨p₅.1, p₅.2.2.1, _, _, n₅, back _⟩, p₆⟩
/-- The links and the dealings: three messages of zeros, then the zeros that each party deals. -/
theorem opening : ∃ x₁ x₂ x₃ x₄ : Party duo, ∃ b, (next (oracles τ γ ms) a ((mem a).start (oracles τ γ ms) 0) (List.replicate 32 0) = x₁ ∧ next (oracles τ γ ms) a x₁ (List.replicate 6272 0) = x₂ ∧
    next (oracles τ γ ms) a x₂ (List.replicate 3200 0) = x₃ ∧ next (oracles τ γ ms) a x₃ b = { x₄ with
      one := ((Helper.new _).round (oracles τ γ ms) (Party.first (oracles τ γ ms) (mem a) x₄ a) (Party.first (oracles τ γ ms) (mem a) x₄ a).task).2 }) ∧
    (x₁.phase = .keys ∧ x₂.phase = .ciphers ∧ x₃.phase = .deals) ∧ x₄.phase = .circuit ∧ x₄.view = [] ∧ ∀ p, ∀ u ∈ x₄.got p, u = 0 := by
  obtain ⟨o₁, l₁, e₁, n₁, m₁⟩ : ∃ o l, ((mem a).start (oracles τ γ ms) 0).link.first (oracles τ γ ms) flat = .ok (o, l) ∧ l.n = 3 ∧ l.me = a :=
    ⟨_, _, if_pos fun _ _ => rfl, rfl, rfl⟩
  obtain ⟨o₂, l₂, e₂, n₂, m₂⟩ : ∃ o l, l₁.second (oracles τ γ ms) flat (List.replicate 6272 0) = .ok (o, l) ∧ l.n = 3 ∧ l.me = a :=
    ⟨_, _, if_pos ⟨by rw [n₁, List.length_replicate], fun _ _ => ⟨rfl, rfl⟩⟩, n₁, m₁⟩
  obtain ⟨k, e₃⟩ : ∃ k, l₂.third (oracles τ γ ms) flat (List.replicate 3200 0) = .ok k := by
    have pe : l₂.peers.length = 2 := by rw [Linking.peers, n₂, m₂]; fin_cases a <;> decide
    unfold Linking.third
    simp only []
    rw [if_neg (by rw [n₂, List.length_replicate]; decide), if_neg (not_not.2 ?_)]
    · exact ⟨_, if_pos fun _ _ => rfl⟩
    · intro p hp
      have lt := List.idxOf_lt_length_of_mem hp
      rw [Linking.part, List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
      simp only [Linking.mac, oracles, if_neg (show label "link" ≠ label "keygen-batch" by decide)]
      exact (List.ofFn_const 32 0).symm
  generalize List.replicate 6272 (0 : Fin 256) = b₂ at e₂
  generalize List.replicate 3200 (0 : Fin 256) = b₃ at e₃
  generalize hy : ({ (mem a).start (oracles τ γ ms) 0 with phase := .deals, link := l₂, lasting := k.1, runKey := k.2 } : Party duo) = y
  let v : {x : Fin 3 → List Fq // ∀ p : Fin 3, (x p).length = (Party.sent (oracles τ γ ms) (mem a) y p 0 a).length} := ⟨fun p => Party.sent (oracles τ γ ms) (mem a) y p 0 a, fun _ => rfl⟩
  have small (p : Fin 3) : Small (v.1 p) := by
    have := count_le duo p
    simp only [GyreHelped.Small, v, Party.sent, Deal.formSent]
    split_ifs <;> simp [List.length_flatMap, Deal.forms]
    omega
  have rd : read (fun x : {x : Fin 3 → List Fq // ∀ p : Fin 3, (x p).length = (Party.sent (oracles τ γ ms) (mem a) y p 0 a).length} =>
      (ofFn fun p => wire (x.1 p)).flatten) (ofFn fun p => wire (v.1 p)).flatten = some v := read_enc fun u e => by
    have s (p) : Small (u.1 p) := by have := small p; rwa [GyreHelped.Small, u.2]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil] at e
    obtain ⟨a₀, e⟩ := wire_append_inj (s _) (small _) e
    obtain ⟨a₁, e⟩ := wire_append_inj (s _) (small _) e
    obtain ⟨a₂, -⟩ := wire_append_inj (s _) (small _) e
    exact Subtype.ext (_root_.funext fun p => by fin_cases p; exacts [a₀, a₁, a₂])
  refine ⟨{ (mem a).start (oracles τ γ ms) 0 with phase := .keys, link := l₁ }, { (mem a).start (oracles τ γ ms) 0 with phase := .ciphers, link := l₂ }, y,
    { y with phase := .circuit, got := fun p => if h : p < 3 then v.1 ⟨p, h⟩ else [] }, (ofFn fun p => wire (v.1 p)).flatten, ⟨?_, ?_, ?_, ?_⟩,
    ⟨rfl, rfl, hy ▸ rfl⟩, rfl, hy ▸ rfl, fun p u hu => ?_⟩
  · unfold next Party.round; simp only [show ((mem a).start (oracles τ γ ms) 0).phase = .start from rfl, show List.replicate 32 0 = (mem a).task from rfl, if_true, e₁, Except.map]
  · unfold next Party.round; simp only [e₂, Except.map]
  · unfold next Party.round; simp only [e₃, Except.map, if_pos (show (mem a).me < (mem a).c.M from a.2), ← hy]
  · refine helps_next (.inl (hy ▸ rfl)) (q := (?_, _)) ?_
    swap
    rw [Party.helps, show y.phase = .deals from hy ▸ rfl]
    dsimp only
    erw [rd]
    simp only [Party.relay, Helper.round, Helper.new, if_true, Except.bind]
    rfl
  · dsimp only at hu
    split_ifs at hu
    · exact formSent_zero _ _ _ _ _ u hu
    · cases hu
end Refine.GyreHelpedBatch.Witness.Crew
