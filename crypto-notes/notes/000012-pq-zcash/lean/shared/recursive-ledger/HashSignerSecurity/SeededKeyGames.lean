import HashSignerSecurity.QueryRenaming
import HashSignerSecurity.QuantumForgeryBound
/-! Games over keys with secret seeds, and one layer of derivation by a random function. -/
open Finset BigOperators Classical Function
namespace HashSigs.SeedDerive
open QuantumForgery
/-- F: the public functions; use: the game's answer for a key; ev: an evaluation; win reads the
seed of the target and the set of its uses; lim bounds the uses of each key. -/
structure Game where
  (F Sd X Y A O : Type)
  [fF : Fintype F]
  [nF : Nonempty F]
  [fS : Fintype Sd]
  [nS : Nonempty Sd]
  [nY : Nonempty Y]
  [nO : Nonempty O]
  use : F → Sd → X → A
  ev : F → Y → A
  win : F → Sd → O → Set X → Prop
  lim : Set X → Prop
  lim0 : lim ∅
attribute [instance] Game.fF Game.nF Game.fS Game.nS Game.nY Game.nO
inductive Qy (U X Y : Type) | use (u : U) (x : X) | corrupt (u : U) | ev (y : Y)
def Qy.isEv {U X Y : Type} : Qy U X Y → Prop
  | .ev _ => True
  | _ => False
/-- A corrupted key is not used again. -/
def Ord {U X Y α : Type} (θ : Hs (Qy U X Y) α) : Prop :=
  ∀ η u x a, (.use u x, a) :: η <:+ θ → ¬ asked η (.corrupt u)
namespace Game
variable (G : Game) {U : Type}
def ans (f : G.F) (s : U → G.Sd) : Qy U G.X G.Y → G.A ⊕ G.Sd
  | .use u x => .inl (G.use f (s u) x)
  | .corrupt u => .inr (s u)
  | .ev y => .inl (G.ev f y)
def Wins {α : Type} (f : G.F) (s : U → G.Sd) (o : U × G.O) (θ : Hs (Qy U G.X G.Y) α) : Prop :=
  G.win f (s o.1) o.2 {x | asked θ (.use o.1 x)} ∧ ¬ asked θ (.corrupt o.1) ∧
    (∀ u, G.lim {x | asked θ (.use u x)}) ∧ Ord θ
/-- A bound of the shape of the forgery bound, for seeds drawn as law u of independent uniform coins. -/
def Sec [Fintype U] {C : Type} [Fintype C] (law : U → C → G.Sd) (a b φ : ℝ) : Prop :=
  ∀ (R : Reg (Qy U G.X G.Y) (G.A ⊕ G.Sd)) (p : Prog R (U × G.O)) (ψ : R.St) (q c : ℕ),
    (∀ x, (R.pt x).isEv) → ‖ψ‖ = 1 → nq p q → nc Qy.isEv p c →
    √(𝔼 ω : G.F × (U → C), prob (fun _ => G.ans ω.1 fun u => law u (ω.2 u))
      (G.Wins ω.1 fun u => law u (ω.2 u)) p [] ψ) ≤ 2 * q * a + √(c * b + φ)
/-- Devices hold masters; account l has the seed h(master, l); at most r accounts a device, with
labels chosen at any time; sibling outputs are public; one evaluation shows a whole slice of h. -/
@[reducible] noncomputable def derive (S0 Lab Sib : Type) [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab]
    [Fintype Sib] [Nonempty Sib] (r : ℕ) : Game where
  F := G.F × (S0 → (Lab → G.Sd) × Sib)
  Sd := S0
  X := Lab × G.X
  Y := G.Y ⊕ S0
  A := (G.A × Sib) ⊕ G.A ⊕ ((Lab → G.Sd) × Sib)
  O := Lab × G.O
  use f s x := .inl (G.use f.1 ((f.2 s).1 x.1) x.2, (f.2 s).2)
  ev f := Sum.elim (fun y => .inr (.inl (G.ev f.1 y))) fun s => .inr (.inr (f.2 s))
  win f s o Xs := G.win f.1 ((f.2 s).1 o.1) o.2 {x | (o.1, x) ∈ Xs} ∧ ∃ x, (o.1, x) ∈ Xs
  lim Xs := Set.ncard {l | ∃ x, (l, x) ∈ Xs} ≤ r ∧ ∀ l, G.lim {x | (l, x) ∈ Xs}
  lim0 := ⟨by simp, fun _ => G.lim0⟩
end Game

section lists
open OracleWorlds
variable {D Lab X Y α : Type}
noncomputable def stp (θ : Hs (Qy D (Lab × X) Y) α) (d : D) (l : List Lab) : Qy D (Lab × X) Y → List Lab
  | .use d' x => if d' = d ∧ ¬ asked θ (.corrupt d) then ins l x.1 else l
  | _ => l
noncomputable def lab : Hs (Qy D (Lab × X) Y) α → D → List Lab
  | [], _ => []
  | e :: θ, d => stp θ d (lab θ d) e.1
theorem stp_cases (θ : Hs (Qy D (Lab × X) Y) α) (d l q) :
    stp θ d l q = l ∨ ∃ x, q = .use d x ∧ ¬ asked θ (.corrupt d) ∧ stp θ d l q = ins l x.1 := by
  cases q with
  | use d' x =>
    by_cases k : d' = d ∧ ¬ asked θ (.corrupt d)
    · right; obtain ⟨rfl, k⟩ := k; exact ⟨x, rfl, k, by simp [stp, k]⟩
    · left; simp only [stp, if_neg k]
  | _ => left; rfl
theorem lab_nodup (θ : Hs (Qy D (Lab × X) Y) α) (d) : (lab θ d).Nodup := by
  induction θ with
  | nil => simp [lab]
  | cons e θ ih =>
    rw [lab]
    rcases stp_cases θ d (lab θ d) e.1 with h | ⟨x, -, -, h⟩ <;> rw [h]
    · exact ih
    · exact ins_nodup _ ih
theorem lab_prefix_mono {η θ : Hs (Qy D (Lab × X) Y) α} (h : η <:+ θ) (d) :
    lab η d <+: lab θ d ∧ (asked η (.corrupt d) → lab θ d = lab η d) := by
  obtain ⟨s, rfl⟩ := h
  induction s with
  | nil => exact ⟨List.prefix_rfl, fun _ => rfl⟩
  | cons e s ih =>
    rw [List.cons_append, lab]
    rcases stp_cases (s ++ η) d (lab (s ++ η) d) e.1 with h | ⟨x, -, c, h⟩ <;> rw [h]
    · exact ih
    · exact ⟨ih.1.trans (ins_pre _ _), fun k => absurd (asked_up (List.suffix_append _ _) k) c⟩
theorem lab_mem_asked (θ : Hs (Qy D (Lab × X) Y) α) (d y) (h : y ∈ lab θ d) : ∃ x, asked θ (.use d (y, x)) := by
  induction θ with
  | nil => simp [lab] at h
  | cons e θ ih =>
    have ih' : y ∈ lab θ d → ∃ x, asked (e :: θ) (.use d (y, x)) :=
      fun h => (ih h).imp fun o k => asked_up (List.suffix_cons _ _) k
    rw [lab] at h
    rcases stp_cases θ d (lab θ d) e.1 with k | ⟨x, a, -, k⟩ <;> rw [k] at h
    · exact ih' h
    · rcases (mem_ins _ _ _).1 h with h | rfl
      · exact ih' h
      · exact ⟨x.2, by rw [asked_cons]; exact Or.inl a⟩
theorem asked_mem_lab {θ : Hs (Qy D (Lab × X) Y) α} {d x} (c : ¬ asked θ (.corrupt d) ∨ Ord θ) (h : asked θ (.use d x)) :
    x.1 ∈ lab θ d := by
  obtain ⟨η, a, s⟩ := asked_suf h
  apply (lab_prefix_mono s d).1.subset
  have : ¬ asked η (.corrupt d) := c.elim (fun c k => c (asked_up (suf_tail s) k)) fun c => c _ _ _ _ s
  simp [lab, stp, this, mem_ins]
theorem lab_length_le [Finite Lab] (θ : Hs (Qy D (Lab × X) Y) α) (d) :
    (lab θ d).length ≤ Set.ncard {l | ∃ x, asked θ (.use d (l, x))} := by
  rw [← List.toFinset_card_of_nodup (lab_nodup θ d), ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun y hy => lab_mem_asked θ d y (by simpa using hy)) (Set.toFinite _)
theorem same_idx {η θ : Hs (Qy D (Lab × X) Y) α} (s : η <:+ θ) {d y} (h : y ∈ lab η d) (i : ℕ) :
    (lab θ d)[i]? = some y ↔ (lab η d)[i]? = some y := by
  refine ⟨fun a => ?_, pre_get (lab_prefix_mono s d).1⟩
  obtain ⟨j, b⟩ := List.getElem?_of_mem h
  rwa [get_inj (lab_nodup θ d) a (pre_get (lab_prefix_mono s d).1 b)]
end lists
theorem ord_cons {U X Y α : Type} {θ : Hs (Qy U X Y) α} {q a} :
    Ord ((q, a) :: θ) ↔ (∀ u x, q = .use u x → ¬ asked θ (.corrupt u)) ∧ Ord θ := by
  refine ⟨fun h => ⟨fun u x e => h θ u x a (e ▸ List.suffix_rfl),
    fun η u x b s => h η u x b (s.trans (List.suffix_cons _ _))⟩, fun h η u x b s => ?_⟩
  rcases List.suffix_cons_iff.1 s with k | k
  · injection k with k1 k2; injection k1 with k1; exact k2 ▸ h.1 u x k1.symm
  · exact h.2 _ _ _ _ k
theorem nc_succ {Q A O : Type} {R : Reg Q A} {ev : Q → Prop} (p : Prog R O) (c) (h : nc ev p c) :
    nc ev p (c + 1) := by
  induction p generalizing c with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ (h i)
  | qry p ih => exact ih _ h
  | ask y nx ih => obtain ⟨c', e, h⟩ := h; exact ⟨c' + 1, by omega, fun a => ih _ _ (h _)⟩
noncomputable def orcL {Q A : Type} (R : Reg Q A) (F : Q → A) : R.St →ₗ[ℂ] R.St where
  toFun := orc F
  map_add' := orc_add F
  map_smul' c ψ := by ext i; simp [orc]

theorem birthday' {D C W : Type} [Fintype D] [Fintype C] [Nonempty C] (law : D → C → W) (μ : ℝ) (h0 : 0 ≤ μ)
    (h : ∀ d x, pr (fun c => law d c = x) ≤ μ) :
    pr (fun ω : D → C => ¬ Injective fun d => law d (ω d)) ≤ crd D ^ 2 * μ := by
  calc _ ≤ pr (fun ω : D → C => ∃ x : D × D, x.2 ≠ x.1 ∧ law x.1 (ω x.1) = law x.2 (ω x.2)) := by
        refine pr_mono fun ω hω => ?_
        simp only [Injective, not_forall] at hω
        obtain ⟨a, b, hab, hne⟩ := hω
        exact ⟨(a, b), Ne.symm hne, hab⟩
    _ ≤ ∑ _x : D × D, μ := by
        refine (pr_exists _).trans (sum_le_sum fun x _ => ?_)
        let l : Lens (D → C) C := ⟨fun ω => ω x.1, fun ω v => update ω x.1 v, by simp, by simp⟩
        unfold pr
        rw [l.expect]
        refine expect_le univ_nonempty fun ω _ => le_trans (pr_mono fun v hv => ?_) (h x.1 (law x.2 (ω x.2)))
        simpa [l, hv.1] using hv.2
    _ = _ := by simp [crd, sq]
end HashSigs.SeedDerive
