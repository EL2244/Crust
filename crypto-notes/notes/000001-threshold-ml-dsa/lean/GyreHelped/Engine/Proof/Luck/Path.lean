import GyreHelped.Engine.Proof.Check.Rules
import GyreHelped.Engine.Proof.Check.Bounded
/-! # The coins that a batch reads

Along inputs that the plan of a batch accepts, the plan reads at most ten coins: the coin that joins the shows, one coin for
each of at most eight folds, and the coin of the degree test. `Plan.mass` adds, for each coin along the inputs, the most
values that the check's soundness may call bad there (`Plan.budget` of the node, after the shows before it), and at the degree
test's coin also the count `n` of the program's random sharings, which the degree test may miss. Past the caps of the check this
is at most `2^24 + 256` for a whole batch (`mass_batch`): the joining coin's budget is the count of shows, which the caps keep,
with `n`, at most `2^24`, and each fold's coin has a budget of 32. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Common Polynomial

variable {κ : ℕ} {S α β γ : Type}

namespace Plan

/-- The input fits the node: a dealing, lanes of as many shows, an echo, a take, as many polynomials as values for a list or a sealed
list, or a coin. -/
def Fits : Plan κ S α → Input κ → Prop
  | .deal .., .dealt => True
  | .show v _, .shown o => o.length = v.length
  | .echo _, .echoed => True
  | .take _, .taken => True
  | .list v _, .listed ps => ps.length = v.length
  | .coin _ _, .coin _ => True
  | .sealed v _, .sealed ps => ps.length = v.length
  | _, _ => False

/-- The plan accepts each input in turn. -/
def Along : Plan κ S α → List (Input κ) → Prop
  | _, [] => True
  | c, e :: V => c.Fits e ∧ (c.after e).Along V

/-- The most bad values of one coin: at a coin node, its budget after the shows of the inputs `W` before it, and `n` more at
the degree test's coin. -/
def cost (n : ℕ) (W : List (Input κ)) : Plan κ S α → Input κ → ℕ
  | .coin t k, .coin _ => (Plan.coin t k).budget (showCount W) + if t = .degree then n else 0
  | _, _ => 0

/-- The cost of the coins along the inputs `V`, after the inputs `W`. -/
def mass (n : ℕ) : Plan κ S α → List (Input κ) → List (Input κ) → ℕ
  | _, _, [] => 0
  | c, W, e :: V => c.cost n W e + (c.after e).mass n (W ++ [e]) V


theorem along_append {c : Plan κ S α} {V₁ V₂ : List (Input κ)} : c.Along (V₁ ++ V₂) ↔ c.Along V₁ ∧ (c.run V₁).Along V₂ := by
  induction V₁ generalizing c with
  | nil => simp [Along]
  | cons e V ih => simp [Along, ih, and_assoc]

theorem mass_append (n : ℕ) (c : Plan κ S α) (W V₁ V₂ : List (Input κ)) :
    c.mass n W (V₁ ++ V₂) = c.mass n W V₁ + (c.run V₁).mass n (W ++ V₁) V₂ := by
  induction V₁ generalizing c W with
  | nil => simp [mass]
  | cons e V ih => simp only [List.cons_append, mass, ih, run_cons, List.append_assoc, List.singleton_append, List.nil_append]; omega

theorem along_stop {V : List (Input κ)} (h : (Plan.stop : Plan κ S α).Along V) : V = [] := by
  cases V with
  | nil => rfl
  | cons e V => cases e <;> exact h.1.elim

theorem along_pass {a : α} {V : List (Input κ)} (h : (Plan.pass a : Plan κ S α).Along V) : V = [] := by
  cases V with
  | nil => rfl
  | cons e V => cases e <;> exact h.1.elim

end Plan

namespace Plan
variable (n : ℕ)
/-- From the plan `c`, after inputs `W` that meet `P`, any inputs that `c` accepts cost at most `B` until the plan stands at some
`K b`, with the inputs so far meeting `P' b`. -/
def Reach (c : Plan κ S α) (P : List (Input κ) → Prop) (K : β → Plan κ S α) (P' : β → List (Input κ) → Prop) (B : ℕ) :
    Prop :=
  ∀ W V, P W → c.Along V → ∃ V₁ V₂, V = V₁ ++ V₂ ∧ c.mass n W V₁ ≤ B ∧ (V₂ = [] ∨ ∃ b, c.run V₁ = K b ∧ P' b (W ++ V₁))

variable {n}
theorem Reach.trans {c : Plan κ S α} {P : List (Input κ) → Prop} {K : β → Plan κ S α} {P' : β → List (Input κ) → Prop}
    {B : ℕ} (h : Reach n c P K P' B) {K' : γ → Plan κ S α} {P'' : γ → List (Input κ) → Prop} {B' : ℕ}
    (h' : ∀ b, Reach n (K b) (P' b) K' P'' B') : Reach n c P K' P'' (B + B') := by
  intro W V hW hV
  obtain ⟨V₁, V₂, rfl, m₁, h₂⟩ := h W V hW hV
  rcases h₂ with rfl | ⟨b, e, hb⟩
  · exact ⟨V₁, [], by simp, m₁.trans (Nat.le_add_right _ _), .inl rfl⟩
  · have hV2 : (K b).Along V₂ := by rw [← e]; exact (along_append.1 hV).2
    obtain ⟨U₁, U₂, rfl, m₂, h₃⟩ := h' b (W ++ V₁) V₂ hb hV2
    refine ⟨V₁ ++ U₁, U₂, by simp, ?_, ?_⟩
    · rw [mass_append, e]; omega
    · rcases h₃ with rfl | ⟨b', e', hb'⟩
      · exact .inl rfl
      · exact .inr ⟨b', by rw [run_append, e, e'], by rwa [← List.append_assoc]⟩

theorem Reach.mono {c : Plan κ S α} {P : List (Input κ) → Prop} {K : β → Plan κ S α} {P' : β → List (Input κ) → Prop}
    {B B' : ℕ} (h : Reach n c P K P' B) (hB : B ≤ B') : Reach n c P K P' B' := fun W V hW hV =>
  let ⟨V₁, V₂, e, m, r⟩ := h W V hW hV; ⟨V₁, V₂, e, m.trans hB, r⟩

theorem Reach.weaken {c : Plan κ S α} {P Q : List (Input κ) → Prop} {K : β → Plan κ S α} {P' : β → List (Input κ) → Prop}
    {B : ℕ} (h : Reach n c P K P' B) (hQ : ∀ W, Q W → P W) : Reach n c Q K P' B := fun W V hW hV => h W V (hQ W hW) hV

/-- The plan stands at `K b` at once. -/
theorem reach_here {c : Plan κ S α} {P : List (Input κ) → Prop} {K : β → Plan κ S α} {P' : β → List (Input κ) → Prop}
    (b : β) (e : c = K b) (hP : ∀ W, P W → P' b W) : Reach n c P K P' 0 :=
  fun W V hW _ => ⟨[], V, rfl, by simp [mass], .inr ⟨b, e, by simpa using hP W hW⟩⟩

theorem reach_stop {P : List (Input κ) → Prop} {K : β → Plan κ S α} {P' : β → List (Input κ) → Prop} :
    Reach n (.stop : Plan κ S α) P K P' 0 :=
  fun _ V _ hV => ⟨V, [], by simp, by rw [along_stop hV]; simp [mass], .inl rfl⟩

theorem reach_ite {p : Prop} [Decidable p] {k : Plan κ S α} {P : List (Input κ) → Prop} {K : β → Plan κ S α}
    {P' : β → List (Input κ) → Prop} {B : ℕ} (h : ¬ p → Reach n k P K P' B) :
    Reach n (if p then .stop else k) P K P' B := by
  split_ifs with hp
  · exact reach_stop.mono (Nat.zero_le _)
  · exact h hp

/-- One input at a node. -/
theorem reach_one {c : Plan κ S α} {P : List (Input κ) → Prop} {P' : Input κ → List (Input κ) → Prop} {B : ℕ}
    (hB : ∀ W e, P W → c.Fits e → c.cost n W e ≤ B) (hP : ∀ W e, P W → c.Fits e → P' e (W ++ [e])) :
    Reach n c P (fun e => c.after e) (fun e W => c.Fits e ∧ P' e W) B := by
  intro W V hW hV
  cases V with
  | nil => exact ⟨[], [], rfl, by simp [mass], .inl rfl⟩
  | cons e V => exact ⟨[e], V, rfl, by simpa [mass] using hB W e hW hV.1, .inr ⟨e, rfl, hV.1, hP W e hW hV.1⟩⟩
end Plan

namespace Plan
variable {n : ℕ}

private theorem nil_reach {c : Plan κ S α} {W : List (Input κ)} {K : β → Plan κ S α} {P' : β → List (Input κ) → Prop}
    {B : ℕ} : ∃ V₁ V₂, ([] : List (Input κ)) = V₁ ++ V₂ ∧ c.mass n W V₁ ≤ B ∧ (V₂ = [] ∨ ∃ b, c.run V₁ = K b ∧ P' b (W ++ V₁)) :=
  ⟨[], [], rfl, by simp [mass], .inl rfl⟩

theorem reach_show (v : List (Show S)) (k : List (Fin κ → Fq) → Plan κ S α) {P : List (Input κ) → Prop}
    {P' : List (Fin κ → Fq) → List (Input κ) → Prop} (hP : ∀ W o, P W → o.length = v.length → P' o (W ++ [.shown o])) :
    Reach n (.show v k) P k P' 0 := by
  intro W V hW hV
  cases V with
  | nil => exact nil_reach
  | cons e V =>
    cases e with
    | shown o => exact ⟨[.shown o], V, rfl, by simp [mass, cost], .inr ⟨o, by simp only [run, List.foldl, after]; exact if_pos (hV.1 : o.length = v.length), hP W o hW hV.1⟩⟩
    | _ => exact hV.1.elim

theorem reach_deal (r c : ℕ) (k : Plan κ S α) {P Q : List (Input κ) → Prop} (hP : ∀ W, P W → Q (W ++ [.dealt])) :
    Reach n (.deal r c k) P (fun _ : Unit => k) (fun _ => Q) 0 := by
  intro W V hW hV
  cases V with
  | nil => exact nil_reach
  | cons e V =>
    cases e with
    | dealt => exact ⟨[.dealt], V, rfl, by simp [mass, cost], .inr ⟨(), rfl, hP W hW⟩⟩
    | _ => exact hV.1.elim

theorem reach_echo (k : Plan κ S α) {P Q : List (Input κ) → Prop} (hP : ∀ W, P W → Q (W ++ [.echoed])) :
    Reach n (.echo k) P (fun _ : Unit => k) (fun _ => Q) 0 := by
  intro W V hW hV
  cases V with
  | nil => exact nil_reach
  | cons e V =>
    cases e with
    | echoed => exact ⟨[.echoed], V, rfl, by simp [mass, cost], .inr ⟨(), rfl, hP W hW⟩⟩
    | _ => exact hV.1.elim

theorem reach_take (k : Plan κ S α) {P Q : List (Input κ) → Prop} (hP : ∀ W, P W → Q (W ++ [.taken])) :
    Reach n (.take k) P (fun _ : Unit => k) (fun _ => Q) 0 := by
  intro W V hW hV
  cases V with
  | nil => exact nil_reach
  | cons e V =>
    cases e with
    | taken => exact ⟨[.taken], V, rfl, by simp [mass, cost], .inr ⟨(), rfl, hP W hW⟩⟩
    | _ => exact hV.1.elim

theorem reach_list (v : List (S × ℕ)) (k : List Fq[X] → Plan κ S α) {P : List (Input κ) → Prop}
    {P' : List Fq[X] → List (Input κ) → Prop} (hP : ∀ W ps, P W → P' ps (W ++ [.listed ps])) :
    Reach n (.list v k) P k P' 0 := by
  intro W V hW hV
  cases V with
  | nil => exact nil_reach
  | cons e V =>
    cases e with
    | listed ps => exact ⟨[.listed ps], V, rfl, by simp [mass, cost], .inr ⟨ps, by simp only [run, List.foldl, after]; exact if_pos (hV.1 : ps.length = v.length), hP W ps hW⟩⟩
    | _ => exact hV.1.elim

theorem reach_sealed (v : List (S × ℕ)) (k : List Fq[X] → Plan κ S α) {P : List (Input κ) → Prop}
    {P' : List Fq[X] → List (Input κ) → Prop} (hP : ∀ W ps, P W → P' ps (W ++ [.sealed ps])) :
    Reach n (.sealed v k) P k P' 0 := by
  intro W V hW hV
  cases V with
  | nil => exact nil_reach
  | cons e V =>
    cases e with
    | sealed ps => exact ⟨[.sealed ps], V, rfl, by simp [mass, cost], .inr ⟨ps, by simp only [run, List.foldl, after]; exact if_pos (hV.1 : ps.length = v.length), hP W ps hW⟩⟩
    | _ => exact hV.1.elim

theorem reach_coin (t : Tag) (k : Ext Fq → Plan κ S α) {P : List (Input κ) → Prop} {P' : Ext Fq → List (Input κ) → Prop}
    {B : ℕ} (hB : ∀ W, P W → (Plan.coin t k).budget (showCount W) + (if t = .degree then n else 0) ≤ B)
    (hP : ∀ W r, P W → P' r (W ++ [.coin r])) : Reach n (.coin t k) P k P' B := by
  intro W V hW hV
  cases V with
  | nil => exact ⟨[], [], rfl, by simp [mass], .inl rfl⟩
  | cons e V =>
    cases e with
    | coin r => exact ⟨[.coin r], V, rfl, by simpa [mass, cost] using hB W hW, .inr ⟨r, rfl, hP W r hW⟩⟩
    | _ => exact hV.1.elim
end Plan


theorem showCount_append_shown {κ : ℕ} (W : List (Input κ)) (o : List (Fin κ → Fq)) :
    showCount (W ++ [.shown o]) = showCount W + o.length := by
  simp [showCount]
theorem showCount_append_of {κ : ℕ} (W : List (Input κ)) {e : Input κ} (he : ∀ o, e ≠ .shown o) :
    showCount (W ++ [e]) = showCount W := by
  cases e with
  | shown o => exact (he o rfl).elim
  | _ => simp [showCount]

namespace Plan
variable {n : ℕ}

/-! ## After a pass -/

theorem after_bind_of {c : Plan κ S α} (hc : ∀ a, c ≠ .pass a) (k : α → Plan κ S β) (e : Input κ) :
    (c.bind k).after e = (c.after e).bind k := by
  cases c <;> cases e <;> simp_all [bind, after] <;> split_ifs <;> rfl
theorem fits_bind_of {c : Plan κ S α} (hc : ∀ a, c ≠ .pass a) (k : α → Plan κ S β) (e : Input κ) :
    (c.bind k).Fits e ↔ c.Fits e := by
  cases c <;> cases e <;> simp_all [bind, Fits]
theorem cost_bind_of {c : Plan κ S α} (hc : ∀ a, c ≠ .pass a) (k : α → Plan κ S β) (W : List (Input κ)) (e : Input κ) :
    (c.bind k).cost n W e = c.cost n W e := by
  cases c with
  | pass a => exact (hc a rfl).elim
  | coin t k' =>
    cases e with
    | coin r => rcases t with ⟨_ | i⟩ | _ | _ <;> rfl
    | _ => rfl
  | _ => cases e <;> rfl

/-- Inputs along `c.bind k` are inputs along `c`, or inputs along `c` to a pass and then inputs along `k` of its result; the cost of
the coins adds up. -/
theorem along_bind {c : Plan κ S α} {k : α → Plan κ S β} {V : List (Input κ)} (h : (c.bind k).Along V) :
    (c.Along V ∧ ∀ W, (c.bind k).mass n W V = c.mass n W V) ∨
    ∃ V₁ V₂ a, V = V₁ ++ V₂ ∧ c.Along V₁ ∧ c.run V₁ = .pass a ∧ (k a).Along V₂ ∧
      ∀ W, (c.bind k).mass n W V = c.mass n W V₁ + (k a).mass n (W ++ V₁) V₂ := by
  induction V generalizing c with
  | nil => exact .inl ⟨trivial, fun W => by simp [mass]⟩
  | cons e V ih =>
    by_cases hp : ∃ a, c = .pass a
    · obtain ⟨a, rfl⟩ := hp
      exact .inr ⟨[], e :: V, a, rfl, trivial, rfl, h, fun W => by simp [mass, bind]⟩
    · push_neg at hp
      have hf : c.Fits e := (fits_bind_of hp k e).1 h.1
      have h' : ((c.after e).bind k).Along V := by rw [← after_bind_of hp]; exact h.2
      rcases ih h' with ⟨hV, hm⟩ | ⟨V₁, V₂, a, rfl, h₁, hr, h₂, hm⟩
      · exact .inl ⟨⟨hf, hV⟩, fun W => by simp only [mass, cost_bind_of hp, after_bind_of hp, hm]⟩
      · refine .inr ⟨e :: V₁, V₂, a, rfl, ⟨hf, h₁⟩, hr, h₂, fun W => ?_⟩
        simp only [List.cons_append, mass, cost_bind_of hp, after_bind_of hp, hm]
        rw [List.append_assoc, List.singleton_append]; omega

variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)

theorem reach_coinPlan (τ' : ℕ → S) (i : ℕ) (tag : Tag) (k : Ext Fq → Plan g.κ S α) {P : List (Input g.κ) → Prop}
    {P' : Ext Fq → List (Input g.κ) → Prop} {B : ℕ}
    (hB : ∀ W ps, P W → (Plan.coin tag k).budget (showCount (W ++ [.listed ps])) + (if tag = .degree then n else 0) ≤ B)
    (hP : ∀ W ps r, P W → P' r (W ++ [.listed ps] ++ [.coin r])) :
    Reach n (coinPlan g τ' i tag k) P k P' B := by
  unfold coinPlan
  refine ((reach_list _ _ (P' := fun ps W => ∃ W₀, P W₀ ∧ W = W₀ ++ [.listed ps]) fun W ps hW => ⟨W, hW, rfl⟩).trans
    fun ps => reach_coin (B := B) _ _ ?_ ?_).mono (by simp)
  · rintro W ⟨W₀, hW₀, rfl⟩; exact hB W₀ ps hW₀
  · rintro W r ⟨W₀, hW₀, rfl⟩; exact hP W₀ ps r hW₀

/-- Anything: the inputs after the joining coin need no condition, since the budget of a fold's coin is 32 whatever came
before. -/
abbrev Any (_ : List (Input g.κ)) : Prop := True

theorem reach_fold (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) {R : ℕ} {Kf : γ → Plan g.κ S α}
    {Pf : γ → List (Input g.κ) → Prop} (hk : ∀ i' r F G H, Reach n (k i' r F G H) (Any g) Kf Pf R) :
    Reach n (fold g pub τ' f K lo a b i len u v z k) (Any g) Kf Pf (32 + R) := by
  unfold fold
  refine Reach.mono (B := 0 + (32 + R)) ?_ (by omega)
  refine (reach_show _ _ (P' := fun _ => Any g) fun _ _ _ _ => trivial).trans fun o => ?_
  dsimp only
  refine Reach.mono (B := 0 + (32 + R)) ?_ (by omega)
  refine (reach_echo _ (Q := Any g) fun _ _ => trivial).trans fun _ => ?_
  refine (reach_coinPlan g τ' _ _ _ (P' := fun _ => Any g) (B := 32) ?_ fun _ _ _ _ => trivial).trans
    fun r => reach_ite fun _ => hk _ _ _ _ _
  intro W ps _; simp [budget]

theorem reach_folds (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) {R : ℕ} {Kf : γ → Plan g.κ S α}
    {Pf : γ → List (Input g.κ) → Prop} (hl : ∀ i F G H, Reach n (last i F G H) (Any g) Kf Pf R) :
    ∀ fuel f i len u v z, Reach n (foldsTo g pub τ' last fuel f i len u v z) (Any g) Kf Pf (32 * fuel + R)
  | 0, _, _, _, _, _, _ => by simp only [foldsTo]; exact reach_stop.mono (Nat.zero_le _)
  | fuel + 1, f, i, len, u, v, z => by
    simp only [foldsTo]
    split_ifs
    · exact (reach_fold g pub τ' _ _ _ _ _ _ _ _ _ _ _ fun i' _ F G H =>
        reach_folds τ' last hl fuel (f + 1) i' ((len + 15) / 16) F G H).mono (by ring_nf; omega)
    · exact (reach_fold g pub τ' _ _ _ _ _ _ _ _ _ _ _ fun i' _ F G H => hl i' (F 0) (G 0) H).mono (by ring_nf; omega)

theorem reach_lastOpen (τ τ' : ℕ → S) (i : ℕ) (F G H : Ext S) (k : Plan g.κ S α) {R : ℕ} {Kf : γ → Plan g.κ S α}
    {Pf : γ → List (Input g.κ) → Prop} (hk : Reach n k (Any g) Kf Pf R) :
    Reach n (lastOpen g n τ τ' i F G H k) (Any g) Kf Pf (n + R) := by
  unfold lastOpen
  refine Reach.mono (B := 0 + (n + R)) ?_ (by omega)
  refine (reach_echo _ (Q := Any g) fun _ _ => trivial).trans fun _ => ?_
  refine (reach_coin (B := n) _ _ (P' := fun _ => Any g) ?_ fun _ _ _ => trivial).trans fun δ => ?_
  · intro W _; simp [budget]
  refine Reach.mono (B := 0 + R) ?_ (by omega)
  refine (reach_list _ _ (P' := fun _ => Any g) fun _ _ _ => trivial).trans fun ps => ?_
  by_cases h : ∀ s : Fin g.κ, (laneExt ps 0 s).mul (laneExt ps 16 s) = laneExt ps 32 s
  · rw [if_pos h]
    exact ((reach_echo _ (Q := Any g) fun _ _ => trivial).trans fun _ => hk).mono (by omega)
  · rw [if_neg h]; exact reach_stop.mono (Nat.zero_le _)

theorem reach_check (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) {R : ℕ}
    {Kf : γ → Plan g.κ S α} {Pf : γ → List (Input g.κ) → Prop} (hk : Reach n k (Any g) Kf Pf R) :
    Reach n (check g pub n τ τ' log k) (fun W => showCount W ≤ log.length) Kf Pf (2 ^ 24 + 256 + R) := by
  simp only [check_to]
  unfold checkTo
  dsimp only
  refine reach_ite fun hcap => ?_
  have hn : n + log.length ≤ 2 ^ 24 := by omega
  have keep : ∀ e : Input g.κ, (∀ o, e ≠ .shown o) → ∀ W : List (Input g.κ),
      showCount W ≤ log.length → showCount (W ++ [e]) ≤ log.length :=
    fun e h W hW => by rw [showCount_append_of W h]; exact hW
  refine Reach.mono (B := 0 + (0 + (0 + (0 + (log.length + (32 * 8 + (n + R))))))) ?_ (by omega)
  refine (reach_deal _ _ _ (Q := fun W => showCount W ≤ log.length) (keep .dealt (by simp))).trans fun _ => ?_
  refine (reach_echo _ (Q := fun W => showCount W ≤ log.length) (keep .echoed (by simp))).trans fun _ => ?_
  refine (reach_take _ (Q := fun W => showCount W ≤ log.length) (keep .taken (by simp))).trans fun _ => ?_
  refine (reach_echo _ (Q := fun W => showCount W ≤ log.length) (keep .echoed (by simp))).trans fun _ => ?_
  refine (reach_coinPlan g τ' _ _ _ (P' := fun _ => Any g) (B := log.length) ?_ fun _ _ _ _ => trivial).trans
    fun γ => ?_
  · intro W ps hW
    simpa [budget, showCount_append_of W (e := .listed ps) (by simp)] using hW
  exact reach_folds g pub τ' _ (fun i F G H => reach_lastOpen g τ τ' i F G H k hk) 8 0 _ _ _ _ _

theorem reach_circ {K : α → List (Show S × (Fin g.κ → Fq)) → Plan g.κ S β} {Kf : γ → Plan g.κ S β}
    {Pf : γ → List (Input g.κ) → Prop} {B : ℕ}
    (hK : ∀ a log, Reach n (K a log) (fun W => showCount W ≤ log.length) Kf Pf B) :
    ∀ (c : Circ g.κ S α) log, Reach n (c.plan K log) (fun W => showCount W ≤ log.length) Kf Pf B
  | .ret a, log => hK a log
  | .ask v c, log => by
    show Reach n (.show v fun o => (c o).plan K (log ++ v.zip o)) _ Kf Pf B
    refine Reach.mono (B := 0 + B) ?_ (by omega)
    refine (reach_show v _ (P' := fun o W => showCount W ≤ (log ++ v.zip o).length)
      fun W o hW ho => ?_).trans fun o => reach_circ hK (c o) (log ++ v.zip o)
    rw [showCount_append_shown, List.length_append, List.length_zip, ho, Nat.min_self]
    omega

/-- **The coins of a batch.** From the start of a batch, after inputs with no show, the coins along any inputs that it accepts
cost at most `2^24 + 256` before it passes. -/
theorem reach_batch (nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) :
    Reach n (batch g pub n nC τ τ' c) (fun W => showCount W = 0) (fun a => .pass a) (fun _ => Any g) (2 ^ 24 + 256) := by
  unfold batch
  refine reach_ite fun _ => ?_
  refine Reach.mono (B := 0 + (0 + (2 ^ 24 + 256 + 0))) ?_ (by omega)
  refine (reach_deal _ _ _ (Q := fun W => showCount W = 0) fun W hW => by
    rw [showCount_append_of W (by simp)]; exact hW).trans fun _ => ?_
  refine (reach_take _ (Q := fun W => showCount W ≤ ([] : List (Show S × (Fin g.κ → Fq))).length)
    fun W hW => by rw [showCount_append_of W (by simp)]; simp [hW]).trans fun _ => ?_
  exact reach_circ g (fun a log => reach_check g pub τ τ' log (.pass a) (reach_here a rfl fun _ h => h)) c []

/-- Along any inputs that a batch accepts, after inputs with no show, its coins cost at most `2^24 + 256`. -/
theorem mass_batch (nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) {W V : List (Input g.κ)} (hW : showCount W = 0)
    (hV : (batch g pub n nC τ τ' c).Along V) : (batch g pub n nC τ τ' c).mass n W V ≤ 2 ^ 24 + 256 := by
  obtain ⟨V₁, V₂, rfl, m, h⟩ := reach_batch (n := n) g pub nC τ τ' c W V hW hV
  rcases h with rfl | ⟨a, e, -⟩
  · simpa using m
  · have e' : (batch g pub n nC τ τ' c).run V₁ = .pass a := e
    have : V₂ = [] := along_pass (a := a) (by rw [← e']; exact (along_append.1 hV).2)
    subst this; simpa using m
end Plan
end GyreHelped.Engine
