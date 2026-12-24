import Gyre.Records.Late.Proof.StepHelp
/-! # The relation after a change of one process -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem find_zipIdx_set {α : Type} (l : List α) (n k : ℕ) (a b : α) (hb : l[n]? = some b) (f : α → Bool) (hf : f a = f b) :
    ((l.set n a).zipIdx k).find? (fun y => f y.1) = ((l.zipIdx k).find? fun y => f y.1).map fun y => if y.2 = n + k then (a, n + k) else y := by
  induction l generalizing n k with
  | nil => simp at hb
  | cons c l ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simp only [List.set_cons_zero, List.zipIdx_cons, List.find?_cons, hf, zero_add]
      cases hc : f c
      · simp only
        cases hr : (l.zipIdx (k + 1)).find? fun y => f y.1 with
        | none => rfl
        | some y =>
          have hm := List.mem_of_find?_eq_some hr
          have : k + 1 ≤ y.2 := (List.mem_zipIdx hm).1
          simp [show y.2 ≠ k by omega]
      · simp
    | succ n =>
      simp only [List.getElem?_cons_succ] at hb
      simp only [List.set_cons_succ, List.zipIdx_cons, List.find?_cons]
      cases hc : f c
      · simp only
        rw [ih n (k + 1) hb]
        congr 1; funext y
        rw [show n + (k + 1) = n + 1 + k by omega]
      · simp

/-- Replacing a process by one with the same party and batch keeps the index that a member lookup finds. -/
theorem member_set (s : State κ) {n : ℕ} {x x₁ : Proc κ} (hx : s.procs[n]? = some x) (hp : x₁.party = x.party) (hb : x₁.batch = x.batch)
    (sid : κ.Digest) (i : Party p) : ({ s with procs := s.procs.set n x₁ } : State κ).member sid i =
      (s.member sid i).map fun y => if y.2 = n then (x₁, n) else y := by
  unfold State.member
  have := find_zipIdx_set s.procs n 0 x₁ x hx (fun y => decide (y.party = i ∧ y.batch.map (·.1) = some sid)) (by simp [hp, hb])
  simpa using this

theorem mem_set_cases {α : Type} {l : List α} {n : ℕ} {a y : α} (h : y ∈ l.set n a) : y = a ∨ y ∈ l := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact .inr h
  · exact .inl h
theorem mem_set_self {α : Type} {l : List α} {n : ℕ} {a b : α} (hb : l[n]? = some b) : a ∈ l.set n a := by
  have hn : n < l.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
  exact List.mem_iff_getElem.2 ⟨n, by simpa using hn, by simp⟩
theorem mem_set_other {α : Type} {l : List α} {n : ℕ} {a b y : α} (hb : l[n]? = some b) (hy : y ∈ l) : y ∈ l.set n a ∨ y = b := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hy
  by_cases e : m = n
  · subst e; right; simp_all
  · left; exact List.mem_iff_getElem.2 ⟨m, by simpa using hm, by simp [Ne.symm e]⟩

/-- Changing one process, with no change of its party, job, batch or header, and only new claims, keeps the relation. -/
theorem rel_set {ρ : Record κ} {ω : Coins p} {s : State κ} {s' : Reshare.State p} (hr : Rel Γ H E ρ ω s s') {n : ℕ} {x x₁ : Proc κ}
    (hx : s.procs[n]? = some x) (hp : x₁.party = x.party) (hb : x₁.batch = x.batch) (hj : x₁.job = x.job) (ho : x₁.own = x.own)
    (hpts : ∀ V ∈ x₁.seen, ∃ W ∈ x.seen, W.D = V.D ∧ x₁.points = x.points) (hsub : ∀ c ∈ x.said, c ∈ x₁.said)
    (said' : List (Party p × Sid p × Statement p))
    (hsaid : ∀ e, e ∈ said' ↔ e ∈ s'.said ∨ ∃ c ∈ x₁.said, c ∉ x.said ∧ ∃ b ∈ x.batch, e = (x.party, sid' ρ b.1, claim' ρ c.1)) :
    Rel Γ H E ρ ω { s with procs := s.procs.set n x₁ } { s' with procs := s'.procs.set n (proc' ρ x₁), said := said' } where
  procs := by simp [hr.procs, List.map_set]
  said j sid y := by
    rw [hsaid, hr.said]
    constructor
    · rintro (⟨x', hx', rfl, b, hb', rfl, c, hc, rfl⟩ | ⟨c, hc, -, b, hb', he⟩)
      · rcases mem_set_other (a := x₁) hx hx' with h | rfl
        · exact ⟨x', h, rfl, b, hb', rfl, c, hc, rfl⟩
        · exact ⟨x₁, mem_set_self hx, hp, b, hb ▸ hb', rfl, c, hsub c hc, rfl⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨x₁, mem_set_self hx, hp, b, hb ▸ hb', rfl, c, hc, rfl⟩
    · rintro ⟨x', hx', rfl, b, hb', rfl, c, hc, rfl⟩
      rcases mem_set_cases hx' with rfl | h
      · by_cases hcx : c ∈ x.said
        · exact .inl ⟨x, List.mem_of_getElem? hx, hp.symm, b, hb ▸ hb', rfl, c, hcx, rfl⟩
        · exact .inr ⟨c, hc, hcx, b, hb ▸ hb', by rw [hp]⟩
      · exact .inl ⟨x', h, rfl, b, hb', rfl, c, hc, rfl⟩
  disclosed j a := by rw [hr.disclosed]; simp only [member_set s hx hp hb, Option.isSome_map]
  disk := hr.disk
  first := hr.first
  own m y hy b hyb k hk := by
    by_cases e : m = n
    · subst e
      have hn : m < s.procs.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
      simp only [List.getElem?_set_self hn, Option.some.injEq] at hy
      subst hy
      rw [hp, hj]
      exact hr.own m x hx b (hb ▸ hyb) k (ho ▸ hk)
    · have : s.procs[m]? = some y := by simpa [List.getElem?_set, Ne.symm e] using hy
      exact hr.own m y this b hyb k hk
  points y hy b hyb V hV i hi hiC m hm := by
    rw [member_set s hx hp hb] at hm
    obtain ⟨m₀, hm₀, rfl⟩ := Option.mem_map.1 hm
    have hidx : (if m₀.2 = n then (x₁, n) else m₀).2 = m₀.2 := by split <;> simp_all
    rw [hidx]
    rcases mem_set_cases hy with rfl | h
    · obtain ⟨W, hW, hWD, hpt⟩ := hpts V hV
      rw [hpt, hj, hp]
      exact hr.points x (List.mem_of_getElem? hx) b (hb ▸ hyb) W hW i (hWD ▸ hi) hiC m₀ hm₀
    · exact hr.points y h b hyb V hV i hi hiC m₀ hm₀
  gifts := hr.gifts
theorem set_self_of {α : Type} {l : List α} {n : ℕ} {a : α} (h : l[n]? = some a) : l.set n a = l := by
  apply List.ext_getElem?; intro i
  rw [List.getElem?_set]; split_ifs with e <;> simp_all
theorem Chain.mono_s {l l' : List (Entry κ)} {h : κ.Digest} {r : View p} {V : κ.Digest} (c : Chain l h r V) (hl : ∀ e ∈ l, e ∈ l') :
    Chain l' h r V := by
  induction c with
  | nil => exact .nil
  | snoc _ hm ih => exact .snoc ih (hl _ hm)
/-- The transcript of a process, translated. -/
theorem viewAt_of {ν} {F : Format κ} {ρ : Record κ} (hf : Facts F Γ H E ν ρ)
    {s : State κ} (hi : Inv ν s) (hu : Under ρ s) {x : Proc κ} (hx : x ∈ s.procs) {b} (hb : x.batch = some b) {V : Seen κ}
    (hV : x.seen = some V) {rest : View p} {d : κ.Digest} (hr : rest <+: V.rest) (hc : Chain s.log V.head rest d) :
    viewAt ρ d = view ρ V.head rest := by
  obtain ⟨-, -, -, h, u, hfirst, -⟩ := hi.tested x hx b hb V hV
  exact hf.viewAt_eq _ _ _ ⟨_, _, _, _, _, _, log_sub hu hfirst⟩ (hc.mono_s fun e he => log_sub hu he)
theorem Proc.Grows.refl_s (x : Proc κ) : x.Grows x :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => ⟨h, rfl⟩, fun V h => ⟨V, h, rfl, rfl, List.prefix_refl _, rfl, rfl⟩⟩
theorem grows_set {s : State κ} {n : ℕ} {x x₁ : Proc κ} (hx : s.procs[n]? = some x) (hg : x.Grows x₁) :
    ∀ (m : ℕ) y, s.procs[m]? = some y → ∃ y', (s.procs.set n x₁)[m]? = some y' ∧ y.Grows y' := by
  intro m y hy
  by_cases e : m = n
  · subst e
    have hn : m < s.procs.length := by by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
    rw [hx] at hy; cases hy
    exact ⟨x₁, by simp [List.getElem?_set_self hn], hg⟩
  · exact ⟨y, by simp [List.getElem?_set, Ne.symm e, hy], .refl_s y⟩
end Gyre.Records.Late
