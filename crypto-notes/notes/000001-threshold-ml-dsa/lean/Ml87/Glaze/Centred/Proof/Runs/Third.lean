import Ml87.Glaze.Centred.Proof.Runs.Deal
-- A copy of `Glaze.Centred.Proof.Runs.Third` at the constants of ML-DSA-87.
/-! # Honest key generation: round 3 -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop} {u α β γ : Type} {L : PMF γ}
variable {R₀ Qa Qs Qr : ℕ} {K : Crew Γ π} {z : Conf π D test own binds} {g : Fn Γ π} {i : Party Γ.ρ} {b : Base Γ π} {T : Whole Γ π}

/-- What party `i` draws of the deal `d`: all that it holds but `u₀`. -/
def mine (d : Deal Γ.ρ) (i : Party Γ.ρ) : Deal Γ.ρ := ⟨(d.heldBy i).piece, fun G => if i ∈ G then d.estimate G else 0⟩
theorem shift_mine (d : Deal Γ.ρ) (v : Pair) : shift (mine d i) v = (shift d (v - d.estimate ∅)).heldBy i := by
  refine congrArg (Deal.mk _) (funext fun G => ?_)
  by_cases e : G = ∅
  · subst e; simp [mine, shift]
  · simp [mine, shift, e]
/-- A check reads only the pieces and estimates of its party. -/
theorem clear_congr (un : Unweighted Γ.Δ) {d d' : Deal Γ.ρ} (e : mine d i = mine d' i) : Clear Γ.Δ test d i ↔ Clear Γ.Δ test d' i := by
  have a (d : Deal Γ.ρ) (S) : Γ.Δ.rest d S i = (mine d i).share S i - Γ.Δ.cut S i (mine d i).estimate := by
    rw [Dealer.rest, ← un S i (d.heldBy i).estimate 0]
    refine congrArg (fun e => (d.heldBy i).share S i - Γ.Δ.cut S i e) (funext fun G => ?_)
    by_cases e : G = ∅
    · subst e; simp [mine]
    · simp [mine, Deal.heldBy, e]
  simp only [Clear, a, e]
theorem mine_mine (d : Deal Γ.ρ) : mine (mine d i) i = mine d i := by
  simp only [mine, Deal.heldBy]
  congr 1 <;> funext _ <;> split <;> rfl
theorem commonSum_mine (d : Deal Γ.ρ) {G} (m : i ∈ G) : commonSum (mine d i) G = commonSum d G := by
  have a {H : Finset (Party Γ.ρ)} (m : i ∈ H) : ∑ U with Disjoint U.1 H, (mine d i).piece U = ∑ U with Disjoint U.1 H, d.piece U :=
    sum_congr rfl fun U o => if_neg fun c => disjoint_left.1 (mem_filter.1 o).2 c m
  unfold commonSum
  have c : ∀ H ∈ univ.filter fun H => G ⊆ H ∧ Γ.ρ.noise H ≠ none, (mine d i).estimate H - ∑ U with Disjoint U.1 H, (mine d i).piece U =
      d.estimate H - ∑ U with Disjoint U.1 H, d.piece U := fun H o => by
    rw [a ((mem_filter.1 o).2.1 m), show (mine d i).estimate H = d.estimate H from if_pos ((mem_filter.1 o).2.1 m)]
  rw [a m, sum_congr rfl c]
/-- The run from round 3 on. -/
def Base.later (b : Base Γ π) (g : Fn Γ π) (i : Party Γ.ρ) (k : ℕ) (com : Dig) (coms : Party Γ.ρ → Dig) : Run π Γ.ρ :=
  { b.run g i with round := k, salt := (b.made g).salt, a := (b.made g).a, com, coms }
theorem drawn_eq : drawn g i (b.later g i 4 0 0) = mine (b.made g).d i := by
  have a : (drawn g i (b.later g i 4 0 0)).piece = (mine (b.made g).d i).piece := funext fun U => by
    simp only [drawn, mine, Deal.heldBy]; split
    · rfl
    · exact congrArg (fun s => val g (.piece _ U (val g (.root _ _ s)))) (among_held (mem_compl.2 ‹_›))
  refine congr (congrArg _ a) (funext fun G => ?_)
  by_cases m : i ∈ G
  · simp only [m, not_true, false_or, if_true, Base.made]
    refine ite_congr rfl (fun _ => rfl) fun _ => congrArg₂ (· + ·) (sum_congr rfl fun U o => (congrFun a U).trans ?_) ?_
    · exact if_neg fun c => disjoint_left.1 (mem_filter.1 o).2 c m
    · exact congrArg (fun s => val g (.noise _ G (val g (.root _ _ s)))) (among_held m)
  · simp [m]
/-- The opening of party `i`, and the value under agree from `i` to `j`. -/
def Base.op (b : Base Γ π) (g : Fn Γ π) (i : Party Γ.ρ) (ψ : Pair) (y : B32) : Opened₅ := opening g i (b.later g i 4 0 0) (mine (b.made g).d i) ψ y
def Base.agree (b : Base Γ π) (g : Fn Γ π) (i j : Party Γ.ρ) : B32 := val g (.agree (b.made g).salt i j (b.root g {i, j}) (commonSum (b.made g).d {i, j}))
/-- How round 3 ends at party `i` with the noise `ψ`: it commits if its rests pass, and else it stops. -/
def Third (test : ℕ → Pair → Prop) (g : Fn Γ π) (b : Base Γ π) (i : Party Γ.ρ) (ψ : Pair) (o : Said₅ π Γ) (r : Option (Run π Γ.ρ) × Secrets Γ.ρ) (f : Folder) : Prop :=
  Blank f ∧ (¬ Clear Γ.Δ test (b.made g).d i → r.1 = none) ∧ (Clear Γ.Δ test (b.made g).d i → ∃ y ag, let op := b.op g i ψ y; let com := val g (.commit (b.sid g) i op)
    o = .three com ag ∧ r = (some (b.later g i 4 com 0), ⟨b.coins i, mine (b.made g).d i, op⟩) ∧ ∀ j ≠ i, ag j = b.agree g i j)
structure Three (g : Fn Γ π) (K : Crew Γ π) (b : Base Γ π) (ψ : Party Γ.ρ → Pair) (r : Hist π D test own binds) (z : Conf π D test own binds) : Prop where
  calm : Calm K b.cms r.2 z
  first : firsts (r.1 0) = b.cms
  second : firsts (r.1 1) = b.coins
  third : ∀ i, Third test g b i (ψ i) (r.1 2 i) (runOf r.2 z i) (folder r.2 z i)
theorem third_step (un : Unweighted Γ.Δ) {r : Hist π D test own binds} {m g₀ bad reg f ld} (bl : Blank f) (h₀ : Opened g₀ K b r z)
    (pre : Ever T fun g => Opened g K b r z ∧ b.made g = m) :
    Via (low D test (ro laws₅) ⟨bad, i, K.secret i⟩) (advance i own binds (b.run g₀ i) f (.three b.coins (b.same · i))) (({ coin := b.coins i }, ld), reg, T)
      (ownNoise Γ.ρ) fun ψ a w => w.2.1 = reg ∧ Keeps T w.2.2 ∧ Ever w.2.2 fun g => Third test g b i ψ a.1 (a.2.1, w.1.1) a.2.2 := by
  replace pre : Ever T fun g => Opened g K b r z ∧ b.made g = m ∧ b.run g₀ i = b.run g i :=
    pre.mono fun g h => ⟨h.1, h.2, Option.some.inj (congrArg Prod.fst ((h₀.run i).symm.trans (h.1.run i)))⟩
  have round : (b.run g₀ i).round = 3 := rfl
  have cms : (b.run g₀ i).cms = b.cms := rfl
  generalize b.run g₀ i = ru at pre round cms
  rw [advance]
  dsimp only
  rw [if_pos round]
  refine via_fixed (a := b.cms) (s' := ({ coin := b.coins i }, ld)) pre (fun g h => (gives_each fun l => ?_).sat ⟨rfl, rfl, rfl⟩) fun T₁ k₁ => ?_
  · exact h.1.coin l ▸ gives_hashed
  refine via_fixed (a := fun j => if j ∈ univ.erase i then some (b.same j i) else none) (s' := ({ coin := b.coins i }, ld)) (pre.keep k₁) (fun g h => (gives_each fun j => ?_).sat ⟨rfl, rfl, rfl⟩)
    fun T₂ k₂ => ?_
  · obtain ⟨h, -, rfl⟩ := h
    split
    · next n =>
      obtain ⟨e, a, c⟩ := h.same i j (ne_of_mem_erase n)
      beta_reduce
      rw [show (b.run g i).sent j = some e from a, c]
      exact sat_map.2 (gives_hashed.sat ⟨rfl, rfl⟩)
    · exact sat_pure.2 ⟨rfl, rfl⟩
  rw [if_pos ⟨fun l => by rw [cms], fun j n => if_pos (by simp [n])⟩]
  replace k₂ := k₁.trans k₂
  refine via_fixed (a := (m.a.1, m.salt)) (s' := ({ coin := b.coins i }, ld)) (pre.keep k₂) (fun g h => ?_) fun T₃ k₃ => ?_
  · obtain ⟨-, rfl, rfl⟩ := h; exact gives_hashed.sat ⟨rfl, rfl, rfl⟩
  replace k₃ := k₂.trans k₃
  refine via_fixed (a := m.a.2) (s' := ({ coin := b.coins i }, ld)) (pre.keep k₃) (fun g h => ?_) fun T₄ k₄ => ?_
  · obtain ⟨-, rfl, rfl⟩ := h; exact gives_hashed.sat ⟨rfl, rfl, rfl⟩
  replace k₄ := k₃.trans k₄
  refine via_fixed (a := Clear Γ.Δ test m.d i) (s' := (⟨b.coins i, mine m.d i, 0⟩, ld)) (pre.keep k₄) (fun g h => ?_) fun T₅ k₅ => ?_
  · obtain ⟨-, rfl, rfl⟩ := h
    refine sat_draw (r := b.later g i 4 0 0) ?_
    rw [drawn_eq]
    exact ⟨propext (clear_congr un (mine_mine _)), rfl, rfl⟩
  replace k₅ := k₄.trans k₅
  split
  · next clear =>
    refine (via_commit (S := fun g ψ a s x => x = reg ∧ Third test g b i ψ a.1 (a.2.1, s.1) a.2.2) (pre.keep k₅) fun g h ψ y => ?_).mono
      fun ψ a w c => ⟨(c.2.some laws₅).elim fun _ h => h.1, k₅.trans c.1, c.2.mono fun _ h => h.2⟩
    obtain ⟨-, rfl, rfl⟩ := h
    refine sat_bind.2 ((sat_others (fun j y => y = b.agree g i j) fun j _ => gives_agree.sat ⟨?_, rfl⟩).mono ?_)
    · exact congrArg (fun s => val g (.agree _ i j _ s)) (commonSum_mine _ (mem_insert_self ..))
    · rintro ag _ ⟨a, rfl⟩
      exact sat_pure.2 ⟨rfl, bl, fun n => (n clear).elim, fun _ => ⟨y, ag, rfl, rfl, a⟩⟩
  · next fail => exact via_pure fun _ => ⟨rfl, k₅, (pre.keep k₅).mono fun g h => ⟨bl, fun _ => rfl, fun c => (fail (h.2.1 ▸ c)).elim⟩⟩
variable [Inhabited π.kem.CT]
theorem third_round (un : Unweighted Γ.Δ) {r : Hist π D test own binds} {m} (pre : Ever T fun g => Opened g K b r z ∧ b.made g = m) :
    Via (net (ro laws₅) (model₅ π D test own binds R₀ Qa Qs Qr)) (next 1 r) (z, T) (each Γ.ρ.N fun _ => ownNoise Γ.ρ)
      fun ψ r y => Keeps T y.2 ∧ Ever y.2 fun g => Three g K b ψ r y.1 := by
  obtain ⟨g₀, h, -⟩ := pre.some laws₅
  rw [next_eq (x := fun i => .three b.coins (b.same · i)) h.said fun _ => rfl]
  refine via_fmap ((h.calm.round_via (fun _ => by exact trivial) (letting_inr (v := b.cms) fun _ => by exact trivial) Keeps (fun _ _ _ => id) (fun _ _ _ => Keeps.trans) _
    (fun i => control_later (by exact trivial) ..) (fun i ψ o r f _ T => Ever T fun g => Third test g b i ψ o r f) (fun _ _ _ _ _ _ _ _ k e => e.keep k)
    fun i bad reg T' k => ?_).mono fun ψ a y c => ⟨c.2.1, fun g f => ⟨c.1, h.first, (congrArg firsts h.said).trans rfl, fun i => c.2.2 i g f⟩⟩)
  rw [h.run]
  exact third_step un (h.blank i) h (pre.keep k)

end Glaze.Game.Generated.Runs
