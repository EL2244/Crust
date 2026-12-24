import Gyre.Reshare.Proof.Formed
import Gyre.Engine.Proof.Apart
/-! # Facts on hopeful states: the last state, the batches of the record, and what lies outside it -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω ω₁ ω₂ : Coins p} {s s₁ : State p} {g N : ℕ} {π : Record p}

/-- A last state that makes the first state hopeful. -/
structure Final (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (π : Record p) (ω : Coins p) (s s₁ : State p) : Prop where
  later : Later Γ H E ω s s₁
  ext : Extends s s₁
  luck : ¬ Lucky Γ H E ω s₁
  basic : Basic Γ H E ω s₁
  inv : Inv Γ H E ω s₁
  record : record Γ H E g s₁ = π
  counted : Counted Γ H E g N ω s₁
  formed : π.Formed (Γ := Γ) H E N
theorem Hopeful.final (G : Γ.Good) (h : Hopeful Γ H E g N π ω s) : ∃ s₁, Final Γ H E g N π ω s s₁ := by
  have hf := hopefulFormed p Γ G H E g N π ω s h
  obtain ⟨h₀, s₁, h₁, hr, hc⟩ := h
  exact ⟨s₁, h₁, h₁.extends, hc.1, (reaches p Γ G H E ω).2 _ (h₀.trans h₁), (invariant p Γ G H E ω).2 _ (h₀.trans h₁) hc.1,
    hr, hc, hf⟩
theorem Hopeful.not_lucky (h : Hopeful Γ H E g N π ω s) : ¬ Lucky Γ H E ω s :=
  let ⟨_, _, h₁, _, hc⟩ := h; fun hl => hc.1 (h₁.extends.lucky hl)
theorem Hopeful.basic (G : Γ.Good) (h : Hopeful Γ H E g N π ω s) : Basic Γ H E ω s := (reaches p Γ G H E ω).2 s h.1
theorem Hopeful.inv (G : Γ.Good) (h : Hopeful Γ H E g N π ω s) : Inv Γ H E ω s := (invariant p Γ G H E ω).2 s h.1 h.not_lucky
theorem TrueView.prefix {sid : Sid p} {V W : View p} (h : TrueView Γ H E ω sid W) (hV : V <+: W) (h₀ : V ≠ []) :
    TrueView Γ H E ω sid V := by
  obtain ⟨U, rfl⟩ := hV
  cases V with
  | nil => exact (h₀ rfl).elim
  | cons e V => cases e <;> first | exact h.elim | exact Plan.True.prefix h (List.prefix_append _ _)
/-- Before its lock a program does not read the key. -/
theorem front_unlocked {S : Type} [CommRing S] [Algebra Fq S] (n : ℕ) (s1 s2 : Vec 5 S) (τ : ℕ → S) (kind : Kind p) (V : View p)
    (hl : ((program Γ H E n s1 τ kind).run V).2 = false) :
    ((program Γ H E n s1 τ kind).run V).1.front = ((program Γ H E n s2 τ kind).run V).1.front := by
  cases kind with
  | keygen => rfl
  | sign name w B =>
    simp only [program] at hl ⊢
    split
    · rename_i hc
      rw [if_pos hc, Engine.sign_eq] at hl
      rw [Engine.sign_eq, Engine.sign_eq]
      exact ((Engine.hole_batch _ _).before _ _ V hl).2.1
    · rfl
  | reshare old new =>
    simp only [program] at hl ⊢
    split
    · rename_i hc
      rw [if_pos hc] at hl
      cases V with
      | nil => simp only [Plan.run_nil, Plan.front]
      | cons e V =>
        rw [quick_run] at hl
        rw [quick_run, quick_run]
        split
        · rename_i he; rw [if_pos he, Engine.runFrom_locked _ _ rfl] at hl; cases hl
        · rfl
    · rfl

namespace Final
variable (G : Γ.Good) (F : Final Γ H E g N π ω s s₁)
include G F
theorem batch {b : Used p} (hb : b ∈ π.batches) : b = used Γ H E s₁ b.sid ∧ (∃ V k, (b.sid, V, k) ∈ s₁.first) ∧
    (∃ j x, s₁.member b.sid j = some x ∧ b.view <+: x.view) ∧ LockedAt Γ H E b.sid b.view ∧ TrueView Γ H E ω b.sid b.view ∧
    b.sid.1.com.T ≤ #{j ∈ p.C | (b.sid.2 j).isSome} + #b.lockers ∧ ∀ j, (j, b.sid) ∉ s₁.disclosed := by
  rw [← F.record] at hb
  obtain ⟨sid, V, k, hf, fit, rfl⟩ := F.counted.mem_batches hb
  obtain ⟨j, x, hx, hV₁, hV₂, a⟩ := F.basic.used_view G F.luck fit hf
  have hV := hV₁.trans hV₂
  obtain ⟨-, h₂, h₃⟩ := F.inv.used sid V k fit hf
  exact ⟨rfl, ⟨V, k, hf⟩, ⟨j, x, hx, hV⟩, a, (F.inv.locked sid j x fit hx (skeleton_mono hV a.1)).prefix hV a.ne_nil, h₃, h₂⟩
theorem locker {b : Used p} (hb : b ∈ π.batches) {j} (hj : j ∈ b.lockers) :
    ∃ x, s₁.member b.sid j = some x ∧ b.view <+: x.view := by
  rw [(F.batch G hb).1] at hj ⊢
  exact (mem_filter.1 hj).2
/-- The honest dealers of a batch of the record are its members. -/
theorem dealer {b : Used p} (hb : b ∈ π.batches) {i m} (d : b.Deals i m) : ∃ y, s₁.member b.sid i = some y := by
  obtain ⟨D, h, V, e, hi, hC, -⟩ := d
  obtain ⟨-, -, ⟨j, x, hx, hV⟩, -⟩ := F.batch G hb
  obtain ⟨D', h', U', e₂, -, -, ht⟩ := F.basic.tested b.sid j x hx (by rintro e'; rw [e, e'] at hV; simp at hV)
  rw [e, e₂] at hV
  obtain ⟨e₃, -⟩ := List.cons_prefix_cons.1 hV
  cases e₃
  have := ht i
  rw [if_pos hi] at this
  obtain ⟨-, k, -, hk⟩ := this
  rw [if_neg hC] at hk
  exact hk.1.imp fun _ h => h.1
theorem deals_sid {b : Used p} (hb : b ∈ π.batches) {i m} (d : b.Deals i m) {sid j x} (hx : s₁.member sid j = some x)
    (hm : sid.2 j = some m) : sid = b.sid ∧ j = i := by
  obtain ⟨y, hy⟩ := F.dealer G hb d
  obtain ⟨-, -, -, -, -, -, hm'⟩ := d
  obtain ⟨n, a₁, a₂, a₃, a₄, a₅⟩ := member_spec hx
  obtain ⟨n', b₁, b₂, b₃, b₄, b₅⟩ := member_spec hy
  rw [hm] at a₁; rw [hm'] at b₁
  cases a₁; cases b₁
  rw [a₂] at b₂; cases b₂
  exact ⟨Prod.ext (a₄.symm.trans b₄) (Option.some.inj (a₅.symm.trans b₅)), a₃.symm.trans b₃⟩
omit G in
theorem key_sid : ∃ sid c, s₁.born[g]? = some sid ∧ sid.1.kind = .keygen c ∧ c.Fit ∧ π.key = some (used Γ H E s₁ sid) ∧
    π.batches = used Γ H E s₁ sid :: π.uses := by
  obtain ⟨c, r, M, V, rho, t, i, hg, fit, -, -, e⟩ := F.counted.key
  rw [← F.record]
  exact ⟨_, c, hg, rfl, fit, by simp only [Reshare.record, hg]; rfl, e⟩
omit G in
/-- A first release of key generation number g, or of a batch on its line, has its batch in the record. -/
theorem first_in_record {sid V k} (h : (sid, V, k) ∈ s₁.first) (hs : s₁.born[g]? = some sid ∨ OnLine g s₁ sid) :
    ∃ b ∈ π.batches, b.sid = sid := by
  obtain ⟨sid₀, c, hg, -, -, -, e⟩ := F.key_sid
  rw [e]
  rcases hs with h₂ | hs
  · rw [hg] at h₂; cases h₂
    exact ⟨_, List.mem_cons_self, rfl⟩
  · exact ⟨_, List.mem_cons_of_mem _ (F.record ▸ mem_uses.2 ⟨sid, V, k, h, hs, rfl⟩), rfl⟩
omit G in
theorem batch_cases {b : Used p} (hb : b ∈ π.batches) : s₁.born[g]? = some b.sid ∨ OnLine g s₁ b.sid := by
  obtain ⟨sid₀, c, hg, -, -, -, e⟩ := F.key_sid
  rw [e] at hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact .inl hg
  · rw [← F.record] at hb
    obtain ⟨sid, V, k, -, on, rfl⟩ := mem_uses.1 hb
    exact .inr on
/-- A stored name on the line was made by a batch of the record, with the same dealings. -/
theorem name_in_record {j n v} (hd : (j, n, v) ∈ s₁.disk) (hn : Descends g s₁ n) :
    ∃ b ∈ π.batches, b.sid = n.sid ∧ b.view <+: n.view := by
  cases n with
  | born c r M V rho t =>
    obtain ⟨-, V', k, hf⟩ := mem_born.1 (List.mem_of_getElem? hn.1)
    obtain ⟨b, hb, e⟩ := F.first_in_record hf (.inl hn.1)
    refine ⟨b, hb, e, ?_⟩
    rw [(F.batch G hb).1, e]
    exact (F.basic.born_head G F.luck hd hn.2).1
  | moved old c r M V =>
    obtain ⟨_, _, _, _, -, -, -, hf, -⟩ := (F.basic.key_spec G F.luck hd hn.2).2.2.2.2 _ _ _ _ _ rfl
    have on : OnLine g s₁ (⟨.reshare old c, r⟩, M) := ⟨old, rfl, hn.1, hn.2.1⟩
    obtain ⟨b, hb, e⟩ := F.first_in_record hf (.inr on)
    refine ⟨b, hb, e, ?_⟩
    rw [(F.batch G hb).1, e]
    exact (F.basic.used_view G F.luck on.fit hf).choose_spec.choose_spec.2.1
end Final

namespace Final
variable (G : Γ.Good) (F : Final Γ H E g N π ω₁ s s₁) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
include F L
/-- A member of a batch outside the record has the same coins on both sides. -/
theorem coins_same {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) {i y m} (hy : s₁.member sid i = some y) (hm : sid.2 i = some m) :
    ω₁.of m = ω₂.of m := L.same m fun b hb _ d => hs b hb (F.deals_sid G hb d hy hm).1.symm
theorem dealt_same {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) {j x D h V} (hx : s₁.member sid j = some x)
    (hV : x.view = .dealt D h :: V) {i} (hi : i ∈ D) : (∃ k v, h i = some k ∧ k.points = some v) ∨
      dealt ω₁ sid.1.com ((sid.2 i).getD 0) = dealt ω₂ sid.1.com ((sid.2 i).getD 0) := by
  obtain ⟨D', h', V', e, -, -, ht⟩ := F.basic.tested sid j x hx (by simp [hV])
  rw [hV] at e
  cases e
  have := ht i
  rw [if_pos hi] at this
  obtain ⟨-, k, hk, hc⟩ := this
  split at hc
  · obtain ⟨-, v, hv, -⟩ := hc
    exact .inl ⟨k, v, hk, hv⟩
  · obtain ⟨⟨z, hz, -⟩, -⟩ := hc
    obtain ⟨m, hm, -⟩ := member_spec hz
    refine .inr (funext fun t => ?_)
    simp only [dealt, hm, Option.getD_some, F.coins_same G L hs hz hm]
theorem tapePoly_same {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) {j x D h V} (hx : s₁.member sid j = some x)
    (hV : x.view = .dealt D h :: V) : tapePoly ω₁ sid D h = tapePoly ω₂ sid D h := by
  funext y
  refine sum_congr rfl fun i hi => ?_
  have : rowPoly ω₁ sid h i = rowPoly ω₂ sid h i := by
    funext t
    rcases F.dealt_same G L hs hx hV hi with ⟨k, v, hk, hv⟩ | e
    · simp only [rowPoly, hk, hv, Option.bind_some, Option.map_some]
    · simp only [rowPoly, e]
  rw [this]
theorem tape_same {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) {j x D h V} (hx : s₁.member sid j = some x)
    (hV : x.view = .dealt D h :: V) (a : Party p) :
    (tape sid.1.com D fun i => pointsOf ω₁ sid h i a) = tape sid.1.com D fun i => pointsOf ω₂ sid h i a := by
  funext y
  refine sum_congr rfl fun i hi => ?_
  have : pointsOf ω₁ sid h i a = pointsOf ω₂ sid h i a := by
    rcases F.dealt_same G L hs hx hV hi with ⟨k, v, hk, hv⟩ | e
    · simp only [pointsOf, hk, hv, Option.bind_some]
    · simp only [pointsOf, e]
  simp only [this]
/-- Outside the record, nodes agree if the stored shares that the task reads agree, and their fronts agree before the lock. -/
theorem node_apart {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) {j x} (hx : s₁.member sid j = some x) {V : View p} (h₀ : V ≠ [])
    (hV : V.head? = x.view.head?) (t t' : State p) (a : Party p) :
    ((∀ n ∈ sid.1.name, t'.stored a n = t.stored a n) → node Γ H E ω₂ t' sid a V = node Γ H E ω₁ t sid a V) ∧
    ((node Γ H E ω₁ t sid a V).2 = false → (node Γ H E ω₁ t sid a V).1.front = (node Γ H E ω₂ t' sid a V).1.front) := by
  obtain ⟨D, h, W, e, -⟩ := F.basic.tested sid j x hx (by intro h; rw [h] at hV; cases V <;> simp_all)
  obtain ⟨U, rfl⟩ := head_eq e h₀ hV
  simp only [node]
  rw [F.tape_same G L hs hx e a]
  refine ⟨fun hn => ?_, front_unlocked _ _ _ _ _ _⟩
  cases hn' : sid.1.name with
  | none => rfl
  | some n => simp only [Option.bind_some, hn n hn']
end Final
end Gyre.Reshare
