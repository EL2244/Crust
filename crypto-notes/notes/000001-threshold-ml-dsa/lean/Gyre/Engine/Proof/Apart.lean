import Gyre.Engine.Proof.Formed
import Gyre.Engine.Proof.Invariant
/-! # Facts on hopeful states: the last state, the batches of the record, and what lies outside it -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω ω₁ ω₂ : Coins p} {s s₁ : State p} {g N : ℕ} {π : Record p}

/-- `s₁` is a last state that makes `s` hopeful. -/
structure Final (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (π : Record p) (ω : Coins p) (s s₁ : State p) : Prop where
  later : Later Γ H E ω s s₁
  ext : Extends s s₁
  luck : ¬ Lucky Γ H E ω s₁
  basic : Basic Γ H E ω s₁
  inv : Inv Γ H E ω s₁
  record : record Γ H E g s₁ = π
  born : (s₁.born[g]?).isSome
  count : (s₁.first.map (·.2.2)).sum ≤ N
  formed : π.Formed (Γ := Γ) H E N

theorem hopefulFormed : HopefulFormed := hopefulFormed_of natural reaches
theorem Hopeful.final (G : Γ.Good) (hp : p.Ok) (h : Hopeful (Γ := Γ) H E g N π ω s) : ∃ s₁, Final Γ H E g N π ω s s₁ := by
  have hf := hopefulFormed p Γ G H E g N π ω s hp h
  obtain ⟨h₀, s₁, h₁, hL, hr, hg, hN⟩ := h
  exact ⟨s₁, h₁, h₁.extends, hL, (reaches p Γ G H E ω hp).2 _ (h₀.trans h₁), (invariant p Γ G H E ω hp).2 _ (h₀.trans h₁) hL,
    hr, hg, hN, hf⟩
theorem Hopeful.not_lucky (h : Hopeful (Γ := Γ) H E g N π ω s) : ¬ Lucky Γ H E ω s :=
  let ⟨_, _, h₁, hL, _⟩ := h; fun hl => hL (h₁.extends.lucky hl)
theorem Hopeful.basic (G : Γ.Good) (hp : p.Ok) (h : Hopeful (Γ := Γ) H E g N π ω s) : Basic Γ H E ω s :=
  (reaches p Γ G H E ω hp).2 s h.1
theorem Hopeful.inv (G : Γ.Good) (hp : p.Ok) (h : Hopeful (Γ := Γ) H E g N π ω s) : Inv Γ H E ω s :=
  (invariant p Γ G H E ω hp).2 s h.1 h.not_lucky

theorem Plan.True.prefix {c : Plan Fq} {V W : View p} (h : c.True W) (hV : V <+: W) : c.True V :=
  (c.true_iff V).2 ⟨fun U o hU => ((c.true_iff W).1 h).1 U o (hU.trans hV), fun U o hU => ((c.true_iff W).1 h).2 U o (hU.trans hV)⟩
theorem Plan.True.suffix {c : Plan Fq} {V W : View p} (h : c.True (V ++ W)) : (c.run V).1.True W := by
  induction V generalizing c with
  | nil => exact h
  | cons e V ih =>
    rw [Plan.run_cons]
    refine ih ?_
    cases c <;> cases e <;> exact h.2
theorem TrueView.prefix {sid : Sid p} {V W : View p} (h : TrueView Γ H E ω sid W) (hV : V <+: W) (h₀ : V ≠ []) :
    TrueView Γ H E ω sid V := by
  obtain ⟨U, rfl⟩ := hV
  cases V with
  | nil => exact (h₀ rfl).elim
  | cons e V => cases e <;> first | exact h.elim | exact Plan.True.prefix h (List.prefix_append _ _)

namespace Final
variable (G : Γ.Good) (hp : p.Ok) (F : Final Γ H E g N π ω s s₁)
include G hp F
theorem batch {b : Used p} (hb : b ∈ π.batches) : b = used Γ H E s₁ b.sid ∧ (∃ V k, (b.sid, V, k) ∈ s₁.first) ∧
    (∃ j x, s₁.member b.sid j = some x ∧ b.view <+: x.view) ∧ LockedAt Γ H E b.sid b.view ∧ TrueView Γ H E ω b.sid b.view ∧
    p.T ≤ #{j ∈ p.C | (b.sid.2 j).isSome} + #b.lockers ∧ ∀ j, (j, b.sid) ∉ s₁.disclosed := by
  rw [← F.record] at hb
  obtain ⟨sid, V, k, hf, rfl⟩ := mem_batches F.born hb
  obtain ⟨j, x, hx, hV, a⟩ := F.basic.used_view natural G hp F.luck hf
  obtain ⟨-, h₂, h₃⟩ := F.inv.used sid V k hf
  refine ⟨rfl, ⟨V, k, hf⟩, ⟨j, x, hx, hV⟩, a, (F.inv.locked sid j x hx (skeleton_mono hV a.1)).prefix hV ?_, h₃, h₂⟩
  obtain ⟨D, h, U, o, e, -⟩ := a.shape
  exact fun h₀ => List.cons_ne_nil _ _ (e.symm.trans h₀)
theorem locker {b : Used p} (hb : b ∈ π.batches) {j} (hj : j ∈ b.lockers) :
    ∃ x, s₁.member b.sid j = some x ∧ b.view <+: x.view := by
  rw [(F.batch G hp hb).1] at hj ⊢
  exact (mem_filter.1 hj).2
/-- The honest dealers of a batch of the record are its members. -/
theorem dealer {b : Used p} (hb : b ∈ π.batches) {i m} (d : b.Deals i m) : ∃ y, s₁.member b.sid i = some y := by
  obtain ⟨D, h, V, e, hi, hC, -⟩ := d
  obtain ⟨-, -, ⟨j, x, hx, hV⟩, -⟩ := F.batch G hp hb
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
  obtain ⟨y, hy⟩ := F.dealer G hp hb d
  obtain ⟨-, -, -, -, -, -, hm'⟩ := d
  obtain ⟨n, a₁, a₂, a₃, a₄, a₅⟩ := member_spec hx
  obtain ⟨n', b₁, b₂, b₃, b₄, b₅⟩ := member_spec hy
  rw [hm] at a₁; rw [hm'] at b₁
  cases a₁; cases b₁
  rw [a₂] at b₂; cases b₂
  exact ⟨Prod.ext (a₄.symm.trans b₄) (Option.some.inj (a₅.symm.trans b₅)), a₃.symm.trans b₃⟩
omit G hp in
theorem key_sid : ∃ M, s₁.born[g]? = some M ∧ π.key.sid = (.keygen, M) := by
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 F.born
  exact ⟨M, hM, by rw [← F.record]; simp [Engine.record, used, hM]⟩
omit G hp in
/-- A first release of key generation number `g`, or of a batch that signs under it, has its batch in the record. -/
theorem first_in_record {sid V k} (h : (sid, V, k) ∈ s₁.first)
    (hs : (sid.1 = .keygen ∧ s₁.born[g]? = some sid.2) ∨ Signs g s₁ sid) : ∃ b ∈ π.batches, b.sid = sid := by
  rcases hs with ⟨h₁, h₂⟩ | hs
  · obtain ⟨M, hM, e⟩ := F.key_sid
    rw [h₂] at hM; cases hM
    exact ⟨π.key, List.mem_cons_self, e.trans (Prod.ext h₁.symm rfl)⟩
  · rw [← F.record]
    exact ⟨used Γ H E s₁ sid, List.mem_cons_of_mem _ (List.mem_map.2 ⟨sid, List.mem_eraseDups.2 (List.mem_map.2
      ⟨(sid, V, k), List.mem_filter.2 ⟨List.mem_reverse.2 h, by simpa using hs⟩, rfl⟩), rfl⟩), rfl⟩
end Final
theorem Extends.signs (h : Extends s s₁) {sid : Sid p} (hs : Signs g s sid) : Signs g s₁ sid :=
  let ⟨name, w, B, h₁, h₂⟩ := hs; ⟨name, w, B, h₁, h.born_get h₂⟩

namespace Final
variable (G : Γ.Good) (hp : p.Ok) (F : Final Γ H E g N π ω₁ s s₁) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
include hp F L
theorem tapePoly_same {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) {j x D h V} (hx : s₁.member sid j = some x)
    (hV : x.view = .dealt D h :: V) : tapePoly ω₁ sid.2 D h = tapePoly ω₂ sid.2 D h := by
  obtain ⟨D', h', V', e, -, -, ht⟩ := F.basic.tested sid j x hx (by simp [hV])
  rw [hV] at e
  cases e
  funext y
  refine sum_congr rfl fun i hi => ?_
  have := ht i
  rw [if_pos hi] at this
  obtain ⟨-, k, hk, hc⟩ := this
  have hk : h i = some k := hk
  have : rowPoly ω₁ sid.2 h i = rowPoly ω₂ sid.2 h i := by
    funext t
    split at hc
    · obtain ⟨v, hv, -⟩ := hc
      have hv : k.points = some v := hv
      simp only [rowPoly, hk, hv]
    · obtain ⟨⟨z, hz, -⟩, e⟩ := hc
      obtain ⟨m, hm, -⟩ := member_spec hz
      have hv : k.points = none := by rw [e]; rfl
      have := L.same m fun b hb i' d => hs b hb (F.deals_sid G hp hb d hz hm).1.symm
      simp only [rowPoly, hk, hv, hm, Option.getD_some, this]
  rw [this]
theorem keyPoly_same {j name v} (hd : (j, name, v) ∈ s₁.disk) (hn : name.members ≠ π.key.sid.2) :
    keyPoly Γ H E ω₁ name = keyPoly Γ H E ω₂ name := by
  obtain ⟨-, x, hx, hv, hs⟩ := F.basic.stored j name v hd
  obtain ⟨D, h, V, e, -⟩ := F.basic.tested _ j x hx (by intro h; rw [← hv, h] at hs; cases hs)
  have := F.tapePoly_same G hp L (sid := (.keygen, name.members)) (fun b hb e => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hn (by rw [e])
    · obtain ⟨_, _, _, e'⟩ := F.formed.uses b hb
      rw [e] at e'; cases e') hx e
  rw [hv] at e
  simp only [keyPoly, e]
  rw [show tapePoly ω₁ name.members D h = tapePoly ω₂ name.members D h from this]
theorem sharing_same {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid)
    (hn : ∀ name w B, sid.1 = .sign name w B → name.members ≠ π.key.sid.2) {j x} (hx : s₁.member sid j = some x)
    {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) : sharing Γ H E ω₁ sid V = sharing Γ H E ω₂ sid V := by
  obtain ⟨D, h, W, e, -⟩ := F.basic.tested sid j x hx (by intro h; rw [h] at hV; cases V <;> simp_all)
  obtain ⟨U, rfl⟩ := head_eq e h₀ hV
  have hk : sid.1.keyPoly Γ H E ω₁ = sid.1.keyPoly Γ H E ω₂ := by
    obtain ⟨n, -, hn', -, ht, -⟩ := member_spec hx
    cases hs : sid.1 with
    | keygen => rfl
    | sign name w B =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (F.basic.holds x (List.mem_of_getElem? hn') name w B (ht.trans hs))
      exact F.keyPoly_same G hp L (stored_mem hv) (hn name w B hs)
  simp only [sharing]
  rw [hk, F.tapePoly_same G hp L hs hx e]
theorem front_same_unlocked {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) {j x} (hx : s₁.member sid j = some x)
    {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) (hl : (skeleton Γ H E sid V).2 = false) :
    (sharing Γ H E ω₁ sid V).1.front = (sharing Γ H E ω₂ sid V).1.front := by
  obtain ⟨D, h, W, e, -⟩ := F.basic.tested sid j x hx (by intro h; rw [h] at hV; cases V <;> simp_all)
  obtain ⟨U, rfl⟩ := head_eq e h₀ hV
  rw [skeleton_bare natural G ω₂] at hl
  simp only [sharing] at hl ⊢
  rw [F.tapePoly_same G hp L hs hx e]
  obtain ⟨task, M⟩ := sid
  cases task with
  | keygen => rfl
  | sign name w B =>
    simp only [programIn] at hl ⊢
    split
    · rename_i hc
      rw [if_pos hc] at hl
      rw [sign_eq] at hl
      rw [sign_eq, sign_eq]
      exact ((hole_batch _ _).before _ _ U hl).2.1.symm
    · rfl
end Final
end Gyre.Engine
