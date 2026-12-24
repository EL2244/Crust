import Gyre.Reshare.Proof.ReleaseSign
/-! # The release of a resharing, and batches outside the record -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext opensOf Twin opensFrom keyVec
  serve_notes chain consumed addCalls nodup_eraseDups)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s' t s₁ : State p} {g N : ℕ} {π : Record p}

theorem born_rule' {β : Type} {l l' : List β} (hp : l <+: l') (nd : l'.Nodup) {M} (hM : M ∈ l') (hall : ∀ x ∈ l', x ∈ l ∨ x = M)
    (g : ℕ) : ¬ ((l ++ [M])[g]? ≠ some M ∨ M ∈ l.take g) ↔ l'[g]? = some M := by
  obtain ⟨X, rfl⟩ := hp
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 nd
  have hX : ∀ x ∈ X, x = M := fun x hx => (hall x (List.mem_append_right _ hx)).resolve_left fun h => n3 x h x hx rfl
  rw [not_or, not_not]
  by_cases h : M ∈ l
  · obtain rfl : X = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => n3 M h x hx (hX x hx).symm
    rw [List.append_nil]
    rcases lt_or_ge g l.length with hg | hg
    · rw [List.getElem?_append_left hg]
      refine ⟨fun a => a.1, fun a => ⟨a, fun b => ?_⟩⟩
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 b
      rw [List.getElem_take] at e
      obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.1 a
      have := (List.Nodup.getElem_inj_iff n1).1 (e.trans a.symm)
      rw [List.length_take] at hi; omega
    · rw [List.take_of_length_le hg, List.getElem?_eq_none hg]; simp [h]
  · obtain rfl : X = [M] := by
      match X with
      | [] => exact absurd (by simpa using hM) h
      | [x] => rw [hX x (by simp)]
      | x :: y :: X => rw [hX x (by simp), hX y (by simp)] at n2; simp at n2
    exact ⟨fun a => a.1, fun a => ⟨a, fun b => h (List.mem_of_mem_take b)⟩⟩

variable (G : Γ.Good) (B : Basic Γ H E ω₁ s) (hL : ¬ Lucky Γ H E ω₁ s) (e : Extends s t) (F : Final Γ H E g N π ω₁ t s₁)
  {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
  (hs' : s' = { s with disk := s.disk.map (midDisk Γ H E g ω₂ s) })
include G B hL e F in
theorem on_of_batch {b : Used p} (hb : b ∈ π.batches) {j x} (hx : s.member b.sid j = some x) : ∀ n ∈ b.sid.1.name, Descends g s n := by
  intro n hn
  rcases F.batch_cases hb with h1 | h1
  · obtain ⟨⟨c, hc⟩, -⟩ := mem_born.1 (List.mem_of_getElem? h1)
    simp [Task.name, hc] at hn
  · obtain ⟨n', h2, h3⟩ := (onLine_member G B hL (e.trans F.ext) hx).1 h1
    obtain rfl : n' = n := Option.some.inj ((Option.mem_def.1 h2).symm.trans hn)
    exact h3
include e F L hs' in
theorem outside_node {sid : Sid p} (hs : ∀ b ∈ π.batches, b.sid ≠ sid) (no : ¬ OnLine g s sid) {j x} (hx : s.member sid j = some x)
    (h₀ : x.view ≠ []) : node Γ H E ω₂ s' sid j x.view = node Γ H E ω₁ s sid j x.view := by
  obtain ⟨x₁, hx₁, gr⟩ := (e.trans F.ext).member hx
  refine (F.node_apart G L hs hx₁ h₀ (head_of_prefix gr.2.2.2.1 h₀) s s' j).1 fun n hn => ?_
  have : ¬ Descends g s n := fun a => no ⟨n, hn, a⟩
  rw [stored_mid hs']; simp [this]
include B hL e F L hs' in
/-- Both values of a member at a place of a batch of the record. -/
theorem both_fronts {b : Used p} (hb : b ∈ π.batches) {j x} (hx : s.member b.sid j = some x)
    (hk : (skeleton Γ H E b.sid x.view).1.front.1 = 3 ∨ (skeleton Γ H E b.sid x.view).1.front.1 = 4) :
    ((node Γ H E ω₁ s b.sid j x.view).1.front.2.1 = (polys Γ H E ω₁ b.sid x.view).map (eval (b.sid.1.com.point j)) ∧
      ∀ y ∈ polys Γ H E ω₁ b.sid x.view, y.natDegree ≤ b.sid.1.com.f) ∧
    ((node Γ H E ω₂ s' b.sid j x.view).1.front.2.1 = (polys Γ H E ω₂ b.sid x.view).map (eval (b.sid.1.com.point j)) ∧
      ∀ y ∈ polys Γ H E ω₂ b.sid x.view, y.natDegree ≤ b.sid.1.com.f) ∧
    ∀ a ∈ b.sid.1.com.padded, (polys Γ H E ω₁ b.sid x.view).map (eval (b.sid.1.com.point a)) =
      (polys Γ H E ω₂ b.sid x.view).map (eval (b.sid.1.com.point a)) := by
  have fit := (F.formed.fit b hb).2.1
  obtain ⟨x₁, hx₁, gr⟩ := (e.trans F.ext).member hx
  obtain ⟨D, h, W, eV⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := b.sid) (V := x.view) (by omega)
  have h₀ : x.view ≠ [] := by simp [eV]
  exact ⟨real_front G B hL fit hx hk, mid_front G B hL hs' fit (on_of_batch G B hL e F hb hx) hx rfl hk,
    polys_padded G F L hb hx₁ h₀ (head_of_prefix gr.2.2.2.1 h₀)⟩
include B hL e F L hs' in
/-- A corrupt newcomer gets the same shares in both games. -/
theorem gift_same {old new r M j x} (hx : s.member (⟨.reshare old new, r⟩, M) j = some x)
    (hk : (skeleton Γ H E (⟨.reshare old new, r⟩, M) x.view).1.front.1 = 4)
    (hf : ∃ k, ((⟨.reshare old new, r⟩, M), x.view, k) ∈ t.first) {a} (ha : a ∈ p.C ∩ new.members) :
    slice (node Γ H E ω₁ s (⟨.reshare old new, r⟩, M) j x.view).1.front.2.1 a =
      slice (node Γ H E ω₂ s' (⟨.reshare old new, r⟩, M) j x.view).1.front.2.1 a := by
  obtain ⟨D, h, eV, hn, -⟩ := reshare_place (.inr hk)
  by_cases on : OnLine g s (⟨.reshare old new, r⟩, M)
  swap
  · rw [outside_node G e F L hs' (fun b hb eb => ?_) on hx (by simp [eV])]
    rcases F.batch_cases hb with h1 | h1
    · obtain ⟨⟨c, hc⟩, -⟩ := mem_born.1 (List.mem_of_getElem? h1)
      rw [eb] at hc; cases hc
    · exact on ((onLine_member G B hL (e.trans F.ext) hx).1 (eb ▸ h1))
  obtain ⟨k₀, hf⟩ := hf
  obtain ⟨b, hb, eb⟩ := F.first_in_record (F.ext.first.subset hf) (.inr ((e.trans F.ext).onLine on))
  obtain ⟨ok, fit, fit'⟩ := F.formed.fit b hb
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := both_fronts G B hL e F L hs' hb (eb ▸ hx) (eb ▸ .inr hk)
  obtain ⟨x₁, hx₁, gr⟩ := (e.trans F.ext).member hx
  have pre := F.extended G hb (eb ▸ hx₁) gr.2.2.2.1 (eb ▸ (reshare_place (.inr hk)).choose_spec.choose_spec.2.2.1)
  have keys := L.keys b hb (.moved old new r M x.view) eb.symm (head_of_prefix pre (F.batch G hb).2.2.2.1.ne_nil).symm
  rw [eb] at ok fit fit' a1 a2 a3 a4 a5
  have ha' := (Committee.padded_spec ok.2 (fit' old new rfl)).1 ha
  rw [a1, a3]
  have len := polys_length (H := H) (E := E) G ω₁ ω₂ (⟨.reshare old new, r⟩, M) x.view
  have zero : slice ((polys Γ H E ω₁ (⟨.reshare old new, r⟩, M) x.view).map (eval 0)) a =
      slice ((polys Γ H E ω₂ (⟨.reshare old new, r⟩, M) x.view).map (eval 0)) a := by
    have pl : ∀ ω, polys Γ H E ω (⟨.reshare old new, r⟩, M) x.view = (List.finRange p.N).flatMap
        (gift new (keyPoly Γ H E ω old) (tapePoly ω (⟨.reshare old new, r⟩, M) D h)) := fun ω => by
      rw [eV]
      exact congrArg (fun y : Plan Fq[X] × Bool => y.1.front.2.1) (tell_run (Γ := Γ) (H := H) (E := E) _ _ old hn)
    apply List.ext_getElem (by simp only [slice, List.length_take, List.length_drop, List.length_map, len])
    intro i h1 h2
    have hi : i < 5 * 256 := by simp only [slice, List.length_take] at h1; omega
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, pl, pl]
    have k1 := keys ⟨i, hi⟩ a ha'
    rw [eV] at k1
    refine (slice_gift _ _ _ 0 a ⟨i, hi⟩).trans (Eq.trans ?_ (slice_gift _ _ _ 0 a ⟨i, hi⟩).symm)
    exact (eval_moved ω₁ old new r M D h _ ⟨i, hi⟩ a).symm.trans (k1.trans (eval_moved ω₂ old new r M D h _ ⟨i, hi⟩ a))
  simp only [slice, ← List.map_drop, ← List.map_take] at zero ⊢
  refine evals_eq ok.1 fit.com (fun y hy => a2 y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
    (fun y hy => a4 y (List.mem_of_mem_drop (List.mem_of_mem_take hy))) (fun c hc => ?_) zero j
  simp only [List.map_take, List.map_drop, a5 c hc]
end Gyre.Reshare
