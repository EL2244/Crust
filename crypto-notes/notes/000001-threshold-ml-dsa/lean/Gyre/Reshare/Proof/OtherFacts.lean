import Gyre.Reshare.Proof.Other
import Gyre.Reshare.Proof.Apart
/-! # The four facts that the moves of Other read -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header Twin)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g N : ℕ} {π : Record p} {ω₁ ω₂ : Coins p}

theorem Basic.acts_member {ω : Coins p} {s : State p} (B : Basic Γ H E ω s) {n x M} (hA : Acts s n x M) :
    s.member (x.task, M) x.party = some x := ((B.honest n x hA.proc).2.2.2.2.2 M hA.joined).1
theorem dealt_of_coins {ω ω' : Coins p} {m : ℕ} (h : ω.of m = ω'.of m) (c : Committee p) : dealt ω c m = dealt ω' c m := by
  funext t; simp only [dealt, h]

section
variable (G : Γ.Good) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
include G L

/-- A process that deals in a batch of the record belongs to that batch in every hopeful state. -/
theorem deals_batch {s : State p} (h : Hopeful Γ H E g N π ω₁ s) {n x M} (hA : Acts s n x M) {b : Used p} (hb : b ∈ π.batches) {i}
    (d : b.Deals i n) : ∃ s₁, Final Γ H E g N π ω₁ s s₁ ∧ (x.task, M) = b.sid ∧ x.party = i ∧
      ∃ x', s₁.member b.sid i = some x' ∧ x.Grows x' := by
  obtain ⟨s₁, F⟩ := h.final G
  have hx := (h.basic G).acts_member hA
  obtain ⟨x', hx', gr⟩ := F.ext.member hx
  obtain ⟨-, -, -, -, -, -, hm⟩ := id d
  have e := F.deals_sid G hb d hx' ((((h.basic G).honest n x hA.proc).2.2.2.2.2 M hA.joined).2.1)
  obtain ⟨e1, e2⟩ := e
  refine ⟨s₁, F, e1, e2, x', ?_, gr⟩
  rw [← e1, ← e2]; exact hx'

theorem fact_shown {s : State p} (h : Hopeful Γ H E g N π ω₁ s) {n x M} (hA : Acts s n x M) {j}
    (hj : (j, (x.task, M)) ∈ s.disclosed) : ω₁.of n = ω₂.of n :=
  L.same n fun b hb i d => by
    obtain ⟨s₁, F, e1, -, -⟩ := deals_batch G L h hA hb d
    exact (F.batch G hb).2.2.2.2.2.2 j (e1 ▸ F.ext.disclosed.subset hj)

theorem fact_own {s : State p} (h : Hopeful Γ H E g N π ω₁ s) {n x M} (hA : Acts s n x M) {o : Header p} (ho : x.own = some o) :
    header (rowsOf (x.task, M)) (dealt ω₁ x.task.com n) o.gamma = header (rowsOf (x.task, M)) (dealt ω₂ x.task.com n) o.gamma := by
  by_cases hd : ∀ b ∈ π.batches, ∀ i, ¬ b.Deals i n
  · rw [dealt_of_coins (L.same n hd)]
  push Not at hd
  obtain ⟨b, hb, i, d⟩ := hd
  obtain ⟨s₁, F, e1, e2, x', hx', gr⟩ := deals_batch G L h hA hb d
  obtain ⟨D, hh, V, hv, hiD, hiC, hm⟩ := d
  obtain ⟨-, -, ⟨j, y, hy, hpre⟩, -⟩ := F.batch G hb
  obtain ⟨D', hh', V', ev, -, -, ht⟩ := F.basic.tested _ _ _ hy (fun h0 => by rw [h0, hv] at hpre; exact List.cons_ne_nil _ _ (List.prefix_nil.1 hpre))
  obtain ⟨U, hU⟩ := hpre
  rw [hv, ev] at hU
  obtain ⟨⟨rfl, rfl⟩, -⟩ : (D = D' ∧ hh = hh') ∧ V ++ U = V' := by simpa using hU
  have := ht i
  rw [if_pos hiD] at this
  obtain ⟨-, kk, hk, hkk⟩ := this
  rw [if_neg hiC] at hkk
  obtain ⟨⟨y', hy', hown⟩, -⟩ := hkk
  have hyx : y' = x' := Option.some.inj ((Option.mem_def.1 hy').symm.trans hx')
  have hown' : x'.own = x.own := (gr.2.2.1 M hA.joined).2
  have : kk = o := Option.some.inj (hown.symm.trans ((congrArg Proc.own hyx).trans (hown'.trans ho)))
  subst this
  have hxt : x.task = b.sid.1 := congrArg Prod.fst e1
  rw [e1, hxt]
  exact L.header b hb D hh V hv i n ⟨D, hh, V, hv, hiD, hiC, hm⟩ kk hk

theorem fact_padded {s : State p} (h : Hopeful Γ H E g N π ω₁ s) {n x M} (hA : Acts s n x M) (t) (i) (hi : i ∈ p.C ∩ x.task.com.members) :
    x.task.com.at (trim (rowsOf (x.task, M)) (dealt ω₁ x.task.com n) t) i =
      x.task.com.at (trim (rowsOf (x.task, M)) (dealt ω₂ x.task.com n) t) i := by
  by_cases hd : ∀ b ∈ π.batches, ∀ i, ¬ b.Deals i n
  · rw [dealt_of_coins (L.same n hd)]
  push Not at hd
  obtain ⟨b, hb, i', d⟩ := hd
  obtain ⟨s₁, F, e1, -, -⟩ := deals_batch G L h hA hb d
  obtain ⟨ok, fit, -⟩ := F.formed.fit b hb
  have hc : i ∈ b.sid.1.com.padded := (Committee.padded_spec ok.1 fit.com).1 (by rw [← e1]; exact hi)
  have := L.padded b hb i' n d t i hc
  rw [e1]
  unfold trim
  split
  · simp [Committee.at_zero]
  · rw [← e1] at this; exact this
end

theorem born_back {s s' : State p} (h : Extends s s') {g : ℕ} {sid : Sid p} (hs : sid ∈ s.born) (hg : s'.born[g]? = some sid) :
    s.born[g]? = some sid := by
  have hnd : s'.born.Nodup := by unfold State.born; exact Engine.nodup_eraseDups _
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
  have e1 := h.born_get hi
  obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.1 e1
  obtain ⟨hg1, hg2⟩ := List.getElem?_eq_some_iff.1 hg
  obtain rfl : i = g := (hnd.getElem_inj_iff (i := i) (j := g)).1 (hi2.trans hg2.symm)
  exact hi

theorem fact_store (G : Γ.Good) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ) {s : State p}
    (hr : Reached Γ H E ω₁ s) (hL : ¬ Lucky Γ H E ω₁ s) {sid j x} (hx : s.member sid j = some x) {o v note kk rho t s1 v' note' kk' s1'}
    (h1 : (node Γ H E ω₁ s sid j x.view).1 = .show v note kk) (h2 : kk o = .store rho t s1)
    (h3 : (node Γ H E ω₂ (mirror Γ H E g ω₂ s) sid j x.view).1 = .show v' note' kk') (h4 : kk' o = .store rho t s1')
    {s'' : State p} (hs'' : Hopeful Γ H E g N π ω₁ s'') (he : Extends s s'') (hk : ∃ c, sid.1.kind = .keygen c)
    (hd : (j, .born sid.1.com sid.1.rows sid.2 (x.view ++ [.shown o]) rho t, s1) ∈ s''.disk) :
    s1' = if Descends g s'' (.born sid.1.com sid.1.rows sid.2 (x.view ++ [.shown o]) rho t) then
      fun i => (keyPoly Γ H E ω₂ (.born sid.1.com sid.1.rows sid.2 (x.view ++ [.shown o]) rho t) i).eval (sid.1.com.point j) else s1 := by
  have B := (reaches p Γ G H E ω₁).2 s hr
  have hne : x.view ≠ [] := fun h0 => by rw [h0] at h1; cases h1
  obtain ⟨c, hc⟩ := hk
  have a1 := node_snoc (Γ := Γ) (H := H) (E := E) (ω := ω₁) (s := s) (sid := sid) (j := j) hne (.shown o)
  have a2 := node_snoc (Γ := Γ) (H := H) (E := E) (ω := ω₂) (s := mirror Γ H E g ω₂ s) (sid := sid) (j := j) hne (.shown o)
  rw [h1, Plan.after_eq] at a1; rw [h3, Plan.after_eq] at a2
  simp only [Plan.pre, h2, h4, Plan.settle] at a1 a2
  have hh : (x.view ++ [Event.shown o]).head? = x.view.head? := by
    rcases hv : x.view with _ | _
    · exact absurd hv hne
    · rfl
  obtain ⟨D, hh', W, hW⟩ : ∃ D hh' W, x.view = .dealt D hh' :: W := by
    rcases hv : x.view with _ | ⟨e, W⟩
    · exact absurd hv hne
    · cases e <;> first | exact ⟨_, _, _, rfl⟩ | (rw [hv] at h1; cases h1)
  split
  · rename_i hD
    have fit : sid.1.Fit := by
      have := hD.2; simp only [Name.Fit] at this; unfold Task.Fit; rw [hc]; simpa [Task.com, hc] using this
    have n2 := (B.onPoly' G hL ω₂ (mirror Γ H E g ω₂ s) fit hx (fun n hn => by unfold Task.name at hn; rw [hc] at hn; simp at hn)
      (V := x.view ++ [Event.shown o]) (by simp) hh).1
    have n2' := (congrArg Prod.fst n2).symm.trans a2
    have kb := keyPoly_born (Γ := Γ) (H := H) (E := E) ω₂ sid.1.com sid.1.rows sid.2 D hh' (W ++ [Event.shown o]) rho t
    rw [show Event.dealt D hh' :: (W ++ [Event.shown o]) = x.view ++ [Event.shown o] by rw [hW]; rfl] at kb
    have hsid : ((⟨Kind.keygen sid.1.com, sid.1.rows⟩, sid.2) : Sid p) = sid := by
      obtain ⟨⟨kind, r⟩, M⟩ := sid; simp only [Task.com] at hc ⊢; subst hc; rfl
    rw [hsid] at kb
    rw [kb]
    revert n2'
    generalize (sharing Γ H E ω₂ sid (x.view ++ [Event.shown o])).1 = w
    intro n2'
    cases w <;> simp only [Plan.map, reduceCtorEq] at n2'
    obtain ⟨-, -, e⟩ := Plan.store.inj n2'
    funext i
    simp only [storedBy]
    rw [← e]; rfl
  · rename_i hD
    obtain ⟨s₁, F⟩ := hs''.final G
    have hout : ∀ b ∈ π.batches, b.sid ≠ sid := by
      intro b hb hbs
      obtain ⟨sid₀, c₀, hg, hk₀, hf₀, -, hbs'⟩ := F.key_sid
      have hb0 : b = used Γ H E s₁ sid₀ := by
        rw [hbs'] at hb
        rcases List.mem_cons.1 hb with h | h
        · exact h
        · have := F.formed.uses b h; rw [hbs] at this; unfold Task.name at this; rw [hc] at this; simp at this
      have e0 : sid = sid₀ := by rw [← hbs, hb0]; rfl
      subst e0
      have hborn := (hs''.basic G).stored _ _ _ hd
      simp only [Name.sid] at hborn
      have hsid : ((⟨Kind.keygen sid.1.com, sid.1.rows⟩, sid.2) : Sid p) = sid := by
        obtain ⟨⟨kind, r⟩, M⟩ := sid; simp only [Task.com] at hc ⊢; subst hc; rfl
      rw [hsid] at hborn
      refine hD ⟨?_, ?_⟩
      · simp only [Name.root, Name.sid]; rw [hsid]; exact born_back F.ext hborn.1 hg
      · simp only [Name.Fit]; rw [hc] at hk₀; cases hk₀; simpa [Task.com, hc] using hf₀
    obtain ⟨x₀, hx₀, gr₀⟩ := he.member hx
    obtain ⟨x₁, hx₁, gr⟩ := F.ext.member hx₀
    have e := (F.node_apart G L hout hx₁ (V := x.view ++ [Event.shown o]) (by simp)
      (by rw [hh]; exact head_of_prefix (gr₀.2.2.2.1.trans gr.2.2.2.1) hne) s (mirror Γ H E g ω₂ s) j).1
      (fun n hn => by unfold Task.name at hn; rw [hc] at hn; simp at hn)
    have e' := (a2.symm.trans (congrArg Prod.fst e)).trans a1
    exact (Plan.store.inj e').2.2

theorem otherFacts (G : Γ.Good) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ) : OtherFacts Γ H E g N π ω₁ ω₂ where
  own s h n x M hA o ho := fact_own G L h hA ho
  shown s h n x M hA j hj := fact_shown G L h hA hj
  padded s h n x M hA t i hi := fact_padded G L h hA t i hi
  store s hr hL sid j x hx o v note kk rho t s1 v' note' kk' s1' h1 h2 h3 h4 s'' hs'' he hk hd :=
    fact_store G L hr hL hx h1 h2 h3 h4 hs'' he hk hd
theorem stepOther : StepOther := stepOther_of fun _ _ G _ _ _ _ _ _ _ _ _ L => otherFacts G L
end Gyre.Reshare
