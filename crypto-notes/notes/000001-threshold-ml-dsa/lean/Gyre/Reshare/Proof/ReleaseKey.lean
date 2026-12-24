import Gyre.Reshare.Proof.ReleaseMove
/-! # The values at the ends of the check, in key generation and in a resharing -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext opensOf Twin opensFrom keyVec
  serve_notes chain consumed addCalls nodup_eraseDups)
open Gyre.Engine (Pre pre_programIn open_once keygen_after keyRest keyRest_none keyRest_some keyRest_eq rhoVec key_vectors)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s₁ : State p} {g N : ℕ} {π : Record p}

theorem pre_of_kind {sid : Sid p} (h : sid.1.kind.new = none) (D) : Pre (bare Γ H E sid D) false := by
  rcases sid with ⟨⟨c | ⟨name, w, B⟩ | ⟨old, new⟩, r⟩, M⟩
  · exact pre_programIn (p := p) Γ H E _ 0 _ .keygen
  · exact pre_programIn (p := p) Γ H E _ _ _ (.sign name.plain w B)
  · cases h
/-- In a resharing the only release comes after two echoes. -/
theorem reshare_place {old new r M} {V : View p}
    (hk : (skeleton Γ H E (⟨.reshare old new, r⟩, M) V).1.front.1 = 3 ∨ (skeleton Γ H E (⟨.reshare old new, r⟩, M) V).1.front.1 = 4) :
    ∃ D h, V = [.dealt D h, .echoed, .echoed] ∧ 1280 * new.f ≤ size (⟨.reshare old new, r⟩, M) D ∧
      (skeleton Γ H E (⟨.reshare old new, r⟩, M) V).2 = true ∧ (skeleton Γ H E (⟨.reshare old new, r⟩, M) V).1.front.1 = 4 := by
  obtain ⟨D, h, W, rfl⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := (⟨.reshare old new, r⟩, M)) (V := V) (by omega)
  obtain ⟨rfl, hn⟩ := reshare_tell (Γ := Γ) (H := H) (E := E) (S := PUnit) (s1 := 0) (τ := 0) (old := old) (new := new) (W := W) hk
  have := tell_run (Γ := Γ) (H := H) (E := E) (S := PUnit) 0 0 old hn
  exact ⟨D, h, rfl, hn, congrArg Prod.snd this, congrArg (·.1.front.1) this⟩
theorem lock_shown {sid : Sid p} (h : sid.1.kind.new = none) {L : View p} (a : LockedAt Γ H E sid L) :
    ∃ D hd V o, L = .dealt D hd :: (V ++ [.shown o]) ∧ ((bare Γ H E sid D).run V).2 = false ∧
      ((bare Γ H E sid D).run V).1.front.1 = 3 := by
  obtain ⟨D, hd, V, e, rfl, a₁, a₂, ⟨a₃, o, rfl⟩ | ⟨rfl, rfl, a₃⟩⟩ := a.shape
  · exact ⟨D, hd, V, o, rfl, a₁, a₃⟩
  · exfalso
    have := pre_of_kind (Γ := Γ) (H := H) (E := E) h D
    generalize bare Γ H E sid D = c at a₂ a₃ this
    cases c <;> simp only [Plan.front] at a₃ <;> try omega
    rename_i k
    have h2 := this.2
    cases k <;> first | exact h2.elim | cases a₂
theorem clear_front (G : Γ.Good) (ω : Coins p) (sid : Sid p) (D h) (V : View p) :
    ((clear Γ H E ω sid D h fun i => (sid.1.name.elim 0 (keyPoly Γ H E ω) i).eval 0).run V).1.front =
      ((skeleton Γ H E sid (.dealt D h :: V)).1.front.1, (polys Γ H E ω sid (.dealt D h :: V)).map (eval 0),
        (skeleton Γ H E sid (.dealt D h :: V)).1.front.2.2) := by
  rw [clear_eq G, skeleton_bare G ω, Plan.front_map, Plan.front_map]
theorem clear_locks (G : Γ.Good) (ω : Coins p) {sid : Sid p} {D h} {V : View p} (a : LockedAt Γ H E sid (.dealt D h :: V))
    (hV : V ≠ []) (s1) : (clear Γ H E ω sid D h s1).LocksAt V := by
  obtain ⟨h1, h2⟩ := a
  rw [List.dropLast_cons_of_ne_nil hV] at h2
  rw [skeleton_clear G H E ω sid D h s1] at h1 h2
  exact ⟨h1, h2⟩

variable (G : Γ.Good) (F : Final Γ H E g N π ω₁ s s₁) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
include G F
/-- A locked member's transcript extends the record's. -/
theorem Final.extended {b : Used p} (hb : b ∈ π.batches) {j x} (hx : s₁.member b.sid j = some x) {V : View p} (hV : V <+: x.view)
    (hl : (skeleton Γ H E b.sid V).2 = true) : b.view <+: V := by
  obtain ⟨L₀, h₀, a⟩ := exists_lockedAt hl
  rw [(F.batch G hb).1]
  show lockView Γ H E s₁ b.sid <+: V
  rwa [F.basic.lockView_eq G F.luck (F.formed.fit b hb).2.1 hx (h₀.trans hV) a]
include L
/-- Before the lock, both sharings of a batch of the record open to the same values. -/
theorem open_zero {b : Used p} (hb : b ∈ π.batches) (hn : b.sid.1.kind.new = none) {j x} (hx : s₁.member b.sid j = some x)
    {V : View p} (hV : V <+: x.view) (hl : (skeleton Γ H E b.sid V).2 = false)
    (hk : (skeleton Γ H E b.sid V).1.front.1 = 3 ∨ (skeleton Γ H E b.sid V).1.front.1 = 4) :
    (polys Γ H E ω₁ b.sid V).map (eval 0) = (polys Γ H E ω₂ b.sid V).map (eval 0) := by
  obtain ⟨D₀, h₀, V₀, e₀⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := b.sid) (V := V) (by omega)
  obtain ⟨-, -, ⟨j', x', hx', hV'⟩, a, tr, -⟩ := F.batch G hb
  obtain ⟨D, h, U, o, e, a₁, a₃⟩ := lock_shown hn a
  have hW : (.dealt D h :: U : View p) <+: x'.view := (List.prefix_append _ [.shown o]).trans (by rw [e] at hV'; exact hV')
  have : V = .dealt D h :: U := by
    subst e₀
    rcases F.inv.agree _ _ _ _ _ _ _ (F.formed.fit b hb).2.1 hx hx' hV hW (by rcases hk with hk | hk <;> simp [hk])
      (by rw [skeleton_dealt, a₃]; simp) with hh | hh
    · obtain ⟨e₁, hh'⟩ := List.cons_prefix_cons.1 hh
      obtain ⟨rfl, rfl⟩ := Event.dealt.inj e₁
      rw [skeleton_dealt] at hk
      exact congrArg _ (open_once (pre_of_kind hn _) hh' a₁ hk (by omega))
    · obtain ⟨e₁, hh'⟩ := List.cons_prefix_cons.1 hh
      obtain ⟨rfl, rfl⟩ := Event.dealt.inj e₁
      rw [skeleton_dealt] at hk hl
      exact congrArg _ (open_once (pre_of_kind hn D) hh' hl (.inl a₃) (by omega)).symm
  subst this
  rw [e] at tr
  have t₂ := L.true b hb D h _ _ e tr fun i => (b.sid.1.name.elim 0 (keyPoly Γ H E ω₂) i).eval 0
  have k3 : (skeleton Γ H E b.sid (.dealt D h :: U)).1.front.1 = 3 := a₃
  have o₁ := ((Plan.true_iff _ _).1 tr).2 U o List.prefix_rfl (by rw [clear_front G]; exact k3)
  have o₂ := ((Plan.true_iff _ _).1 t₂).2 U o List.prefix_rfl (by rw [clear_front G]; exact k3)
  rw [clear_front G] at o₁ o₂
  exact o₁.symm.trans o₂
/-- After the lock of key generation number g, the real sharing opens to the planted key. -/
theorem key_zero {b : Used p} (hb : π.key = some b) {c r M} (eS : b.sid = (⟨.keygen c, r⟩, M)) {j x}
    (hx : s₁.member b.sid j = some x) {V : View p} (hV : V <+: x.view) (hl : (skeleton Γ H E b.sid V).2 = true)
    (hk : (skeleton Γ H E b.sid V).1.front.1 = 3 ∨ (skeleton Γ H E b.sid V).1.front.1 = 4) :
    keyVec E k V = (polys Γ H E ω₁ b.sid V).map (eval 0) := by
  have hb' : b ∈ π.batches := by simp [Record.batches, hb]
  obtain ⟨U, rfl⟩ := F.extended G hb' hx hV hl
  obtain ⟨-, -, -, a, tr, -⟩ := F.batch G hb'
  have tv := (F.inv.locked _ j x (F.formed.fit b hb').2.1 hx (skeleton_mono hV hl)).prefix hV (by
    intro h; rw [h] at hk; simp [skeleton, Plan.front] at hk)
  have km := L.key b hb tr
  obtain ⟨D, h, W, o₀, e, -⟩ := lock_shown (by rw [eS]; rfl) a
  have em : materialOf ω₁ b = (Engine.walk (keyPrepare fun i => tapeClear ω₁ (⟨.keygen c, r⟩, M) D h (2944 + i))
      (W ++ [.shown o₀])).join := by simp only [materialOf, e, eS]
  rw [e, eS] at a tv hk ⊢
  have lk := clear_locks G ω₁ a (by simp) fun i => ((⟨.keygen c, r⟩ : Task p).name.elim 0 (keyPoly Γ H E ω₁) i).eval 0
  obtain ⟨-, after⟩ := keygen_after (Γ := Γ) (H := H) (s1 := 0) (h := lk)
  have fr := clear_front (H := H) (E := E) G ω₁ (⟨.keygen c, r⟩, M) D h (W ++ [.shown o₀] ++ U)
  have fr := (congrArg (fun y : Plan Fq × Bool => y.1.front) (after U)).symm.trans fr
  dsimp only at fr
  rw [← em] at fr
  have tU : (keyRest E (materialOf ω₁ b)).True U := by
    have tv : (clear Γ H E ω₁ (⟨.keygen c, r⟩, M) D h fun i =>
      ((⟨.keygen c, r⟩ : Task p).name.elim 0 (keyPoly Γ H E ω₁) i).eval 0).True (W ++ [.shown o₀] ++ U) := tv
    have := tv.suffix
    have e₁ := congrArg Prod.fst (after [])
    rw [List.append_nil] at e₁
    rw [em]
    exact (congrArg (fun c : Plan Fq => c.True U) e₁).mp this
  rw [List.cons_append] at hk ⊢
  have kk := congrArg Prod.fst fr
  have vv := congrArg (·.2.1) fr
  dsimp only at kk vv
  rw [← kk] at hk
  rw [← vv]
  rcases Option.eq_none_or_eq_some (materialOf ω₁ b) with hm | ⟨mat, hm⟩
  · rw [hm, keyRest_none] at hk; simp [Plan.front] at hk
  · rw [km (by simp [hm])] at hk tU ⊢
    rcases keyRest_some E k.material U with ⟨-, c⟩ | ⟨rfl, c⟩ | ⟨o, rfl, c⟩ | ⟨o, o', rfl, c⟩ | c
    · simp [c] at hk
    · rw [c, keyVec, if_pos (by rw [← List.cons_append, List.getLast?_append]; simp), ← (key_vectors (E := E) k).1]
    · rw [keyRest_eq] at tU
      obtain rfl : o = rhoVec k.material := tU.2.1
      rw [c, keyVec, if_neg (by rw [← List.cons_append, List.getLast?_append]; simp), ← (key_vectors k).2]
    · simp [c, Plan.front] at hk
    · simp [c, Plan.front] at hk
end Gyre.Reshare
