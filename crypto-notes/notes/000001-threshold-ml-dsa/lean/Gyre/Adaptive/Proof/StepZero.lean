import Gyre.Adaptive.Proof.Near
/-! # The values at the ends of the check, in key generation and at sums -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s₁ : State p} {g N : ℕ} {π : Record p}
  {F : Finset (Party p)}

variable (G : Γ.Good) (hp : Bound F) (Z : Final Γ H E g N F π ω₁ s s₁) {k : KeyDraw} {δ : Fin N → G.Draw}
  (L : Linked G H E F π ω₁ ω₂ k δ)
include G hp Z
/-- A locked member's transcript extends the record's. -/
theorem Final.extends {b : Used p} (hb : b ∈ π.batches) {j x} (hx : s₁.member b.sid j = some x) {V : View p} (hV : V <+: x.view)
    (hl : (skeleton Γ H E b.sid V).2 = true) : b.view <+: V := by
  obtain ⟨L₀, h₀, a⟩ := exists_lockedAt hl
  rw [(Z.batch G hp hb).1]
  show lockView Γ H E s₁ b.sid <+: V
  rwa [Z.basic.lockView_eq natural G hp Z.luck hx (h₀.trans hV) a]
include L
/-- Before the lock, both sharings open to the same values. -/
theorem open_zero {sid j x} (hx : s₁.member sid j = some x) {V : View p} (hV : V <+: x.view)
    (hl : (skeleton Γ H E sid V).2 = false) (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) :
    (polys Γ H E ω₁ sid V).map (eval 0) = (polys Γ H E ω₂ sid V).map (eval 0) := by
  obtain ⟨D₀, h₀, V₀, e₀⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := sid) (V := V) (by omega)
  by_cases hs : ∀ b ∈ π.batches, b.sid ≠ sid
  · unfold polys
    rw [Z.front_same_unlocked G hp L hs hx (by simp [e₀]) (head_of_prefix hV (by simp [e₀])) hl]
  push Not at hs
  obtain ⟨b, hb, rfl⟩ := hs
  obtain ⟨-, -, ⟨j', x', hx', hV'⟩, a, tr, -⟩ := Z.batch G hp hb
  obtain ⟨D, h, U, o, e, a₁, -, a₃⟩ := a.shape
  have hW : (.dealt D h :: U : View p) <+: x'.view := (List.prefix_append _ [.shown o]).trans (by rw [e] at hV'; exact hV')
  have : V = .dealt D h :: U := by
    subst e₀
    rcases Z.basic.agree natural G hp Z.luck hx hx' hV hW (by rcases hk with hk | hk <;> simp [hk])
      (by rw [skeleton_dealt, a₃]; simp) with hh | hh
    · obtain ⟨e₁, hh'⟩ := List.cons_prefix_cons.1 hh
      obtain ⟨rfl, rfl⟩ := Event.dealt.inj e₁
      rw [skeleton_dealt] at hk
      exact congrArg _ (open_once (pre_bare b.sid _) hh' a₁ hk (by omega))
    · obtain ⟨e₁, hh'⟩ := List.cons_prefix_cons.1 hh
      obtain ⟨rfl, rfl⟩ := Event.dealt.inj e₁
      rw [skeleton_dealt] at hk hl
      exact congrArg _ (open_once (pre_bare b.sid D) hh' hl (.inl a₃) (by omega)).symm
  subst this
  rw [e] at tr
  have t₂ := L.true b hb D h _ _ e tr fun i => (b.sid.1.keyPoly Γ H E ω₂ i).eval 0
  have k3 : (skeleton Γ H E b.sid (.dealt D h :: U)).1.front.1 = 3 := a₃
  have o₁ := ((Plan.true_iff _ _).1 tr).2 U o List.prefix_rfl (by rw [clear_front G]; exact k3)
  have o₂ := ((Plan.true_iff _ _).1 t₂).2 U o List.prefix_rfl (by rw [clear_front G]; exact k3)
  rw [clear_front G] at o₁ o₂
  exact o₁.symm.trans o₂
/-- After the lock of key generation number g, the real sharing opens to the planted key. -/
theorem key_zero {j x} (hx : s₁.member π.key.sid j = some x) {V : View p} (hV : V <+: x.view)
    (hl : (skeleton Γ H E π.key.sid V).2 = true)
    (hk : (skeleton Γ H E π.key.sid V).1.front.1 = 3 ∨ (skeleton Γ H E π.key.sid V).1.front.1 = 4) :
    keyVec E k V = (polys Γ H E ω₁ π.key.sid V).map (eval 0) := by
  have hb : π.key ∈ π.batches := List.mem_cons_self
  obtain ⟨U, rfl⟩ := Z.extends G hp hb hx hV hl
  obtain ⟨-, -, -, a, tr, -⟩ := Z.batch G hp hb
  have tv := (Z.basic.locked natural G hp Z.luck coinSound hx (skeleton_mono hV hl)).prefix hV (by
    intro h; rw [h] at hk; simp [skeleton, Plan.front] at hk)
  have km := L.key tr
  obtain ⟨M, -, eS⟩ := Z.key_sid
  obtain ⟨D, h, W, o₀, e, -⟩ := a.shape
  have em : materialOf ω₁ π.key = (walk (keyPrepare fun i => tapeClear ω₁ M D h (2944 + i)) (W ++ [.shown o₀])).join := by
    simp only [materialOf, e, eS]
  rw [e, eS] at a tv hk ⊢
  have lk := clear_locks G ω₁ a (by simp) fun i => ((Task.keygen : Task p).keyPoly Γ H E ω₁ i).eval 0
  obtain ⟨-, after⟩ := keygen_after (h := lk)
  have fr := clear_front (H := H) (E := E) G ω₁ (.keygen, M) D h (W ++ [.shown o₀] ++ U)
  have fr := (congrArg (fun y : Plan Fq × Bool => y.1.front) (after U)).symm.trans fr
  dsimp only at fr
  rw [← em] at fr
  have tU : (keyRest E (materialOf ω₁ π.key)).True U := by
    have tv : (clear Γ H E ω₁ (.keygen, M) D h fun i =>
      ((Task.keygen : Task p).keyPoly Γ H E ω₁ i).eval 0).True (W ++ [.shown o₀] ++ U) := tv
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
  rcases Option.eq_none_or_eq_some (materialOf ω₁ π.key) with hm | ⟨mat, hm⟩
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
/-- On a transcript that a locked member held, both sharings open to the same sums. -/
theorem same_sums {b} (hb : b ∈ π.batches) {j x} (hx : s.member b.sid j = some x)
    (hj : j ∈ b.lockers) (hk : (skeleton Γ H E b.sid x.view).1.front.1 = 0) (hun : (skeleton Γ H E b.sid x.view).2 = false) :
    (polys Γ H E ω₁ b.sid x.view).map (eval 0) = (polys Γ H E ω₂ b.sid x.view).map (eval 0) := by
  have B := Z.basic
  have hN := Engine.natural
  obtain ⟨y, hy, grow⟩ := Z.ext.member hx
  have hxy : x.view <+: y.view := grow.2.2.2.1
  have hby : b.view <+: y.view := by
    obtain ⟨y', hy', h⟩ := Z.locker G hp hb hj
    obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
    exact h
  have hlock : (skeleton Γ H E b.sid b.view).2 = true := (Z.batch G hp hb).2.2.2.1.1
  have hpre : x.view <+: b.view := (List.prefix_or_prefix_of_prefix hxy hby).resolve_right fun h => by
    rw [skeleton_mono h hlock] at hun; cases hun
  obtain ⟨D, h, W, hV⟩ := ne_nil_of_kind (sid := b.sid) (V := x.view) (by rw [hk]; omega)
  obtain ⟨U, hU⟩ := hpre
  obtain ⟨e, U, rfl⟩ : ∃ e U', U = e :: U' := by
    cases U with
    | nil => rw [← hU, List.append_nil, hun] at hlock; cases hlock
    | cons e U => exact ⟨e, U, rfl⟩
  have hstep : x.view ++ [e] <+: b.view := ⟨U, by rw [← hU]; simp⟩
  have hfit := B.fits _ _ _ x.view e hy (by simp [hV]) (hstep.trans hby)
  rw [hk] at hfit
  obtain ⟨o, rfl⟩ : ∃ o, e = .sums o := by cases e <;> first | exact ⟨_, rfl⟩ | cases hfit
  obtain ⟨U', hU'⟩ := hby
  have t0 := B.locked hN G hp Z.luck coinSound hy (skeleton_mono ⟨U', hU'⟩ hlock)
  have hbv : b.view = .dealt D h :: (W ++ .sums o :: U) := by rw [← hU, hV]; rfl
  rw [← hU', hbv] at t0
  have t1 : (clear Γ H E ω₁ b.sid D h fun i => (b.sid.1.keyPoly Γ H E ω₁ i).eval 0).True (W ++ .sums o :: U) := by
    have t := (Plan.true_iff _ _).1 t0
    exact (Plan.true_iff _ _).2 ⟨fun A o' hA => t.1 A o' (hA.trans (List.prefix_append _ _)),
      fun A o' hA => t.2 A o' (hA.trans (List.prefix_append _ _))⟩
  have t2 := L.true b hb D h _ _ hbv t1 fun i => (b.sid.1.keyPoly Γ H E ω₂ i).eval 0
  have read : ∀ ω : Coins p, (clear Γ H E ω b.sid D h fun i => (b.sid.1.keyPoly Γ H E ω i).eval 0).True (W ++ .sums o :: U) →
      o = (sharing Γ H E ω b.sid x.view).1.front.2.1.map (eval 0) := fun ω t => by
    have := ((Plan.true_iff _ _).1 t).1 W o ⟨U, by simp⟩
    rw [clear_eq hN G ω, Plan.front_map, ← hV, ← kind_eq hN G ω] at this
    exact this hk
  exact (read ω₁ t1).symm.trans (read ω₂ t2)

end Gyre.Adaptive
