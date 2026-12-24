import Gyre.Engine.Proof.ReleaseCalls
import Gyre.Engine.Proof.KeyIs
/-! # The values at the ends of the check and in key generation -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s₁ : State p} {g N : ℕ} {π : Record p}

/-- Before the lock there is one show, and the program locks or stops after it. -/
theorem open_once {S : Type} {c : Plan S} (hc : Pre c false) {V W : View p} (h : V <+: W) (hW : (c.run W).2 = false)
    (hk : (c.run V).1.front.1 = 3 ∨ (c.run V).1.front.1 = 4) (hk' : (c.run W).1.front.1 ≠ 8) : V = W := by
  obtain ⟨U, rfl⟩ := h
  cases U with
  | nil => simp
  | cons e U =>
    exfalso
    obtain ⟨b, hb⟩ := st_run hc V
    have hV := c.unlocked_prefix (List.prefix_append _ _) hW
    simp only [St, hV, Bool.false_eq_true, if_false] at hb
    rw [Plan.run_append, Plan.run_cons, Plan.after_eq] at hW hk'
    generalize (c.run V).1 = a at hb hk hW hk'
    cases a <;> simp only [Plan.front, Pre] at hk hb <;> try omega
    rename_i v n k
    cases e <;> try (simp [Plan.pre, Plan.settle, Plan.stop_run, Plan.front] at hk'; done)
    rename_i o
    have := hb.2 o
    simp only [Plan.pre] at hW hk'
    generalize k o = a at this hW hk'
    cases a <;> simp [AfterEnds, Plan.settle, Plan.stop_run, Plan.front] at this hW hk'
/-- The values in the clear after a transcript. -/
theorem clear_front (G : Γ.Good) (ω : Coins p) (sid : Sid p) (D h) (V : View p) :
    ((clear Γ H E ω sid D h fun i => (sid.1.keyPoly Γ H E ω i).eval 0).run V).1.front =
      ((skeleton Γ H E sid (.dealt D h :: V)).1.front.1, (polys Γ H E ω sid (.dealt D h :: V)).map (eval 0),
        (skeleton Γ H E sid (.dealt D h :: V)).1.front.2.2) := by
  rw [clear_eq natural G, skeleton_bare natural G ω, Plan.front_map, Plan.front_map]
theorem clear_locks (G : Γ.Good) (ω : Coins p) {sid : Sid p} {D h} {V : View p} (a : LockedAt Γ H E sid (.dealt D h :: V))
    (hV : V ≠ []) (s1) : (clear Γ H E ω sid D h s1).LocksAt V := by
  obtain ⟨h1, h2⟩ := a
  rw [List.dropLast_cons_of_ne_nil hV] at h2
  rw [skeleton_clear G H E ω sid D h s1] at h1 h2
  exact ⟨h1, h2⟩

variable (G : Γ.Good) (hp : p.Ok) (F : Final Γ H E g N π ω₁ s s₁) {k : KeyDraw} {δ : Fin N → G.Draw}
  (L : Linked G H E π ω₁ ω₂ k δ)
include G hp F
/-- A locked member's transcript extends the record's. -/
theorem Final.extends {b : Used p} (hb : b ∈ π.batches) {j x} (hx : s₁.member b.sid j = some x) {V : View p} (hV : V <+: x.view)
    (hl : (skeleton Γ H E b.sid V).2 = true) : b.view <+: V := by
  obtain ⟨L₀, h₀, a⟩ := exists_lockedAt hl
  rw [(F.batch G hp hb).1]
  show lockView Γ H E s₁ b.sid <+: V
  rwa [F.basic.lockView_eq natural G hp F.luck hx (h₀.trans hV) a]
include L
/-- Before the lock, both sharings open to the same values. -/
theorem open_zero {sid j x} (hx : s₁.member sid j = some x) {V : View p} (hV : V <+: x.view)
    (hl : (skeleton Γ H E sid V).2 = false) (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) :
    (polys Γ H E ω₁ sid V).map (eval 0) = (polys Γ H E ω₂ sid V).map (eval 0) := by
  obtain ⟨D₀, h₀, V₀, e₀⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := sid) (V := V) (by omega)
  by_cases hs : ∀ b ∈ π.batches, b.sid ≠ sid
  · unfold polys
    rw [F.front_same_unlocked G hp L hs hx (by simp [e₀]) (head_of_prefix hV (by simp [e₀])) hl]
  push Not at hs
  obtain ⟨b, hb, rfl⟩ := hs
  obtain ⟨-, -, ⟨j', x', hx', hV'⟩, a, tr, -⟩ := F.batch G hp hb
  obtain ⟨D, h, U, o, e, a₁, -, a₃⟩ := a.shape
  have hW : (.dealt D h :: U : View p) <+: x'.view := (List.prefix_append _ [.shown o]).trans (by rw [e] at hV'; exact hV')
  have : V = .dealt D h :: U := by
    subst e₀
    rcases F.inv.agree _ _ _ _ _ _ _ hx hx' hV hW (by rcases hk with hk | hk <;> simp [hk])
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
omit G hp F L in
theorem tVec_length (k : Material Fq) (o : List Fq) : (tVec E k o).length = 6 * 256 := by
  have : ∀ (n : ℕ) (f : ℕ → Fq), ((List.range n).map f).length = n := by simp
  exact this 1536 _
omit G hp F L in
theorem key_vectors (k : KeyDraw) : rhoVec k.material =
      (List.ofFn fun i : Fin 16 => (((nth k.2.2 (2 * i)).val + 256 * (nth k.2.2 (2 * i + 1)).val : ℕ) : Fq)) ∧
    tVec E k.material (rhoVec k.material) = List.ofFn (image (E k.2.2) k.key) := by
  constructor
  · apply List.ext_getElem (by simp [rhoVec])
    intro i h1 h2
    have hi : i < 16 := by simpa [rhoVec] using h1
    simp only [rhoVec, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact dif_pos hi
  · have r := Circuit.Main.generates.2 E k
    rw [keyFinish_eq] at r
    simp only [Circ.run, Round.value, List.map_nil, List.nil_append] at r
    have r₂ : tOf (tVec E k.material (rhoVec k.material)) = image (E k.2.2) k.key := (Prod.mk.inj r).2
    rw [← r₂]
    have : ∀ (n : ℕ) (o : List Fq), o.length = n → o = List.ofFn fun i : Fin n => o.getD i 0 := fun n o h =>
      List.ext_getElem (by simp [h]) fun i h1 h2 => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h1]
    exact this (6 * 256) _ (tVec_length _ _)
/-- After the lock of key generation number g, the real sharing opens to the planted key. -/
theorem key_zero {j x} (hx : s₁.member π.key.sid j = some x) {V : View p} (hV : V <+: x.view)
    (hl : (skeleton Γ H E π.key.sid V).2 = true)
    (hk : (skeleton Γ H E π.key.sid V).1.front.1 = 3 ∨ (skeleton Γ H E π.key.sid V).1.front.1 = 4) :
    keyVec E k V = (polys Γ H E ω₁ π.key.sid V).map (eval 0) := by
  have hb : π.key ∈ π.batches := List.mem_cons_self
  obtain ⟨U, rfl⟩ := F.extends G hp hb hx hV hl
  obtain ⟨-, -, -, a, tr, -⟩ := F.batch G hp hb
  have tv := (F.inv.locked _ j x hx (skeleton_mono hV hl)).prefix hV (by
    intro h; rw [h] at hk; simp [skeleton, Plan.front] at hk)
  have km := L.key tr
  obtain ⟨M, -, eS⟩ := F.key_sid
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
end Gyre.Engine
