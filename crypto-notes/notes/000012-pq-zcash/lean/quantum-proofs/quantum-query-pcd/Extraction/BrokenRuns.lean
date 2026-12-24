import Extraction.Instances
/-! Schemes that are broken by a constant digest and by a constant nonce. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Pt Dig Co Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype Y] [Fintype C]
  [Fintype Dig] [Fintype Co] (π : Pic (Φ →ₗ[F] Y) Cu Y C Pt) (τ : Y → Dig) (kap : Y → Co)
  (Lc : Locator F Φ (Dig ⊕ Co) Pt) (bits) (L : Link Lc π bits) (μ : ℝ) (hμ : ∀ r, P (fun y => kap y = r) ≤ μ)
/-- No trace is good. The prover commits to a guess c by the digest of the point inr c, and wins if the challenge is c. -/
def guessPcd : PCDBlocks F Φ Y Bool (Dig ⊕ Co) Unit Unit Unit Unit Unit Co Pt (Dig ⊕ Co) Dig Unit where
  Lc := Lc
  O := {
    pI := [], aI := false, enc := fun _ _ => none, kap := kap
    V := fun _ _ p ρ => p.top [false] = some (.inr (ρ ()))
    tru := fun _ _ => True
    Valid := fun _ _ _ _ => False
    gates := fun _ => [], δ := 0, gate_den := fun _ _ h => nomatch h
    Ext := fun _ => ()
    u := 0, J := fun _ => ∅, J_card := fun _ => le_rfl
    Bad := fun _ p ρ => p.top [false] = some (.inr (ρ ())), Bad_meas := fun _ _ _ _ _ h => h
    ε := μ
    Bad_den := fun _ p => by
      rw [← P_equiv (Equiv.funUnique Unit Y).symm]
      by_cases h : ∃ c, p.top [false] = some (.inr c)
      · obtain ⟨c, e⟩ := h
        exact le_trans (P_mono fun y a => Sum.inr.inj (Option.some.inj (a.symm.trans e))) (hμ c)
      · exact le_trans (P_mono (B := fun y => kap y = kap 0) fun y a => absurd ⟨_, a⟩ h) (hμ _)
    sound := fun _ _ _ _ p' p _ v r _ _ nb _ => absurd (by cases r with
      | start s => exact s _ _ v
      | next _ s => exact s _ _ v) nb
    u' := 0, tree := fun _ => False, Jc := fun _ _ => ∅, Jt := fun _ _ => ∅, Jc_card := fun _ _ => le_rfl
    Jt_card := fun _ _ => le_rfl, lag := fun _ => .inl rfl }
  M := { τ := τ, ty := Sum.isLeft, slot := fun w t => if t then none else w.getLeft?
         slot_lt := fun w t _ h => by cases t <;> cases w <;> simp at h ⊢
         data := id, kind := fun w => if w.isLeft then .first else .other, lk := fun _ => false }
  o := 0
  hd := id
  blk _ a := a
  hd_hd _ := rfl
  slot_hd _ := rfl
  head_ty _ _ _ _ := rfl
  round_hd _ _ := rfl
  hd_blk _ _ _ := rfl
  blk_inj _ _ _ _ _ := rfl
  tree_kind _ h := h.elim
  key _ _ := τ 0
  which _ := ()
  kids _ _ := []
  mute _ := False
  mute_ok _ _ _ _ _ _ h := h.elim
  plain := True
  plain_ok _ _ _ := rfl
def guessSys : Sys F Φ Y Bool (Dig ⊕ Co) Unit Unit Unit Unit Unit Co Pt (Dig ⊕ Co) Dig Unit Cu C where
  Z := guessPcd τ kap Lc μ hμ
  H := ⟨fun _ _ => none, fun _ => ((), ()), fun _ _ _ _ _ _ _ e => (nomatch e), fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩
  π := π
  bits := bits
  r_eq := L.r_eq
  van_iff := L.van_iff
  far := L.far
  App _ := False
  app_hd _ := Iff.rfl
  i0 := ()
  blk0 _ _ := rfl
  blks a x _ e := ⟨(), e.symm⟩
  once t p := once_of_parent _ (fun w w' a h h' => by
    cases a <;> cases w <;> cases w' <;> first | rfl | exact absurd rfl h | exact absurd rfl h') t p
  ixs := id
  Circ _ _ _ := False
  valid _ _ _ _ v := v.elim
  wired _ _ h := h.elim
  pins _ _ _ h := h.elim
variable [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)]
theorem guess_run (const : ∀ y, τ y = τ 0) : ∃ (M : Type) (_ : Fintype M) (χ : _) (T : M → Finset Cu) (claims : _),
    TrueRun π (guessSys π τ kap Lc bits L μ hμ).cl ((guessSys π τ kap Lc bits L μ hμ).out ∅) M 1 1 χ ∧
    (∀ m, π.weight (guessSys π τ kap Lc bits L μ hμ).cl ((guessSys π τ kap Lc bits L μ hμ).out ∅) ∅ (T m) ≤ 2) ∧
    (guessSys π τ kap Lc bits L μ hμ).risk (fun _ => ∅) (fun _ => ∅) T claims 3 (π.plain χ) = 1 := by
  set S := guessSys π τ kap Lc bits L μ hμ
  have r0 : TrueRun S.π S.cl (S.out ∅) Unit 0 0 (Sys.det fun _ => ()) := .start ()
  have r1 := S.ask_point r0 fun _ => .inl (τ 0)
  let T : Unit × Y → Finset Cu := fun m => {bits (.inl (τ 0)), bits (.inr (kap m.2))}
  let k : (Unit × Y) × (Pt → Option Y) × (Cu → Option Y) → Kid Unit Unit (Dig ⊕ Co) Unit Co :=
    fun m => ((), (), .inl (τ 0), fun _ _ => kap m.1.2)
  rw [show (0 + 1 : ℝ) = 1 by norm_num] at r1
  refine ⟨_, inferInstance, _, T, fun m => [k m], r1, fun m => (S.weight_le _ _).trans card_le_two, le_antisymm ?_ ?_⟩
  · exact (cut_le _ _).trans_eq (S.total_det _ _ _)
  refine le_trans (S.sure (fun _ => ∅) T _ k fun f => ?_).ge (cut_mono fun x _ a => .inl ⟨_, List.mem_singleton.2 rfl, a, fun d => ?_⟩)
  swap
  · cases d.holds with | mk c p => exact p.1
  have q : ∀ w, bits w ∈ T ((), f (Lc.e (.inl (τ 0)))) →
      S.q0 (S.tbl f ∅ (T ((), f (Lc.e (.inl (τ 0)))))).2 w = some (f (Lc.e w)) :=
    fun w m => (S.q0_tbl id m).trans (congrArg some (zero_add _))
  have q0 := q (.inl (τ 0)) (by simp [T])
  have q1 := q (.inr (kap (f (Lc.e (.inl (τ 0)))))) (by simp [T])
  refine ⟨⟨.start (.inl (τ 0)), .start fun p => if p = [false] then some (.inr (kap (f (Lc.e (.inl (τ 0)))))) else none,
    .start rfl, rfl, ⟨_, q0⟩, trivial, fun _ => ⟨_, q0, if_neg id⟩, .start fun p s e => ?_, rfl, .inl trivial⟩,
    .inl trivial, fun _ _ => trivial⟩
  split_ifs at e with c
  cases e; subst c
  exact ⟨_, .cons ⟨τ 0, rfl, rfl, _, q1, const _⟩ (.nil _), rfl⟩
end QueryPcd
namespace QueryPcd
variable {F Φ Y Pt Dig Co Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype Y] [Fintype C]
  [Fintype Dig] [Fintype Co] (π : Pic (Φ →ₗ[F] Y) Cu Y C Pt) (τ : Y → Dig) (kap : Y → Co)
  (Lc : Locator F Φ (Fin 4 × Dig × Co) Pt) (bits) (L : Link Lc π bits) (μ : ℝ) (hμ : ∀ r, P (fun y => kap y = r) ≤ μ)
/-- No trace is good. Rounds 0, 1 and 2 are chained, and the verifier tests that the second challenge is the challenge part of f at the
fixed point (3, τ 0, kap 0), which is the probe. The points of type 3 are first cells of another format. -/
def probePcd : PCDBlocks F Φ Y (Fin 4) (Fin 4 × Dig × Co) Unit Unit Unit Unit Co Co Pt (Fin 4 × Dig × Co) Dig Unit where
  Lc := Lc
  O := {
    pI := [], aI := 0, enc := fun _ _ => none, kap := kap
    V := fun _ z p _ => ∃ m0 ρ0 m1 m2 d, p = .next (.next (.start m0) ρ0 m1) (fun _ => z) m2 ∧ m2 [] = some (2, d, z)
    tru := fun f z => kap (f (Lc.e (3, τ 0, kap 0))) = z
    Valid := fun _ _ _ _ => False
    gates := fun _ => [], δ := 0, gate_den := fun _ _ h => nomatch h
    Ext := fun _ => ()
    u := 1
    J := fun p => match p with
      | .start _ => ∅
      | .next .. => {Lc.cube (3, τ 0, kap 0)}
    J_card := fun p => by cases p <;> simp
    Bad := fun f p ρ => (∃ p0 ρ0 m, p = .next p0 ρ0 m) ∧ ρ () = kap (f (Lc.e (3, τ 0, kap 0)))
    Bad_meas := by
      rintro p f g a ρ ⟨⟨p0, ρ0, m, rfl⟩, h⟩
      exact ⟨⟨_, _, _, rfl⟩, h.trans (congrArg kap (a _ (mem_spanPts (mem_singleton_self _))))⟩
    ε := μ
    Bad_den := fun f p => by
      rw [← P_equiv (Equiv.funUnique Unit Y).symm]
      exact le_trans (P_mono fun y a => a.2) (hμ _)
    sound := fun f _ x z p' p _ v r _ cl _ t => by
      obtain ⟨m0, ρ0, m1, m2, d, rfl, -⟩ := v
      cases r with | next r s2 => cases r with | next r s1 =>
      generalize e : Pre.next _ _ _ = q at cl
      cases cl with
      | start => cases e
      | next _ _ _ nb => cases e; exact absurd ⟨⟨_, _, _, rfl⟩, t.symm⟩ nb
    u' := 1, tree := fun _ => False, Jc := fun _ _ => {Lc.cube (3, τ 0, kap 0)}, Jt := fun _ _ => ∅, Jc_card := fun _ _ => by simp
    Jt_card := fun _ _ => by simp
    lag := fun p => by
      cases p with
      | start => exact .inl rfl
      | next p ρ m => exact .inr (.inl ⟨p, ρ, m, rfl, subset_rfl⟩) }
  M := { τ := τ, ty := Prod.fst, slot := fun w t => if w.1 ≠ 3 ∧ w.1.1 = t.1 + 1 then some w.2.1 else none
         slot_lt := fun w t _ h => by
           split_ifs at h with c
           exact Fin.lt_def.2 (by omega)
         data := id, kind := fun w => if w.1 = 0 ∨ w.1 = 3 then .first else .abs, lk := fun w => if w.1 = 2 then 1 else 0 }
  o := 0
  hd := id
  blk _ a := a
  hd_hd _ := rfl
  slot_hd _ := rfl
  head_ty _ _ _ _ := rfl
  round_hd _ _ := rfl
  hd_blk _ _ _ := rfl
  blk_inj _ _ _ _ _ := rfl
  tree_kind _ h := h.elim
  key _ _ := τ 0
  which _ := ()
  kids _ _ := []
  mute _ := False
  mute_ok _ _ _ _ _ _ h := h.elim
  plain := True
  plain_ok _ _ _ := rfl
lemma probe_chain {q sk} (c : (probePcd τ kap Lc μ hμ).M.ChHeads q sk) (h : sk.top.1 ≠ 3) : sk.first.1 ≠ 3 := by
  induction c with
  | start => exact h
  | @next _ _ b _ l _ ih =>
    refine ih fun e => ?_
    have a : (if b.1 = 2 then (1 : Fin 4) else 0) = 3 := l.2.1.trans e
    by_cases k : b.1 = 2
    · rw [if_pos k] at a; exact absurd a (by decide)
    · rw [if_neg k] at a; exact absurd a (by decide)
def probeSys : Sys F Φ Y (Fin 4) (Fin 4 × Dig × Co) Unit Unit Unit Unit Co Co Pt (Fin 4 × Dig × Co) Dig Unit Cu C where
  Z := probePcd τ kap Lc μ hμ
  H := ⟨fun _ _ => none, fun p => ((), ((p.top []).getD (0, τ 0, kap 0)).2.2), fun _ _ _ _ _ _ _ e => (nomatch e),
    fun x z p' p ρ v r => by
      obtain ⟨m0, ρ0, m1, m2, d, rfl, a⟩ := v
      cases r with | next r s2 => simp only [Pre.top, s2 _ _ a, Option.getD_some],
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  π := π
  bits := bits
  r_eq := L.r_eq
  van_iff := L.van_iff
  far := L.far
  App _ := False
  app_hd _ := Iff.rfl
  i0 := ()
  blk0 _ _ := rfl
  blks a x _ e := ⟨(), e.symm⟩
  once t p := once_of_parent _ (fun w w' a h h' => by
    have a1 : w.1.1 = a.1 + 1 := by_contra fun n => h (if_neg fun c => n c.2)
    have a2 : w'.1.1 = a.1 + 1 := by_contra fun n => h' (if_neg fun c => n c.2)
    exact Fin.ext (a1.trans a2.symm)) t p
  ixs := id
  Circ _ _ _ := False
  valid _ _ _ _ v := v.elim
  wired _ _ h := h.elim
  pins _ _ _ h := h.elim
/-- one cell of type 3, which holds the nonce, with the challenge part of y -/
def probeAsk (y : Y) : (probeSys π τ kap Lc bits L μ hμ).Ask 1 where
  len := 1
  cell _ d := (3, d, kap 0)
  prev _ := none
  coin _ _ := y
  round _ _ := ⟨.inl rfl, id⟩
  inj k d k' d' _ _ e := ⟨Subsingleton.elim _ _, congrArg (·.2.1) e⟩
  first _ _ _ := rfl
  chain _ _ e := nomatch e
end QueryPcd
