import Model.PW.TopC
/-! The jobs. -/
namespace E2E.PW.Tp
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local instance] Semiring.natCast Ring.intCast

theorem partySlot_glue (V : Views) (B x i) : V.partySlot (glue B x) i = V.partySlot B i := rfl
theorem form_key (E o ky I j x) : form E o ky (.key I j x) = if x = keyOf o (phNo I) j then ⟨[1], []⟩ else .nil := rfl
theorem ans_key (O B V y i I j x) :
    ans0 O B V y i (.key I j x) = if x = keyX (y.T i i) j then (keyAns true, some j) else (keyAns false, none) := rfl
attribute [local irreducible] form shut muProg pickSeed pickP keyOf keyX tab phNo nonces back Views.out Views.key Views.opens psiAns vAns
  rowsOf text partY termA usePts xorY selO
theorem serve_late {O E k sh} {t : SD} {b B V κ i} {w : Job} (hw : w.Late) {y} (e : (t.at b w.codes).bind (·.1.y) = some y) (cl : Cl) (G) :
    ((serve (src0 O) E k sh t b B V κ i w).run onc cl).E G =
      G (((ans0 O B V y i w).1, t.back b w.codes (ans0 O B V y i w).2), cl) := by
  have a : serve (src0 O) E k sh t b B V κ i w = ((src0 O).late B V b y i w).map fun r => (r.1, t.back b w.codes r.2) := by
    cases w <;> first | exact hw.elim | (simp only [serve]; rw [e]; exact if_neg (not_not_intro hw))
  rw [a, E_run_map]
  exact E_pure ..
variable {O : Bytes → Y} {E : Env} {k : FKey} {gx gc s t cl} (h : RelG O E k gx gc s t cl) {b : Nat} {sh : Nat → Fq} {B V κ i}
  (hB : t.bats[b]? = some B) (hV : t.rd b = some (V, κ)) (F : Frm O E k (glue B (gx b)) B V κ (gc b) i)
  {f : AH × StH → Rat} {g : (AH × SD) × Cl → Rat} (hf : ∀ a s' t' cl', RelG O E k gx gc s' t' cl' → f (a, s') ≤ g ((a, t'), cl'))
  (h0 : ∀ r, 0 ≤ g r)
/-- The job w does no better at funR than at the dealer. -/
def Le (O : Bytes → Y) (E : Env) (k : FKey) (sh : Nat → Fq) (C : HBat) (s : StH) (t : SD) (cl : Cl) (b : Nat) (B : HBat) (V : Views)
    (κ : Nat → List FP) (i : Id) (f : AH × StH → Rat) (g : (AH × SD) × Cl → Rat) (w : Job) : Prop :=
  (under O (work E k sh s b C V i w)).E f ≤ ((serve (src0 O) E k sh t b B V κ i w).run onc cl).E g
include h hB hV F
theorem tested {I cs} (e : (s.at b I).bind (·.1.y) = some cs) : ∃ y, (t.at b I).bind (·.1.y) = some y ∧ y.cs = cs ∧
    Ent O E B V I y i (V.out k (glue B (gx b)) i) (V.key k i) (V.opens k (glue B (gx b)) I cs) := by
  rw [at_map h.phs] at e
  cases e' : t.at b I with
  | none => rw [e'] at e; cases e
  | some x =>
    obtain ⟨φ, u⟩ := x
    obtain ⟨hu, rfl, rfl⟩ := at_get e'
    have p := h.phAt hu hB hV
    rw [e'] at e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (show φ.y.map (·.cs) = some cs from e)
    obtain ⟨a, _, -, c⟩ := p.y y hy
    have := F.ent _ p.sh _ (picked_cs c)
    rw [← a] at this
    exact ⟨y, hy, rfl, this⟩
include hf h0

theorem job_psi (I M) : Le O E k sh (glue B (gx b)) s t cl b B V κ i f g (.psi I M) := by
  unfold Le; simp only [work, serve, at_map h.phs]
  cases e : t.at b I with
  | some x =>
    obtain ⟨φ, u⟩ := x
    obtain ⟨hu, rfl, rfl⟩ := at_get e
    simp only [Option.map_some, show (toH φ).M = φ.M from rfl]
    split
    · simp only [under_ret, run, E_pure]; rw [← F.psi _ (h.phAt hu hB hV).sh]; exact hf _ _ _ _ h
    · rw [under_fail]; exact E_nonneg _ h0
  | none =>
    simp only [Option.map_none]
    split
    · rw [under_fail]; exact E_nonneg _ h0
    · next c =>
      have c := Classical.not_not.1 c
      have c' : NewOk b V I (t.phs.map fun φ => (φ.b, φ.I)) t.ret := ⟨c.1, c.2.1, fun φ m => by
        obtain ⟨ψ, m', rfl⟩ := List.mem_map.1 m
        exact c.2.2.1 (toH ψ) (h.phs ▸ List.mem_map_of_mem m'), h.ret ▸ c.2.2.2⟩
      have un := h.cell b (by rw [hV]; nofun) (phNo I) 0 c.1.2.2.2.2.1 (by decide) fun φ m e1 e2 _ => h.fresh c' φ m e1 e2
      rw [if_neg (not_not_intro c'), under_ret, E_run_map]
      simp only [src0]
      rw [run_read un]
      simp only [run, E_pure]
      rw [← F.psi _ ⟨c.1, c.2.1⟩]; exact hf _ _ _ _ (h.add hB hV c')

theorem job_test (hs : t.kr.e = some sh) (I cs) : Le O E k sh (glue B (gx b)) s t cl b B V κ i f g (.test I cs) := by
  unfold Le; simp only [work, serve, at_map h.phs]
  cases e : t.at b I with
  | none => simp only [Option.map_none, under_fail]; exact E_nonneg _ h0
  | some x =>
    obtain ⟨φ, u⟩ := x
    obtain ⟨hu, rfl, rfl⟩ := at_get e
    have p := h.phAt hu hB hV
    simp only [Option.map_some]
    rw [under_bind, under_mu, under_bind, under_pickSeed, w_glue, F.seed _ p.sh]
    split
    · rw [under_fail]; exact E_nonneg _ h0
    · next d =>
      have d : picked O E k sh B V φ.M (κ (phNo φ.I)) φ.I = some cs := Classical.not_not.1 d
      have fv := F.v _ p.sh cs (picked_cs d)
      rw [run_up, under_pickP O E k sh B V _ _ (nonces_le p.sh.1), if_neg (not_not_intro d), under_ret, fv]
      cases hy : φ.y with
      | some y =>
        obtain ⟨a1, sh', a2, a3⟩ := p.y y hy
        rw [hs] at a2; cases a2
        have q : y.cs = cs := Option.some.inj (a3.symm.trans d)
        subst q
        have same : ({ toH φ with y := some y.cs } : PhH) = toH φ := by simp only [toH, hy, Option.map_some]
        have a : s.phs[u]? = some (toH φ) := by rw [h.phs, List.getElem?_map, hu]; rfl
        simp only [if_true, run, E_pure]
        rw [same, set_same a, ← a1]; exact hf _ _ _ _ h
      | none =>
        have ee : ∀ T, datOf cs (rowsOf k B φ.I (tsOf φ.I) φ.er cs) T =
            datOf cs (rowsOf k B φ.I (tsOf φ.I) ((gc φ.b (phNo φ.I, 0)).er.take (nonces φ.I).length) cs) T := fun T => by rw [← p.er]
        simp only [src0]
        rw [E_run_map, run_read (h.unread hu (by decide) (by simp [Read, hy]))]
        simp only [run, E_pure, ee]
        exact hf _ _ _ _ (h.set (φ' := { φ with y := some (datAt k B (gc φ.b) φ.I cs) }) hu rfl rfl hB hV
          ⟨p.sh, p.er, fun y q => by cases q; exact ⟨rfl, sh, hs, d⟩⟩ (.inr ⟨rfl, nofun⟩) fun j r => r.imp id fun a => ⟨a.1, nofun⟩)

theorem job_row (I) : Le O E k sh (glue B (gx b)) s t cl b B V κ i f g (.row I) := by
  unfold Le; simp only [work]
  split
  · next cs e =>
    obtain ⟨y, hy, rfl, p⟩ := tested h hB hV F e
    rw [serve_late (w := .row I) trivial hy, ← p.row]
    simp only [if_true, under_ret]
    exact hf _ _ _ _ h
  · rw [under_fail]; exact E_nonneg _ h0
theorem job_part (I j) : Le O E k sh (glue B (gx b)) s t cl b B V κ i f g (.part I j) := by
  unfold Le; simp only [work]
  split
  · next cs e =>
    obtain ⟨y, hy, rfl, p⟩ := tested h hB hV F e
    split
    · next c =>
      rw [serve_late (w := .part I j) c hy, under_map, partySlot_glue]
      exact Rat.le_trans (le_of_eq' (p.part j c.1 c.2 fun a => f (a, s))) (hf _ _ _ _ h)
    · rw [under_fail]; exact E_nonneg _ h0
  · rw [under_fail]; exact E_nonneg _ h0
theorem job_encResp (I j) : Le O E k sh (glue B (gx b)) s t cl b B V κ i f g (.encResp I j) := by
  unfold Le; simp only [work]
  split
  · next cs e =>
    obtain ⟨y, hy, rfl, p⟩ := tested h hB hV F e
    split
    · next c =>
      rw [serve_late (w := .encResp I j) c hy, under_map]
      exact Rat.le_trans (le_of_eq' (p.encResp j c fun a => f (a, s))) (hf _ _ _ _ h)
    · rw [under_fail]; exact E_nonneg _ h0
  · rw [under_fail]; exact E_nonneg _ h0
theorem job_chk (I j ys) : Le O E k sh (glue B (gx b)) s t cl b B V κ i f g (.chk I j ys) := by
  unfold Le; simp only [work]
  split
  · next cs e =>
    obtain ⟨y, hy, rfl, p⟩ := tested h hB hV F e
    split
    · next c =>
      rw [serve_late (w := .chk I j ys) c hy, under_ret, partySlot_glue, p.chk j ys c]
      exact hf _ _ _ _ h
    · rw [under_fail]; exact E_nonneg _ h0
  · rw [under_fail]; exact E_nonneg _ h0
theorem job_key (I j x) : Le O E k sh (glue B (gx b)) s t cl b B V κ i f g (.key I j x) := by
  unfold Le; simp only [work]
  split
  · next cs e =>
    obtain ⟨y, hy, rfl, p⟩ := tested h hB hV F e
    split
    · next c =>
      rw [serve_late (w := .key I j x) c hy, under_ret, form_key, ans_key, p.key j c]
      by_cases q : x = keyX (y.T i i) j
      · simp only [if_pos q]
        exact hf _ _ _ _ ⟨h.kr, congrArg _ h.ret, h.msgs, h.phs, h.vw, h.bats, h.ok, h.rdy, h.ph, h.cell, h.apart⟩
      · simp only [if_neg q]; exact hf _ _ _ _ h
    · rw [under_fail]; exact E_nonneg _ h0
  · rw [under_fail]; exact E_nonneg _ h0

end E2E.PW.Tp
