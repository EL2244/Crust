import Refine.Stateless.Proof.GameKeys
import Refine.Stateless.Proof.RelayStatement
import Refine.Stateless.Proof.Pure
/-! # The invariant between the code's state, the relay's notes and the model's book

The settings that the tables give are those of the model's true values. While no cookie or MAC is forged, the facts that an
honest evaluator takes hold in the model's book and give the true g. -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open Refine.Nunatak (H)
open nunatak_stateless (Abort)

variable (a : Rho × Mat) (s : Pair) (J : Party) (M : Names) (Z : Seals) (key : Party → KeyPiece) (F : Pieces)
  (κ : Party → Party → TagKey)
/-- What a run fixes. -/
abbrev dealtAt : Dealt :=
  ⟨⟨a, image a.2 s, key, M.seed, M.rules.val, fun P W _ => keyTags (κ P W) (key W), Z, .full M.named⟩, s, F, κ⟩

/-! ## The tables -/

theorem mu_length (t : Vec 6 Fq) (x : Listing) : (muAt a t x).length = 64 := by
  unfold muAt muOf Common.take; rw [List.length_take, List.length_ofFn]; rfl
theorem ofNat_val {n : ℕ} [NeZero n] (i : Fin n) : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem find_seed (h : M.Ok) (j : Party) : (List.finRange 4).find? (M.seed · = M.seed j) = some j := by
  simp only [h.1.eq_iff]; revert j; decide
theorem le_index {ν ν' : Index} (h : le 4 ν.val = le 4 ν'.val) : ν = ν' :=
  Fin.ext (by rw [← (number_le4 ν).1, h, (number_le4 ν').1])
theorem code_inj {i i' : Item} {p p' : Poly} (h : itemCode i p = itemCode i' p') (e : place p = place p') :
    p' = p ∧ maskAt i' p' = maskAt i p := by
  obtain rfl : p = p' := by rw [← polyAt_place p, e, polyAt_place]
  refine ⟨rfl, ?_⟩
  cases p with
  | inl p => exact Prod.ext (le_index (List.append_cancel_left h)).symm rfl
  | inr p =>
    have h : le 4 0 ++ le 4 i.1.val ++ le 4 i.2.val = le 4 0 ++ le 4 i'.1.val ++ le 4 i'.2.val := h
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj (List.append_cancel_left h) (by simp)
    exact Prod.ext (le_index h1).symm (le_index h2).symm
variable {M Z} (hM : M.Ok) (kd : Z.kd = M.kd)
include hM kd
/-- The setting of the tables is that of the true values, with tag keys that test alike. -/
theorem setting_eq (p : Passed) (e : Party) : ∃ κ', settingOf (oracles M F κ) J (dealtAt a s M Z key F κ) p.s p.err e
    (truthOf (dealtAt a s M Z key F κ) p.s).g = { settingAt a s J key F κ p e with κ := κ' } ∧
    ∀ x, ({ settingAt a s J key F κ p e with κ := κ' } : Setting).Holds x ↔ (settingAt a s J key F κ p e).Holds x := by
  have mu := mu_length a (image a.2 s) p.s
  refine ⟨((κ (p.s.model.other e) e).1, (κ (p.s.model.other e) e).2.1, fun _ i r =>
    (κ (p.s.model.other e) e).2.2 (label (muAt a (image a.2 s) p.s)) (maskAt i r) r), ?_, fun x => ?_⟩
  · unfold settingOf setting settingAt
    dsimp only
    congr 1
    · funext ν j
      simp only [oracles, kd, find_seed M hM, ofNat_val, ν.isLt, mu, and_self, if_true, Option.map_some, Option.getD_some]
    · funext i j
      simp only [oracles, kd, find_seed M hM, ofNat_val, i.1.isLt, i.2.isLt, mu, and_self, if_true, Option.map_some,
        Option.getD_some]
    · simp only [oracles, kd, find_seed M hM, ofNat_val, e.isLt, mu, and_self, if_true, Option.map_some, Option.getD_some,
        Prod.mk.injEq, true_and]
      funext _ i r
      have h : ∃ x : Item × Poly, itemCode i r = itemCode x.1 x.2 ∧ place r = place x.2 := ⟨(i, r), rfl, rfl⟩
      rw [dif_pos h, (code_inj h.choose_spec.1 h.choose_spec.2).2, (code_inj h.choose_spec.1 h.choose_spec.2).1]
  · simp only [Setting.Holds, expectedTag, maskAt_maskAt]; rfl
theorem steps_eq (p : Passed) (e : Party) :
    let L := settingOf (oracles M F κ) J (dealtAt a s M Z key F κ) p.s p.err e (truthOf (dealtAt a s M Z key F κ) p.s).g
    let L' := settingAt a s J key F κ p e
    L.step6 = L'.step6 ∧ (∀ x, L.step7 x = L'.step7 x) ∧ (∀ x, L.step8 x = L'.step8 x) ∧ ∀ o x, L.step9 o x = L'.step9 o x := by
  obtain ⟨κ', e1, h⟩ := setting_eq a s J key F κ hM kd p e
  simp only [e1]
  exact ⟨rfl, Setting.step7_keys h, Setting.step8_keys h, Setting.step9_keys h⟩
omit hM kd

/-! ## The invariant -/

variable (M Z)
/-- The session q of the notes is the one that the requests p name, and its honest evaluators start on the true g. -/
def Matched (N : Notes) (b : Book) (p : Slice U8 × Slice U8 × Errors) (q : Passed) : Prop :=
  q.err = p.2.2 ∧ Good a s key F κ q N b ∧ ∀ first : Bool, ∃ l, started true (if first then p.1 else p.2.1) = some (q.s, l) ∧
    ((if first then q.s.model.E₁ else q.s.model.E₂) ≠ J → ∃ g,
      starts (dealtAt a s M Z key F κ).K q.s (if first then q.s.model.E₁ else q.s.model.E₂) l = .ok g ∧
      ∀ ν ∈ (q.s.listed.map (·.1)).dedup, g ν = (truthOf (dealtAt a s M Z key F κ) q.s).g ν)
/-- Each reported fact has its cookie in the book, and a reported rounding is true and noted. -/
def Made (N : Notes) (b : Book) : Prop := ∀ o mu f, (o, mu, f) ∈ N.made →
  (∃ e : Party, e.val = o ∧ (e, label mu, f.fact) ∈ b.cookies) ∧ ∀ ν g, f = .rounding ν g →
    g = (truthAt a s key F κ mu).g (.ofNat _ ν) ∧ N.g (mu, .ofNat _ ν) = g
structure Inv (st : State) (N : Notes) (b : Book) : Prop where
  passed : List.Forall₂ (Matched a s J M Z key F κ N b) st.passed N.passed
  approved : st.approved = b.approved
  book : b.passed = {S | ∃ p ∈ st.passed, ∃ x ∈ started true p.1, S = x.1.model}
  made : Made a s key F κ N b
/-- The relay's result is the code's, and the invariant holds after it. -/
def Agrees {α : Type} (st : State) (x : SPlay (α × State)) (r : (Except (Option Abort) α × Notes) × Book) : Prop :=
  match x with
  | .ok y => r.1.1 = .ok y.1 ∧ Inv a s J M Z key F κ y.2 r.1.2 r.2
  | .error e => r.1.1 = .error e ∧ Inv a s J M Z key F κ st r.1.2 r.2
variable {a s J M Z key F κ}
theorem Matched.mono {N N' b b' p q} (h : Matched a s J M Z key F κ N b p q) (hb : b.passed ⊆ b'.passed)
    (hg : ∀ mu ν, N.g (mu, ν) = (truthAt a s key F κ mu).g ν → N'.g (mu, ν) = (truthAt a s key F κ mu).g ν) :
    Matched a s J M Z key F κ N' b' p q :=
  ⟨h.1, ⟨h.2.1.valid, hb h.2.1.passed, h.2.1.w1, fun i m => hg _ _ (h.2.1.g i m)⟩, h.2.2⟩
/-- Reports of plain facts whose cookies the book gains keep the invariant. -/
theorem Inv.told {st N b b'} (h : Inv a s J M Z key F κ st N b) {mu e fs} (g : Gains b b' e (label mu) fs)
    (pl : ∀ f ∈ fs, f.Plain) : Inv a s J M Z key F κ st (N.told mu e fs) b' := by
  refine ⟨h.passed.imp fun _ _ m => m.mono (g.1 ▸ subset_rfl) fun _ _ => id, g.2.1 ▸ h.approved, g.1 ▸ h.book, ?_⟩
  intro o mu' f hf
  rcases List.mem_append.1 hf with m | m
  · obtain ⟨f', m, e'⟩ := List.mem_map.1 m
    cases e'
    exact ⟨⟨e, rfl, g.2.2.2 f m⟩, fun ν x e => by subst e; exact (pl _ m).elim⟩
  · obtain ⟨⟨e', x, y⟩, z⟩ := h.made o mu' f m
    exact ⟨⟨e', x, g.2.2.1 y⟩, z⟩
theorem Inv.grow {st N b b'} (h : Inv a s J M Z key F κ st N b) (g1 : b'.passed = b.passed) (g2 : b'.approved = b.approved)
    (g3 : b.cookies ⊆ b'.cookies) : Inv a s J M Z key F κ st N b' :=
  h.told (mu := []) (e := 0) (fs := []) ⟨g1, g2, g3, fun _ m => by cases m⟩ fun _ m => by cases m
theorem Inv.named {st N b} (h : Inv a s J M Z key F κ st N b) : ∀ p ∈ st.passed, Named2 p := by
  intro p m
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have x := (List.forall₂_iff_get.1 h.passed).2 i hi (h.passed.length_eq ▸ hi)
  obtain ⟨l₁, h₁, -⟩ := x.2.2 true
  obtain ⟨l₂, h₂, -⟩ := x.2.2 false
  exact ⟨_, l₁, l₂, h₁, h₂, x.2.1.valid.1⟩

/-! ## Facts -/

/-- The offered facts hold, and an honest giver of one did not report it. -/
def Forges (J : Party) (Z : Seals) (N : Notes) (mu : Bytes) (x : Listing) (e : Party) (l : List Offered) : Prop :=
  (∀ y ∈ l, Z.Holds mu x e y) ∧ ∃ y ∈ l, ∃ o ∈ (if y.proof.isLeft then [e.val] else x.others e), o ≠ J ∧ (o, mu, y.fact) ∉ N.made
theorem rounding_some {l : List Offered} {ν : ℕ} {g} (h : Seals.rounding l ν = some g) : ∃ y ∈ l, y.fact = .rounding ν g := by
  obtain ⟨y, m, e⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨y, m, ?_⟩
  split at e
  · rename_i e'; split at e <;> cases e; subst_vars; exact e'
  · cases e
/-- Facts that are needed and not forged hold in the model, and give the true g. -/
theorem facts_hold {N b} (hm : Made a s key F κ N b) {x : Listing} (v : x.Valid) {e : Party} (hJ : e ≠ J)
    (he : e = x.model.E₁ ∨ e = x.model.E₂) {mu l gs} (hn : Z.needed mu x e l = .ok gs) (nf : ¬ Forges J Z N mu x e l) :
    FactsHold J b.cookies (label mu) x.model e ∧ ∀ ν ∈ (x.listed.map (·.1)).dedup,
      (Seals.rounding l ν.val).getD 0 = (truthAt a s key F κ mu).g ν ∧ N.g (mu, ν) = (truthAt a s key F κ mu).g ν := by
  unfold Seals.needed at hn
  split at hn
  swap; · cases hn
  rename_i c
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨r1, r2, r3⟩ := v.roles
  have d := v.distinct
  have mem (o : Party) : o.val ∈ x.others e ↔ (o = x.model.D ∨ o = x.model.E₁ ∨ o = x.model.E₂) ∧ o ≠ e := by
    simp [Listing.others, ← r1, ← r2, ← r3, Fin.val_inj]
  have given (y) (m : y ∈ l) (o : Party) (ho : o.val ∈ (if y.proof.isLeft then [e.val] else x.others e)) (n : o ≠ J) :
      (o.val, mu, y.fact) ∈ N.made := by
    by_contra k; exact nf ⟨c1, y, m, o, ho, fun h => n (Fin.ext h), k⟩
  have cookie {o : Party} {f} (h : (o.val, mu, f) ∈ N.made) : (o, label mu, f.fact) ∈ b.cookies := by
    obtain ⟨⟨e', x, y⟩, -⟩ := hm _ _ _ h; exact Fin.ext x ▸ y
  have takes (y) (m : y ∈ l) : Takes J b.cookies (label mu) x.model e y.fact.fact := by
    cases h : y.proof.isLeft
    · refine .inr fun o ho n => (Classical.em (o = J)).imp_right fun n' => cookie (given y m o ?_ n')
      rw [h, if_neg (by simp), mem]; exact ⟨by simpa using ho, n⟩
    · exact .inl (cookie (given y m e (by simp [h]) hJ))
  have some' (y) (m : y ∈ l) : ∃ o, (o, mu, y.fact) ∈ N.made := by
    cases h : y.proof.isLeft
    · obtain ⟨o, h1, h2, h3⟩ : ∃ o, (o = x.model.D ∨ o = x.model.E₁ ∨ o = x.model.E₂) ∧ o ≠ e ∧ o ≠ J := by
        obtain ⟨d1, d2, d3⟩ := d
        by_cases k : x.model.D = J
        · rcases he with rfl | rfl
          exacts [⟨_, .inr (.inr rfl), d3.symm, k ▸ d2.symm⟩, ⟨_, .inr (.inl rfl), d3, k ▸ d1.symm⟩]
        · exact ⟨_, .inl rfl, by rcases he with rfl | rfl <;> assumption, k⟩
      exact ⟨_, given y m o (by rw [h, if_neg (by simp), mem]; exact ⟨h1, h2⟩) h3⟩
    · exact ⟨_, given y m e (by simp [h]) hJ⟩
  refine ⟨fun ν => ⟨fun r hr => ?_, fun h ⟨ν', lt, h'⟩ => ?_⟩, fun ν m => ?_⟩
  · rw [Listing.model_items] at hr
    split at hr
    swap; · cases hr
    rename_i hν
    cases hr
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (c2 _ hν).1
    obtain ⟨y, m, ey⟩ := rounding_some hg
    refine ⟨by simpa [ey, Told.fact, ofNat_val] using takes y m, fun a' lt => ?_⟩
    obtain ⟨y, m, ey⟩ := List.mem_map.1 ((c2 _ hν).2 _ lt)
    simpa [ey, Told.fact, ofNat_val] using takes y m
  · rw [Listing.model_items] at h h'
    have n1 : ν.val ∉ x.nonces := fun k => by simp [k] at h
    have n2 : ν'.val ∈ x.nonces := by by_contra k; simp [k] at h'
    obtain ⟨y, m, ey⟩ := List.mem_map.1 (c3 _ (lt_of_lt_of_le lt (v.le_last n2)) n1)
    simpa [ey, Told.fact, ofNat_val] using takes y m
  · have hν : ν.val ∈ x.nonces := v.nonces_val ▸ List.mem_map_of_mem m
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (c2 _ hν).1
    obtain ⟨y, m, ey⟩ := rounding_some hg
    obtain ⟨o, ho⟩ := some' y m
    have := (hm _ _ _ ho).2 _ _ ey
    rw [ofNat_val] at this
    exact ⟨by rw [hg]; exact this.1, this.2.trans this.1⟩

end Refine.Stateless.Code
