import SeedEngine.Setup.Proof.MarksValues
import GyreHelped.Links.Proof.Kem
/-! Two inputs of the hash on marks seldom take one value, since the game on marks never reads the secrets. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Marking
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal

variable {G : Setting} {W : G.Wiring} {L α : Type}

/-! ## Moves -/
section Moves
variable {g : Fn G L} {s s' : G.State L} {U : Set (L × G.Plain)}

theorem move_input {c a} (h : Move g s c a s' U) {m p} (e : (s m).input = some p) : (s' m).input = some p := by
  cases h with
  | idle | result | read => exact e
  | start n _ _ _ d | name n _ _ _ d | deal n _ _ _ _ d k | echo n _ _ _ d k | finish n _ _ d =>
    by_cases c : m = n
    · subst c
      rw [d] at e
      rw [update_self]
      first
        | (subst k; exact e)
        | (split_ifs <;> exact e)
        | cases e
    · rwa [update_of_ne c]
theorem move_named {c a} (h : Move g s c a s' U) {m i x} (e : s m = .named i x) :
    s' m = .named i x ∨ ∃ links, c = .inl (.deal m links) := by
  cases h with
  | idle | result | read => exact .inl e
  | deal n links =>
    by_cases c : m = n
    · exact .inr ⟨links, c ▸ rfl⟩
    · exact .inl (by rwa [update_of_ne c])
  | start n _ _ _ d | name n _ _ _ d | echo n _ _ _ d | finish n _ _ d =>
    exact .inl (by rwa [update_of_ne fun c : m = n => by rw [← c, e] at d; cases d])
theorem move_name {m salts a} (h : Move g s (.inl (.name m salts)) a s' U) : (a = none ∧ s' = s) ∨
    ∃ i τ, s m = .salted i τ (salts i) ∧ a = some ⟨i, τ, G.hashName (naming τ salts)⟩ ∧
      s' = update s m (.named i (naming τ salts)) := by
  cases h with
  | idle => exact .inl ⟨rfl, rfl⟩
  | name _ _ i τ e => exact .inr ⟨i, τ, e, rfl, rfl⟩
end Moves

/-- What the layer keeps fits the state of the run. -/
def KeptOk (t : G.Kept G.Mark) (s : G.State L) : Prop := ∀ m h mine, t m = some (h, mine) →
  ∃ x, s m = .named h.party x ∧ h.name = G.hashName x ∧ h.terms = x.1 ∧ Marked h mine

theorem KeptOk.move {g : Fn G L} {s s' : G.State L} {U t c a} (k : KeptOk t s) (h : Move g s c a s' U)
    (n : ∀ m links, c = .inl (.deal m links) → t m = none) : KeptOk t s' := fun m hd mine e => by
  obtain ⟨x, a, b⟩ := k m hd mine e
  exact ⟨x, (move_named h a).resolve_right fun ⟨l, d⟩ => by simp [n m l d] at e, b⟩
theorem kept_drop {t : G.Kept G.Mark} (m) : ∀ n h mine, update t m none n = some (h, mine) →
    n ≠ m ∧ t n = some (h, mine) := fun n h mine e => by
  by_cases c : n = m
  · subst c; simp at e
  · exact ⟨c, by rwa [update_of_ne c] at e⟩
theorem KeptOk.deal {g : Fn G L} {s s' : G.State L} {U t m links a} (k : KeptOk t s) (h : Move g s (.inl (.deal m links)) a s' U) :
    KeptOk (update t m none) s' := fun n hd mine e => by
  obtain ⟨c, e⟩ := kept_drop m n hd mine e
  obtain ⟨x, a, b⟩ := k n hd mine e
  exact ⟨x, (move_named h a).resolve_right fun ⟨l, d⟩ => by cases d; exact c rfl, b⟩
theorem KeptOk.name {s : G.State L} {t m i τ salts a mine} (k : KeptOk t s) (e : s m = .salted i τ a)
    (hm : Marked ⟨i, τ, G.hashName (naming τ salts)⟩ mine) :
    KeptOk (update t m (some (⟨i, τ, G.hashName (naming τ salts)⟩, mine))) (update s m (.named i (naming τ salts))) :=
  fun n hd mine' d => by
  by_cases c : n = m
  · subst c
    rw [update_self] at d ⊢
    cases d
    exact ⟨_, rfl, rfl, rfl, hm⟩
  · rw [update_of_ne c] at d ⊢
    exact k n hd mine' d

/-! ## The game on marks as a host -/

/-- `F` under a key. -/
def underF (W : G.Wiring) : Fn G G.K := fun y => W.F y.1 y.2.label
/-- A table of keys. -/
abbrev Keys' (G : Setting) := Tab fun _ : G.Pairing G.Mark => G.K
/-- The honest parties beside the hash. -/
abbrev low (W : G.Wiring) := under (ro (V := fun _ : G.Pairing G.Mark => G.K) fun _ => unif G.K) (below W)

theorem mem_low_inl {c : G.Call G.K} {s T r} (hr : r ∈ (lawWith (low W) (.ask (.inl c) .ret) (s, T)).support) :
    r.2.2 = T ∧ ∃ U, Move (underF W) s c r.1 r.2.1 U := by
  rw [show Prog.ask (R := Two Call.Ans fun _ => G.K) (.inl c) .ret = call _ from rfl, lawWith_call] at hr
  simp only [under, below, lawWith_answered, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨u, hu, rfl⟩ := hr
  exact ⟨rfl, fixed_move _ hu⟩
theorem mem_low_inr {y : G.Pairing G.Mark} {s T r} (hr : r ∈ (low W (.inr y) (s, T)).support) :
    r.2.1 = s ∧ ∀ x, r.2.2 x ≠ none → x = y ∨ T x ≠ none := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨v, hv, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  cases mem_lawWith_pure.1 hu
  refine ⟨rfl, fun x hx => or_iff_not_imp_left.2 fun n => ?_⟩
  dsimp only at hx
  rwa [(mem_ro _ hv).1, @update_of_ne _ _ (_) _ _ n] at hx

/-- The input belongs to a run that has formed its keys. -/
def Owned (t : G.Kept G.Mark) (s : G.State G.K) (ent : G.Id → G.H → G.Pairing G.Mark) (y : G.Pairing G.Mark) : Prop :=
  ∃ m l i x, t m = none ∧ (s m).input = some (i, x) ∧ y = ent m l ∧ y.1 = G.hashName x ∧ y.2.1 = s(i, l)
/-- Each entry of the table is a call of the environment or belongs to a run. -/
def Traced (q k : ℕ) (u : G.Kept G.Mark × G.State G.K × Keys' G) : Prop :=
  KeptOk u.1 u.2.1 ∧ ∃ (E : Finset (G.Pairing G.Mark)) (ent : G.Id → G.H → G.Pairing G.Mark), #E + k ≤ q ∧
    (∀ y ∈ E, y.2.2.1.isRight ∧ y.2.2.2.isRight) ∧ ∀ y, u.2.2 y ≠ none → y ∈ E ∨ Owned u.1 u.2.1 ent y

theorem Owned.move {t s s' ent y c a U} (o : Owned t s ent y) (h : Move (underF W) s c a s' U) : Owned t s' ent y :=
  let ⟨m, l, i, x, a, b, d⟩ := o; ⟨m, l, i, x, a, move_input h b, d⟩

theorem Traced.pass {q k t s T c r} (i : Traced q k (t, s, T)) (n : ∀ m links, c ≠ .inl (.deal m links))
    (hr : r ∈ (lawWith (low W) (.ask (.inl c) .ret) (s, T)).support) : Traced q k (t, r.2) := by
  obtain ⟨e, U, h⟩ := mem_low_inl hr
  obtain ⟨a, E, ent, b, d, f⟩ := i
  exact ⟨a.move h fun m l x => absurd x (n m l), E, ent, b, d, fun y hy => (f y (e ▸ hy)).imp_right (·.move h)⟩

variable (z : Seeds W.κ G.H G.Slot)

theorem links_support {h : G.Head} {mine : G.H → Option G.Mark} {cts s T r}
    (hr : r ∈ (lawWith (low W) (eachOf fun l => (mine l).elim (pure (Classical.arbitrary G.K)) fun e =>
      .ask (.inr (entry z h cts l e)) .ret) (s, T)).support) :
    r.2.1 = s ∧ ∀ y, r.2.2 y ≠ none → T y ≠ none ∨ ∃ l e, mine l = some e ∧ y = entry z h cts l e := by
  let o : G.Call G.K ⊕ G.Pairing G.Mark → Bool := fun c => decide (¬ ∃ l e, mine l = some e ∧ c = .inr (entry z h cts l e))
  obtain ⟨_, -, k⟩ := lawWith_inv_calls (h := low W) (o := o) (m := 0)
    (Inv := fun m u => m = 0 ∧ u.1 = s ∧ ∀ y, u.2 y ≠ none → T y ≠ none ∨ ∃ l e, mine l = some e ∧ y = entry z h cts l e)
    (fun x u m le i v hv => by
      obtain ⟨rfl, rfl, i⟩ := i
      obtain ⟨l, e, a, rfl⟩ : ∃ l e, mine l = some e ∧ x = .inr (entry z h cts l e) := by
        by_contra n; rw [show o x = true from decide_eq_true n] at le; simp at le
      obtain ⟨b, d⟩ := mem_low_inr hv
      refine ⟨by simp, b, fun y hy => ?_⟩
      exact (d y hy).elim (fun c => .inr ⟨l, e, a, c⟩) (i y))
    (Prog.Calls.law (Prog.Calls.map ((Prog.Calls.each (a := 0) fun i => by
      dsimp only
      cases e : mine ((Fintype.equivFin G.H).symm i) with
      | none => exact Prog.Calls.pure _ _
      | some a => exact Prog.Calls.call_zero (o := o) (decide_eq_false (p := ¬ ∃ l e, mine l = some e ∧ _ = Sum.inr (entry z h cts l e))
          fun k => k ⟨_, _, e, rfl⟩) 0).mono (by simp))))
    (s := (s, T)) ⟨rfl, rfl, fun _ => .inl⟩ r hr
  exact k

theorem traced_step {q : ℕ} (c u k) (le : (Wire.isHash c).toNat ≤ k) (i : Traced q k u) :
    ∀ r ∈ (under (low W) (layer (keyBox z)) c u).support, Traced q (k - (Wire.isHash c).toNat) r.2 := by
  obtain ⟨t, s, T⟩ := u
  intro r hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  dsimp only at hv ⊢
  rcases c with (_ | y | _ | ⟨m, salts⟩ | ⟨m, cts⟩ | _ | _) | c
  case inl.keys => cases mem_lawWith_pure.1 hv; exact i
  case inl.hash =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv
    obtain ⟨a, b⟩ := mem_low_inr ((lawWith_call (low W) _ _) ▸ hw)
    obtain ⟨d, E, ent, e, f, g⟩ := i
    refine ⟨a ▸ d, insert (y.1, y.2.1, .inr y.2.2.1, .inr y.2.2.2) E, ent, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have := card_insert_le (y.1, y.2.1, (.inr y.2.2.1 : G.Mark), (.inr y.2.2.2 : G.Mark)) E
      simp only [Wire.isHash, Bool.toNat_true] at le ⊢; omega
    · rcases mem_insert.1 hx with rfl | hx
      exacts [⟨rfl, rfl⟩, f x hx]
    · rcases b x hx with n | n
      · exact .inl (n ▸ mem_insert_self ..)
      · exact (g x n).imp mem_insert_of_mem (a ▸ id)
  case inl.name =>
    rw [keyBox, layer_name] at hv
    obtain ⟨⟨a, s', T'⟩, hw, hv'⟩ := mem_lawWith_seq.1 hv
    obtain ⟨eT, U, h⟩ := mem_low_inl hw
    dsimp only at eT h
    clear hv hw hr
    subst eT
    rcases move_name h with ⟨rfl, rfl⟩ | ⟨j, τ, e, rfl, rfl⟩
    · cases mem_lawWith_pure.1 hv'; exact i
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv'
      rw [lawWith_sends, PMF.mem_support_map_iff] at hw
      obtain ⟨out, ho, rfl⟩ := hw
      obtain ⟨d, E, ent, b, f, g⟩ := i
      refine ⟨d.name e (sends_marked z m _ out ho), E, ent, b, f, fun y hy => (g y hy).imp_right ?_⟩
      rintro ⟨n, l, j', x, k1, k2, k3⟩
      have ne : n ≠ m := fun c => by dsimp only at k2; rw [c, e] at k2; cases k2
      exact ⟨n, l, j', x, by dsimp only; rwa [update_of_ne ne], by dsimp only; rwa [update_of_ne ne], k3⟩
  case inl.deal =>
    cases e : t m with
    | none => rw [keyBox, layer_deal_none _ _ _ _ e] at hv; cases mem_lawWith_pure.1 hv; exact i
    | some p =>
      obtain ⟨h, mine⟩ := p
      rw [keyBox, layer_deal _ _ _ _ e] at hv
      obtain ⟨⟨links, s', T'⟩, hw, hv'⟩ := mem_lawWith_seq.1 hv
      obtain ⟨es, grow⟩ := links_support z hw
      dsimp only at es grow
      clear hv hw hr
      subst es
      obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv'
      obtain ⟨eT, U, mv⟩ := mem_low_inl hw
      obtain ⟨d, E, ent, b, f, g⟩ := i
      obtain ⟨x, k1, k2, -⟩ := d m h mine e
      refine ⟨d.deal mv, E, update ent m fun l => entry z h cts l ((mine l).getD (.inr 0)), b, f, fun y hy => ?_⟩
      rcases grow y (eT ▸ hy) with old | ⟨l, a, k3, rfl⟩
      · refine (g y old).imp_right ?_
        rintro ⟨n, l, j, x', m1, m2, m3⟩
        have ne : n ≠ m := fun c => by dsimp only at m1; rw [c, e] at m1; cases m1
        exact ⟨n, l, j, x', by dsimp only; rwa [update_of_ne ne], move_input mv m2, by rwa [update_of_ne ne]⟩
      · exact .inr ⟨m, l, h.party, x, by simp, move_input mv (by dsimp only at k1; rw [k1]; rfl), by simp [k3], k2, rfl⟩
  all_goals
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv
    exact i.pass (by simp) hw

/-! ## The count -/
variable [Fintype (G.Slot → Key)]

theorem val_rare {e e' : G.Mark} (ne : e ≠ e') :
    mean (unif (G.Slot → Key)) (fun u => ind (val u e = val u e')) ≤ (Fintype.card Key : ℝ≥0∞)⁻¹ := by
  have left (x) (e' : G.Mark) (ne : .inl x ≠ e') :
      mean (unif (G.Slot → Key)) (fun u => ind (val u (.inl x) = val u e')) ≤ (Fintype.card Key : ℝ≥0∞)⁻¹ := by
    rw [GyreHelped.Links.mean_unif_entry x, mean_comm]
    refine mean_le _ fun u _ => le_of_eq ?_
    have (v : Key) : val (@update _ _ (fun a b => propDecidable (a = b)) u x v) e' = val u e' := by
      rcases e' with y | k
      · exact @update_of_ne _ (fun _ => Key) (fun a b => propDecidable (a = b)) _ _ (fun c : y = x => ne (c ▸ rfl)) _ _
      · rfl
    simp only [this]
    simp only [val, Sum.elim_inl, update_self, mean_ind_eq, unif_apply]
  rcases e with x | k
  · exact left x e' ne
  · rcases e' with x | k'
    · simpa only [eq_comm] using left x _ ne.symm
    · exact mean_le _ fun u _ => (ind_neg fun c : k = k' => ne (c ▸ rfl)).trans_le zero_le

theorem pair_rare {y y' : G.Pairing G.Mark} : mean (unif (G.Slot → Key))
    (fun u => ind (y ≠ y' ∧ onPair (val u) y = onPair (val u) y')) ≤ (Fintype.card Key : ℝ≥0∞)⁻¹ := by
  by_cases a : y.2.2.1 = y'.2.2.1
  · by_cases b : y.2.2.2 = y'.2.2.2
    · refine mean_le _ fun u _ => (ind_neg fun c => c.1 ?_).trans_le zero_le
      simp only [onPair, Prod.mk.injEq] at c
      exact Prod.ext c.2.1 (Prod.ext c.2.2.1 (Prod.ext a b))
    · exact (mean_ind_mono _ fun u _ c => congrArg (·.2.2.2) c.2).trans (val_rare b)
  · exact (mean_ind_mono _ fun u _ c => congrArg (·.2.2.1) c.2).trans (val_rare a)

theorem clash_rare {q k : ℕ} {u : G.Kept G.Mark × G.State G.K × Keys' G} (i : Traced q k u) (once : ¬ u.2.1.Twice) :
    mean (unif (G.Slot → Key)) (fun v => ind (Clash (V := fun _ => G.K) (onPair (val v)) u.2.2)) ≤
      (2 * (q + Fintype.card G.Id * Fintype.card G.H) : ℕ) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
  obtain ⟨-, E, ent, b, f, g⟩ := i
  let D : Finset (G.Pairing G.Mark) := E ∪ univ.image fun p : G.Id × G.H => ent p.1 p.2
  let P (y : G.Pairing G.Mark) (i : G.H) : Finset (G.Pairing G.Mark) := univ.filter fun y' =>
    ∃ m l x, (u.2.1 m).input = some (i, x) ∧ y' = ent m l ∧ G.hashName x = y.1 ∧ s(i, l) = y.2.1
  let N (y : G.Pairing G.Mark) : Finset (G.Pairing G.Mark) := P y y.2.1.out.1 ∪ P y y.2.1.out.2
  have one (y i) : #(P y i) ≤ 1 := card_le_one.2 fun a ha b hb => by
    obtain ⟨m, l, x, a1, rfl, a3, a4⟩ := (mem_filter.1 ha).2
    obtain ⟨m', l', x', b1, rfl, b3, b4⟩ := (mem_filter.1 hb).2
    obtain rfl : m = m' := by_contra fun n => once ⟨m, m', i, x, x', n, a1, b1, a3.trans b3.symm⟩
    rw [Sym2.congr_right.1 (a4.trans b4.symm)]
  have two (y) : #(N y) ≤ 2 := (card_union_le _ _).trans (add_le_add (one ..) (one ..))
  have size : #D ≤ q + Fintype.card G.Id * Fintype.card G.H :=
    (card_union_le _ _).trans (add_le_add (by omega) (card_image_le.trans (by simp)))
  have inD (y) (hy : u.2.2 y ≠ none) : y ∈ D := (g y hy).elim (mem_union_left _) fun ⟨m, l, _, _, _, _, e, _⟩ =>
    mem_union_right _ (mem_image.2 ⟨(m, l), mem_univ _, e.symm⟩)
  have inN (v) (y y') (o : Owned u.1 u.2.1 ent y') (e : onPair (val v) y = onPair (val v) y') : y' ∈ N y := by
    obtain ⟨m, l, i, x, -, a, b, c, d⟩ := o
    simp only [onPair, Prod.mk.injEq] at e
    have : y' ∈ P y i := mem_filter.2 ⟨mem_univ _, m, l, x, a, b, by rw [← c, e.1], by rw [← d, e.2.1]⟩
    have k : i ∈ s(y.2.1.out.1, y.2.1.out.2) := by
      rw [show s(y.2.1.out.1, y.2.1.out.2) = y.2.1 from Quot.out_eq _, e.2.1, d]; simp
    rcases Sym2.mem_iff.1 k with rfl | rfl
    exacts [mem_union_left _ this, mem_union_right _ this]
  refine (mean_ind_mono _ (E' := fun v => ∃ y ∈ D, ∃ y' ∈ N y, y ≠ y' ∧ onPair (val v) y = onPair (val v) y') ?_).trans ?_
  · rintro v - ⟨x, x', hx, hx', ne, e⟩
    rcases g x' hx' with a | a
    · rcases g x hx with c | c
      · have inj {e e' : G.Mark} (h : e.isRight) (h' : e'.isRight) (k : val v e = val v e') : e = e' := by
          obtain ⟨_, rfl⟩ := Sum.isRight_iff.1 h
          obtain ⟨_, rfl⟩ := Sum.isRight_iff.1 h'
          exact congrArg _ k
        simp only [onPair, Prod.mk.injEq] at e
        exact (ne (Prod.ext e.1 (Prod.ext e.2.1 (Prod.ext (inj (f _ c).1 (f _ a).1 e.2.2.1) (inj (f _ c).2 (f _ a).2 e.2.2.2))))).elim
      · exact ⟨x', inD x' hx', x, inN v x' x c e.symm, ne.symm, e.symm⟩
    · exact ⟨x, inD x hx, x', inN v x x' a e, ne, e⟩
  · refine (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (2 * (Fintype.card Key : ℝ≥0∞)⁻¹) fun y _ =>
      (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ _ fun y' _ => pair_rare).trans ?_)).trans ?_)
    · rw [nsmul_eq_mul]; gcongr; exact_mod_cast two y
    · rw [nsmul_eq_mul, ← mul_assoc]; gcongr
      exact_mod_cast (by rw [mul_comm]; gcongr : #D * 2 ≤ 2 * (q + Fintype.card G.Id * Fintype.card G.H))

/-- **A clash off a repeated name is rare,** for secrets that are drawn apart from the game. -/
theorem clash_le (A : Network W α) {q : ℕ} (hA : A.Calls Wire.isHash q) :
    mean (unif (G.Slot → Key)) (fun v => mean (lawWith (ro fun _ => unif G.K) (game z A) fun _ => none) fun r =>
      ind (Clash (V := fun _ => G.K) (onPair (val v)) r.2 ∧ ¬ r.1.2.Twice)) ≤
      (2 * (q + Fintype.card G.Id * Fintype.card G.H) : ℕ) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
  rw [mean_comm, game, mean_lawWith_serve, mean_lawWith_serve]
  refine mean_le _ fun r hr => ?_
  obtain ⟨k, i⟩ := lawWith_inv_calls (Inv := Traced q) (traced_step z) hA.law
    (s := (fun _ => none, blank G _, fun _ => none)) ⟨nofun, ∅, fun _ l => (Classical.arbitrary _, s(l, l), .inr 0, .inr 0), by simp, by simp, by simp⟩ r hr
  by_cases once : r.2.2.1.Twice
  · exact mean_le _ fun _ _ => (ind_neg fun c => c.2 once).trans_le zero_le
  · exact (mean_ind_mono _ fun _ _ c => c.1).trans (clash_rare i once)

end SeedEngine.Setup.Proof.Marking
