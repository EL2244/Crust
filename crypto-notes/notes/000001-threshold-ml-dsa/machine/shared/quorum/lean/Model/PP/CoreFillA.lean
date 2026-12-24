import Model.PP.CoreTg
set_option linter.unusedSectionVars false
namespace E2E.PP.Fill
open Lean.Grind MM Classical
open MM.Packed MM.Packed.Lay MM.Index MM.Packed.Layout

variable {F E ι : Type} [Field F] [Field E] [DecidableEq ι] {T : Task} (L : Layout F E ι T) {H : List ι}

def LoS (T : Task) (n : Nat) : Prop := n < T.n0 - 36 ∨ (Lay.base T ≤ n ∧ n < nS T)
def LoW (T : Task) (n : Nat) : Prop := n < oE T ∨ (baseW T ≤ n ∧ n < nW T)
def th (κ : Nat) (a : Nat → Nat → F) (n : Nat) : E → E :=
  interp (fun h => L.Xe.emb (L.sl h)) (List.range κ) fun h => L.Xe.emb (a n h)
def up (b : Nat → F) : Nat → E → E := fun n _ => L.Xe.emb (b n)
def AgS (T : Task) (a a' : Nat → Nat → F) : Prop := ∀ n g, LoS T n → g < T.κ → a n g = a' n g
def AgW (T : Task) (b b' : Nat → F) : Prop := ∀ n, LoW T n → b n = b' n

variable {L} (h : L.Ok H)
include h

theorem th_slot (a : Nat → Nat → F) (n : Nat) {g : Nat} (hg : g < T.κ) : th L T.κ a n (L.P.sl g) = L.Xe.emb (a n g) :=
  interp_pt (pt := fun h => L.Xe.emb (L.sl h)) (Distinct.of_inj List.nodup_range fun x hx y hy e =>
    h.sep.slot x (List.mem_range.1 hx) y (List.mem_range.1 hy) (L.Xe.hom.inj e)) _ (List.mem_range.2 hg)

theorem rdS : L.P.ReadsS (LoS T) := readsS_mono (readsS h (Nat.le_refl 12)) fun n hn => by
  have e := n0_eq T
  by_cases c : n < Lay.base T
  · refine Or.inl (Classical.byContradiction fun d => ?_)
    have := hn.2 _ (src_lt c)
    simp only [Q, valq_pl0 (show n < T.n0 by unfold Lay.base at c; omega)] at this
    unfold Lay.base at c
    unfold val0 at this
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    split at this
    · exact absurd this (by simp only; omega)
    · exact absurd this (by simp only; omega)
  · exact Or.inr ⟨by omega, hn.1⟩

theorem nc_low {p g : Nat} (hp : p < T.b) (hg : g < T.κ) : LoW T (T.un (T.n6 L.live p) g) ∧ LoW T (baseW T + T.κ * p + g) := by
  have o := oS_lt (T := T)
  have u := T.un_lt (n6_lt' h hp) hg
  have w := divmod_lt hg hp
  exact ⟨Or.inl (by unfold oS at o; omega), Or.inr ⟨by omega, by unfold nW; omega⟩⟩

theorem rdW : L.P.ReadsW (LoW T) := fun t q hq => by
  simp only [Layout.P, uprods, List.mem_map] at hq
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hq
  have w : ∀ lst : List (F × WAtom), lst ⊆ q.1 ++ q.2 → (L.wform lst).on (LoW T) := fun lst hs y hy => by
    simp only [wform, List.mem_flatMap] at hy
    obtain ⟨x, hx, hy⟩ := hy
    have ok := h.usp t q hq x (hs hx)
    cases e : x.2 with
    | nc p g =>
      rw [e] at ok hy
      simp only [watom, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (nc_low h ok.1 ok.2).1
      · exact (nc_low h ok.1 ok.2).2
    | sh j =>
      rw [e] at ok hy
      obtain rfl := List.mem_singleton.1 hy
      have o := oS_lt (T := T)
      exact Or.inl (by simp only [oU] at o ⊢; omega)
  exact ⟨em_on (w _ (List.subset_append_left _ _)), em_on (w _ (List.subset_append_right _ _))⟩

theorem rdT (j g : Nat) : (L.P.nc j g).on (LoW T) ∧ (L.P.td j g).on (LoW T) ∧ (L.P.up j).on (LoW T) := by
  have o := oS_lt (T := T)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Layout.P] <;> split <;> first | exact zr0_on _ | skip
  · rename_i c
    refine em_on fun t ht => ?_
    simp only [ncA, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact (nc_low h c.1 c.2).1
    · exact (nc_low h c.1 c.2).2
  · rename_i c
    refine em_on fun t ht => ?_
    unfold tdA at ht
    split at ht
    · cases ht
    · obtain rfl := List.mem_singleton.1 ht
      have := T.un_lt (n11_lt' (by omega) c.1) c.2
      exact Or.inl (by simp only [oS] at o ⊢; omega)
  · exact em_on fun t ht => by obtain rfl := List.mem_singleton.1 ht; exact Or.inl (by simp only [oE]; omega)

section congr
variable {a a' : Nat → Nat → F} {b b' : Nat → F}
theorem th_ag (ha : AgS T a a') {g : Nat} (hg : g < T.κ) (n : Nat) (hn : LoS T n) :
    th L T.κ a n (L.P.sl g) = th L T.κ a' n (L.P.sl g) := by rw [th_slot h _ _ hg, th_slot h _ _ hg, ha n g hn hg]
omit h in
theorem up_ag (hb : AgW T b b') (x y : E) (n : Nat) (hn : LoW T n) : up L b n x = up L b' n y := by
  unfold up; rw [hb n hn]

theorem err_ag (ha : AgS T a a') (hb : AgW T b b') (k : Nat) {g : Nat} (hg : g < T.κ) :
    (L.P.log (th L T.κ a) (up L b)).err k g = (L.P.log (th L T.κ a') (up L b')).err k g := by
  have r := rdS h
  have cv := T.cover
  have c0 := T.c_pos
  have m : ∀ u e, e < T.c * T.κ → (L.P.log (th L T.κ a) (up L b)).resUnit u e = (L.P.log (th L T.κ a') (up L b')).resUnit u e :=
    fun u e he => Aff.congr_on (r.2 _).2 (th_ag h ha (div_lt_of_lt_mul' he))
  have t : (L.P.log (th L T.κ a) (up L b)).tgt k g = (L.P.log (th L T.κ a') (up L b')).tgt k g := by
    unfold Log.tgt
    refine congr (congrArg _ (congr (congrArg _ (ite_congr rfl (fun _ => ?_) fun _ => rfl)) (ite_congr rfl (fun _ => ?_) fun _ => rfl)))
      (ite_congr rfl (fun _ => ?_) fun _ => rfl)
    · exact mix_congr (N := T.c * T.κ) (by show 2 ^ 8 ≤ _; rw [Nat.mul_comm]; omega) _ (m _) (divmod_lt (Nat.mod_lt _ c0) hg)
    · exact Aff.congr_on (rdT h _ _).1 (up_ag hb 0 0)
    · exact Aff.congr_on (rdT h _ _).2.1 (up_ag hb 0 0)
  unfold Log.err
  rw [t]
  congr 2
  · simp only [Log.ip, Prog.log, lsum_map]
    exact lsum_congr fun q hq => by
      rw [Aff.congr_on (r.1 k q hq).1 (th_ag h ha hg), Aff.congr_on (r.1 k q hq).2 (th_ag h ha hg)]
  · exact Aff.congr_on (r.2 k).1 (th_ag h ha hg)
theorem err'_ag (hb : AgW T b b') (A A' : Nat → E → E) (t : Nat) :
    (L.P.log A (up L b)).err' t = (L.P.log A' (up L b')).err' t := by
  unfold Log.err'
  congr 1
  · simp only [Log.ip, Prog.log, lsum_map]
    exact lsum_congr fun q hq => by
      rw [Aff.congr_on (rdW h t q hq).1 (up_ag hb 0 0), Aff.congr_on (rdW h t q hq).2 (up_ag hb 0 0)]
  · exact Aff.congr_on (rdT h t 0).2.2 (up_ag hb 0 0)

theorem fst_ag (ha : AgS T a a') (B B' : Nat → E → E) (γ ς : E) {g : Nat} (hg : g < T.κ) :
    ent1 ((L.P.log (th L T.κ a) B).first γ ς) (L.P.sl g) = ent1 ((L.P.log (th L T.κ a') B').first γ ς) (L.P.sl g) ∧
    ent2 ((L.P.log (th L T.κ a) B).first γ ς) (L.P.sl g) = ent2 ((L.P.log (th L T.κ a') B').first γ ς) (L.P.sl g) :=
  Prog.first_on (rdS h) B B' (th_ag h ha hg) γ ς
theorem snd_ag (hb : AgW T b b') (A A' : Nat → E → E) (γ : E) :
    ent1 ((L.P.log A (up L b)).second γ) 0 = ent1 ((L.P.log A' (up L b')).second γ) 0 ∧
    ent2 ((L.P.log A (up L b)).second γ) 0 = ent2 ((L.P.log A' (up L b')).second γ) 0 :=
  Prog.second_on (rdW h) A A' (up_ag hb 0 0) γ

theorem Hv1_ag (ha : AgS T a a') (hb : AgW T b b') (Φ : Fold E) (ς γ x : E) :
    L.P.Hv1 Φ (th L T.κ a) (up L b) ς γ x = L.P.Hv1 Φ (th L T.κ a') (up L b') ς γ x := by
  unfold Prog.Hv1 Prog.in1
  rw [(snd_ag h hb _ (th L T.κ a') γ).1, (snd_ag h hb _ (th L T.κ a') γ).2]
  refine congrArg (· + _) (lsum_congr fun g hg => ?_)
  · rw [(fst_ag h ha _ (up L b') γ ς (List.mem_range.1 hg)).1, (fst_ag h ha _ (up L b') γ ς (List.mem_range.1 hg)).2]
end congr

theorem elt_fn (ix : Nat → Nat) {A : Nat → E → E} {x : E} {v : Nat → F} {o : Nat}
    (e : ∀ k, k < 12 → A (ix k) x = L.Xe.emb (v (o + k))) : (L.elt ix).fn A x = eltAt L.Xe v o := by
  simp only [elt, Aff.fn, lsum_map, eltAt, Ext.ofCoords]
  rw [lsum_congr (g := fun k => L.Xe.emb (v (o + k)) * L.Xe.Z ^ k) fun k hk => by
    rw [e k (h.dim ▸ List.mem_range.1 hk)]; grind]
  grind
theorem x0_fn (a : Nat → Nat → F) {g : Nat} (hg : g < T.κ) :
    L.P.x0.fn (th L T.κ a) (L.P.sl g) = eltAt L.Xe (a · g) (T.n0 - 36) ∧
    L.P.y0.fn (th L T.κ a) (L.P.sl g) = eltAt L.Xe (a · g) (T.n0 - 24) :=
  ⟨elt_fn h _ fun _ _ => th_slot h a _ hg, elt_fn h _ fun _ _ => th_slot h a _ hg⟩
theorem el_fn (b : Nat → F) (e : Nat) (x : E) : (L.elt (iel T e)).fn (up L b) x = eltAt L.Xe b (oE T + 12 * e) :=
  elt_fn h _ fun k _ => by unfold up iel; rw [Nat.add_assoc]

theorem Hv2_ag {a a' : Nat → Nat → F} {b b' : Nat → F} (ha : AgS T a a') (hb : AgW T b b')
    (e1 : ∀ g, g < T.κ → eltAt L.Xe (a · g) (T.n0 - 36) = eltAt L.Xe (a' · g) (T.n0 - 36) ∧
      eltAt L.Xe (a · g) (T.n0 - 24) = eltAt L.Xe (a' · g) (T.n0 - 24))
    (e2 : eltAt L.Xe b (oE T + 12 * (2 * T.M1 + 2)) = eltAt L.Xe b' (oE T + 12 * (2 * T.M1 + 2)) ∧
      eltAt L.Xe b (oE T + 12 * (2 * T.M1 + 3)) = eltAt L.Xe b' (oE T + 12 * (2 * T.M1 + 3))) (Φ : Fold E) (ς γ γ1 x : E) :
    L.P.Hv2 Φ (th L T.κ a) (up L b) ς γ γ1 x = L.P.Hv2 Φ (th L T.κ a') (up L b') ς γ γ1 x := by
  have u1 : L.P.x0'.fn (up L b) 0 = L.P.x0'.fn (up L b') 0 := (el_fn h b _ 0).trans (e2.1.trans (el_fn h b' _ 0).symm)
  have u2 : L.P.y0'.fn (up L b) 0 = L.P.y0'.fn (up L b') 0 := (el_fn h b _ 0).trans (e2.2.trans (el_fn h b' _ 0).symm)
  unfold Prog.Hv2 Prog.in2 Fold.lst
  rw [(snd_ag h hb _ (th L T.κ a') γ).1, (snd_ag h hb _ (th L T.κ a') γ).2, u1, u2]
  refine congrArg (· + _) (lsum_congr fun g hg => ?_)
  · have hg := List.mem_range.1 hg
    rw [(fst_ag h ha _ (up L b') γ ς hg).1, (fst_ag h ha _ (up L b') γ ς hg).2, (x0_fn h a hg).1, (x0_fn h a hg).2,
      (x0_fn h a' hg).1, (x0_fn h a' hg).2, (e1 g hg).1, (e1 g hg).2]

omit h
variable (L) in
def restS (Φ : Fold E) (ς γ γ1 γ2 : E) (κ : Nat) (a : Nat → Nat → F) (g : Nat) : E × E :=
  (Φ.f2 0 (Φ.f1 (ent1 ((L.P.log (th L κ a) fun _ _ => 0).first γ ς) (L.P.sl g)) γ1) γ2,
   Φ.f2 0 (Φ.f1 (ent2 ((L.P.log (th L κ a) fun _ _ => 0).first γ ς) (L.P.sl g)) γ1) γ2)
variable (L) in
def restW (Φ : Fold E) (γ γ1 γ2 : E) (b : Nat → F) : E × E :=
  (Φ.f2 0 (Φ.f1 (ent1 ((L.P.log (fun _ _ => 0) (up L b)).second γ) 0) γ1) γ2,
   Φ.f2 0 (Φ.f1 (ent2 ((L.P.log (fun _ _ => 0) (up L b)).second γ) 0) γ1) γ2)
include h
theorem restS_ag {a a' : Nat → Nat → F} (ha : AgS T a a') (Φ : Fold E) (ς γ γ1 γ2 : E) {g : Nat} (hg : g < T.κ) :
    restS L Φ ς γ γ1 γ2 T.κ a g = restS L Φ ς γ γ1 γ2 T.κ a' g := by
  unfold restS; rw [(fst_ag h ha _ (fun _ _ => 0) γ ς hg).1, (fst_ag h ha _ (fun _ _ => 0) γ ς hg).2]
theorem restW_ag {b b' : Nat → F} (hb : AgW T b b') (Φ : Fold E) (γ γ1 γ2 : E) :
    restW L Φ γ γ1 γ2 b = restW L Φ γ γ1 γ2 b' := by
  unfold restW; rw [(snd_ag h hb _ (fun _ _ => 0) γ).1, (snd_ag h hb _ (fun _ _ => 0) γ).2]
theorem lxy_eq (Φ : Fold E) (ς γ γ1 γ2 : E) (a : Nat → Nat → F) (B : Nat → E → E) {g : Nat} (hg : g < T.κ) :
    L.P.lx Φ (th L T.κ a) B ς γ γ1 γ2 (L.P.sl g)
      = Φ.l0 γ2 * eltAt L.Xe (a · g) (T.n0 - 36) + (restS L Φ ς γ γ1 γ2 T.κ a g).1 ∧
    L.P.ly Φ (th L T.κ a) B ς γ γ1 γ2 (L.P.sl g)
      = Φ.l0 γ2 * eltAt L.Xe (a · g) (T.n0 - 24) + (restS L Φ ς γ γ1 γ2 T.κ a g).2 := by
  have r := fst_ag h (a := a) (a' := a) (fun _ _ _ _ => rfl) B (fun _ _ => 0) γ ς hg
  unfold Prog.lx Prog.ly Fold.lst restS
  rw [Fold.f2_l0, Fold.f2_l0 (L.P.y0.fn _ _), (x0_fn h a hg).1, (x0_fn h a hg).2, r.1, r.2]
  exact ⟨rfl, rfl⟩
theorem lxy'_eq (Φ : Fold E) (γ γ1 γ2 : E) (A : Nat → E → E) (b : Nat → F) :
    L.P.lx' Φ A (up L b) γ γ1 γ2 0 = Φ.l0 γ2 * eltAt L.Xe b (oE T + 12 * (2 * T.M1 + 2)) + (restW L Φ γ γ1 γ2 b).1 ∧
    L.P.ly' Φ A (up L b) γ γ1 γ2 0 = Φ.l0 γ2 * eltAt L.Xe b (oE T + 12 * (2 * T.M1 + 3)) + (restW L Φ γ γ1 γ2 b).2 := by
  have r := snd_ag h (b := b) (b' := b) (fun _ _ => rfl) A (fun _ _ => 0) γ
  have u1 : L.P.x0'.fn (up L b) 0 = _ := el_fn h b _ 0
  have u2 : L.P.y0'.fn (up L b) 0 = _ := el_fn h b _ 0
  unfold Prog.lx' Prog.ly' Fold.lst restW
  rw [Fold.f2_l0, Fold.f2_l0 (L.P.y0'.fn _ _), u1, u2, r.1, r.2]
  exact ⟨rfl, rfl⟩
theorem h1_fn (b : Nat → F) {j : Nat} (h1 : 1 ≤ j) (h2 : j < 2 * T.M1 - 1) :
    (L.P.h1 j).fn (up L b) 0 = eltAt L.Xe b (oE T + 12 * (3 + j)) := by
  simp only [Layout.P, if_pos (And.intro h1 h2)]; exact el_fn h b _ 0
theorem h2_fn (b : Nat → F) {j : Nat} (h1 : j ≠ 1) (h2 : j < 2 * T.M2 + 1) :
    (L.P.h2 j).fn (up L b) 0 = eltAt L.Xe b (oE T + 12 * e2 T j) := by
  simp only [Layout.P, if_pos (And.intro h1 h2)]; exact el_fn h b _ 0

end E2E.PP.Fill
