import Model.PP.SoundD
set_option linter.unusedSectionVars false
namespace E2E.PP.Snd
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay
open MM.Packed.Layout (isCoin iel)
open E2E.PE (mem_hon S_nodup D_nodup)
attribute [local irreducible] Par.task Real.at' Par.opening Par.onS Par.onW Par.onQ view Par.gives Par.pDeal Par.foldTerm

theorem tab_getD {α : Type} {n k : Nat} (g : Nat → α) (d : α) (h : k < n) : (tab n g).getD k d = g k := by
  simp [tab, List.getD_eq_getElem?_getD, h]
theorem getD_left {α : Type} (a b : List α) (d : α) {k : Nat} (h : k < a.length) : (a ++ b).getD k d = a.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_right {α : Type} (a b : List α) (d : α) {n : Nat} (h : a.length = n) (k : Nat) :
    (a ++ b).getD (n + k) d = b.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show a.length ≤ n + k by omega), h]
section Gen
variable {F E : Type} [Field F] [Field E] (X : Ext F E)
theorem elt_left (y : E) (l : List F) : eltAt X ((coords X y ++ l).getD · 0) 0 = y :=
  (X.ofCoords_congr fun k hk => by
    dsimp only
    rw [Nat.zero_add, getD_left _ _ _ (by simp only [coords, tab, List.length_map, List.length_range]; exact hk)]
    exact tab_getD _ _ hk).trans (X.ofCoords_coord y)
theorem elt_self (y : E) : eltAt X ((coords X y).getD · 0) 0 = y := by
  have := elt_left X y []; rwa [List.append_nil] at this
theorem elt_skip {n : Nat} (hn : X.dim = n) (y : E) (l : List F) (o : Nat) :
    eltAt X ((coords X y ++ l).getD · 0) (n + o) = eltAt X (l.getD · 0) o :=
  X.ofCoords_congr fun k _ => by
    rw [Nat.add_assoc]; exact getD_right _ _ _ (by simp only [coords, tab, List.length_map, List.length_range, hn]) _
variable {pt : Id → F} {d : Nat} {G : List Id} (hG : Distinct pt G) (hl : d + 1 ≤ G.length)
include hG hl
theorem fit_poly {e : Id → List F} {lo hi : Nat} (fit : FitAll pt d G e lo hi) (o : Nat) (h1 : lo ≤ o) (h2 : o + X.dim ≤ hi) :
    ∃ g : E → E, IsPoly (d + 1) g ∧ (∀ j ∈ G, g (pe X pt j) = eltAt X ((e j).getD · 0) o) ∧
      ∀ x, g (X.emb x) = eltAt X (fun n => interp pt G (fun i => (e i).getD n 0) x) o := by
  obtain ⟨g, p, e1, -⟩ := X.fit_ofCoords (pt := pt) (d := d) (S := G) (sh := fun k j => (e j).getD (o + k) 0)
    (v := fun k => valAt pt G e (o + k)) fun k hk => by
      obtain ⟨v, hv⟩ := (fit (o + k) (by omega) (by omega)).fit
      have := hv.eq_interp hG hl
      subst this; exact hv
  refine ⟨g, p, fun j hj => (e1 j hj).symm, fun x => ?_⟩
  rw [← interp_poly (X.hom.distinct hG) p hl (X.emb x), interp_congr fun j hj => (e1 j hj).symm]
  exact X.interp_ofCoords pt G (fun k j => (e j).getD (o + k) 0) x
theorem open_eq {e : Id → List F} {lo hi : Nat} (fit : FitAll pt d G e lo hi) (o : Nat) (h1 : lo ≤ o) (h2 : o + X.dim ≤ hi)
    {H : List Id} (hH : Distinct pt H) (lH : d + 1 ≤ H.length) (hs : H ⊆ G) {s : Id → Nat → F} {o' : Nat}
    (own : ∀ j ∈ H, ∀ k, k < X.dim → s j (o' + k) = (e j).getD (o + k) 0) : upEl X pt H s o' 0 = eltAt X (valAt pt G e) o := by
  obtain ⟨g, p, e1, e2⟩ := fit_poly X hG hl fit o h1 h2
  unfold upEl
  rw [interp_congr (v := fun j => eltAt X (s j) o') (w := fun j => g (pe X pt j)) fun j hj => (X.ofCoords_congr (own j hj)).trans (e1 j (hs hj)).symm,
    interp_poly (X.hom.distinct hH) p lH, ← X.hom.zero, e2]; rfl
theorem canon_val {v : Id → F} (c : Cons pt d G v) {a : E → E} (ha : ∀ j ∈ G, a (pe X pt j) = X.emb (v j)) (x : F) :
    canon (pe X pt) G d a (X.emb x) = X.emb (interp pt G v x) := by
  obtain ⟨g, p, e⟩ := c
  unfold canon
  rw [interp_congr (w := fun j => X.emb (g (pt j))) fun j hj => by
      have hj := List.take_subset _ _ hj; rw [← e j hj]; exact ha j hj, interp_congr e, interp_poly hG p hl]
  exact (X.hom.interp pt _ _ x).symm.trans (congrArg _ (interp_poly (hG.take _) p (by rw [List.length_take]; omega) x))
end Gen

theorem err_congr {E : Type} [Field E] {P : Prog E} {Φ : Fold E} (h : P.Ok Φ) {p : Nat → Prop} (hW : P.ReadsW p)
    (hn : ∀ k g, (P.nc k g).on p ∧ (P.td k g).on p) (hu : ∀ k, (P.up k).on p) {a a' b b' : Nat → E → E}
    (ea : ∀ n, n < P.nS → ∀ g, g < P.κ → a n (P.sl g) = a' n (P.sl g)) (eb : ∀ n, p n → b n 0 = b' n 0) :
    (∀ k g, g < P.κ → (P.log a b).err k g = (P.log a' b').err k g) ∧ ∀ t, (P.log a b).err' t = (P.log a' b').err' t := by
  have cp : 0 < P.c := Nat.pos_of_ne_zero fun e => by
    have := h.cover; have := Nat.two_pow_pos P.lg; rw [e] at *; omega
  refine ⟨fun k g hg => ?_, fun t => ?_⟩
  · have m : ∀ u, Packed.mix P.lg P.c0 ((P.log a b).resUnit u) (P.c * g + (k - P.n4) % P.c)
        = Packed.mix P.lg P.c0 ((P.log a' b').resUnit u) (P.c * g + (k - P.n4) % P.c) := fun u =>
      mix_congr h.cover _ (fun e he => Aff.congr (h.rl _).2 fun n hn => ea n hn _ (Nat.div_lt_of_lt_mul he))
        (Index.divmod_lt (Nat.mod_lt _ cp) hg)
    have e1 : Log.ip ((P.log a b).prods k) (P.sl g) = Log.ip ((P.log a' b').prods k) (P.sl g) := by
      simp only [Log.ip, Prog.log, lsum_map]
      exact lsum_congr fun q hq => by
        rw [Aff.congr (h.rp k q hq).1 fun n hn => ea n hn g hg, Aff.congr (h.rp k q hq).2 fun n hn => ea n hn g hg]
    have e2 : (P.lin k).fn a (P.sl g) = (P.lin k).fn a' (P.sl g) := Aff.congr (h.rl k).1 fun n hn => ea n hn g hg
    have add : ∀ {x x' y y' : E}, x = x' → y = y' → x + y = x' + y' := fun p q => by rw [p, q]
    have e3 : (P.log a b).tgt k g = (P.log a' b').tgt k g := by
      unfold Log.tgt
      exact add (add (ite_eq' (fun _ => m _) fun _ => rfl) (ite_eq' (fun _ => Aff.congr_on (hn _ g).1 eb) fun _ => rfl))
        (ite_eq' (fun _ => Aff.congr_on (hn _ g).2 eb) fun _ => rfl)
    unfold Log.err
    rw [e3]
    exact congrArg (· - (P.log a' b').tgt k g) (add e1 e2)
  · simp only [Log.err', Log.ip, Prog.log, lsum_map]
    rw [Aff.congr_on (hu t) eb, lsum_congr fun q hq => by rw [Aff.congr_on (hW t q hq).1 eb, Aff.congr_on (hW t q hq).2 eb]]

noncomputable def progOf (R : Par) (live : Nat → Nat) (word : Nat → Nat → FP) (us : Nat → FP) : Prog EP :=
  ({ R.lay [] with live := live, word := word, us := us } : Layout FP EP Id R.task).P
theorem lay_κ (R : Par) (cs : List Common) : (R.lay cs).P.κ = R.task.κ := rfl
theorem lay_sl (R : Par) (cs : List Common) (g : Nat) : (R.lay cs).P.sl g = XP.emb (slP g) := rfl
theorem lay_s1 (R : Par) (cs : List Common) :
    (R.lay cs).s1 = fun j => eltAt XP ((cs.getD 11 .nil).sum.p.getD · 0) (12 * (j - 1)) := by unfold Par.lay; dsimp only
theorem lay_s2 (R : Par) (cs : List Common) :
    (R.lay cs).s2 = fun j => eltAt XP ((cs.getD 13 .nil).sum.p.getD · 0) (12 * (j - 1)) := by unfold Par.lay; dsimp only
theorem prog_take (R : Par) (cs : List Common) : (R.lay (cs.take 10)).P = (R.lay cs).P := by
  have e : ∀ c, (R.lay c).P = progOf R (R.live c) (R.opened c) (Par.uSum c) := fun _ => rfl
  rw [e, e, live_take R cs (by omega), opened_take R cs (by omega), uSum_take cs (by omega)]

section
variable {R : Par} (h : R.Ok) (k : R.pk) {ω : Om} {t : RunSt} {c0 : List Common} (st : Struct R t c0) (ow : Owned R ω t c0)
include h k st ow
theorem ent_at {r : Nat} {L : Lst} (hr : r < 16) (h1 : 9 ≤ r) (e : R.lstP r = some L) {j : Id} (hj : j ∈ R.hon L.snd) :
    ∃ tr : List Reply, tr.length = r ∧ tr.map (·.com) = c0.take r ∧ R.onS (R.viewAt ω t j) j tr = atS R ω t j ∧
      R.onW (R.viewAt ω t j) j tr = atW R ω t j ∧ R.onQ (R.viewAt ω t j) j tr = atQ R ω t j ∧
      (c0.getD r .nil).ents j = (R.sendP (R.viewAt ω t j) j tr).ent := by
  rw [← lst_eq k] at e
  have hS : j ∈ R.hon R.places := mem_hon.2 ⟨lst_snd k e (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩
  have l := st.long hS
  refine ⟨(t.tr j).take r, by rw [List.length_take]; omega, ?_, onS_take R _ j _ h1, onW_take R _ j _ (by omega),
    onQ_take R _ j _ (by omega), ow r L hr e j hj⟩
  rw [← st.coms j hS, List.take_take, List.map_take, Nat.min_eq_left (by omega)]
theorem ent_coin {j : Id} (hj : j ∈ R.hon R.D) :
    (c0.getD 10 .nil).ents j = ⟨(tab 12 fun x => atW R ω t j (iel R.task 0 x)) ++ tab 12 fun x => atW R ω t j (iel R.task 1 x),
      tab 32 fun x => atQ R ω t j (2816 * R.task.Kc + 32 + x)⟩ ∧
    ((c0.getD 12 .nil).ents j).p = (tab 12 fun x => atW R ω t j (iel R.task 2 x)) ∧
    ((c0.getD 14 .nil).ents j).p = tab 12 fun x => atW R ω t j (iel R.task 3 x) := by
  have hD := (mem_hon.1 hj).1
  obtain ⟨x, a1, -, -, a3, a4, a5⟩ := ent_at h k st ow (r := 10) (by omega) (by omega) rfl hj
  obtain ⟨y, b1, -, -, b3, -, b5⟩ := ent_at h k st ow (r := 12) (by omega) (by omega) rfl hj
  obtain ⟨z, c1, -, -, c3, -, c5⟩ := ent_at h k st ow (r := 14) (by omega) (by omega) rfl hj
  rw [a5, b5, c5, ← a4]
  refine ⟨?_, ?_, ?_⟩
  · rw [← a3]; unfold Par.sendP; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (fun n => n hD), if_pos a1]
  · rw [← b3]; unfold Par.sendP; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (fun n => n hD),
      if_neg (by omega), if_pos b1]
  · rw [← c3]; unfold Par.sendP; dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (fun n => n hD),
      if_neg (by omega), if_neg (by omega), if_pos c1]
theorem ent_gate {j : Id} (hj : j ∈ R.hon R.places) :
    (c0.getD 15 .nil).ents j = R.gateP j c0 (atS R ω t j) (atW R ω t j) (atQ R ω t j) := by
  obtain ⟨x, a1, a2, a3, a4, a5, a6⟩ := ent_at h k st ow (r := 15) (by omega) (by omega) rfl hj
  rw [a6]; unfold Par.sendP; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos a1, a2, a3, a4, a5]
  unfold Par.gateP
  rw [lay_take R c0 (Nat.le_refl _), pCoinQ_take R c0 (by omega)]
omit h k ow in
theorem len_take {r : Nat} (hr : r < 16) : (c0.take r).length = r := by rw [List.length_take, st.len]; omega

theorem coins_eq {s : Id → Nat → FP} (hs : ∀ j ∈ R.hon R.places, s j = atW R ω t j) {u : Id → Nat → Fq}
    (hu : ∀ j ∈ R.hon R.places, u j = atQ R ω t j) :
    coins R s = ((((R.lay c0).ς, (R.lay c0).γ), (R.lay c0).γ1), (R.lay c0).γ2) ∧ coinQ R u = R.pCoinQ c0 := by
  have l := lens h k
  have d := dists h k (p := P) (by decide); have d' := dists h k (p := q) (by decide)
  have sD : R.D ⊆ R.places := fun _ x => S_sub (D_subS k x)
  have dD := dist h k (p := P) (by decide) (D_nodup h) sD; have dD' := dist h k (p := q) (by decide) (D_nodup h) sD
  have sub : R.hon R.D ⊆ R.D := fun _ x => (mem_hon.1 x).1
  have hp : ∀ j ∈ R.hon R.D, j ∈ R.hon R.places := fun j x => mem_hon.2 ⟨sD (mem_hon.1 x).1, (mem_hon.1 x).2⟩
  have t0 := (st.tests 10 (by omega)).1.2.1 (len_take st (by omega))
  have t2 := (st.tests 12 (by omega)).1.2.2.1 (len_take st (by omega))
  have t4 := (st.tests 14 (by omega)).1.2.2.2.1 (len_take st (by omega))
  have dim : XP.dim = 12 := Setting.dimP; have dim' : XQ.dim = 32 := Setting.dimQ
  have ie : ∀ e x, iel R.task e 0 + x = iel R.task e x := fun e x => by unfold iel; omega
  have e0 : coinE R s 0 = R.pCoin c0 10 0 := open_eq XP dD l.2.2.2.2.2.1 t0.1 0 (by omega) (by omega) d.2.2 l.2.2.1 sub
    fun j hj x hx => by
      rw [(ent_coin h k st ow hj).1, hs j (hp j hj), ie, Nat.zero_add, getD_left _ _ _ (by simp [tab]; omega), tab_getD _ _ (by omega)]
  have e1 : coinE R s 1 = R.pCoin c0 10 1 := open_eq XP dD l.2.2.2.2.2.1 t0.1 12 (by omega) (by omega) d.2.2 l.2.2.1 sub
    fun j hj x hx => by
      rw [(ent_coin h k st ow hj).1, hs j (hp j hj), ie, getD_right _ _ _ (by simp [tab]), tab_getD _ _ (by omega)]
  have e2 : coinE R s 2 = R.pCoin c0 12 0 := open_eq XP dD l.2.2.2.2.2.1 t2 0 (by omega) (by omega) d.2.2 l.2.2.1 sub
    fun j hj x hx => by rw [(ent_coin h k st ow hj).2.1, hs j (hp j hj), ie, Nat.zero_add, tab_getD _ _ (by omega)]
  have e3 : coinE R s 3 = R.pCoin c0 14 0 := open_eq XP dD l.2.2.2.2.2.1 t4.1 0 (by omega) (by omega) d.2.2 l.2.2.1 sub
    fun j hj x hx => by rw [(ent_coin h k st ow hj).2.2, hs j (hp j hj), ie, Nat.zero_add, tab_getD _ _ (by omega)]
  refine ⟨by rw [coins, e0, e1, e2, e3]; rfl, open_eq XQ dD' l.2.2.2.2.2.1 t0.2.1 0 (by omega) (by omega) d'.2.2 l.2.2.1 sub
    fun j hj x hx => ?_⟩
  rw [(ent_coin h k st ow hj).1, hu j (hp j hj), Nat.zero_add, tab_getD _ _ (by omega)]
end

end E2E.PP.Snd
