import Faest.QProof.RecGDefs
/-! The potential lemmas for properties that may hold for the empty database. -/
namespace Faest
namespace Rc
open Prog
variable {m d : Nat} {J : Type}
variable {L LT : List Query}
variable {l : List J} {v : J → BitVec m → QState d → QState d}
variable {tags : List Tag} {P : Fn m → Cache m → Prop} {n : Nat} {δ : Tag → Rat}

structure RecP0 (tags : List Tag) (P : Fn m → Cache m → Prop) (n : Nat) (δ : Tag → Rat) : Prop where
  off : ∀ H H' c, (∀ q : Query, q.tag ∉ tags → H q = H' q) → P H c → P H' c
  mono : ∀ H (c c' : Cache m), (∀ e ∈ c, e.1.tag ∈ tags → e ∈ c') → P H c → P H c'
  step : ∀ H (c : Cache m) (x : Query), x.tag ∈ tags → (c.map (·.1)).Nodup → (∀ e ∈ c, e.1.tag ∈ tags) →
    c.length ≤ n → x ∉ c.map (·.1) → ¬ P H c → avg (fun a => ind (P H ((x, a) :: c))) ≤ δ x.tag

theorem om_le0 (hP : RecP0 tags P n δ) {ign ign' S S'} (h : ∀ x ∈ S, x ∉ ign → x ∈ S' ∧ x ∉ ign') (H : Fn m) :
    om P ign S H ≤ om P ign' S' H :=
  ind_mono (hP.mono H _ _ fun e he _ => by
    simp only [mem_recd, List.mem_filter, decide_eq_true_eq] at he ⊢
    exact ⟨h _ he.1.1 he.1.2, he.2⟩)
theorem om_perm0 (hP : RecP0 tags P n δ) (ign) (S S' : List Query) (p : S.Perm S') : om P ign S = om P ign S' :=
  funext fun H => Rat.le_antisymm (om_le0 hP (fun _ a b => ⟨p.mem_iff.1 a, b⟩) H)
    (om_le0 hP (fun _ a b => ⟨p.mem_iff.2 a, b⟩) H)
theorem P_upd0 (hP : RecP0 tags P n δ) {x : Query} (ht : x.tag ∈ tags) (H a c) : P (upd H x a) c ↔ P H c :=
  have k : ∀ q : Query, q.tag ∉ tags → upd H x a q = H q := fun _ hq => upd_ne _ _ fun e => hq (e ▸ ht)
  ⟨hP.off _ _ c k, hP.off _ _ c fun q hq => (k q hq).symm⟩

theorem pot_tri0 (hP : RecP0 tags P n δ) (h : Iso l v) (hn : LT.Nodup) (hT : ∀ y ∈ LT, y ∈ L ∧ y.tag ∈ tags)
    {x ign} (hx : x ∈ LT) (hi : x ∉ ign) {r : Rat} (hr : 5 * δ x.tag ≤ r * r) {t} (htn : t ≤ n)
    {g : PState m d} (hd : Pot L LT (dg t) g ≤ 0) :
    Tri (lsum l fun j => Pot L LT (om P ign) (app v x j g)) (Pot L LT (om P ign) g) r (NL L g) := by
  intro s hs
  have ⟨hL, ht⟩ := hT x hx
  rw [Pot_front hx (dg_perm _)] at hd
  simp only [Pot_front hx (om_perm0 hP _)]
  rw [sp_fam fun j => h.comm hn.not_mem_erase j,
    ← NL_sp (ws := LT.erase x) (fun y hy => (hT y (List.mem_of_mem_erase hy)).1), ← sp_mul, ← sp_mul,
    ← sp_mul, ← sp_add]
  refine Rat.le_trans ?_ ((fun (a : Rat) {b : Rat} (k : b ≤ 0) => (show a + b ≤ a by grind)) _ hd)
  rw [← sp_add]
  refine sp_mono (fun S hS g => ?_) g
  have nx : x ∉ S := fun e => hn.not_mem_erase (hS.subset e)
  have nx' : x ∉ S.filter (· ∉ ign) := fun k => nx (List.mem_filter.1 k).1
  have b := tr_dg_ge hL t S g
  have N0 := NL_nonneg (L := L) g
  by_cases e : t < S.length
  · have a := tr_app_le h hL (ω := om P ign) (S := S) (fun _ => ind_le_one _) (fun _ => ind_le_one _) g
    rw [ind_true e] at b
    have c1 : 0 ≤ tr x (fun S => Wt L (om P ign S)) S g :=
      Rat.add_nonneg (Wt_nonneg (fun _ => ind_nonneg _) _) (Wt_nonneg (fun _ => ind_nonneg _) _)
    have c2 := Rat.mul_nonneg (show 0 ≤ 1 + s by grind) c1
    have c3 := Rat.mul_nonneg (show 0 ≤ 1 + 1 / s by have := one_div_pos hs; grind) (Rat.mul_nonneg (sq_pos r) N0)
    grind
  · rw [ind_false e] at b
    have k := Wt_tri h hL (ω := om P ign (x :: S)) (fun _ => ind_nonneg _) hr
      (fun H => P H (recd H (S.filter (· ∉ ign)))) (fun H a => by rw [P_upd0 hP ht, recd_upd nx'])
      (fun H p => Rat.le_antisymm (ind_le_one _) (by
        have := om_le0 hP (ign := ign) (S := S) (S' := x :: S) (fun _ a b => ⟨List.mem_cons_of_mem _ a, b⟩) H
        rwa [om, ind_true p] at this))
      (fun H p => by
        have sub := (List.filter_sublist (p := (· ∉ ign)) (l := S)).trans (hS.trans List.erase_sublist)
        have keys : (recd H (S.filter (· ∉ ign))).map (·.1) = S.filter (· ∉ ign) := by simp [recd, Function.comp_def]
        refine Rat.le_trans (avg_mono fun a => ?_) (hP.step H _ x ht (by rw [keys]; exact hn.sublist sub)
          (fun e he => (hT _ (sub.subset (mem_recd.1 he).1)).2)
          (by have := List.length_filter_le (· ∉ ign) S; simp only [recd, List.length_map]; omega)
          (by rw [keys]; exact nx') p)
        have : (x :: S).filter (· ∉ ign) = x :: S.filter (· ∉ ign) := by simp [hi]
        rw [om, this, P_upd0 hP ht]
        have := recd_upd nx' H a
        simp only [recd, List.map_cons, upd_same] at this ⊢
        rw [this]; exact Rat.le_refl) g s hs
    have k' : lsum l (fun j => tr x (fun S => Wt L (om P ign S)) S (app v x j g)) ≤
      (1 + s) * tr x (fun S => Wt L (om P ign S)) S g + (1 + 1 / s) * (r * r * NL L g) := k
    grind


theorem end_tri0 (hP : RecP0 tags P n δ) (hn : LT.Nodup) (hT : ∀ y ∈ LT, y ∈ L ∧ y.tag ∈ tags)
    {R ign : List Query} (hR : R.Nodup) (hRT : ∀ x ∈ R, x ∈ LT ∧ x ∉ ign) (hlen : R.length ≤ n) {r0 : Rat}
    (hr0 : (n : Rat) / 2 ^ m ≤ r0 * r0) (y : Fn m) {g : PState m d}
    (hg : ∀ H w, g H w ≠ 0 → (∀ x ∈ R, H x = y x) ∧ P H (recd y R)) :
    Tri (NL L g) (Pot L LT (om P ign) g) r0 (NL L g) := by
  let ω : Fn m → Rat := fun H => ind ((∀ x ∈ R, H x = y x) ∧ P H (recd y R))
  let rest := LT.filter (· ∉ R)
  have perm : LT.Perm (R ++ rest) := (List.perm_ext_iff_of_nodup hn (by
      refine List.nodup_append.2 ⟨hR, hn.filter _, fun a ha b hb e => ?_⟩
      subst e; simpa [ha] using (List.mem_filter.1 hb).2)).2 fun a => by
    by_cases e : a ∈ R
    · simp [e, (hRT a e).1]
    · simp [e, rest]
  have e0 : NL L g = Wt L ω g := by
    refine Es_congr fun H => ?_
    by_cases z : ∃ w, g H w ≠ 0
    · obtain ⟨w, z⟩ := z; simp only [ω, ind_true (hg H w z)]
    · rw [qnorm_eq, lsum_congr (g := fun _ => 0) fun w _ => by
        rw [show g H w = 0 from Classical.byContradiction fun k => z ⟨w, k⟩]; simp, lsum_zero]; simp
  have a : Wt L ω (BR R g) ≤ Pot L LT (om P ign) g := by
    unfold Pot
    rw [sp_perm perm fun S S' p g => by simp only [om_perm0 hP ign S S' p]]
    refine Rat.le_trans ?_ (sp_BR R rest (fun S g => Wt_nonneg (fun _ => ind_nonneg _) g) g)
    rw [← sp_const (ws := rest) (F := Wt L ω) (fun z hz g => ?_), sp_op (comm_BR rest R)]
    · refine sp_mono (fun S _ g => Wt_mono (fun H => ind_mono fun ⟨c, p⟩ => hP.mono H _ _ (fun e he _ => ?_) p) _) g
      have ⟨e1, e2⟩ := mem_recd.1 he
      exact mem_recd.2 ⟨by simp [e1, (hRT _ e1).2], by rw [e2, c _ e1]⟩
    · have ⟨z1, z2⟩ := List.mem_filter.1 hz
      have z2 : z ∉ R := by simpa using z2
      refine Wt_pyth (hT z z1).1 (fun H a => ind_congr ?_) g
      rw [P_upd0 hP (hT z z1).2]
      refine and_congr_left' (forall_congr' fun x => forall_congr' fun hx => ?_)
      rw [upd_ne _ _ fun (e : x = z) => z2 (e ▸ hx)]
  have b : NL L (psub g (BR R g)) ≤ r0 * r0 * NL L g := by
    refine Rat.le_trans (rest_le R (fun x hx => (hT x (hRT x hx).1).1) g) ?_
    refine Rat.le_trans (lsum_le_length_mul fun x hx =>
      Wt_thin (hT x (hRT x hx).1).1 (y := y x) fun H w k => (hg H w k).1 x hx) ?_
    have N0 := NL_nonneg (L := L) g
    have l : (R.length : Rat) * (1 / 2 ^ m) ≤ r0 * r0 := by
      refine Rat.le_trans ?_ hr0
      have := div_le_div_right' (c := 2 ^ m) (Rat.pow_nonneg (by decide)) (Rat.natCast_le_natCast.2 hlen)
      simp only [Rat.div_def] at *; grind
    have := Rat.mul_le_mul_of_nonneg_right l N0
    unfold NL at *; grind
  have k := Wt_split (L := L) (ω := ω) (fun _ => ind_nonneg _) (fun _ => ind_le_one _) g (BR R g)
  rw [← e0] at k
  have k2 : Tri (NL L g) (Wt L ω (BR R g)) r0 (NL L g) := k.scale (by grind)
  intro t ht
  have := k2 t ht
  have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + t by grind)
  grind


def ded : Cache m → Cache m
  | [] => []
  | e :: E => e :: (ded E).filter (·.1 ≠ e.1)

theorem mem_ded {E : Cache m} {e} : e ∈ ded E ↔ E.lookup e.1 = some e.2 := by
  induction E with
  | nil => simp [ded]
  | cons x E ih =>
    obtain ⟨q, a⟩ := x; obtain ⟨q', a'⟩ := e
    by_cases h : q' = q
    · subst h; simp [ded, eq_comm]
    · simp only [ded, List.mem_cons, List.mem_filter, ih, lookup_cons_ne h]; simp [h]

theorem ded_nodup (E : Cache m) : ((ded E).map (·.1)).Nodup := by
  induction E with
  | nil => simp [ded]
  | cons x E ih =>
    simp only [ded, List.map_cons, List.nodup_cons]
    exact ⟨by simp, ih.sublist (List.filter_sublist.map _)⟩

theorem ded_length (E : Cache m) : (ded E).length ≤ E.length := by
  induction E with
  | nil => simp [ded]
  | cons x E ih =>
    have := List.length_filter_le (fun e : Query × BitVec m => decide (e.1 ≠ x.1)) (ded E)
    simp only [ded, List.length_cons]; omega

def eff2 (E c : Cache m) : Cache m := ded E ++ c.filter fun e => (E.lookup e.1).isNone

theorem mem_eff {E c : Cache m} {e} :
    e ∈ eff E c ↔ E.lookup e.1 = some e.2 ∨ (e ∈ c ∧ E.lookup e.1 = none) := by
  simp only [eff, List.mem_append, List.mem_filter, beq_iff_eq, Option.isNone_iff_eq_none]
  exact or_congr_left ⟨fun h => h.2, fun h => ⟨mem_of_lookup h, h⟩⟩
theorem mem_eff2 {E c : Cache m} {e} :
    e ∈ eff2 E c ↔ E.lookup e.1 = some e.2 ∨ (e ∈ c ∧ E.lookup e.1 = none) := by
  simp only [eff2, List.mem_append, List.mem_filter, mem_ded, Option.isNone_iff_eq_none]

theorem eff2_nodup (E : Cache m) {c : Cache m} (h : (c.map (·.1)).Nodup) : ((eff2 E c).map (·.1)).Nodup := by
  simp only [eff2, List.map_append]
  refine List.nodup_append.2 ⟨ded_nodup E, h.sublist (List.filter_sublist.map _), fun a ha b hb e => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
  have := (List.mem_filter.1 hy).2
  rw [← e, mem_ded.1 hx] at this; cases this

theorem eff2_length (E c : Cache m) : (eff2 E c).length ≤ E.length + c.length := by
  have := ded_length E
  have := List.length_filter_le (fun e : Query × BitVec m => (E.lookup e.1).isNone) c
  simp only [eff2, List.length_append]; omega

theorem eff2_tag {E c : Cache m} (hE : ∀ e ∈ E, e.1.tag ∈ tags) (hc : ∀ e ∈ c, e.1.tag ∈ tags) :
    ∀ e ∈ eff2 E c, e.1.tag ∈ tags := fun e he => by
  rcases mem_eff2.1 he with h | h
  · exact hE _ (mem_of_lookup h)
  · exact hc _ h.1

def PE (P : Fn m → Cache m → Prop) (E : Cache m) : Fn m → Cache m → Prop := fun H c => P H (eff E c)

theorem recP_PE (hP : RecP tags P n δ) (hδ : ∀ t, 0 ≤ δ t) {E : Cache m} (hE : ∀ e ∈ E, e.1.tag ∈ tags) {nb}
    (hn : E.length + nb ≤ n) : RecP0 tags (PE P E) nb δ where
  off H H' c h := hP.off H H' _ h
  mono H c c' h := hP.mono H _ _ fun e he ht => by
    rw [mem_eff] at he ⊢; exact he.imp id fun k => ⟨h e k.1 ht, k.2⟩
  step H c x ht hk hc hl hx h0 := by
    cases e : E.lookup x with
    | some b =>
      refine avg_le fun a => ?_
      rw [ind_false (p := PE P E H ((x, a) :: c)) fun p => h0 (hP.mono H _ _ (fun y hy _ => ?_) p)]; exact hδ _
      rw [mem_eff] at hy ⊢
      refine hy.imp id fun k => ⟨(List.mem_cons.1 k.1).resolve_left fun z => ?_, k.2⟩
      subst z; rw [e] at k; cases k.2
    | none =>
      refine Rat.le_trans (avg_mono fun a => ind_mono (hP.mono H _ _ fun y hy _ => ?_))
        (hP.step H (eff2 E c) x ht (eff2_nodup E hk) (eff2_tag hE hc)
          (by have := eff2_length E c; omega) (fun k => ?_)
          fun p => h0 (hP.mono H _ _ (fun y hy _ => mem_eff.2 (mem_eff2.1 hy)) p))
      · rw [List.mem_cons, mem_eff2]
        rcases mem_eff.1 hy with h | h
        · exact .inr (.inl h)
        · exact (List.mem_cons.1 h.1).imp id fun z => .inr ⟨z, h.2⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 k
        rcases mem_eff2.1 hy with h | h
        · rw [e] at h; cases h
        · exact hx (List.mem_map.2 ⟨y, h.1, rfl⟩)

theorem ghost_pt (hP : RecP tags P n δ) (hδ : ∀ t, 0 ≤ δ t) {E c : Cache m} (hE : ∀ e ∈ E, e.1.tag ∈ tags)
    (hc : ∀ e ∈ c, e.1.tag ∈ tags) (hk : (c.map (·.1)).Nodup) (hn : E.length + c.length ≤ n) {x : Query}
    (ht : x.tag ∈ tags) (H) :
    avg (fun a => ind (PE P ((x, a) :: E) H c)) ≤ ind (PE P E H c) + δ x.tag := by
  by_cases p : PE P E H c
  · rw [ind_true p]; exact avg_le fun a => by have := ind_le_one (PE P ((x, a) :: E) H c); have := hδ x.tag; grind
  · rw [ind_false p, Rat.zero_add]
    have sub : ((eff2 E c).filter (·.1 ≠ x)).Sublist (eff2 E c) := List.filter_sublist
    refine Rat.le_trans (avg_mono fun a => ind_mono (hP.mono H _ _ fun y hy _ => ?_))
      (hP.step H ((eff2 E c).filter (·.1 ≠ x)) x ht ((eff2_nodup E hk).sublist (sub.map _))
        (fun e he => eff2_tag hE hc e (sub.subset he))
        (by have := eff2_length E c; have := sub.length_le; omega) (by simp)
        fun k => p (hP.mono H _ _ (fun y hy _ => mem_eff.2 (mem_eff2.1 (sub.subset hy))) k))
    obtain ⟨q, b⟩ := y
    rw [mem_eff] at hy
    by_cases z : q = x
    · subst z; simp only [lookup_cons_self] at hy
      rcases hy with h | h
      · cases h; exact List.mem_cons_self
      · cases h.2
    · simp only [lookup_cons_ne z] at hy
      exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem_eff2.2 hy, by simpa using z⟩)

theorem sp_avg {Y : Type} [Enum Y] (ws) (G : Y → Form m d) (g) :
    sp ws (fun S g => avg fun a => G a S g) g = avg fun a => sp ws (G a) g := by
  induction ws generalizing G with
  | nil => rfl
  | cons x ws ih => simp only [sp, ← ih]; congr 1; funext S g; simp only [tr, avg_add]

theorem pot_ghost (hP : RecP tags P n δ) (hδ : ∀ t, 0 ≤ δ t) (hn : LT.Nodup) (hT : ∀ y ∈ LT, y ∈ L ∧ y.tag ∈ tags)
    {E : Cache m} (hE : ∀ e ∈ E, e.1.tag ∈ tags) {t} (hl : E.length + t ≤ n) {x : Query} (ht : x.tag ∈ tags)
    {g : PState m d} (hd : Pot L LT (dg t) g ≤ 0) :
    avg (fun a => Pot L LT (om (PE P ((x, a) :: E)) []) g) ≤ Pot L LT (om (PE P E) []) g + δ x.tag * NL L g := by
  unfold Pot at *
  rw [← sp_avg, ← NL_sp (ws := LT) (fun y hy => (hT y hy).1), ← sp_mul, ← sp_add]
  refine Rat.le_trans ?_ ((fun (a : Rat) {b : Rat} (k : b ≤ 0) => (show a + b ≤ a by grind)) _ hd)
  rw [← sp_add]
  refine sp_mono (fun S hS g => ?_) g
  unfold NL Wt E0
  rw [← Es_avg, ← Es_mul_left, ← Es_add, ← Es_add]
  refine Es_mono fun H => ?_
  have q0 := qn_nonneg (g H)
  have k : avg (fun a => om (PE P ((x, a) :: E)) [] S H) ≤ om (PE P E) [] S H + δ x.tag + dg t S H := by
    have i0 := ind_nonneg (t < S.length)
    by_cases e : t < S.length
    · refine avg_le fun a => ?_
      have := ind_le_one (PE P ((x, a) :: E) H (recd H (S.filter (· ∉ ([] : List Query)))))
      have := ind_nonneg (PE P E H (recd H (S.filter (· ∉ ([] : List Query)))))
      have := hδ x.tag
      simp only [om, dg, ind_true e]; grind
    · have f : S.filter (· ∉ ([] : List Query)) = S := List.filter_eq_self.2 (by simp)
      have keys : (recd H S).map (·.1) = S := by simp [recd, Function.comp_def]
      have := ghost_pt hP hδ hE (c := recd H S) (fun e he => (hT _ (hS.subset (mem_recd.1 he).1)).2)
        (by rw [keys]; exact hn.sublist hS) (by simp only [recd, List.length_map]; omega) ht H
      simp only [om, dg, f]; grind
  have := Rat.mul_le_mul_of_nonneg_right k q0
  rw [avg_mul_right]; grind

end Rc
end Faest
