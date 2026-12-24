import Model.PE.Main
/-! The check of a key generation passes on fitting shares, true openings and true sums. -/
namespace E2E.Hon.Ck
open Lean.Grind MM MM.Pg Fields Classical E2E.PE
attribute [local irreducible] keygen keygenShape

theorem prg' {R : Par} [Plain R] (c0 : List Common) : Prg R c0 := by
  have g := good_keygen realC
  have f := keygen_fits realC (R.zp c0)
  have e : R.rounds c0 = ((keygen realC).run (R.zp c0) 0 (cnt3 0 0 0)).1 := PE.rounds_eq R c0
  refine ⟨fun x hx => ?_, keygen_placed.1, ?_, fun x hx p hp cs => rfl, ?_⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    have := f.chain.reads (e ▸ hj)
    rw [(g.log _).1, keygen_counts.2.2.2] at this
    exact this
  · rw [e]; exact f.M_le
  · rw [e, lens_eq, ← (g.run (R.zp c0) 0).1]; simp [Function.comp_def]

attribute [local irreducible] Par.rounds Par.log Par.nsm Par.nP Par.nq Par.M2 Par.k

section
variable {F E : Type} [Field F] [Field E] (X : Ext F E) {pt : Id → F} {f : Nat} {G : List Id} {e : Id → List F} {T : Id → E} {v : E}
  (o : Nat) (hT : Fit (fun i => X.emb (pt i)) f G T v) (he : ∀ i ∈ G, ∀ k, k < X.dim → (e i).getD (o + k) 0 = X.coord (T i) k)
include hT he
theorem fit_at (k : Nat) (hk : k < X.dim) : Fit pt f G (fun i => (e i).getD (o + k) 0) (X.coord v k) :=
  ((X.fit_iff pt f G T v).1 hT k hk).congr fun i hi => he i hi k hk
theorem all_at {hi : Nat} (hh : hi = o + X.dim) : FitAll pt f G e o hi := fun n h1 h2 => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact (fit_at X o hT he k (by omega)).cons
theorem val_at (hG : Distinct pt G) (hl : f + 1 ≤ G.length) : eltAt X (valAt pt G e) o = v :=
  (X.ofCoords_congr fun k hk => ((fit_at X o hT he k hk).eq_interp hG hl).symm).trans (X.ofCoords_coord v)
end
theorem all_join {F : Type} [Field F] {pt : Id → F} {f : Nat} {G : List Id} {e : Id → List F} {a b c : Nat}
    (x : FitAll pt f G e a b) (y : FitAll pt f G e b c) : FitAll pt f G e a c := fun n h1 h2 =>
  if h : n < b then x n h1 h else y n (by omega) h2
theorem flat8 {α β : Type} (g : α → Nat → β) : ∀ (L : List α) (j : Nat) (e : α) (k : Nat), L[j]? = some e → k < 12 →
    (L.flatMap fun e => tab 12 (g e))[12 * j + k]? = some (g e k)
  | [], _, _, _, h, _ => by cases h
  | x :: L, 0, e, k, h, hk => by
    obtain rfl : x = e := by simpa using h
    rw [List.flatMap_cons, List.getElem?_append_left (by simp [tab]; omega)]
    simp [tab, hk]
  | x :: L, j + 1, e, k, h, hk => by
    rw [List.flatMap_cons, List.getElem?_append_right (by simp [tab]; omega)]
    have : 12 * (j + 1) + k - (tab 12 (g x)).length = 12 * j + k := by simp [tab]; omega
    rw [this]; exact flat8 g L j e k (by simpa using h) hk
theorem tab_get {α : Type} {n k : Nat} (g : Nat → α) (h : k < n) : (tab n g)[k]? = some (g k) := by simp [tab, h]
theorem pts1_at (R : Par) {e : Nat} (h0 : 0 < e) (h1 : e < 2 * 972 - 1) :
    R.pts1[R.layout.m1 e - 3]? = some e ∧ R.layout.m1 e - 3 < 2 * 972 - 2 := by
  have m : R.layout.m1 e = if e % 2 = 0 then 3 + (e / 2 - 1) else 3 + (972 - 1) + e / 2 := rfl
  have l : (tab 971 fun j => 2 * (j + 1)).length = 971 := Snd.tab_len _ _
  rw [m]; unfold Par.pts1
  split
  · rw [List.getElem?_append_left (by omega), tab_get _ (by omega)]
    exact ⟨congrArg some (by omega), by omega⟩
  · rw [List.getElem?_append_right (by omega), l, tab_get _ (by omega)]
    exact ⟨congrArg some (by omega), by omega⟩
theorem pts2_at (R : Par) {e : Nat} (h0 : e ≠ 1) (h1 : e ≤ 2 * R.M2) : R.pts2[e - 1]? = some e := by
  unfold Par.pts2
  by_cases z : e = 0
  · subst z; rfl
  · obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 := ⟨e - 2, by omega⟩
    rw [show n + 2 - 1 = n + 1 by omega, List.getElem?_cons_succ, tab_get _ (by omega)]

structure Data (R : Par) (c0 : List Common) (s : Id → Val → FP) (u : Id → Val → Fq) (a : Val → FP) (b : Val → Fq) : Prop where
  len : c0.length = R.k + 6
  fP : ∀ v, InP R v → Fit ptP R.f R.D (s · v) (a v)
  oP : ∀ n, n < R.nP + 12 → Fit ptP R.f R.S (s · (.inr n)) (a (.inr n))
  zP : ∀ v, ¬ InP R v → a v = 0
  fQ : ∀ n, n < 32 → Cons ptQ R.f R.D (u · (.inl n))
  oQ : ∀ n, n < R.nq + 32 → Fit ptQ R.f R.S (u · (.inr n)) (b (.inr n))
  rel : TrueOn R c0 a
  entD : ∀ c, c ≤ 2 → ∀ i ∈ R.D, (c0.getD (R.k + 2 * c) .nil).ents i = entOf R i (c0.take (R.k + 2 * c)) (s i) (u i)
  entS : ∀ i ∈ R.S, (c0.getD (R.k + 5) .nil).ents i = entOf R i (c0.take (R.k + 5)) (s i) (u i)
  sum : ∀ r, r = R.k + 1 ∨ r = R.k + 3 → ∀ n T, n < (R.sumLen r).1 → (forms R (c0.take r))[n]? = some T → ∃ p : Id → Id → FP,
    (c0.getD r .nil).sum.p.getD n 0 = lsum R.D fun i => lag ptP R.D i 0 * T (s i) + pad Fin.val R.D p i

section
variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) {c0 : List Common} {s : Id → Val → FP} {u : Id → Val → Fq}
  {a : Val → FP} {b : Val → Fq} (D : Data R c0 s u a b)
/-- The shares, cut to the places in use. -/
noncomputable def cut (R : Par) (s : Id → Val → FP) (v : Val) (i : Id) : FP := if InP R v then s i v else 0
include D
theorem Data.cut_fit (v : Val) : Fit ptP R.f R.D (cut R s v) (a v) := by
  by_cases c : InP R v
  · exact (D.fP v c).congr fun i _ => if_pos c
  · rw [D.zP v c]; exact (Fit.const _ _ _ 0).congr fun i _ => if_neg c
omit D in
theorem cut_agree (i : Id) : Layout.Agree R.layout (R.log (c0.take R.k)) (s i) (fun v => cut R s v i) ∧
    ∀ n, R.layout.elt n (s i) = R.layout.elt n fun v => cut R s v i :=
  agree_in (prg' c0) fun _ hv => (if_pos hv).symm
theorem Data.take_len {r : Nat} (hr : r ≤ R.k + 6) : (c0.take r).length = r := by rw [List.length_take, D.len]; omega
include h hk
theorem Data.sum_at {r : Nat} (hr : r = R.k + 1 ∨ r = R.k + 3) {L : List Nat} {g : Nat → (Val → FP) → EP}
    (hf : forms R (c0.take r) = L.flatMap fun e => tab 12 fun k s => XP.coord (g e s) k) {j e : Nat} (hj : L[j]? = some e)
    (hl : 12 * j + 12 ≤ (R.sumLen r).1) (fit : Fit (fun i => XP.emb (ptP i)) (R.f + R.f) R.D (fun i => g e (s i)) (g e a)) :
    eltAt XP ((c0.getD r .nil).sum.p.getD · 0) (12 * j) = g e a := by
  refine (XP.ofCoords_congr fun k hk' => ?_).trans (XP.ofCoords_coord _)
  have k8 : k < 12 := dimP ▸ hk'
  obtain ⟨p, hp⟩ := D.sum r hr (12 * j + k) _ (by omega) (by rw [hf]; exact flat8 (fun e k s => XP.coord (g e s) k) L j e k hj k8)
  refine hp.trans ?_
  exact sum_true (distinct_sub h Snd.hpP (D_nodup h) (D_sub h)) (by have := D_len h; omega) ((XP.fit_iff _ _ _ _ _).1 fit k hk') _ _
theorem Data.s2_true {e : Nat} (h0 : 0 < e) (h1 : e < 2 * 972 - 1) :
    R.s2 c0 e = R.layout.term1 (R.log (c0.take R.k)) (R.coinAt c0 R.k) e a := by
  have z := k_range (R := R)
  obtain ⟨p1, p2⟩ := pts1_at R h0 h1
  refine D.sum_at h hk (.inl rfl) (g := fun e s => R.layout.term1 (R.log (c0.take R.k)) (R.coinAt c0 R.k) e s) ?_ p1 ?_ ?_
  · unfold forms
    rw [D.take_len (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, take_take_k (by omega), coinAt_take (by omega)]
  · unfold Par.sumLen
    rw [if_neg hk, if_neg (npk R), if_neg (by omega), if_pos rfl]
    show _ ≤ 12 * (2 * 972 - 2)
    omega
  · exact (Layout.fit_term1 (L := R.layout) D.cut_fit _ _ e).congr fun i _ => (cut_agree i).1.term1 _ e
theorem Data.s4_true {e : Nat} (h0 : e ≠ 1) (h1 : e ≤ 2 * R.M2) :
    R.s4 c0 e = R.layout.term2 (R.log (c0.take R.k)) (R.coinAt c0 R.k) (R.coinAt c0 (R.k + 2)) e a := by
  have z := k_range (R := R)
  have m := (size_facts h).2.1
  refine D.sum_at h hk (.inr rfl) (g := fun e s => R.layout.term2 (R.log (c0.take R.k)) (R.coinAt c0 R.k) (R.coinAt c0 (R.k + 2)) e s)
    ?_ (pts2_at R h0 h1) ?_ ?_
  · unfold forms
    rw [D.take_len (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, take_take_k (by omega),
      coinAt_take (by omega), coinAt_take (by omega)]
  · unfold Par.sumLen
    rw [if_neg hk, if_neg (npk R), if_neg (by omega), if_neg (by omega), if_pos rfl]
    show _ ≤ 24 * R.M2
    omega
  · exact (Layout.fit_term2 (L := R.layout) D.cut_fit _ _ _ e).congr fun i _ => (cut_agree i).1.term2 (layout_ok h) _ _ e
theorem Data.prod : (chkOf R c0).x a * (chkOf R c0).y a = (chkOf R c0).z a := by
  refine Layout.complete_val (L := R.layout) (layout_ok h) (R.log (c0.take R.k)) ?_ a (fun t ht => ?_) _ _ _ _ _
    (fun e h0 h1 => D.s2_true h hk h0 h1) fun e h0 h1 => D.s4_true h hk h0 h1
  · rw [log_take]; exact toLog_takes _ _ rfl rfl (prg' c0).M_le
  · rw [trueOn_log D.rel ht, log_take]; rfl
theorem Data.coin {c : Nat} (hc : c ≤ 2) : FitAll ptP R.f R.D (fun i => ((c0.getD (R.k + 2 * c) .nil).ents i).p) 0 12 := by
  have z := k_range (R := R)
  refine all_at XP 0 ((Layout.fit_elt (L := R.layout) D.cut_fit c).congr (sh' := fun i => R.layout.elt c (s i))
    fun i _ => (cut_agree (c0 := c0) i).2 c) (fun i hi k hk' => ?_) (by rw [dimP])
  rw [D.entD c hc i hi, Nat.zero_add]; unfold entOf
  rw [D.take_len (by omega), if_neg (by omega), if_neg (fun x => x hi)]
  have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rw [if_pos (by omega)]; exact Snd.coords_getD _ _ hk'
  · rw [if_neg (by omega), if_pos (by omega)]; exact Snd.coords_getD _ _ hk'
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; exact Snd.coords_getD _ _ hk'
theorem Data.coinQ : FitAll ptQ R.f R.D (fun i => ((c0.getD R.k .nil).ents i).q) 0 32 := fun n _ hn => by
  have z := k_range (R := R)
  refine (D.fQ n hn).congr fun i hi => ?_
  have := D.entD 0 (by omega) i hi
  rw [Nat.mul_zero, Nat.add_zero] at this
  dsimp only
  rw [this]; unfold entOf
  rw [D.take_len (by omega), if_neg (by omega), if_neg (fun x => x hi), if_pos rfl]
  exact Snd.tab_getD _ _ hn
theorem Data.chalIx : let eP := fun i => ((c0.getD (R.k + 5) .nil).ents i).p
    FitAll ptP R.f R.S eP 0 12 ∧ FitAll ptQ R.f R.S (fun i => ((c0.getD (R.k + 5) .nil).ents i).q) 0 32 ∧ FitAll ptP R.f R.D eP 12 60 ∧
    eltAt XP (valAt ptP R.D eP) 12 * eltAt XP (valAt ptP R.D eP) 24 = eltAt XP (valAt ptP R.D eP) 36 := by
  intro eP
  have dD : Distinct ptP R.D := distinct_sub h Snd.hpP (D_nodup h) (D_sub h)
  have lD : R.f + 1 ≤ R.D.length := by have := D_len h; omega
  have dim : XP.dim = 12 := dimP
  have dq : XQ.dim = 32 := dimQ
  have cl : ∀ x, (coords XP x).length = 12 := fun x => (Snd.tab_len _ _).trans dim
  generalize hK : chkOf R c0 = K
  have en : ∀ i ∈ R.S, (c0.getD (R.k + 5) .nil).ents i = ⟨coords XP (K.co (s i)) ++ if i ∈ R.D then coords XP (K.x (s i)) ++
      coords XP (K.y (s i)) ++ coords XP (K.z (s i)) ++ coords XP (K.cw (s i)) else [], coords XQ (combQ R c0 (u i))⟩ := fun i hi => by
    rw [D.entS i hi]; unfold entOf
    rw [D.take_len (by omega), if_pos rfl, gate_eq (by omega), hK]
  have eD : ∀ i ∈ R.D, eP i = coords XP (K.co (s i)) ++ (coords XP (K.x (s i)) ++ (coords XP (K.y (s i)) ++
      (coords XP (K.z (s i)) ++ coords XP (K.cw (s i))))) := fun i hi => by
    simp only [eP, en i (D_sub h hi), hi, if_true, List.append_assoc]
  have fo : Fit (fun i => XP.emb (ptP i)) R.f R.S (fun i => K.co (s i)) (K.co a) := by
    subst hK
    exact fit_comb XP _ _ _ _ (sh := fun v i => s i v) (fun k hk' => D.oP _ (by omega)) fun t ht => D.oP t (Nat.lt_add_right 12 ht)
  have fq : Fit (fun i => XQ.emb (ptQ i)) R.f R.S (fun i => combQ R c0 (u i)) (combQ R c0 b) :=
    fit_comb XQ _ _ _ _ (sh := fun v i => u i v) (fun k hk' => D.oQ _ (by omega)) fun t ht => D.oQ t (Nat.lt_add_right 32 ht)
  have fw : Fit (fun i => XP.emb (ptP i)) R.f R.D (fun i => K.cw (s i)) (K.cw a) := by
    subst hK
    exact fit_comb XP _ _ _ _ (sh := fun v i => s i v) (fun k _ => D.fP _ (el_in _ k).1)
      fun t ht => D.fP (.inl t) (Nat.lt_of_lt_of_le ht (Nat.sub_le _ _))
  have fx : Fit (fun i => XP.emb (ptP i)) R.f R.D (fun i => K.x (s i)) (K.x a) := by
    subst hK
    exact (Layout.fit_X2 (L := R.layout) D.cut_fit _ _ _ _).congr fun i _ => congrFun ((cut_agree i).1.X2 (layout_ok h) _ _) _
  have fy : Fit (fun i => XP.emb (ptP i)) R.f R.D (fun i => K.y (s i)) (K.y a) := by
    subst hK
    exact (Layout.fit_Y2 (L := R.layout) D.cut_fit _ _ _).congr fun i _ => congrFun ((cut_agree i).1.Y2 (layout_ok h) _) _
  have fz : Fit (fun i => XP.emb (ptP i)) R.f R.D (fun i => K.z (s i)) (K.z a) := by
    subst hK
    exact (Layout.fit_z2 (L := R.layout) D.cut_fit _ _ _ _ _ _).congr fun i _ => (cut_agree i).1.z2 _ _ _ _ _
  have gx : ∀ i ∈ R.D, ∀ k, k < XP.dim → (eP i).getD (12 + k) 0 = XP.coord (K.x (s i)) k := fun i hi k hk' => by
    rw [eD i hi, Snd.getD_right _ _ _ (cl _), Snd.getD_left _ _ _ (by rw [cl]; omega), Snd.coords_getD _ _ hk']
  have gy : ∀ i ∈ R.D, ∀ k, k < XP.dim → (eP i).getD (24 + k) 0 = XP.coord (K.y (s i)) k := fun i hi k hk' => by
    rw [eD i hi, show 24 + k = 12 + (12 + k) by omega, Snd.getD_right _ _ _ (cl _), Snd.getD_right _ _ _ (cl _),
      Snd.getD_left _ _ _ (by rw [cl]; omega), Snd.coords_getD _ _ hk']
  have gz : ∀ i ∈ R.D, ∀ k, k < XP.dim → (eP i).getD (36 + k) 0 = XP.coord (K.z (s i)) k := fun i hi k hk' => by
    rw [eD i hi, show 36 + k = 12 + (12 + (12 + k)) by omega, Snd.getD_right _ _ _ (cl _), Snd.getD_right _ _ _ (cl _),
      Snd.getD_right _ _ _ (cl _), Snd.getD_left _ _ _ (by rw [cl]; omega), Snd.coords_getD _ _ hk']
  have gw : ∀ i ∈ R.D, ∀ k, k < XP.dim → (eP i).getD (48 + k) 0 = XP.coord (K.cw (s i)) k := fun i hi k hk' => by
    rw [eD i hi, show 48 + k = 12 + (12 + (12 + (12 + k))) by omega, Snd.getD_right _ _ _ (cl _), Snd.getD_right _ _ _ (cl _),
      Snd.getD_right _ _ _ (cl _), Snd.getD_right _ _ _ (cl _), Snd.coords_getD _ _ hk']
  refine ⟨all_at XP 0 fo (fun i hi k hk' => ?_) (by omega), all_at XQ 0 fq (fun i hi k hk' => ?_) (by omega),
    all_join (all_join (all_at XP 12 fx gx (hi := 24) (by omega)) (all_at XP 24 fy gy (hi := 36) (by omega)))
      (all_join (all_at XP 36 fz gz (hi := 48) (by omega)) (all_at XP 48 fw gw (by omega))), ?_⟩
  · simp only [eP, en i hi]
    rw [Nat.zero_add, Snd.getD_left _ _ _ (by rw [cl]; omega), Snd.coords_getD _ _ hk']
  · simp only [en i hi]
    rw [Nat.zero_add, Snd.coords_getD _ _ hk']
  · rw [val_at XP 12 fx gx dD lD, val_at XP 24 fy gy dD lD, val_at XP 36 fz gz dD lD, ← hK]
    exact D.prod h hk
theorem Data.test (hc : ∀ j, 1 ≤ j → j ≤ R.M2 → R.coinAt c0 (R.k + 4) ≠ R.layout.q2 j) {r : Nat} (h1 : R.k ≤ r) (h2 : r < R.k + 6) :
    R.testKB (c0.take r) (c0.getD r .nil) := by
  have z := k_range (R := R)
  unfold Par.testKB
  simp only [D.take_len (Nat.le_of_lt h2)]
  refine ⟨fun e => by omega, fun _ e => by omega, fun _ e => by omega, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e
  · exact ⟨D.coin h hk (c := 0) (by omega), D.coinQ h hk⟩
  · exact D.coin h hk (c := 1) (by omega)
  · exact ⟨D.coin h hk (c := 2) (by omega), hc⟩
  · exact D.chalIx h hk
end
end E2E.Hon.Ck
