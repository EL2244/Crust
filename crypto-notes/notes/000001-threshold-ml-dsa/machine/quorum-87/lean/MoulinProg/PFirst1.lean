import MoulinProg.PFill
import MoulinProg.PPoly
import MoulinProg.PMask
/-! The packed batch: one deal, and facts for round 2. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem pdeal_spec {p : Nat} [FermatPrime p] (hp : Md p) {o : Ops} (hO : Tied O o) {R : Par} {i : Place} {hd sx ks z : Vec} (hh : Params R i hd)
    (hn : R.places.Nodup) (hl : R.places.length ≤ 128) (h128 : ∀ j ∈ R.places, j.val < 128) (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40)
    (hk : ks.size = 85672) (bk : Bnd ks 256) {v ow wd : Nat} (sz : z.size = 64) (z50 : rd z 50 = v) (z47 : rd z 47 = ow)
    (z5 : rd z 5 = R.places.idxOf i) (z0 : rd z 0 = R.places.length) (z9 : rd z 9 = wd) {l : E2E.Lab} {st : Place → Place → Nat → Zp p}
    (hs : ∀ j ∈ R.places, j ≠ i → Src o (rkAt ks j) (.strm l i j (decide (p = 8380417))) (st i j) ∧
      Src o (rkAt ks j) (.strm l j i (decide (p = 8380417))) (st j i))
    {n dg cnt tg ne lim f a base gap ws : Nat} {old : Nat → Zp p} (h1 : n ≤ R.places.length) (h2 : dg + 2 ≤ n) (h3 : dg ≤ 63)
    (h4 : Index.cdiv cnt wd ≤ 2 ^ 21) (h5 : lim ≤ Index.cdiv cnt wd) (h6 : n - dg + ne ≤ 128) (h7 : ne ≤ 63) (h8 : ow + 8 * Index.cdiv cnt wd ≤ tg)
    (h9 : tg + 8 * (ne * lim) ≤ v) (h10 : v + 8 * (Index.cdiv cnt wd * R.places.length) ≤ f)
    (h11 : f + 8 * (Index.cdiv cnt wd * (n - dg - 1)) ≤ sx.size) (hw : ws = 8 ∨ ws = 4 ∧ p = 8380417) (h12 : 0 < wd) (h13 : wd ≤ 128)
    (h14 : cnt < 2 ^ 24) (h15 : base ≤ cnt) (ha : Wd ws sx a (cnt + gap) old) (h16 : a + ws * (cnt + gap) ≤ ow) :
    j_pdeal.Does O [labByte l, n, dg, Index.cdiv cnt wd, cnt, tg, ne, lim, f, a, base, gap, ws, p] [sx, hd, ks, z] fun r out =>
      r = (corrs (ptZ p) (R.places.take n) dg wd cnt st i).length ∧ r ≤ Index.cdiv cnt wd * (n - dg - 1) ∧
      But (fun x => Ico a (a + ws * (cnt + gap)) x ∨ Ico ow (ow + 8 * Index.cdiv cnt wd) x ∨ Ico tg (tg + 8 * (ne * lim)) x ∨
        Ico v (v + 8 * (Index.cdiv cnt wd * R.places.length)) x ∨ Ico f (f + 8 * r) x) sx (out 0) ∧
      Wd 8 (out 0) f r ((corrs (ptZ p) (R.places.take n) dg wd cnt st i).getD · 0) ∧
      Wd 8 (out 0) tg (ne * lim) (fun x => dpoly (R.places.take n) dg st i (x / ne) (nat (Index.sl (x % ne)))) ∧
      (R.places.idxOf i < n → ∃ new : Nat → Zp p, Wd ws (out 0) a (cnt + gap) new ∧ (∀ x, base ≤ x → x < base + gap → new x = old x) ∧
        ∀ k, k < cnt → new (spot base gap k) = pshare (ptZ p) R.places (R.places.take n) dg wd cnt st [] i k) := by
  have m1 : Index.cdiv cnt wd * n ≤ Index.cdiv cnt wd * R.places.length := Nat.mul_le_mul_left _ h1
  have m2 := corrs_le (wd := wd) (cnt := cnt) (i := i) (hn.sublist (List.take_sublist n _)) (by rw [List.length_take]; omega) st (dg := dg)
  rw [List.length_take, Nat.min_eq_left h1] at m2
  have sh := hh.size
  vc_start
  vc_call args (pfill_spec O hp hh hn hl bs ss hO (out := true) (st := st i) (v := v) (n := n) (nd := Index.cdiv cnt wd) (l := l) hk bk h1 h4
    (by omega) fun j hj e => (hs j (List.mem_of_mem_take hj) e).1) (by (try simp only [z50]) <;> rfl)
  obtain ⟨b1, w1⟩ := h_j_pfill
  have s1 := b1.size
  vc_call args (ppoly_spec O hp hh hn hl h128 b1.bnd (by omega) (st := st) h1 h2 h3 h4 h5 h6 h7 w1 h8 h9) (by (try simp only [z50, z47]) <;> rfl)
  obtain ⟨b2, ⟨g, w2, hg⟩, w3, w4⟩ := h_j_ppoly
  have s2 := b2.size
  vc_call args (pcorr_spec O hp hn hl b2.bnd (by omega) (f := f) hh.me h1 h2 h4 w2 hg (by omega) (by omega)) (by (try simp only [z50, z5]) <;> rfl)
  obtain ⟨e3, b3, w5⟩ := h_j_pcorr
  have s3 := b3.size
  have B3 := but_trans (but_trans b1 b2 (q'' := fun x => Ico ow (ow + 8 * Index.cdiv cnt wd) x ∨ Ico tg (tg + 8 * (ne * lim)) x ∨
    Ico v (v + 8 * (Index.cdiv cnt wd * R.places.length)) x) fun x h => by simp only [Ico] at h ⊢; omega) b3 (fun x h => h)
  have w4' := wd_but w4 b3 fun x a b => by simp only [Ico]; omega
  have w3' := wd_but w3 b3 fun x a b => by simp only [Ico]; omega
  have ha' := wd_but ha B3 fun x a b => by simp only [Ico]; omega
  vc_split
  · vc_call args (pfill_spec O hp hh hn hl b3.bnd (by omega) hO (out := false) (st := fun j => st j i) (v := v) (n := R.places.length)
      (nd := Index.cdiv cnt wd) (l := l) hk bk (Nat.le_refl _) h4 (by omega) fun j hj e => (hs j (List.mem_of_mem_take hj) e).2)
      (by (try simp only [z50, z0]) <;> rfl)
    obtain ⟨b4, w6⟩ := h_j_pfill
    have s4 := b4.size
    vc_call args (pext_spec O hp hh hn hl b4.bnd (by omega) hw h12 h13 h14 h15 h128 w6 (wd_but w3' b4 fun x a b => by simp only [Ico]; omega)
      (wd_but ha' b4 fun x a b => by simp only [Ico]; omega) h16 (by omega)) (by (try simp only [z50, z47, z0, z9]) <;> rfl)
    obtain ⟨b5, new, w7, n1, n2⟩ := h_j_pext
    vc
    refine ⟨e3, by omega, but_trans (but_trans B3 b4 fun x h => h) b5 fun x h => by simp only [Ico] at h ⊢; omega,
      wd_but (wd_but w5 b4 fun x a b => by simp only [Ico]; omega) b5 fun x a b => by simp only [Ico]; omega,
      wd_but (wd_but w4' b4 fun x a b => by simp only [Ico]; omega) b5 fun x a b => by simp only [Ico]; omega,
      fun _ => ⟨new, w7, n1, fun k hk => ?_⟩⟩
    rw [n2 k hk, pshare_eq hn hh.me, List.getD_nil, ite_self, Lean.Grind.AddCommMonoid.add_zero]
    refine lsum_congr fun t ht => ?_
    have ht := List.mem_range.1 ht
    rw [Index.divmod_div _ ht, Index.divmod_mod _ ht]
    split <;> rfl
  · vc
    exact ⟨e3, by omega, but_mono B3 fun x h => by simp only [Ico] at h ⊢; omega, w5, w4', fun h => by omega⟩

theorem bzero48 (a : Vec) (h : a.size = 64) : Code.bzero.Does O [] [a] fun _ out => (out 0).toList = List.replicate 64 0 ∧ Bnd (out 0) 256 :=
  (Code.bzero.spec O a).mono fun _ _ e => by rw [e, h]; exact ⟨toList_zeros, Bnd.zeros (by decide)⟩
theorem spot_fill {α : Type} {new u : Nat → α} {base gap cnt : Nat} (h : base ≤ cnt) (h1 : ∀ x, base ≤ x → x < base + gap → new x = u x)
    (h2 : ∀ k, k < cnt → new (spot base gap k) = u (spot base gap k)) (x : Nat) (hx : x < cnt + gap) : new x = u x := by
  by_cases c : x < base
  · have := h2 x (by omega); rwa [spot, if_pos c] at this
  · by_cases c' : x < base + gap
    · exact h1 x (by omega) c'
    · have := h2 (x - gap) (by omega); rwa [spot, if_neg (by omega), show x - gap + gap = x by omega] at this
theorem mix_congr {n e : Nat} {c0 : FP} {a b : Nat → FP} (h : ∀ k, k < 2 ^ n ∨ k = e → a k = b k) : Packed.mix n c0 a e = Packed.mix n c0 b e := by
  unfold Packed.mix
  rw [lsum_congr (g := fun k => Packed.had n e k * b k) fun k hk => by rw [h k (.inl (List.mem_range.1 hk))], h e (.inr rfl)]
theorem wd_app {p : Nat} [FermatPrime p] {a : Vec} {o : Nat} {l l' : List (Zp p)} (h : Wd 8 a o l.length (l.getD · 0))
    (h' : Wd 8 a (o + 8 * l.length) l'.length (l'.getD · 0)) : Wd 8 a o (l ++ l').length ((l ++ l').getD · 0) := by
  rw [List.length_append]
  refine Wd.join (h.congr fun k hk => ?_) (h'.congr fun k _ => ?_)
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
theorem tab_getD {α : Type} (l : List α) (d : α) : tab l.length (l.getD · d) = l :=
  List.ext_getElem (by simp [tab]) fun k h1 h2 => by simp [tab, List.getD_eq_getElem?_getD, h2]
theorem getD_tab {α : Type} {n k : Nat} (f : Nat → α) (d : α) (h : k < n) : (tab n f).getD k d = f k := by
  simp [tab, List.getD_eq_getElem?_getD, h]
theorem cdiv_mul {a b : Nat} (h : 0 < a) : Index.cdiv (a * b) a = b := by
  unfold Index.cdiv
  rw [show a * b + a - 1 = a * b + (a - 1) by omega, Index.divmod_div _ (by omega)]
theorem plain_give (g : E2E.Vec) : plain (({ give := g } : Msg), []) [] = List.replicate 64 0 ++ (encP g.p ++ encQ g.q) := by
  have e : ids.flatMap (fun _ => body E2E.Vec.nil ++ body E2E.Vec.nil) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  show List.replicate 64 0 ++ [] ++ ([] ++ [] ++ [] ++ body g ++ ids.flatMap (fun _ => body E2E.Vec.nil ++ body E2E.Vec.nil) ++ []) = _
  rw [e]; simp [body]
/-- The order of the arrays of the deal. -/
theorem lay_first {T : Task} {e me : Nat} {z : Vec} (D : Dims T e me z) :
    e + 8 * (T.n0 + (nS T - base T)) = xB T e ∧ xB T e + 8 * (T.n1 + (nW T - baseW T)) = xQ T e ∧ xQ T e + 4 * (T.n2 + 0) ≤ xZ T e ∧
    xZ T e + 8 * (T.wd * nD T + 0) ≤ xX T e ∧
    (xX T e + 8 * Index.cdiv T.n0 T.wd ≤ xT T e ∧ xX T e + 8 * Index.cdiv T.n1 T.wd ≤ xT T e ∧ xX T e + 8 * Index.cdiv T.n2 T.wd ≤ xT T e ∧
      xX T e + 8 * nD T ≤ xT T e) ∧
    (xT T e + 8 * (T.κ * T.nmx) + 8 * (1 * (T.κ * T.nun)) = xV T e ∧ xT T e + 8 * (T.κ * (T.nmx + T.nun)) = xV T e) ∧
    (xV T e + 8 * (Index.cdiv T.n0 T.wd * T.m) ≤ xF T e ∧ xV T e + 8 * (Index.cdiv T.n1 T.wd * T.m) ≤ xF T e ∧
      xV T e + 8 * (Index.cdiv T.n2 T.wd * T.m) ≤ xF T e ∧ xV T e + 8 * (nD T * T.m) ≤ xF T e) ∧
    xF T e + 8 * (Index.cdiv T.n0 T.wd * (T.m - T.fb - 1)) + 8 * (Index.cdiv T.n1 T.wd * (T.w - T.f - 1)) + 8 * (nD T * (T.κ - 1)) = xG T e ∧
    xG T e + 8 * (Index.cdiv T.n2 T.wd * (T.w - T.f - 1)) ≤ top T e ∧
    (Index.cdiv T.n0 T.wd ≤ 2 ^ 21 ∧ Index.cdiv T.n1 T.wd ≤ 2 ^ 21 ∧ Index.cdiv T.n2 T.wd ≤ 2 ^ 21 ∧ nD T ≤ 2 ^ 21) ∧
    (T.n0 < 2 ^ 24 ∧ T.n1 < 2 ^ 24 ∧ T.n2 < 2 ^ 24 ∧ T.wd * nD T < 2 ^ 24 ∧ base T ≤ T.n0 ∧ baseW T ≤ T.n1 ∧ base T ≤ nS T ∧ baseW T ≤ nW T) ∧
    6 * (Index.cdiv T.n0 T.wd * (T.m - T.fb - 1) + Index.cdiv T.n1 T.wd * (T.w - T.f - 1) + nD T * (T.κ - 1)) +
      3 * (Index.cdiv T.n2 T.wd * (T.w - T.f - 1)) ≤ mx T ∧ T.c * (T.nmx / T.c) = T.nmx := by
  obtain ⟨v1, v2, v3, v4, -, -, -, -, v5, v6, v7, -⟩ := D.vals
  obtain ⟨-, -, -, -, -, -, -, -, -, k1, -, -, k2, k3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k4, k5, k6, k7, -⟩ := D.le
  have a : Index.cdiv T.n0 T.wd ≤ nV T ∧ Index.cdiv T.n1 T.wd ≤ nV T ∧ Index.cdiv T.n2 T.wd ≤ nV T ∧ nD T ≤ nV T := by
    unfold nV a0 a1 a2; omega
  have b0 := Nat.mul_le_mul_right T.m a.1
  have b1 := Nat.mul_le_mul_right T.m a.2.1
  have b2 := Nat.mul_le_mul_right T.m a.2.2.1
  have b3 := Nat.mul_le_mul_right T.m a.2.2.2
  have c := Nat.mul_add T.κ T.nmx T.nun
  have x1 : xB T e = e + 8 * (nS T + 12) := rfl
  have x2 : xQ T e = xB T e + 8 * (nW T + 12) := rfl
  have x3 : xZ T e = xQ T e + 8 * T.n2 := rfl
  have x4 : xX T e = xZ T e + 8 * (T.wd * nD T) + 30720 * T.Kc := rfl
  have x5 : xT T e = xX T e + 8 * nV T := rfl
  have x6 : xV T e = xT T e + 8 * (T.κ * (T.nmx + T.nun)) := rfl
  have x7 : xF T e = xV T e + 8 * (nV T * T.m) := rfl
  have x8 : xG T e = xF T e + 8 * nF T := rfl
  have x9 : xG T e + 8 * nG T ≤ top T e := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have y1 : nF T = Index.cdiv T.n0 T.wd * (T.m - T.fb - 1) + Index.cdiv T.n1 T.wd * (T.w - T.f - 1) + nD T * (T.κ - 1) := rfl
  have y2 : nG T = Index.cdiv T.n2 T.wd * (T.w - T.f - 1) := rfl
  have y3 : 6 * nF T + 3 * nG T ≤ mx T :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left ..)) (Nat.mul_le_mul_left _ (Nat.le_max_left ..))
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  unfold Task.nmx
  rw [Nat.mul_div_cancel_left _ T.c_pos]
end Threshold.JPf.Pk
