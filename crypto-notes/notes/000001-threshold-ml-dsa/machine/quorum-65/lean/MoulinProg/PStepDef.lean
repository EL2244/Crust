import MoulinProg.PStepDef1
/-! The packed batch: the text of a message, and the parts of the state. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {o : Ops} {R : Par} {i : Place} {v : View} {key : E2E.Vec} {tr : List Reply} {x : Reply} {px sx res hd ks inp ix z : Vec}
/-- The message of rounds 3 to 11. -/
noncomputable def sumOf' (R : Par) (v : View) (i : Place) (tr : List Reply) : E2E.Vec :=
  if tr.length = 5 ∧ i ∈ R.D then ⟨addPad v.s.p (.show 7) R.D i (tab (648 * R.task.K) fun t =>
    R.wt ptP i * ((R.lay (tr.map (·.com))).C.uval t (fun n _ => R.onW v i tr n) 0 - R.onW v i tr (oU R.task + t))), []⟩ else .nil
noncomputable def tellOf (R : Par) (v : View) (i : Place) (tr : List Reply) : E2E.Vec :=
  if tr.length = 1 ∧ i ∈ R.D then ⟨[], tab (2816 * R.task.Kc) fun n =>
    R.rounded v i (R.xsP v i tr) n - R.wt ptQ i * R.onQ v i tr n + padAt v.s.q .round R.D i n⟩
  else if tr.length = 2 ∧ i ∈ R.S then ⟨tab 40 (R.rowP (tr.map (·.com)) fun n => ((rowL.lam (n % 2816) : Int) : FP) * R.onW v i tr (R.xAt n)),
    tab 40 (R.rowP (tr.map (·.com)) (R.onQ v i tr))⟩ else .nil
theorem send_mid (hp : R.pk) (h1 : 1 ≤ tr.length) (h9 : tr.length ≤ 9) : R.send v key i tr =
    { give := ⟨R.gives v i tr, []⟩, sum := sumOf' R v i tr, tell := tellOf R v i tr
      seeds := if tr.length = 2 ∧ i ∈ R.D then (R.pDraw (tr.map (·.com))).1.map v.blk else [] } := by
  rw [Par.send, if_neg (by rw [hp.1]; decide), if_pos hp]
  unfold Par.sendP
  simp only []
  rw [if_neg (by omega), if_pos h9]
  rfl
theorem wrote_of {a b c : E2E.Vec} {keys : List Bytes} {x mx n : Nat} (h0 : Has sx (word hd 288 + x) (List.replicate 64 0 ++ keys.flatten ++ body a ++ body b ++ body c))
    (hn : n = 64 + keys.flatten.length + (body a).length + (body b).length + (body c).length) (hm : n ≤ mx + 4096)
    (hr : res.size = 4 ∧ rd res 1 = n ∧ rd res 2 = 0 ∧ rd res 3 = 0) : Wrote { sum := a, tell := b, give := c } keys x mx hd sx res := by
  have e : (plain ({ sum := a, tell := b, give := c }, []) keys).length = n := by
    rw [text_eq, hn]; simp only [List.length_append, List.length_replicate]
  exact ⟨text_eq a b c keys ▸ h0, ⟨⟨Nat.zero_le _, rfl⟩, Nat.zero_le _⟩, ⟨hr.1, e ▸ hr.2.1, hr.2.2⟩, e ▸ hm⟩
theorem pdone_spec (O : Oracle) {res : Vec} {n : Nat} (h : res.size = 4) : j_pdone.Does O [n] [res] fun _ out =>
    (out 0).size = 4 ∧ rd (out 0) 1 = n ∧ rd (out 0) 2 = 0 ∧ rd (out 0) 3 = 0 := by
  vc_start; vc
  simp [rd_wr, h]
theorem spot_ext {p : Nat} [FermatPrime p] {ws o cnt base gap : Nat} {a : Vec} {f g : Nat → Zp p} (h : Wd ws a o (cnt + gap) f) (hb : base ≤ cnt)
    (h1 : ∀ x, base ≤ x → x < base + gap → f x = g x) (h2 : ∀ n, n < cnt → f (spot base gap n) = g (spot base gap n)) : Wd ws a o (cnt + gap) g :=
  h.congr fun x hx => by
    by_cases c : x < base
    · have := h2 x (by omega); rwa [spot, if_pos c] at this
    · by_cases d : x < base + gap
      · exact h1 x (by omega) d
      · have := h2 (x - gap) (by omega); rwa [spot, if_neg (by omega), show x - gap + gap = x by omega] at this
theorem length_encP (l : List FP) : (encP l).length = lenP l.length := by rw [← encZ_P, length_encZ, lenZ_P]
theorem length_encQ (l : List Fq) : (encQ l).length = 3 * l.length := by rw [← encZ_Q, length_encZ, lenZ_Q]
theorem body_P (l : List FP) : body ⟨l, []⟩ = encP l := List.append_nil _
theorem lenP_le (n : Nat) : lenP n ≤ 6 * n := by unfold lenP; omega
theorem length_tab {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]
theorem has_zeros {a : Vec} {o : Nat} (h : o + 64 ≤ a.size) : Has (splice a o (Lang.zeros 64)) o (List.replicate 64 0) :=
  Has.splice (a := a) (b := Lang.zeros 64) (by rwa [size_zeros])
theorem but_only {a b : Vec} {l : List (Nat × Nat)} (h : b.size = a.size ∧ Bnd b 256 ∧ ∀ n, (∀ r ∈ l, n < r.1 ∨ r.2 ≤ n) → rd b n = rd a n) :
    But (fun n => ∃ r ∈ l, Ico r.1 r.2 n) a b :=
  ⟨h.1, h.2.1, fun n hn => h.2.2 n fun r hr => Classical.byContradiction fun c => hn ⟨r, hr, by unfold Ico; omega⟩⟩
theorem Early.but {s : Strm} {sx' : Vec} {q} (hp : R.pk) (hR : R.Ok) (h : Early R i s tr px sx) (hb : But q sx sx')
    (hq : ∀ n, eOf R ≤ n → n < xC R.task (eOf R) → ¬ q n) : Early R i s tr px sx' :=
  h.keep hp hR rfl hb.size (fun _ _ => rfl) fun n a b => hb.same n (hq n a b)
theorem Early.but1 {s : Strm} {sx' : Vec} {q} (h : Early R i s tr px sx) (h1 : tr.length ≤ 1) (hb : But q sx sx')
    (hq : ∀ n, eOf R ≤ n → n < xX R.task (eOf R) → ¬ q n) : Early R i s tr px sx' := by
  have o := order R.task (eOf R)
  refine ⟨wd_but h.a hb fun x _ _ => hq x (by omega) (by omega), fun a => wd_but (h.b a) hb fun x _ _ => hq x (by omega) (by omega),
    fun a => wd_but (h.q a) hb fun x _ _ => hq x (by omega) (by omega), wd_but h.z hb fun x _ _ => hq x (by omega) (by omega),
    fun a b => wd_but (h.hat a b) hb fun x _ _ => hq x (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a <;> omega
/-- The parts of the state outside the values on S and the log; c, d, e and f say which of them are claimed. -/
structure Mid (R : Par) (i : Place) (s : Strm) (tr : List Reply) (c d e f : Prop) (px sx : Vec) : Prop where
  b : c → i ∈ R.S → W8 sx (xB R.task (eOf R)) (nW R.task + 12) (R.onW (vw s) i tr)
  q : i ∈ R.S → W4 sx (xQ R.task (eOf R)) R.task.n2 (R.onQ (vw s) i tr)
  z : W8 sx (xZ R.task (eOf R)) (R.task.wd * nD R.task) (R.zAt (vw s) i)
  live : R.task.Live (R.live (tr.map (·.com))) ∧ ∀ a, a < R.K → rd px (219168 + a) = R.live (tr.map (·.com)) a
  mix : d → W8 sx (xM R.task (eOf R)) R.task.b fun p => evA (R.onS (vw s) i tr) (Packed.Layout.mxA R.task p)
  x' : e → i ∈ R.S → W8 sx (xX' R.task (eOf R)) (7128 * R.K) fun t => ((prods2 (R.lay (tr.map (·.com))) (R.onW (vw s) i tr)).getD t (0, 0)).1
  y' : e → i ∈ R.S → W8 sx (xY' R.task (eOf R)) (7128 * R.K) fun t => ((prods2 (R.lay (tr.map (·.com))) (R.onW (vw s) i tr)).getD t (0, 0)).2
  nc : e → i ∈ R.S → Nonces R (eOf R) (tr.map (·.com)) (R.onW (vw s) i tr) sx
  up : f → i ∈ R.S → W8 sx (xU R.task (eOf R)) (648 * R.K) fun t => R.onW (vw s) i tr (oU R.task + t) + Par.uSum (tr.map (·.com)) t
  wp : f → W4 px 22560 (1536 * R.K) fun n => wpub (fun _ _ => 0) R (tr.map (·.com)) (n / 1536) (n % 1536)
section
variable {s : Strm} {c d e f c' d' e' f' : Prop}
theorem Mid.but {sx' : Vec} {q} (hp : R.pk) (hR : R.Ok) (h : Mid R i s tr c d e f px sx) (hb : But q sx sx')
    (h1 : c' → c ∧ ∀ n, xB R.task (eOf R) ≤ n → n < xQ R.task (eOf R) → ¬ q n) (h2 : ∀ n, xQ R.task (eOf R) ≤ n → n < xH R.task (eOf R) → ¬ q n)
    (h3 : d' → d ∧ ∀ n, xM R.task (eOf R) ≤ n → n < xX' R.task (eOf R) → ¬ q n)
    (h4 : e' → e ∧ ∀ n, xX' R.task (eOf R) ≤ n → n < xU R.task (eOf R) ∨ (xN R.task (eOf R) ≤ n ∧ n < xD R.task (eOf R)) → ¬ q n)
    (h5 : f' → f ∧ ∀ n, xU R.task (eOf R) ≤ n → n < xN R.task (eOf R) → ¬ q n) : Mid R i s tr c' d' e' f' px sx' := by
  have o := order R.task (eOf R)
  obtain ⟨-, -, hκ, hK, -⟩ := task_eq hp hR
  rw [hκ, hK] at o
  exact ⟨fun a b => wd_but (h.b (h1 a).1 b) hb fun n _ _ => (h1 a).2 n (by omega) (by omega),
    fun b => wd_but (h.q b) hb fun n _ _ => h2 n (by omega) (by omega), wd_but h.z hb fun n _ _ => h2 n (by omega) (by omega), h.live,
    fun a => wd_but (h.mix (h3 a).1) hb fun n _ _ => (h3 a).2 n (by omega) (by omega),
    fun a b => wd_but (h.x' (h4 a).1 b) hb fun n _ _ => (h4 a).2 n (by omega) (by omega),
    fun a b => wd_but (h.y' (h4 a).1 b) hb fun n _ _ => (h4 a).2 n (by omega) (by omega),
    fun a b => wd_but (h.nc (h4 a).1 b) hb fun n _ _ => (h4 a).2 n (by omega) (by omega),
    fun a b => wd_but (h.up (h5 a).1 b) hb fun n _ _ => (h5 a).2 n (by omega) (by omega), fun a => h.wp (h5 a).1⟩
theorem Mid.early (h : Mid R i s tr True (4 ≤ tr.length) (5 ≤ tr.length) (6 ≤ tr.length) px sx) (h2 : 2 ≤ tr.length) (h9 : tr.length ≤ 9)
    (a : W8 sx (eOf R) (nS R.task + 12) (R.onS (vw s) i tr)) (l : Logged R.task (eOf R) (R.lay (tr.map (·.com))) (R.onS (vw s) i tr)
      (xb R.task (tr.length + 3)) (lb R.task (tr.length + 3)) sx) : Early R i s tr px sx :=
  ⟨a, h.b trivial, h.q, h.z, fun _ => by omega, fun _ => h.live, fun _ => by rwa [show min (tr.length + 3) 12 = tr.length + 3 by omega], h.mix, h.x', h.y',
    h.nc, h.up, h.wp, fun _ => by omega, fun _ => by omega⟩
/-- What the state before the reply x says of the state after it. -/
theorem Early.mid (hp : R.pk) (hR : R.Ok) (h : Early R i s tr px sx) (h2 : 2 ≤ tr.length) (h9 : tr.length ≤ 9) (x : Reply) :
    Mid R i s (tr ++ [x]) (tr.length ≠ 4) (4 ≤ tr.length) (5 ≤ tr.length) (6 ≤ tr.length) px sx := by
  have e2 : tr.length ≠ 4 → R.onW (vw s) i (tr ++ [x]) = R.onW (vw s) i tr := fun c => funext fun n => onW_snoc hp hR s x (by omega) fun _ => by omega
  have e3 := onQ_snoc (i := i) hp hR s x (show 1 ≤ tr.length by omega)
  have lc : (tr.map (·.com)).length = tr.length := List.length_map _
  have l1 := live_snoc R x.com (show 2 ≤ (tr.map (·.com)).length by omega)
  have l2 := nc_snoc R x.com (show 2 ≤ (tr.map (·.com)).length by omega)
  have em : (tr ++ [x]).map (·.com) = tr.map (·.com) ++ [x.com] := by simp
  refine ⟨fun a b => e2 a ▸ h.b b, fun b => e3 ▸ h.q b, h.z, by rw [em, l1.1]; exact h.live h2, fun a => Wd.congr (h.mix a) fun p hp' => ?_,
    fun a b => by rw [em, l2.2, e2 (by omega)]; exact h.x' a b, fun a b => by rw [em, l2.2, e2 (by omega)]; exact h.y' a b,
    fun a b => by unfold Nonces; rw [em, l2.1, e2 (by omega)]; exact h.nc a b,
    fun a b => by rw [em, uSum_snoc _ (by omega), e2 (by omega)]; exact h.up a b, fun a => by rw [em, wpub_snoc hp _ (by omega)]; exact h.wp a⟩
  have m := R.task.mx_lt hp'
  have n0 := n0_eq R.task
  have r6 : 2 * R.task.R + (3 * R.task.b + 356 * R.task.G) + R.task.b ≤ rb R.task (tr.length + 2) := by
    have : tr.length = 4 ∨ tr.length = 5 ∨ tr.length = 6 ∨ tr.length = 7 ∨ tr.length = 8 ∨ tr.length = 9 := by omega
    rcases this with e | e | e | e | e | e <;> rw [e] <;> simp only [rb, lb] <;> simp <;> omega
  simp only [evA, Packed.Aff.fn, Packed.Layout.mxA, lsum_cons, lsum_nil]
  rw [onS_snoc hp hR s x (by omega) fun _ => .inl (by unfold Packed.Lay.base; omega),
    onS_snoc hp hR s x (by omega) fun _ => .inl (by simp only [iretM, Task.zr]; omega)]
end
theorem cnt_le (T : Task) (n : Nat) : T.cnt n ≤ T.R ∧ lenP (T.cnt n) ≤ 6 * T.R := by
  have : T.cnt n ≤ T.R := by
    have : T.zr 4 = 3 * T.b + 356 * T.G := rfl
    have : T.b = 352 * T.c := by unfold Task.b; rw [T.K_eq]; omega
    have : T.G ≤ T.c := Index.cdiv_mono _ (show 80 ≤ 256 by decide)
    unfold Task.cnt Task.R; split <;> omega
  exact ⟨this, Nat.le_trans (lenP_le _) (by omega)⟩
/-- The sizes that the steps use. -/
theorem At.facts (h : At R i hd px sx z) : (R.K ≤ 32 ∧ 4 ≤ R.task.Ka ∧ R.task.Ka ≤ 8 ∧ R.task.Kc = R.K + R.task.Ka ∧ R.task.n2 = 2816 * R.task.Kc + 64 ∧
      6 * R.task.R + 3 * R.task.n2 ≤ mx R.task ∧ R.f < R.S.length ∧ R.S.length ≤ R.places.length ∧ R.places.length ≤ 128) ∧
    Nonempty (R.task.fb < R.places.length ∧ 0 < R.task.wd ∧ R.task.wd ≤ 128 ∧ R.task.n0 < 2 ^ 24 ∧ base R.task + 12 = R.task.n0 ∧ base R.task ≤ nS R.task) ∧
    Nonempty (R.task.n1 < 2 ^ 24 ∧ baseW R.task + 12 = R.task.n1 ∧ nW R.task = baseW R.task + R.task.κ * R.task.b ∧ R.task.κ * R.task.b ≤ 111936) := by
  obtain ⟨t1, t2, -, t4, t5, t6, -⟩ := task_eq h.pk h.hdr.ok
  have m1 : 6 * R.task.R + 3 * R.task.n2 ≤ mx R.task := Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _))) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  obtain ⟨-, -, v3, v4, -, -, -, -, v9, v10, v11, -⟩ := h.dims.vals
  obtain ⟨-, -, l3, l4, -, -, -, -, -, l10, -, l12, l13, l14, -, -, -, -, l19, -, l21, l22, -, -, -, -, -, -, l29, -, -, -, l33, l34, -⟩ := h.dims.le
  exact ⟨⟨by omega, l12, l13, by omega, v11, m1, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega, v3, by omega⟩,
    ⟨by omega, v9, v10, l29⟩⟩
end Threshold.JPf.Pk
