import Model.PB.AlgKey
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

theorem form_len (E : Env) (o key : Sec) (w : What) (hw : ∀ I j x, w ≠ .key I j x) : (form E o key w).Len w.len :=
  Alg.form_len' E o key w hw
theorem form_add (E : Env) (a a' b b' : Sec) (w : What) (hw : w.lin) :
    form E (a.add a') (b.add b') w = vadd (form E a b w) (form E a' b' w) :=
  Alg.form_add' E a a' b b' w hw
theorem form_plus (E : Env) (o key a b : Sec) (C : List Id) (i : Id) (w : What) (hw : w.lin) :
    form E (o.add (a.at C i)) (key.add (b.at C i)) w = (form E o key w).plus (form E a b w) C i :=
  Alg.form_plus' E o key a b C i w hw
theorem form_nokey (E : Env) (o b b' : Sec) : form E o b .seed = form E o b' .seed ∧
    (∀ ρ d, form E o b (.tz ρ d) = form E o b' (.tz ρ d)) ∧ ∀ V, form E o b (.tee V) = form E o b' (.tee V) :=
  Alg.form_nokey' E o b b'
theorem form_fit (E : Env) {f : Nat} {H : List Id} {o key : Id → Sec} {a b : Sec} (ho : FitS f H o a) (hk : FitS f H key b)
    (w : What) (hw : w.lin) (t : Nat) :
    Fit ptP f H (fun j => (form E (o j) (key j) w).p.getD t 0) ((form E a b w).p.getD t 0) ∧
    Fit ptQ f H (fun j => (form E (o j) (key j) w).q.getD t 0) ((form E a b w).q.getD t 0) :=
  Alg.form_fit' E ho hk w hw t
theorem plus_sec {v : Vec} (hv : v.Len (2944, 1280)) (k : FKey) (C : List Id) (i : Id) :
    (v.plus (hk k).vec C i).sec = v.sec.add ((hk k).at C i) ∧ (v.plus (hk k).vec C i).Len (2944, 1280) :=
  Alg.plus_sec' hv k C i
theorem stored_len (kd : Kind) (o : Sec) (d : Vec) : (stored kd o d).Len (2944, 1280) :=
  Alg.stored_len' kd o d
theorem stored_plus (kd : Kind) (o a : Sec) (d : Vec) (k : FKey) (hp : ∀ n, n < 2944 → a.p n = (hk k).p n)
    (hq : ∀ n, n < 1280 → a.q n = (hk k).q n) (C : List Id) (i : Id) :
    stored kd (o.add (a.at C i)) d = (stored kd o d).plus (hk k).vec C i :=
  Alg.stored_plus' kd o a d k hp hq C i
theorem stored_fit (kd : Kind) {f : Nat} {H : List Id} {o : Id → Sec} {a : Sec} (ho : FitS f H o a) (d : Vec) :
    FitS f H (fun j => (stored kd (o j) d).sec) (stored kd a d).sec :=
  Alg.stored_fit' kd ho d

theorem visK_add (k : FKey) (a : Sec) (w0 w : Nat → Int) :
    (visK a w0 (xOf k w) k.sd).1.add (hidK k w) = newK a w0 ⟨k.s, k.sd, w⟩ ∧
    (visK a w0 (xOf k w) k.sd).2 = (leadK a w0 ⟨k.s, k.sd, w⟩, fun _ => 0) :=
  Alg.visK_add' k a w0 w
theorem form_low (E : Env) {o o' : Sec} (key : Sec) (hp : ∀ n, n < pv → o.p n = o'.p n) (hq : o.q = o'.q) (w : What) (hw : w.lin)
    (hl : w.low) : form E o key w = form E o' key w := Alg.form_low' E key hp hq w hw hl
theorem priv_low (R : Par) (v : View) (i : Id) : (∀ n, n < pv → (R.priv v i).p n = 0) ∧ ∀ n, (R.priv v i).q n = 0 := Alg.priv_low' R v i
theorem low_of_legal {E : Env} {h : VH} {R : Par} (hR : R.Ok) {n i cs w} (c : LegalForm E h R n i cs w) : w.low := Alg.low_of_legal' hR c
theorem visB_add (k : FKey) (f K : Nat) (live ins : Nat → Bool) (xk : Nat → FP) (yk : Nat → Fq) (d : BatchDraw) :
    (visB K yk d.sh).add (hidB k f K live ins xk d) = newB f K live ins xk yk (flip k d) := Alg.visB_add' k f K live ins xk yk d
theorem flip_law (k : FKey) (f K f' K' : Nat) (live ins : Nat → Bool) (xk : Nat → FP) (yk : Nat → Fq) (G : Sec → Rat) :
    (batchDraw f K).E (fun d => G (newB f' K' live ins xk yk d)) = (batchDraw f K).E fun d => G (newB f' K' live ins xk yk (flip k d)) :=
  Alg.flip_law' k f K f' K' live ins xk yk G
/-- The terms of the honest signers add up to the product of the hidden parts. -/
theorem gate_sum {R : Par} (hR : R.Ok) {a b : Id → FP} (ha : Fit ptP R.f (R.hon R.S) a 0) (hb : Fit ptP R.f (R.hon R.S) b 1) (A N : FP) :
    MM.lsum (R.hon R.S) (fun i => lag ptP R.S i 0 * ((a i + A * ell ptP R.cOld (ptP i)) * (b i + N * ell ptP R.cOld (ptP i)) - a i * b i))
      = A * (1 + N) := Alg.gate_sum' hR ha hb A N
theorem bShare_lc (o o' a : Sec) (α : FP) (h : ∀ n, n < pv → o'.p n = o.p n + a.p n * α) (x : Nat × FP) (hx : x.1 < 200) :
    bShare o' x = bShare o x + bShare a x * α := Alg.bShare_lc' o o' a α h x hx
theorem nuOf_lc {β : Type} (L : List β) (u v : β → FP) (α : FP) (j : Nat) :
    nuOf (L.map fun x => u x + v x * α) j = nuOf (L.map u) j + nuOf (L.map v) j * α := Alg.nuOf_lc' L u v α j
theorem nuOf_fit {f : Nat} {H : List Id} {fam : Id → Sec} {a : Sec} (h : FitS f H fam a) (L : List (Nat × FP)) (j : Nat) :
    Fit ptP f H (fun i => 1 + nuOf (L.map (bShare (fam i))) j) (1 + nuOf (L.map (bShare a)) j) := Alg.nuOf_fit' h L j
theorem zShare_lc (o o' a key key' b : Sec) (β : Fq) (h : ∀ n, o'.q n = o.q n + a.q n * β) (h' : ∀ n, key'.q n = key.q n + b.q n * β)
    (x : Nat) (c : Sig.NP Int) : zShare o' key' x c = tab 1280 fun m => (zShare o key x c).getD m 0 + (zShare a b x c).getD m 0 * β :=
  Alg.zShare_lc' o o' a key key' b β h h' x c
section
variable (E : Env) (k : FKey)
theorem hid_seed (w : Nat → Int) (b : Sec) : form E (hidK k w) b .seed = ⟨tab 12 fun _ => 0, []⟩ :=
  Alg.hid_seed' E k w b
theorem hid_tz (w : Nat → Int) (b : Sec) (d : Vec) : form E (hidK k w) b (.tz k.rho d) = ⟨[], tOf (E.xa k.rho) k.s⟩ :=
  Alg.hid_tz' E k w b d
theorem hid_tee (w : Nat → Int) (b : Sec) (V : List (List Int)) :
    form E (hidK k w) b (.tee V) = ⟨[testSum k.s 0 - 1, testSum k.s 1 - 1] ++ tab 49 (fun l => (d2Of k w V l : FP)),
      tab 49 fun l => (d2Of k w V l : Fq)⟩ :=
  Alg.hid_tee' E k w b V
omit E k in
/-- The two sums of the key test. -/
theorem sums_iff {s : Nat → Int} (hs : Short s) : (testSum s 0 = 1 ∧ testSum s 1 = 1) ↔ rowL.KeyTest s := Alg.sums_iff' hs
omit k in
/-- The opened Ā(a + s), moved by the Sum, is the shifted key. -/
theorem move_key (A : Mat) (a : Sec) (b : Sec) (ρ : Rho) (hA : E.xa ρ = A) (s : Nat → Int) (d d' : Vec) {tt : List Fq} (hl : tt.length = 1536)
    (h : ∀ u, u < 1536 → tt.getD u 0 = (form E a b (.tz ρ d')).q.getD u 0 + (tOf A s).getD u 0) :
    moveT A tt (dOf d) = moveT A (tOf A s) (shiftOf a.q d) := Alg.move_key' E A a b ρ hA s d d' hl h
variable (B : HBat) (live ins : Nat → Bool)
local notation "hB" => hidB k (HBat.f B) (HBat.K B) live ins (HBat.xk B) (HBat.d B)
theorem hid_load : form E hB (hk k) (.load k.rho B.K) = ⟨tab 2816 fun _ => 0, wsOf E k B⟩ := Alg.hid_load' E k B live ins
theorem hid_ex {m : Nat} (h : ins (xb + m) = true) : (hB).p (xb + m) = (B.d.ex m : FP) := Alg.hid_ex' k B live ins h
theorem hid_v (I : List Nat) (L : List (Nat × Nat × Sig.NP Int)) (hL : ∀ x ∈ L, x.1 < B.K ∧ x.1 < 100 ∧ x.2.1 < 200 ∧ live (x.2.1 / 2) = true) :
    form E hB (hk k) (.v (tab 2816 fun n => (B.d.sh n : FP)) I L) = ⟨L.map fun x => B.v k x.1 x.2.1 x.2.2, []⟩ := Alg.hid_v' E k B live ins I L hL
theorem hid_b {a t : Nat} (c : Sig.NP Int) (ht : t < 200 ∧ live (t / 2) = true) (hr : (B.d.nonceKit (t / 2)).r (t % 2) < 16291530649) :
    bShare hB (t, B.v k a t c) = B.bit k a t c := Alg.hid_b' k B live ins c ht hr
theorem hid_z {a : Nat} (ha : a < B.K) (c : Sig.NP Int) : zShare hB (hk k) a c = tab 1280 (B.z k a c) := Alg.hid_z' k B live ins ha c
omit k B live ins in
theorem vis_forms (K : Nat) (yk : Nat → Fq) (st : Nat → Nat) (b : Sec) (hb : ∀ n, b.p n = 0) :
    (∀ ρ, form E (visB K yk st) b (.load ρ K) = ⟨tab 2816 fun n => (st n : FP), (List.range K).flatMap fun a => tab 1536 fun m =>
      (abar (E.xa ρ) (polyQ yk (2816 * a)) (m / 256)).coeff (m % 256)⟩) ∧
    (∀ I M, form E (visB K yk st) b (.psi I M) = ⟨tab 10 fun _ => 0, []⟩) ∧
    (∀ s I L, form E (visB K yk st) b (.v s I L) = ⟨L.map fun _ => 0, []⟩) ∧ ∀ x, bShare (visB K yk st) x = 0 :=
  Alg.vis_forms' E K yk st b hb
end

theorem fkey_short {k : FKey} (h : fkey.Supp k) : Short k.s := Alg.fkey_short' h
theorem sd_rho (k : FKey) {s : SSt} (h : s.sd = k.sd) : s.rho = k.rho := by unfold SSt.rho FKey.rho; rw [h]
theorem ell_ne {R : Par} (hR : R.Ok) {i : Id} (hi : i ∈ (if R.kind = .reshare then R.N else R.S)) (hC : R.C i = false) :
    ell ptP R.cStore (ptP i) ≠ 0 ∧ ell ptQ R.cStore (ptQ i) ≠ 0 :=
  Alg.ell_ne' hR hi hC

end E2E.PB
