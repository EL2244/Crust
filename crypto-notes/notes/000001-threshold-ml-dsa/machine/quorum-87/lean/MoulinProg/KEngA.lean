import MoulinProg.KStepA
import MoulinProg.CK
/-! The states of the engines, and what keeps them. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical

/-- b has the size of a and its bytes from lo to hi - 1. -/
def Agr (a b : Vec) (lo hi : Nat) : Prop := b.size = a.size ∧ ∀ n, lo ≤ n → n < hi → rd b n = rd a n
section
variable {a b c : Vec} {lo hi o n : Nat}
theorem Agr.wd {p : Nat} [FermatPrime p] {s : Nat} {f : Nat → Zp p} (h : Agr a b lo hi) (w : Wd s a o n f) (h1 : lo ≤ o) (h2 : o + s * n ≤ hi) :
    Wd s b o n f := w.keep h.1 fun k k1 k2 => h.2 k (by omega) (by omega)
theorem Agr.w8 {f : Nat → FP} (h : Agr a b lo hi) (w : W8 a o n f) (h1 : lo ≤ o) (h2 : o + 8 * n ≤ hi) : W8 b o n f :=
  w8_iff.2 (h.wd (w8_iff.1 w) h1 h2)
theorem Agr.w4 {f : Nat → Fq} (h : Agr a b lo hi) (w : W4 a o n f) (h1 : lo ≤ o) (h2 : o + 4 * n ≤ hi) : W4 b o n f :=
  w4_iff.2 (h.wd (w4_iff.1 w) h1 h2)
theorem Agr.has {x : Bytes} (h : Agr a b lo hi) (w : Has a o x) (h1 : lo ≤ o) (h2 : o + x.length ≤ hi) : Has b o x :=
  w.keep h.1 fun k k1 k2 => h.2 k (by omega) (by omega)
theorem Agr.mono {lo' hi' : Nat} (h : Agr a b lo hi) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : Agr a b lo' hi' :=
  ⟨h.1, fun k k1 k2 => h.2 k (by omega) (by omega)⟩
theorem Agr.refl : Agr a a lo hi := ⟨rfl, fun _ _ _ => rfl⟩
theorem Agr.splice (h : hi ≤ o ∨ o + b.size ≤ lo) : Agr a (splice a o b) lo hi := ⟨size_splice, fun _ _ _ => rd_splice_out (by omega)⟩
theorem Only.agr {rs} (h : Only a b rs) (d : ∀ r ∈ rs, hi ≤ r.1 ∨ r.2 ≤ lo) : Agr a b lo hi :=
  ⟨h.1, fun k k1 k2 => h.2.2 k fun r hr => by have := d r hr; omega⟩
theorem SegMem.keep {m k : Nat} {l S} (w : SegMem a o m k l S) (h : Agr a b lo hi) (h1 : lo ≤ o) (h2 : o + 16 * m ≤ hi) : SegMem b o m k l S :=
  let ⟨f, g, x, y, z⟩ := w
  ⟨f, g, h.w8 x h1 (by omega), h.w8 y (by omega) (by omega), z⟩
end

theorem outEnd_geK (R : Par) : 8192 + 8 * outP R + 4 * outQ R ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
theorem lay (R : Par) : (oA R = outEnd R ∧ 8192 + 8 * outP R + 4 * outQ R ≤ oA R) ∧ oB R = oA R + 8 * R.cntP false ∧ oQ0 R = oB R + 8 * R.cntP true ∧
    oQ1 R = oQ0 R + 4 * R.cntQ false ∧ oX R = oQ1 R + 4 * R.cntQ true ∧ oY R = oX R + 8 * prK R ∧ oZ R = oY R + 8 * prK R ∧
    oN R = oZ R + 8 * rlK R ∧ oC R = oN R + 81088 ∧ oC R ≤ oE R := ⟨⟨rfl, outEnd_geK R⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_add_right ..⟩
variable {R : Par} {i : Place} {hd px sx px' sx' : Vec} {s : Val → FP} {u : Val → Fq} {cs : List Common} {r lo hi : Nat}
theorem _root_.Threshold.Moulin.Val.KB.eup (h : KB R) : ¬ R.pk := fun p => h.elim (fun e => by have := p.1; rw [e] at this; cases this) fun e => p.2 e.2
theorem _root_.Threshold.Moulin.Val.KB.ene (h : KB R) : R.kind ≠ .reshare := fun p => h.elim (fun e => by rw [e] at p; cases p) fun e => by rw [e.1] at p; cases p
theorem HdrK.words (h : HdrK R i hd px sx) : word hd 288 = oE R ∧ word hd 272 = 293280 ∧ oE R + mxK R + 420000 ≤ sx.size ∧
    293280 + mxK R + 420000 ≤ px.size ∧ 200000 ≤ mxK R := by
  have a := h.eng; have b := h.out; have c := lay R
  have d : 200000 ≤ mxK R := Nat.le_max_left ..
  have e : esK R = oE R - oA R := rfl
  omega
theorem Hdr.kkeep {ep es mx mx' : Nat} (h : Hdr R i ep es mx hd px sx) (h1 : px'.size = px.size) (h2 : Bnd px' 256) (h3 : sx'.size = sx.size)
    (h4 : Bnd sx' 256) (hm : mx' ≤ mx) : Hdr R i ep es mx' hd px' sx' := by
  have a := h.out; have b := h.eng
  exact { h.toParams with ok := h.ok, out := by omega, eng := by omega, bpx := h2, bsx := h4 }
theorem Wrote.mono {m keys x mx mx' res} (h : Wrote m keys x mx hd sx res) (hm : mx ≤ mx') : Wrote m keys x mx' hd sx res :=
  ⟨h.text, h.sent, h.res, Nat.le_trans h.short (by omega)⟩
theorem Wrote.keep {m keys x mx res} (h : Wrote m keys x mx hd sx res) (h1 : Agr sx sx' 0 8192) (h2 : Agr sx sx' (word hd 288) sx.size) :
    Wrote m keys x mx hd sx' res :=
  ⟨h2.has h.text (by omega) h.text.1, ⟨h1.has h.sent.1 (by omega) (by have := h.sent.2; omega), h.sent.2⟩, h.res, h.short⟩
theorem Shares.keep (h : Shares R i s u sx) (k : Agr sx sx' lo hi) (h1 : lo ≤ oA R) (h2 : oX R ≤ hi) : Shares R i s u sx' := by
  have c := lay R
  exact ⟨fun m => ⟨k.w8 (h.a m).1 (by omega) (by omega), k.w4 (h.a m).2 (by omega) (by omega)⟩,
    fun m => ⟨k.w8 (h.b m).1 (by omega) (by omega), k.w4 (h.b m).2 (by omega) (by omega)⟩⟩
theorem OutAt.kkeep {z : Sec} (h : OutAt R z sx) (k : Agr sx sx' lo hi) (h1 : lo ≤ 8192) (h2 : oA R ≤ hi) : OutAt R z sx' := by
  have c := (lay R).1
  unfold OutAt at h ⊢
  split at h
  · rename_i b
    have e1 : extAt R + 8 * nExt R.K R.S.length ≤ outEnd R := by rw [outEnd, if_pos b]; omega
    have e2 : extAt R = kitAt R + 1968 * R.T := rfl
    have e3 : kitAt R = 8192 + 8 * outP R + 4 * outQ R := rfl
    have e4 : outP R = 3840 + 4488 * R.K := by unfold outP; rw [b]
    rw [if_pos b]
    exact ⟨k.w8 h.1 h1 (by omega), fun a ha => k.w8 (h.2.1 a ha) (by omega) (by omega), k.w4 h.2.2.1 (by omega) (by omega),
      fun t ht => k.w8 (h.2.2.2.1 t ht) (by omega) (by omega), k.w8 h.2.2.2.2 (by omega) (by omega)⟩
  · rename_i b
    rw [if_neg b]
    exact ⟨k.w8 h.1 h1 (by omega), k.w4 h.2 (by omega) (by omega)⟩
theorem Kept.kkeep {o k} (ok : R.Ok) (h : Kept o R k cs px) (a : Agr px px' 0 292896) : Kept o R k cs px' := by
  refine ⟨fun b => ?_, fun b => ⟨a.w8 (h.2 b).1 (by omega) (by omega), a.w4 (h.2 b).2 (by omega) (by omega)⟩⟩
  have K : R.K = 32 := (ok.K_ok b).1
  have T : R.T ≤ 80 := nKit_le
  exact ⟨fun t ht => (a.2 t (by omega) (by omega)).trans ((h.1 b).1 t ht), a.w4 (h.1 b).2 (by omega) (by omega)⟩
/-- The log lies in its room. -/
theorem log_le (kb : KB R) (ok : R.Ok) (hr : r ≤ R.k) : pEnd R r ≤ prK R ∧ rel0 R r + R.lens.getD (r - 1) 0 ≤ rlK R := by
  have g := kb.key ok
  obtain ⟨e1, e2, e3, e4, -⟩ := numG g ok
  rw [e2, e3, e4 r (by omega), pEnd, (lensK g ok).1]
  have : ∀ r, r ≤ 15 → [0, 0, 8064, 16686, 17677, 18045, 18229, 18321, 18321, 18321, 20657, 21825, 22409, 22701].getD r 22847 ≤ 22847 ∧
    [0, 0, 22628, 30692, 36654, 37455, 37823, 38007, 38099, 38191, 38264, 40600, 41768, 42352, 42644, 42646].getD r 0 +
      [22628, 8064, 5962, 801, 368, 184, 92, 92, 73, 2336, 1168, 584, 292, 2].getD (r - 1) 0 ≤ 42646 := by decide
  exact this r (by omega)
theorem LogTo.keep (kb : KB R) (ok : R.Ok) (hr : r ≤ R.k) (h : LogTo R cs s r sx) (k : Agr sx sx' lo hi) (h1 : lo ≤ oX R) (h2 : oN R ≤ hi) :
    LogTo R cs s r sx' := by
  have c := lay R; have d := log_le kb ok hr
  exact ⟨k.w8 h.x (by omega) (by omega), k.w8 h.y (by omega) (by omega), k.w8 h.z (by omega) (by omega),
    fun t => k.w8 (h.lin t) (by omega) (by omega)⟩
theorem InvK.keep {o k} (kb : KB R) (ok : R.Ok) (h : InvK o R i k s u cs r px sx) (a : Agr px px' 0 293280) (b : Agr sx sx' 8192 (oC R)) :
    InvK o R i k s u cs r px' sx' := by
  have c := lay R
  have g := kb.key ok
  obtain ⟨e1, e2, e3, -⟩ := numG g ok
  have e5 : outP R = 5604 := by unfold outP; rw [g]
  unfold InvK at h ⊢
  exact {
    log := fun m t => (h.log m t).keep kb ok (by omega) b (by omega) (by omega)
    bits := fun m t t' => b.w8 (h.bits m t t') (by omega) (by omega)
    one := fun m t t' => (h.one m t t').keep b (by omega) (by omega)
    gam := fun m t t' => b.w8 (h.gam m t t') (by omega) (by omega)
    pick := fun t t' x hx => (a.2 _ (by omega) (by omega)).trans (h.pick t t' x hx)
    two := fun m t t' => (h.two m t t').keep b (by omega) (by omega)
    con := fun m t t' => b.w8 (h.con m t t') (by omega) (by omega)
    key := fun t => b.w8 (h.key t) (by omega) (by omega)
    out := fun t => (h.out t).kkeep b (by omega) (by omega)
    tri := fun m t => b.w8 (h.tri m t) (by omega) (by omega) }
theorem InvR.keep (h : InvR R cs r px) (a : Agr px px' 0 293280) : InvR R cs r px' :=
  ⟨fun t => ⟨a.w8 (h.d t).1 (by omega) (by omega), a.w4 (h.d t).2 (by omega) (by omega)⟩,
   fun t => ⟨a.w8 (h.coin t).1 (by omega) (by omega), a.wd (h.coin t).2 (by omega) (by omega)⟩⟩

/-- The shares read the streams and the first reply only. -/
def kvw (s : Strm) : View := ⟨s, fun _ _ _ => 0⟩
theorem shP_vw (v : View) (tr : List Reply) : R.shP v i tr = R.shP (kvw v.s) i tr := by funext n; cases n <;> rfl
theorem shQ_vw (v : View) (tr : List Reply) : R.shQ v i tr = R.shQ (kvw v.s) i tr := by funext n; cases n <;> rfl
theorem shP_more (v : View) {tr : List Reply} (h : 1 ≤ tr.length) (l : List Reply) : R.shP v i (tr ++ l) = R.shP v i tr := by
  cases tr with
  | nil => cases h
  | cons x t => funext n; cases n <;> rfl
theorem shQ_more (v : View) {tr : List Reply} (h : 1 ≤ tr.length) (l : List Reply) : R.shQ v i (tr ++ l) = R.shQ v i tr := by
  cases tr with
  | nil => cases h
  | cons x t => funext n; cases n <;> rfl
/-- The state of a key generation. -/
structure StK (o : Ops) (R : Par) (i : Place) (s : Strm) (k : Key) (tr : List Reply) (px sx : Vec) : Prop where
  kb : KB R
  shares : 1 ≤ tr.length → tr.length ≤ R.k + 5 → Shares R i (R.shP (kvw s) i tr) (R.shQ (kvw s) i tr) sx
  early : 1 ≤ tr.length → tr.length < R.k → ∀ cs, tr.map (·.com) <+: cs → InvK o R i k (R.shP (kvw s) i tr) (R.shQ (kvw s) i tr) cs tr.length px sx
  log : R.k ≤ tr.length → tr.length ≤ R.k + 5 → (i ∈ R.D → LogTo R ((tr.map (·.com)).take R.k) (R.shP (kvw s) i tr) R.k sx) ∧
    CkK R i (offK R) (R.shP (kvw s) i tr) (tr.map (·.com)) px sx
  out : R.k ≤ tr.length → ∀ x, OutAt R (R.out (kvw s) i (tr ++ x)) sx ∧ Kept o R k ((tr ++ x).map (·.com)) px
structure StR (R : Par) (i : Place) (s : Strm) (tr : List Reply) (px sx : Vec) : Prop where
  shares : 1 ≤ tr.length → tr.length < R.stop i → Shares R i (R.shP (kvw s) i tr) (R.shQ (kvw s) i tr) sx
  inv : InvR R (tr.map (·.com)) tr.length px
theorem StK.keep {o k tr} {s : Strm} (ok : R.Ok) (h : StK o R i s k tr px sx) (a : Agr px px' 0 293280) (b : Agr sx sx' 8192 (oE R)) :
    StK o R i s k tr px' sx' := by
  have c := lay R
  have e : oE R = oC R + chkSec R.M2 := by unfold oE; rw [if_neg h.kb.ene]
  exact ⟨h.kb, fun t t' => (h.shares t t').keep b (by omega) (by omega),
    fun t t' cs m => (h.early t t' cs m).keep h.kb ok a (b.mono (by omega) (by omega)),
    fun t t' => ⟨fun m => ((h.log t t').1 m).keep h.kb ok (Nat.le_refl _) b (by omega) (by omega),
      (h.log t t').2.frame a.1 b.1 (fun n n1 n2 => a.2 n (by omega) (by simp only [offK, chkPub] at n2; omega))
        fun n n1 n2 => b.2 n (by simp only [offK] at n1; omega) (by simp only [offK] at n2; omega)⟩,
    fun t x => ⟨(h.out t x).1.kkeep b (by omega) (by omega), (h.out t x).2.kkeep ok (a.mono (by omega) (by omega))⟩⟩
theorem StR.keep {tr} {s : Strm} (h : StR R i s tr px sx) (a : Agr px px' 0 293280) (b : Agr sx sx' 8192 (oE R)) : StR R i s tr px' sx' := by
  have c := lay R
  exact ⟨fun t t' => (h.shares t t').keep b (by omega) (by omega), h.inv.keep a⟩
end Threshold.JPf
