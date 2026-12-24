import MoulinProg.OTags2
import MoulinProg.LStream
import MoulinProg.LExt
import MoulinProg.LGauss
/-! Tags on entries and on symbols. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- The bytes of a list of tags. -/
def tagBytes (l : List (Place × Bytes)) : Bytes := l.flatMap fun g => g.2.map (· % 256)
theorem ot_take_mod (b : Big) (n : Nat) : (b.take n).map (· % 256) = b.take n := by
  rw [Big.take, tab, List.map_map]
  refine List.map_congr_left fun t _ => Nat.mod_eq_of_lt ?_
  unfold Big.byte; split
  · exact Fin.isLt _
  · decide
theorem ot_syms_len (f : Nat) (v : E2E.Vec) (j : Place) :
    (body (syms f v j)).length = lenP (groups f v.p.length) + 3 * groups f v.q.length := by
  rw [length_body, syms, ot_length_tab, ot_length_tab]
theorem ot_groups_le {f : Nat} (n : Nat) : groups f n ≤ n := by
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
  rw [Nat.succ_mul, Nat.mul_succ]
  have := Nat.zero_le (n * f)
  omega
theorem ot_tags_succ {o : Ops} {P : SP} {y : Y} {name : Tn} {G : List Place} {X : Place → E2E.Vec} {k : Nat} (hk : k < G.length) :
    tagBytes (mkTags o P y (((G.take (k + 1)).filter (· ≠ P.i)).map fun j => (name, j, X j))) =
      tagBytes (mkTags o P y (((G.take k).filter (· ≠ P.i)).map fun j => (name, j, X j))) ++
        if G[k] = P.i then [] else tag o P y name P.i G[k] G[k] (X G[k]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append, List.map_append, Spec.mkTags, List.map_append, tagBytes,
    List.flatMap_append]
  refine congr (congrArg _ rfl) ?_
  by_cases c : G[k] = P.i
  · simp [c]
  · simp [c, tag, ot_take_mod]
theorem ot_tag_run {o : Ops} (T : Tied O o) {P : SP} (y : Y) (name : Tn) (b : Place) (v : E2E.Vec) {t ks th nm x : Vec} {a' b' np nq : Nat}
    (ha : a' = P.i.val) (hb : b' = b.val) (hp : np = v.p.length) (hq : nq = v.q.length) (ht : t.size = 32) (hk : ks.size = 75048 ∧ Bnd ks 256)
    (pk : pkAt ks b = P.pk b) (hh : th.toList = bytesOf y) (hn : nm.toList = encTn name ∧ TnOk name) (hx : x.toList = body v)
    (hl : v.p.length ≤ 49152 ∧ v.q.length ≤ 49152) :
    j_tag.Does O [a', b', np, nq] [t, slice ks (1320 + 64 * b') 64, th, nm, x] fun _ out => (out 0).toList = tag o P y name P.i b b v := by
  subst ha hb hp hq
  have e : (slice ks (1320 + 64 * b.val) 64).toList = P.pk b := by rw [← pk, toList_slice]; rfl
  have k := j_tag.spec O T y name P.i b v t _ th nm x ht ⟨size_slice (o := 1320 + 64 * b.val) (n := 64) (by have := b.isLt; omega), hk.2.slice⟩ hh hn
    ⟨hx, by unfold VecOk; omega⟩
  rw [e] at k
  exact k
theorem ot_symP_run {a : Vec} {src dst f n y : Nat} (v : E2E.Vec) (j : Place) (hn : n = v.p.length) (hy : y = j.val % 2 ^ 7 + 1)
    (h : Has a src (encP v.p)) (ba : Bnd a 256) (hf : 1 ≤ f ∧ f ≤ 63) (hl : n ≤ 49152) (hd : dst + lenP (groups f n) ≤ a.size)
    (hx : dst + lenP (groups f n) ≤ src ∨ src + lenP n ≤ dst) (hs : a.size < 2 ^ 41) :
    j_symbols.Does O [src, dst, n, f, y, 16291530649] [a] fun _ out => Keeps a (out 0) dst (dst + lenP (groups f n)) ∧ Bnd (out 0) 256 ∧
      Has (out 0) dst (encP (syms f v j).p) := by
  have lj := j.isLt
  have lz : ∀ a, lenZ Fields.P a = lenP a := fun a => if_neg (by decide)
  have e3 : y = (ptP j).val := by rw [hy]; exact (val_nat (p := Fields.P) (by show _ < 16291530649; omega)).symm
  subst hn
  rw [← encZ_P] at h ⊢
  rw [← lz] at hd hx ⊢
  rw [← lz] at hx
  rw [e3]
  exact symbols_spec O Md.P h ba hf hl hd hx hs
theorem ot_symQ_run {a : Vec} {src dst f n y : Nat} (v : E2E.Vec) (j : Place) (hn : n = v.q.length) (hy : y = j.val % 2 ^ 7 + 1)
    (h : Has a src (encQ v.q)) (ba : Bnd a 256) (hf : 1 ≤ f ∧ f ≤ 63) (hl : n ≤ 49152) (hd : dst + 3 * groups f n ≤ a.size)
    (hx : dst + 3 * groups f n ≤ src ∨ src + 3 * n ≤ dst) (hs : a.size < 2 ^ 41) :
    j_symbols.Does O [src, dst, n, f, y, 8380417] [a] fun _ out => Keeps a (out 0) dst (dst + 3 * groups f n) ∧ Bnd (out 0) 256 ∧
      Has (out 0) dst (encQ (syms f v j).q) := by
  have lj := j.isLt
  have e3 : y = (ptQ j).val := by rw [hy]; exact (val_nat (p := Fields.q) (by show _ < 8380417; omega)).symm
  subst hn
  rw [← encZ_Q] at h ⊢
  rw [← lenZ_Q] at hd hx ⊢
  rw [← lenZ_Q] at hx
  rw [e3]
  exact symbols_spec O Md.q h ba hf hl hd hx hs
theorem otags_spec {o : Ops} (T : Tied O o) {R : Par} {P : SP} {y : Y} {name : Tn} {v : E2E.Vec} {sx ks hd th nm : Vec} {n s src buf x : Nat}
    (h : Params R P.i hd) (hf : 1 ≤ R.f ∧ R.f ≤ 63) (hn : n ≤ R.places.length ∧ n ≤ 128) (hk : ks.size = 75048 ∧ Bnd ks 256)
    (ht : th.toList = bytesOf y) (hm : nm.toList = encTn name ∧ TnOk name) (hv : Has sx src (body v)) (bs : Bnd sx 256)
    (hl : v.p.length ≤ 49152 ∧ v.q.length ≤ 49152) (hs : s ≤ 1) (h1 : s = 1 → (x + 4096 ≤ buf ∨ buf + (body (syms R.f v 0)).length ≤ src) ∧
      buf + (body (syms R.f v 0)).length ≤ sx.size) (hx : src + (body v).length ≤ x ∧ x + 4096 ≤ sx.size ∧ sx.size < 2 ^ 40)
    (pk : ∀ j ∈ R.places.take n, j ≠ P.i → pkAt ks j = P.pk j) :
    j_otags.Does O [n, v.p.length, v.q.length, s, src, buf, x] [sx, ks, hd, th, nm] fun r out =>
      let l := tagBytes (mkTags o P y (((R.places.take n).filter (· ≠ P.i)).map fun j => (name, j, if s = 1 then syms R.f v j else v)))
      r = x + l.length ∧ l.length ≤ 4096 ∧ (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧ Has (out 0) x l ∧
        ∀ k, k < x ∨ x + 4096 ≤ k → s = 0 ∨ k < buf ∨ buf + (body (syms R.f v 0)).length ≤ k → rd (out 0) k = rd sx k := by
  obtain ⟨yy, rfl⟩ : ∃ yy, yy = y := ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ TB : Nat → Bytes, TB = fun k => tagBytes (mkTags o P yy (((R.places.take k).filter (· ≠ P.i)).map
    fun j => (name, j, if s = 1 then syms R.f v j else v))) := ⟨_, rfl⟩
  obtain ⟨LB, hLB⟩ : ∃ LB, LB = (body (syms R.f v 0)).length := ⟨_, rfl⟩
  have eLB : ∀ j, (body (syms R.f v j)).length = LB := fun j => by rw [hLB, ot_syms_len, ot_syms_len]
  have lz : ∀ a, lenZ 16291530649 a = lenP a := fun a => if_neg (by decide)
  have lv := length_body v
  rw [← hLB] at h1 ⊢
  rw [show tagBytes _ = TB n by rw [hTB]]
  obtain ⟨n1, n2⟩ := hn
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨s1, s2⟩ := hk
  have sh := h.size
  have bh := h.bnd
  have st : th.size = 64 := by rw [size_of_toList ht, E2E.PF.bytesOf_length]
  have ef := h.par.2.2.1
  have ei := h.par.2.1
  have l1 := hl.1
  have l2 := hl.2
  vc_start
  vc
  vc_for y = x + (TB (min k n)).length ∧ (TB (min k n)).length ≤ 32 * min k n ∧ Bnd sx 256 ∧ Has sx x (TB (min k n)) ∧
    ∀ z, z < x ∨ x + 4096 ≤ z → s = 0 ∨ z < buf ∨ buf + LB ≤ z → rd sx z = rd sx₀ z
  · have z : TB (min 0 n) = [] := by rw [hTB, Nat.zero_min]; rfl
    rw [z]
    exact ⟨rfl, Nat.zero_le _, bs, has_iff.2 ⟨by simp; omega, fun k hk => by cases hk⟩, fun _ _ _ => rfl⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    vc_split
    · rw [Nat.min_eq_left (Nat.le_of_lt hc)] at i1 i2 i4
      have kl : k < R.places.length := by omega
      have sc := ot_tags_succ (o := o) (P := P) (y := yy) (name := name) (X := fun j => if s = 1 then syms R.f v j else v) kl
      have sc' : TB (k + 1) = TB k ++ if R.places[k] = P.i then [] else
        tag o P yy name P.i R.places[k] R.places[k] (if s = 1 then syms R.f v R.places[k] else v) := by rw [hTB]; exact sc
      clear sc
      have mem : R.places[k] ∈ R.places.take n := List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩
      have ej := h.at kl
      generalize R.places[k] = jj at sc' mem ej
      have lj := jj.isLt
      vc_step 1
      vc_split
      · have ne : jj ≠ P.i := fun e => hc (by rw [hj, ej, ei, e])
        rw [if_neg ne] at sc'
        have a2 : s = 0 ∨ x + 4096 ≤ buf ∨ buf + LB ≤ src := by
          by_cases e : s = 1
          · exact .inr (h1 e).1
          · omega
        have src' : Has sx src (body v) := hv.keep sz_sx fun z _ _ => i5 z (.inl (by omega)) (by omega)
        obtain ⟨TG, hTG⟩ : ∃ TG, TG = tag o P yy name P.i jj jj (if s = 1 then syms R.f v jj else v) := ⟨_, rfl⟩
        have lT : TG.length = 32 := by rw [hTG, tag, Big.take, ot_length_tab]
        have bT : IsBytes TG := by
          rw [hTG, tag, ← ot_take_mod]
          intro z hz
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hz
          exact Nat.mod_lt _ (by decide)
        rw [← hTG] at sc'
        vc_cut t.toList = TG ∧ Bnd sx 256 ∧ ∀ z, s = 0 ∨ z < buf ∨ buf + LB ≤ z → rd sx z = rd sx₀ z
        · vc_split
          · vc_step 1
            rw [lz] at h_j_bytes
            vc_call ot_tag_run O T yy name jj v ei (hj.trans ej) rfl rfl sz_t ⟨s1, s2⟩ (pk jj mem ne) ht hm
              (by rw [h_j_bytes.1, ← lv]; exact src'.slice) hl
            vc
            rw [if_neg (by omega)] at hTG
            exact ⟨h_j_tag.trans hTG.symm, i3, fun _ _ => rfl⟩
          · have s1' : s = 1 := by omega
            obtain ⟨a1, a3⟩ := h1 s1'
            rw [if_pos s1'] at hTG
            have g1 := ot_groups_le (f := R.f) v.p.length
            have g2 := ot_groups_le (f := R.f) v.q.length
            have e5 := eLB jj
            have e6 := ot_syms_len R.f v jj
            vc_step 2
            have egp : gp = groups R.f v.p.length := by rw [hgp, hf, ef]; rfl
            have egq : gq = groups R.f v.q.length := by rw [hgq, hf, ef]; rfl
            have egl := congrArg lenP egp
            obtain ⟨sp, sq⟩ := has_append.1 src'
            rw [length_encP] at sq
            have eg : groups f v.p.length = gp ∧ groups f v.q.length = gq := by rw [egp, egq, hf, ef]; exact ⟨rfl, rfl⟩
            have es : syms f v jj = syms R.f v jj := by rw [hf, ef]
            vc_call ot_symP_run O (f := f) v jj rfl (by rw [hj, ej]) sp i3 (by omega) l1 (by rw [eg.1, egp]; omega) (by rw [eg.1, egp]; omega) (by omega)
            rw [eg.1, es] at h_j_symbols
            obtain ⟨p1, p2, p3⟩ := h_j_symbols
            have p0 := p1.1
            vc_step 2
            rw [lz] at h_j_bytes h_j_bytes_0
            vc_call ot_symQ_run O (f := f) v jj rfl (by rw [hj, ej]) (by
              rw [h_j_bytes_0.1]; exact sq.keep p0 fun z h2 h3 => p1.2 z (by rw [length_encQ] at h3; rw [egp]; omega)) p2 (by omega) l2
              (by rw [eg.2, h_j_bytes.1, egp, egq]; omega) (by rw [eg.2, h_j_bytes.1, h_j_bytes_0.1, egp, egq]; omega) (by omega)
            rw [eg.2, es, h_j_bytes.1] at h_j_symbols
            obtain ⟨q1, q2, q4⟩ := h_j_symbols
            have q0 := q1.1
            have lp : (encP (syms R.f v jj).p).length = lenP gp := by rw [length_encP, syms, ot_length_tab, egp]
            have q3 : Has sx buf (body (syms R.f v jj)) :=
              has_append.2 ⟨p3.keep q0 fun z _ h3 => q1.2 z (by omega), by rw [lp]; exact q4⟩
            clear h_j_bytes h_j_bytes_0
            vc_step 1
            rw [lz, egp] at h_j_bytes
            vc_call ot_tag_run O T yy name jj (syms R.f v jj) ei (hj.trans ej) (by rw [egp, syms, ot_length_tab]) (by rw [egq, syms, ot_length_tab])
              sz_t ⟨s1, s2⟩ (pk jj mem ne) ht hm (by rw [h_j_bytes.1, egq, ← e6]; exact q3.slice)
              (by rw [syms, ot_length_tab, ot_length_tab]; omega)
            vc
            exact ⟨h_j_tag.trans hTG.symm, q2, fun z hz => (q1.2 z (by omega)).trans (p1.2 z (by omega))⟩
        · obtain ⟨c1, c2, c3⟩ := hcut
          vc
          rw [Nat.min_eq_left hc_0, sc', List.length_append, lT]
          refine ⟨by omega, by omega, c2.splice (Pf.bnd_of_bytes c1 bT), has_append.2 ⟨?_, ?_⟩, fun z hz hz' => ?_⟩
          · exact i4.keep (by rw [size_splice]; omega) fun z h2 h3 => by rw [rd_splice_out (by omega), c3 z (by omega)]
          · rw [← i1, ← c1]; exact Has.splice (by omega)
          · rw [rd_splice_out (by omega), c3 z hz', i5 z hz hz']
      · have e : jj = P.i := Fin.ext (by omega)
        rw [if_pos e, List.append_nil] at sc'
        vc
        rw [Nat.min_eq_left hc_0, sc']
        exact ⟨i1, by omega, i3, i4, i5⟩
    · vc
      rw [Nat.min_eq_right (by omega)] at i1 i2 i4 ⊢
      exact ⟨i1, i2, i3, i4, i5⟩
  · vc
    rw [Nat.min_eq_right n2] at inv
    exact ⟨inv.1, by omega, sz_sx, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2⟩
end Threshold.JPf
