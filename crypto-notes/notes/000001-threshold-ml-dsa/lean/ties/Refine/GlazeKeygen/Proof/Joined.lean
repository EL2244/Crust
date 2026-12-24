import Refine.GlazeKeygen.Proof.Late
import Refine.GlazeKeygen.Proof.Store
/-! # The keys of an honest run -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Glaze.Start (reciprocal root)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_need run_take run_done run_num run_pure)
open Refine.Glaze.Dealer (AddsUp total Ready Paired)
namespace Jn

alias bound := Pingo.Kg.bind_ok
theorem needed {c : Prop} {e s v} (h : (Pingo.need c e s).run = some (.ok v)) : c ∧ v.2 = s := by
  rw [run_need] at h; split at h <;> cases h; exact ⟨‹_›, rfl⟩
/-- What a string loads as does not depend on the name and the certificate under which it loads. -/
theorem loaded_one {C desc kid kid' i cert cert' m a b} (h : (loaded C desc kid i cert m).run = some (.ok a))
    (h' : (loaded C desc kid' i cert' m).run = some (.ok b)) : a.1 = b.1 := by
  have out {kid cert a} (h : (loaded C desc kid i cert m).run = some (.ok a)) : ∃ s j x y z, (setup C desc m).run = some (.ok s) ∧
      (Pingo.num s.2).run = some (.ok j) ∧ (Pingo.take (256 + s.1.opening) j.2).run = some (.ok x) ∧
      (Pingo.take (s.1.c.body j.1 + 32) x.2).run = some (.ok y) ∧ (s.1.read x.1 []).run = some (.ok z) ∧ a.1 = ⟨z.1, j.1, y.1.take (s.1.c.body j.1)⟩ := by
    obtain ⟨s, e1, h⟩ := bound h
    obtain ⟨j, e2, h⟩ := bound h
    obtain ⟨x, e3, h⟩ := bound h
    obtain ⟨u, e4, h⟩ := bound h
    obtain ⟨y, e5, h⟩ := bound h
    obtain ⟨d, e6, h⟩ := bound h
    rw [run_done] at e6
    split at e6 <;> cases e6
    obtain ⟨w, e7, h⟩ := bound h
    obtain ⟨t, -, h⟩ := bound h
    obtain ⟨z, e8, e7⟩ := bound e7
    obtain ⟨_, -, e7⟩ := bound e7
    obtain ⟨_, -, e7⟩ := bound e7
    obtain ⟨_, -, e7⟩ := bound e7
    rw [‹y.2 = []›] at e8
    cases h; cases e7
    exact ⟨s, j, x, y, z, e1, e2, e3, (needed e4).2 ▸ e5, e8, rfl⟩
  obtain ⟨s, j, x, y, z, a1, a2, a3, a4, a5, a6⟩ := out h
  obtain ⟨s', j', x', y', z', b1, b2, b3, b4, b5, b6⟩ := out h'
  obtain rfl : s = s' := by simpa using a1.symm.trans b1
  obtain rfl : j = j' := by simpa using a2.symm.trans b2
  obtain rfl : x = x' := by simpa using a3.symm.trans b3
  obtain rfl : y = y' := by simpa using a4.symm.trans b4
  obtain rfl : z = z' := by simpa using a5.symm.trans b5
  rw [a6, b6]
theorem loaded_party {C desc kid i cert m a s} (h : (loaded C desc kid i cert m).run = some (.ok a)) (hs : (setup C desc []).run = some (.ok (s, []))) :
    i < s.c.N ∧ a.1.i = i := by
  obtain ⟨s', e1, h⟩ := bound h
  obtain rfl : s' = (s, m) := by simpa using e1.symm.trans ((setup_ok hs).2.2.2.2.2.2.2 m)
  obtain ⟨j, -, h⟩ := bound h
  obtain ⟨x, -, h⟩ := bound h
  obtain ⟨u, e4, h⟩ := bound h
  obtain ⟨_, -, h⟩ := bound h
  obtain ⟨_, -, h⟩ := bound h
  obtain ⟨_, -, h⟩ := bound h
  obtain ⟨_, -, h⟩ := bound h
  cases h
  exact ⟨(needed e4).1.2 ▸ (needed e4).1.1, (needed e4).1.2⟩
theorem admit_rest {st : Store} (f : Facts st.c) (l : List (ℕ × List ℕ)) {v} (h : (l.mapM st.admit []).run = some (.ok v)) : v.2 = [] := by
  induction l generalizing v with
  | nil => cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨u, e, h⟩ := bound h
    obtain ⟨w, e', h⟩ := bound h
    rw [Sto.admit_run st f] at e
    split at e <;> cases e
    cases h; exact ih (v := w) e'
theorem polys_at (n : ℕ) (f : V) {j : ℕ} (hj : j < n) (c : Fin 256) : ((polysOf n f)[j]!)[c] = f (256 * j + c) := by
  rw [list_at _ _ (by simpa [polysOf] using hj)]; simp [polysOf]
/-- Shares whose sum less D u has the image D t add up to the key of the record. -/
theorem adds_up {x : Record} {f} (e : f = x.s.c.first.format) (A : Glaze.Dealer.Matrix f) (hA : HEq A (x.s.c.matrix x.rho)) (lr : x.rho.length = 32)
    (D : ℤ) (u shares) (key : V) (h1 : ∀ j < x.s.c.polys, ∀ c : Fin 256, ((total D u shares j)[c] : Fq) = D * key (256 * j + c))
    (h2 : ∀ e < 256 * x.s.c.par.k, x.t e = x.s.c.image x.rho (key ·) e) : AddsUp A (Fips204.pkDecode (Mldsa.par (Glaze.setOf f)) x.pk).2 x.t0 D u shares := by
  subst e
  cases hA
  rw [Record.pk, (Glaze.Steer.pk_back _ _ lr _ fun j i => by
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]; have := Fips204.power2Round_spec (x.t (256 * j + i)); omega).1]
  ext j hj i hi
  have hj : j < x.s.c.par.k := hj
  have := h2 (256 * j + i) (by omega)
  have p := Fips204.power2Round_spec (x.t (256 * j + i))
  have e1 : (Glaze.Dealer.image (x.s.c.matrix x.rho) (total D u shares))[j][i] =
      x.s.c.image x.rho (fun e => ((total D u shares (e / 256))[e % 256]! : ℤ)) (256 * j + i) := by
    unfold Class.image
    dsimp only
    rw [show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega, vec_at _ _ hj, vec_at _ _ hi, Glaze.Dealer.image]
    have v (a : ℕ) : Fips204.toRq (total D u shares a) = .ofFn fun b : Fin 256 => (((total D u shares ((256 * a + b) / 256))[(256 * a + b) % 256]! : ℤ) : Fq) :=
      Vector.ext fun b hb => by
        simp only [Fips204.toRq, Vector.getElem_map, Vector.getElem_ofFn]
        rw [show (256 * a + b) / 256 = a by omega, show (256 * a + b) % 256 = b by omega, vec_at _ _ hb]
    simp only [Fips204.modq, Vector.map_ofFn, Function.comp_def, v]
  rw [e1, image_congr _ _ (y := (D : Fq) • fun e => (key e : Fq)) fun e he => ?_, image_smul, ← this]
  · simp only [Fips204.modq, Fips204.toRq, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin, Record.t0]
    rw [show ((polysOf x.s.c.par.k fun e => (Fips204.power2Round (x.t e)).2)[j]!)[i] = _ from polys_at _ _ hj ⟨i, hi⟩]
    have := congrArg (Int.cast : ℤ → Fq) (show _ = (Fips204.power2Round (x.t (256 * j + i))).1 * 2 ^ 13 + (Fips204.power2Round (x.t (256 * j + i))).2 from p.1)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    conv_lhs => rw [this]
    push_cast; ring
  · have m : e % 256 < 256 := Nat.mod_lt _ (by decide)
    rw [vec_at _ _ m]
    exact (h1 _ (by omega) ⟨_, m⟩).trans (by simp [Nat.div_add_mod])
end Jn
open Jn

theorem joined : Joined := by
  intro _ C h desc cert kid set n stored s K W I w tables g file hC ok hw hI hd sent ed ne each hf
  obtain ⟨x, st, -, vx, eu, et, all⟩ := ends C h ok hd sent
  have one (i : Usize) (hi : i ∈ set.val) : i.val < h.s.c.N ∧ (st i.val).i = i.val ∧ IsStore (s i) (st i.val) ∧ ∃ y, Sto.Full reciprocal root (st i.val) (K i) y ∧
      y.row.1.number = n ∧ y.set = nats set.val ∧ ∀ e < 256 * h.s.c.polys, (y.share e : Fq) = (h.world i.val).share (nats set.val).toFinset e := by
    obtain ⟨eb, e1, ⟨a, v, ea, e2, ev⟩, -⟩ := each i hi
    obtain ⟨y, l, is⟩ := (load_does hw hC desc (stored i) cert kid i).out e1
    rw [ed, eb] at l
    obtain ⟨lt, ei⟩ := loaded_party l hd
    obtain ⟨-, -, l', -, -, keys⟩ := all i lt
    have same := loaded_one l l'
    rw [same] at is ei
    obtain ⟨⟨ys, r⟩, run, full⟩ := (Sto.keys_full hw is a (by simp [ea]) hI).out e2
    rw [show asks a.val = [(n.val, nats set.val)] by rw [ea]; rfl] at run
    obtain ⟨u, eu, -⟩ := bound run
    obtain ⟨z, run', named, vals⟩ := keys _ u.1 (by rw [eu, ← admit_rest is.record.setup.cls.facts _ eu])
    obtain rfl : ys = z := (Prod.mk.inj (Except.ok.inj (Option.some.inj (run.symm.trans run')))).1
    rw [ev] at full
    obtain ⟨k, rfl, fk⟩ : ∃ k, ys = [k] ∧ Sto.Full reciprocal root (st i.val) (K i) k := by
      cases full with | cons a b => cases b; exact ⟨_, rfl, a⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at named
    exact ⟨lt, ei, is, k, fk, UScalar.eq_of_val_eq named.1, named.2, fun e he => named.2 ▸ (vals k (by simp) e he).1⟩
  have ex (i : Usize) (hi : i ∈ set.val) : (st i.val).x = x := (all i (one i hi).1).2.2.2.1
  obtain ⟨i₀, m₀⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨-, -, is₀, y₀, f₀, n₀, s₀, -⟩ := one i₀ m₀
  obtain ⟨ρ, mρ, en, ig, eg, tb⟩ := group_out hw is₀.record (each i₀ m₀).2.2.2.2
  rw [ex i₀ m₀] at mρ ig
  obtain ⟨A, L, hA, made⟩ := ig.made file (ig.parts.1 ▸ hf)
  have xs : x.s = h.s := by
    obtain ⟨a, e1, r⟩ := bound vx
    obtain rfl : a = (h.s, []) := by simpa using e1.symm.trans hd
    obtain ⟨b, e2, r⟩ := bound r
    obtain ⟨_, -, r⟩ := bound r
    obtain ⟨_, -, r⟩ := bound r
    obtain ⟨_, -, r⟩ := bound r
    rw [← (Prod.mk.inj (Except.ok.inj (Option.some.inj r))).1]
    obtain ⟨_, -, e2⟩ := bound e2
    obtain ⟨_, -, e2⟩ := bound e2
    obtain ⟨_, -, e2⟩ := bound e2
    cases e2; rfl
  have F : Facts h.s.c := Hon.facts_of hd
  have ids : (set.val.map K).map (·.id.val) = nats set.val := by
    rw [List.map_map]
    exact List.map_congr_left fun i hi => by obtain ⟨-, e, -, y, f, -⟩ := one i hi; exact f.is.names.1.trans e
  have row (i : Usize) (hi : i ∈ set.val) {y} (f : Sto.Full reciprocal root (st i.val) (K i) y) (e : y.row.1.number = n) : y.row = ρ :=
    Sto.row_one F (by have := f.admitted.row.1; rwa [Store.c, ex i hi, xs] at this) (xs ▸ mρ) (e.trans en.symm)
  have ad := f₀.admitted
  rw [row i₀ m₀ f₀ n₀, s₀] at ad
  obtain ⟨-, -, ef, eT, eN, -, sz⟩ := F.rows ρ (xs ▸ mρ)
  have below (j) (hj : j ∈ nats set.val) : j < h.s.c.N := by have := ad.below j hj; rwa [Store.c, ex i₀ m₀, xs] at this
  refine ⟨A, L, made, ⟨?_, fun k hk => ?_, fun k hk => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk; exact (each i hi).2.2.2.1.2, ?_⟩, fun a ma b mb => ?_⟩
  · rw [ids]
    refine ⟨by rw [ad.set.2.2.1, ← ig.parts.1]; rfl, ad.set.1, fun j hj => by show j < g.row.n.val; rw [ig.parts.1, eN]; exact below j hj, fun k hk => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
    obtain ⟨-, -, -, y, f, -, e, -⟩ := one i hi
    exact f.is.names.2.1.trans e
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
    obtain ⟨-, -, is, y, f, e, -⟩ := one i hi
    have := f.fits is.record.setup.cls.facts (by rw [ex i hi, row i hi f e]; exact ig) (by rw [row i hi f e]; exact eg) (group_tag hw ig tb hf)
    exact ⟨f.ok, this.1, this.2.1, this.2.2 (each i hi).2.2.2.1.1⟩
  · obtain ⟨er, pub, cen, -⟩ := ig.parts
    have eD : (setting g).scale = h.s.c.D := by simp only [setting, er, eT, eN]; rfl
    have lr : x.rho.length = 32 := by rw [← pub.2.2.1, bytes_length]; simp
    rw [show (setting g).pk = x.pk from pub.2.2.2.1, pub.2.2.2.2, cen, eD]
    refine adds_up (by rw [er, ef, xs]) A hA lr _ _ _ (h.key - h.centre) (fun j hj c => ?_) fun e he => by rw [xs] at he ⊢; simpa using et e he
    rw [xs] at hj
    have lt : 256 * j + c < 256 * h.s.c.polys := by have := c.2; omega
    have w0 : (h.world 0).c = h.s.c := ((after ok hd 2 (by norm_num) fun m hm => sent m (by omega)).fixed 0 (by have := F.sizes; omega)).2.1
    have sum := congrFun (adds (h.world 0) (nats set.val).toFinset (w0 ▸ F.sizes.2.1.le) (by have := F.sizes.1; rw [w0]; omega)
      (fun j hj => Finset.mem_range.2 (w0 ▸ below j (List.mem_toFinset.1 hj))) (w0 ▸ ad.card ▸ (F.listed.2.2.2.1 _ sz).1)) (256 * j + c)
    have shares : (((((set.val.map K).map fun k => (keyOf k).share).map fun v => (v[j]!)[c]).sum : ℤ) : Fq) =
        ((∑ i ∈ (nats set.val).toFinset, Held.share { h.world 0 with i } (nats set.val).toFinset) (256 * j + c) : ℤ) := by
      rw [Finset.sum_apply, List.sum_toFinset _ (ad.set.1.imp ne_of_lt), Int.cast_list_sum, Int.cast_list_sum, nats]
      simp only [List.map_map]
      refine congrArg _ (List.map_congr_left fun i hi => ?_)
      obtain ⟨-, -, -, y, f, -, -, e⟩ := one i hi
      have v := f.is.values.1
      rw [Store.c, ex i hi, xs] at v
      simp only [Function.comp, v, polys_at _ _ hj]
      exact e _ lt
    simp only [total, Fin.getElem_fin, Vector.getElem_ofFn, Int.cast_sub, Int.cast_mul, Pi.sub_apply, mul_sub] at shares ⊢
    rw [shares, sum, w0]
    congr 1
    · simp [Honest.key]
    · congr 1
      unfold Record.centre
      rw [xs]
      split
      · rename_i r
        simp only [Option.elim_some]
        rw [show ((polysOf h.s.c.polys fun e => (x.u e).valMinAbs)[j]!)[c.val] = _ from polys_at _ _ hj c, ZMod.coe_valMinAbs]
        exact eu _ (by rw [Class.centred, if_pos r]; exact lt)
      · rename_i r
        simp [Honest.centre, r]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ma
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 mb
    obtain ⟨li, ei, -, y, f, -⟩ := one i hi
    obtain ⟨lj, ej, -, y', f', -⟩ := one j hj
    have p := f.is.values.2.2.2.2
    have p' := f'.is.values.2.2.2.2
    rw [Store.c, ex i hi, xs] at p
    rw [Store.c, ex j hj, xs] at p'
    show (strs (K i).pairs.val)[(K j).id.val]! = (strs (K j).pairs.val)[(K i).id.val]!
    rw [p, p', f.is.names.1, f'.is.names.1, ei, ej, Hon.range_at _ _ _ li, Hon.range_at _ _ _ lj]
    by_cases c : j.val = i.val
    · rw [c]
    · exact (all i li).2.2.2.2.1 j lj c

end Refine.GlazeKeygen
