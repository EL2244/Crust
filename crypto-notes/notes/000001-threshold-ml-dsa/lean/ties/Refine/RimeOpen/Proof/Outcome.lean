import Refine.RimeOpen.Proof.Commit
import Refine.RimeOpen.Proof.Rule
import Refine.RimeOpen.Proof.Residue
import Refine.Rime.Proof.SessionAnswer
/-! # open.rs: the outcomes of the attempts -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open ControlFlow Sess
attribute [local irreducible] valuesAt gaussianSample floorOn short Rime.le
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
variable {r : open.OpenRevealed} {k : Token ℓ (φ.world κ)} {c : Content ℓ}
variable (g a k) in
/-- What Sign reads at each attempt. -/
structure IsValues (row : params.Row) (v : open.Values) (tau : Dig) : Prop where
  (place : AtPlace ℓ v.at (placeOf ℓ a.i k.S.1)) (share : IsPair 512 v.share (shareOf a.E a.i k.S)) (image : IsVq 6 v.image.val (rowImage g a.i k.S))
  (table : ExpsAre v.table (placeOf ℓ a.i k.S.1).Z)
  (coins : v.coins.val.map (·.val) = (List.range (ℓ.K + 4)).map fun j => Rime.le (B.take 8 (φ.F a.rootKey 5 j tau)))
section
omit X
theorem place_at {row : params.Row} (hr : IsRowOpen row ℓ) {m : Usize} {P : Place} (h : AtPlace ℓ m P) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Place) row.places m ⦃ p => IsPlace p P ∧ Sane P ⦄ := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  have l := hr.places.length_eq
  step as ⟨p, hp⟩
  exact ⟨by rw [hp, ← e]; exact List.Forall₂.get hr.places (by omega) lt, places_sane ℓ hr.mem P (List.mem_of_getElem? h)⟩
theorem live_at {l : List Usize} {K : ℕ} {pick : Key} (h : AreLive l K pick) (m : Fin K) : l.length = K ∧ (l[m.val]!).val = (live K pick m).val := by
  have n := left_length K pick
  refine ⟨by simpa [n] using congrArg List.length h, ?_⟩
  rw [← nats_get, h, live, getElem!_pos _ _ (by simp [n]), List.getElem_map, List.getD_eq_getElem _ _ (by simp [n])]
/-- The steps on the code of the rule and the bit of Short. -/
theorem codes_spec (code sh : U8) (hc : code.val = 1 ∨ code.val = 2 ∨ code.val = 3) (hs : sh.val ≤ 1) {β : Type} {P : β → Prop}
    (f : U8 → Result β) (hf : ∀ i7 : U8, (code &&& 1#u8 &&& ~~~ i7 &&& sh).val = (if code.val = 1 then sh.val else 0) →
      (∀ (g : U8 → Result β), (∀ i11 : U8, (code ^^^ i11).val = (if code.val = 1 ∧ sh.val = 0 then 3 else code.val) → g i11 ⦃ P ⦄) →
        ((((code &&& 1#u8 &&& ~~~ i7) ^^^ (code &&& 1#u8 &&& ~~~ i7 &&& sh)) <<< 1#i32 : Result U8) >>= g) ⦃ P ⦄) → f i7 ⦃ P ⦄) :
    ((code >>> 1#i32 : Result U8) >>= f) ⦃ P ⦄ := by
  have e : code = 1#u8 ∨ code = 2#u8 ∨ code = 3#u8 := hc.imp UScalar.eq_of_val_eq (Or.imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq)
  have e' : sh = 0#u8 ∨ sh = 1#u8 := by simp only [UScalar.eq_equiv]; simp; omega
  step as ⟨i7, h7⟩
  have : i7 = 0#u8 ∧ code = 1#u8 ∨ i7 = 1#u8 ∧ (code = 2#u8 ∨ code = 3#u8) := by
    rcases e with rfl | rfl | rfl <;> simp [UScalar.eq_equiv, h7]
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> rcases e' with rfl | rfl <;> refine hf _ (by decide) fun g hg => ?_ <;>
    step as ⟨i, hi⟩ <;> refine hg i ?_ <;> rw [UScalar.val_xor, hi, show U8.size = 256 by simp [U8.size, U8.numBits]] <;> decide
theorem short_small {P : Place} (hP : Sane P) {z : Vec 5 ℤ} {res} (h : short P z res = true) (i) :
    ((2 ^ 19 - z i) % 2 ^ 20).toNat = (2 ^ 19 - z i).toNat := by
  have a : (z i).natAbs ≤ (1058 * P.V).sqrt :=
    (Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)).trans (by
      unfold short at h; exact of_decide_eq_true (Bool.and_eq_true _ _ ▸ h).1)
  have b : (1058 * P.V).sqrt < 2 ^ 19 := Nat.sqrt_lt'.2 (by have := hP.2.1; omega)
  omega
end
/-- The outcome from the verdict and the test Short. -/
def settle (t : Verdict) (sb : Bool) (z : Vec 5 ℤ) (res : Vec 6 ℤ) (cs : Seed) : Outcome × Vec 6 ℤ := match t with
  | .accept => (if sb then .answer z else .mark, res) | .excuse => (.excuse cs, 0) | .mark => (.mark, 0)
omit X in
theorem settle_spec (t : Verdict) (sb : Bool) (z res cs) (c : Challenge) (l : List (Challenge × Vec 5 ℤ × Vec 6 ℤ)) :
    (if verdictCode t = 1 ∧ sb.toNat = 0 then 3 else verdictCode t) = codeOf (settle t sb z res cs).1 ∧
    (codeOf (settle t sb z res cs).1 = 1 → sb = true ∧ (settle t sb z res cs).1 = .answer z) ∧
    (if (if verdictCode t = 1 then sb.toNat else 0) = 1 then l ++ [(c, z, res)] else l) =
      l ++ (answerOf (some ⟨[], [], c⟩) (settle t sb z res cs)).toList := by
  cases t <;> cases sb <;> simp [settle, verdictCode, codeOf, answerOf]
omit X in
theorem outcome_eq (S : SignerSet (G φ κ)) (w : Values ℓ) (i : Index ℓ) (ch : Challenge) (U R : ℕ) {z res}
    (hz : z = ((w.nonce i).getD 0).1 + scale ch (shareOf a.E a.i S).1)
    (hr : res = centred (g.A.app (modq z) - scale ch (rowImage g a.i S) - decodeHigh (w.high g.A i))) : outcome g a.toShare S w i ch U R =
    settle (floorRule (placeOf ℓ a.i S.1) ch (shareOf a.E a.i S) ((w.nonce i).getD 0) (dither (w.dv.getD 0) i) U R)
      (short (placeOf ℓ a.i S.1) z res) z res (w.seed i).2 := by
  subst hz hr
  unfold outcome settle
  dsimp only
  generalize floorRule _ _ _ _ _ _ _ = t
  cases t <;> with_reducible rfl
/-- One attempt with a pick. -/
theorem outcome_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed O g a r k c) (v : open.Values)
    (hv : IsValues g a k x.g.row v (valuesAt O g a k).tau) (j : Usize) {i : Index ℓ} (hj : j.val = i.val) (p : rime.steer.Pick) (hp : Chal 49 p.c)
    (o : open.Outcomes) {l} (ho : IsSums o.sums l) (hl : l.length < 256) (h1 : o.codes.val.length < 256) (h2 : o.responses.val.length ≤ 3200 * 256) :
    open.Signer.outcome x r v j p o ⦃ o' =>
      let R := outcome g a.toShare k.S (valuesAt O g a k) i (pz p.c) (Rime.le (xor ((valuesAt O g a k).cell i).2.2 (hs O (.floor c.ct a.i i))))
        (Rime.le (φ.F.use a.rootKey (.coins (valuesAt O g a k).tau) (.ofNat _ i)))
      (∃ d : U8, o'.codes.val = o.codes.val ++ [d] ∧ d.val = codeOf R.1) ∧ (∃ y : Bytes, bytes o'.responses.val = bytes o.responses.val ++ y ∧
        y.length = 3200 ∧ (codeOf R.1 = 1 → y = outcomeBytes R.1)) ∧
      IsSums o'.sums (l ++ (answerOf (some ⟨[], [], pz p.c⟩) R).toList) ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem; have := i.isLt; have h6 := h.keyed.row.level.k
  obtain ⟨n1, n2, n3⟩ := hr.c'.drawn
  obtain ⟨⟨y, e0, hy⟩, hi⟩ := n3 i i.isLt
  have sds := hr.c'.seeds
  have cell := congrFun (val_cell O g a k) i
  have bl := hr.c'.blur
  generalize valuesAt O g a k = w at *
  unfold open.Signer.outcome
  refine spec_bind (place_at h.keyed.row hv.place) fun pl ⟨q1, q2⟩ => ?_
  step as ⟨y', ey⟩
  obtain rfl : y' = y := by rw [ey]; simp only [hj]; exact (List.getElem_eq_iff _).2 e0
  refine spec_bind (times_spec h.keyed.row.level p.c _ hp hv.share (by norm_num) (by norm_num)) fun w1 hw => ?_
  refine spec_bind (energy_spec w1 hw.1 hw.2.1 (both_of hw (by norm_num))) fun q ⟨g1, g2, g3⟩ => ?_
  refine spec_bind (exponent_spec _ _ y' w1 q hw.1 hy.1 hw.2.1 (both_of hw (by norm_num)) (both_of hy (by norm_num))
    (by simp) (by rw [q1.lnMZ]; have := q2.2.2.1; omega) g1 (by omega)) fun E ⟨hE, hE'⟩ => ?_
  refine spec_bind (vec_index _ j (by rw [sds.1]; omega)) fun b hb => spec_bind (coin_part b) fun s hs' => ?_
  refine spec_bind (coin_seed_spec hX h.keyed h.party j hj s (by rw [hs', hb, hj]; exact (sds.2 i).2)) fun w2 hw2 => ?_
  refine spec_bind (coin_spec hX h.keyed h.party j hj w2 hw2 r.ssid) fun u hu => spec_bind (z_open h.keyed.row hv.place) fun z hz => ?_
  refine spec_bind (blur_spec _ bl j (by omega)) fun bl' ⟨b1, b2⟩ => ?_
  have lc : v.coins.val.length = ℓ.K + 4 := by simpa using congrArg List.length hv.coins
  refine spec_bind (vec_index _ j (by omega)) fun co hco => ?_
  have li : i.val < v.coins.val.length := lc.symm ▸ i.isLt
  have eco : co.val = Rime.le (φ.F.use a.rootKey (.coins w.tau) (.ofNat _ i)) := by
    have := congrArg (fun l : List ℕ => l[i.val]?) hv.coins
    simp only [List.getElem?_map, List.getElem?_range i.isLt, List.getElem?_eq_getElem li, Option.map_some, Option.some.injEq] at this
    rw [hco, hj, getElem!_pos v.coins.val i.val li, this]
    refine congrArg Rime.le (funext fun t => ?_)
    have := t.isLt
    simp only [Prf.use, Block.cut, B.take, B.slice, Fin.val_ofNat, Nat.mod_eq_of_lt (show i.val < 160 by omega), dif_pos (show 0 + t.val < 136 by omega)]
    congr 1; exact Fin.ext (by simp; omega)
  refine spec_bind (rule_spec q1 q2 z hz _ hv.table E q bl' u co hE' ⟨g2, g3⟩ b2) fun code hcode => ?_
  rw [hE, g1, b1, hu, eco, q1.lnMZ, hy.2.1, hr.ssid, ← show (w.cell i).2.2 = (hs O (.cs g.gid a.i i (w.seed i).2)).2 from congrArg (·.2.2) cell, hj,
    show 2 * (((1#u64).val : ℕ) : ℤ) = 2 by rfl] at hcode
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have s1 := hy.1.1; have s2 := hw.1.1
  have bw : ∀ t < 256 * 5, |coef y'.one.val t| ≤ 2 ^ 21 ∧ |coef w1.one.val t| ≤ 49 * 512 := fun t ht =>
    ⟨by exact_mod_cast in_abs hy.2.2.1 (by omega), by exact_mod_cast in_abs hw.2.2.1 (by omega)⟩
  have ws : w1.one.slice.val = w1.one.val := rfl
  refine spec_bind (add_times_spec _ _ w1.one.slice (by rw [Slice.length, Slice.length, deref_val, ws, s1, s2]) fun t ht => ?_) fun s3 ⟨t1, t2⟩ => ?_
  · have := bw t (by rwa [Slice.length, ws, s2] at ht)
    simp only [deref_val, ws, abs_le, abs_lt] at this ⊢; simp; omega
  generalize hd : alloc.vec.Vec.deref (⟨s3⟩ : alloc.vec.Vec Poly) = s4
  have dv : s4.val = s3.val := by rw [← hd]; exact deref_val _
  have l3 : s4.val.length = 5 := dv ▸ t1.trans s2
  replace t2 : ∀ t < 256 * 5, coef s4.val t = coef w1.one.val t + coef y'.one.val t := fun t ht => by
    have := t2 t (by rwa [Slice.length, ws, s2])
    rw [deref_val, ws] at this
    rw [dv, this]; simp
  have ez : vz 5 s4.val = ((w.nonce i).getD 0).1 + scale (pz p.c) (shareOf a.E a.i k.S).1 := funext fun t => by
    rw [← hy.2.1, ← show vz 5 w1.one.val = scale (pz p.c) (shareOf a.E a.i k.S).1 from congrArg Prod.fst hw.2.1, Pi.add_apply, add_comm]
    exact t2 t (by have := t.isLt; omega)
  have bz : In (-(2 ^ 25)) (2 ^ 25 + 1) s4.val := in_of fun t ht => by
    have := bw t (by omega); rw [t2 t (by omega)]; simp only [abs_le] at this; omega
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  rw [h6] at e3 e5
  step as ⟨s6, e6, _⟩
  refine spec_bind (residue_spec h.keyed _ l3 p.c hp _ s6 (x := rowImage g a.i k.S) (by rw [deref_val]; exact hv.image)
    (hi := w.high g.A i) ⟨by rw [e6]; simp [List.slice]; omega, fun t => ?_⟩) fun res ⟨r1, r2, r3⟩ => ?_
  · have := t.isLt
    rw [Values.high, ← hi t, coef, coef, e6, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, e3, hj,
      show (1536 * i.val + t.val) / 256 = 6 * i.val + t.val / 256 by omega, show (1536 * i.val + t.val) % 256 = t.val % 256 by omega]
  have hc : code.val = 1 ∨ code.val = 2 ∨ code.val = 3 := by rw [hcode]; generalize floorOn _ _ _ _ _ _ = t; cases t <;> simp [verdictCode]
  obtain ⟨sh, es, hsh⟩ := spec_imp_exists (short_spec q2 pl.v q1.v s4 res.deref l3 (by rw [deref_val]; exact r1))
  rw [deref_val] at hsh
  have le1 : sh.val ≤ 1 := by rw [hsh]; exact Bool.toNat_le _
  refine codes_spec code sh hc le1 _ fun i7 c1 c2 => ?_
  rw [es, bind_tc_ok]
  refine c2 _ fun i11 c3 => ?_
  step as ⟨v6, e7⟩
  refine spec_bind (put_response_spec _ _ ⟨l3, bz⟩ (by omega)) fun v8 e8 => ?_
  refine spec_bind (sums_add ho hl p.c hp _ _ ⟨l3, bz⟩ (by
    rw [deref_val]; exact ⟨r1, fun t ht u hu => by have := r2 t ht u hu; omega⟩) _ (by rw [c1]; split <;> omega)) fun s12 e9 => (spec_ok _).2 ?_
  rw [c1, deref_val, hsh, hcode] at e9
  have c3' := c3.trans (by rw [hsh, hcode])
  rw [outcome_eq k.S w i _ _ _ ez r3, floorRule]
  obtain ⟨u1, u2, u3⟩ := settle_spec _ (short (placeOf ℓ a.i k.S.1) (vz 5 s4.val) (vz 6 res.val)) (vz 5 s4.val) (vz 6 res.val) (w.seed i).2 (pz p.c) l
  refine ⟨⟨_, e7, c3'.trans u1⟩, ⟨_, e8, by simp [bitPack_length], fun e => ?_⟩, by rw [← u3]; exact e9⟩
  rw [(u2 e).2]
  exact congrArg _ (funext (short_small q2 (u2 e).1))
end Rime.Tie.OpenTie
