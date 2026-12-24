import Refine.RangeKeys.Proof.Game.Plan
import Refine.Nilas.Proof.Game.Laws
/-! # The oracles of a call, the group and the draws -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

open Refine.Nilas (padBytes padOf field weights)

theorem plain_tabled (T : Table Y.sam) (a : Rho × Mat) (κ : Fin Y.U) (sid : Bytes) : Plain Y a (tabled (based Y a) T κ sid) :=
  ⟨fun l h1 h2 _ _ => funext fun x => by simp only [tabled, if_neg h1, if_neg h2],
    fun l h1 _ _ => funext fun x => funext fun n => by simp only [tabled, if_neg h1], rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Under a label that marks nothing, the guarded oracles answer as before. -/
theorem guarded_off (O : Oracles) {mark : Bytes → Bytes → Option (Bytes × Bytes × Vals)} {l : Bytes} (h : ∀ x, mark l x = none) :
    (guarded O mark).g l = O.g l ∧ (guarded O mark).gq l = O.gq l ∧ (guarded O mark).values l = O.values l :=
  ⟨funext fun x => by simp only [guarded, h, Option.elim_none], funext fun x => by simp only [guarded, h, Option.elim_none],
    funext fun x => funext fun n => by simp only [guarded, h, Option.elim_none]⟩
/-- The oracles of a call are the tabled ones, guarded under the labels of the dealer and of streams alone. -/
theorem for_cases (s : State Y) (κ l R x c) {P : Oracles → Prop} (h1 : P (tabled (based Y a) T κ x.sid))
    (h2 : ∀ mark, (∀ l, l ≠ label "range-keys/dealer" → l ≠ label "range-keys/stream" → ∀ z, mark l z = none) →
      P (guarded (tabled (based Y a) T κ x.sid) mark)) : P (oraclesFor T a k s κ l R x c) := by
  unfold oraclesFor; split
  · exact h2 _ fun l h h' z => (if_neg fun c => h c.1).trans (if_neg fun c => h' c.1)
  · exact h2 _ fun l _ h' z => Option.bind_eq_none_iff.2 fun _ _ => if_neg fun c => h' c.1
  · exact h1
theorem plain_for (s : State Y) (κ l R x c) : Plain Y a (oraclesFor T a k s κ l R x c) :=
  have p := plain_tabled T a κ x.sid
  for_cases s κ l R x c p fun _ h => ⟨fun l h1 h2 h3 h4 => (guarded_off _ (h l h3 h4)).1.trans (p.g l h1 h2 h3 h4),
    fun l h1 h2 h3 => (guarded_off _ (h l h2 h3)).2.2.trans (p.values l h1 h2 h3), rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem plain_based : Plain Y a (based Y a) := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Plain.lengths {O : Oracles} (h : Plain Y a O) (hY : Y.Ok) : Lengths O := by
  have L := hY.lengths
  refine ⟨h.kemKey ▸ L.kemKey, h.encaps ▸ L.encaps, h.decaps ▸ L.decaps, h.keygen ▸ L.keys, h.keygen ▸ L.once, ?_,
    fun k m r hk σ hσ => L.full k m r hk σ (by rw [h.sign] at hσ; simpa only [based, if_neg hk] using hσ), h.verify ▸ L.taken⟩
  rw [h.sign]
  intro set k m r σ hσ
  simp only [based] at hσ
  split_ifs at hσ with c1 c2
  · cases hσ; exact c2
  · cases hσ
  · exact L.made _ _ _ _ σ hσ
theorem frame_ok (h : Ready T a k grp) : (frame Y (groupOf a k)).Ok := by
  obtain ⟨-, -, -, -, -, b, B, -, R⟩ := h.ok.w
  exact ⟨h.group.ok, h.ok.shape, h.ok.corrupt, rfl, rfl, B.symm, rfl, rfl, rfl, b.symm, R.symm, rfl⟩
theorem lots_le (hY : Y.Ok) : Y.G.Λ ≤ 2 ^ 16 := by
  obtain ⟨h1, h2, h3, h4⟩ := hY.shape
  have cap : Y.row.cap ≤ 8192 := by
    have := List.mem_of_find?_eq_some hY.row
    revert this; generalize Y.row = r; revert r; decide
  have := hY.w.2.2.2.2.2.2.2.1
  have n := hY.size
  have : ((shapeOf Y.sh).nonces * (Y.f + 1) + Y.n - 1) / Y.n ≤ 8192 := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    have : (shapeOf Y.sh).nonces * (Y.f + 1) ≤ 8192 * Y.n :=
      Nat.mul_le_mul (h2.trans (by show Y.w.cap.val ≤ _; omega)) (by unfold Setting.f; omega)
    omega
  show (shapeOf Y.sh).keyLots + ((shapeOf Y.sh).nonces * (Y.f + 1) + Y.n - 1) / Y.n + _ ≤ _
  unfold Shape.keyLots; omega
theorem opBytes_length (op : Op) : (opBytes op).length = 51 := by simp [opBytes]
theorem opBytes_inj {op op' : Op} (h : opBytes op = opBytes op') : op = op' := funext fun j => by
  have e := fun o : Op => seedBytes_cut (List.ofFn o) j.val (by simp)
  have := congrArg number ((e op).symm.trans ((congrArg (cut · (3 * j.val) 3) h).trans (e op')))
  rw [number_le, number_le, ofFn_get, ofFn_get, Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide)),
    Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide))] at this
  exact ZMod.val_injective _ this
/-- The input of a commitment or a draw names its dealer, lot and values. -/
theorem named_stem (hY : Y.Ok) (sid : Bytes) (i : Fin Y.n) (b : Fin Y.G.Λ) (op : Op) :
    named (Y := Y) sid (stem sid (i.val + 1) b.val (opBytes op)) = some ((i, b), op) := by
  have e : stem sid (i.val + 1) b.val (opBytes op) = sid ++ le 1 (i.val + 1) ++ le 2 b.val ++ opBytes op := by
    simp only [stem, List.append_assoc]
  have ex : ∃ e : (Party Y.G × Fin Y.G.Λ) × Op, stem sid (i.val + 1) b.val (opBytes op) =
      sid ++ le 1 (e.1.1.val + 1) ++ le 2 e.1.2.val ++ opBytes e.2 := ⟨((i, b), op), e⟩
  rw [named, dif_pos ex]
  have h := e.symm.trans ex.choose_spec
  generalize ex.choose = z at h
  simp only [List.append_assoc, List.append_cancel_left_eq] at h
  rw [← List.append_assoc, ← List.append_assoc] at h
  obtain ⟨h1, h3⟩ := List.append_inj h (by simp)
  obtain ⟨h1, h2⟩ := List.append_inj h1 (by simp)
  have n := hY.size; have := lots_le hY
  have a1 := i.isLt; have a2 : z.1.1.val < Y.n := z.1.1.isLt; have a3 := b.isLt; have a4 := z.1.2.isLt
  have h1 := congrArg number h1; have h2 := congrArg number h2
  rw [number_le, number_le] at h1 h2
  exact congrArg some (Prod.ext (Prod.ext (Fin.ext (by show z.1.1.val = i.val; omega)) (Fin.ext (by show z.1.2.val = b.val; omega)))
    (opBytes_inj h3).symm)
theorem first_get (x : Bytes) {n : ℕ} (h : x.length = n) : first (x[·]!) n = x :=
  List.ext_getElem (by simp [first, h]) fun i _ hi => by simp [first, hi]
theorem first_append (x y : Bytes) {n : ℕ} (h : x.length = n) : first ((x ++ y)[·]!) n = x :=
  List.ext_getElem (by simp [first, h]) fun i _ hi => by simp [first, hi, List.getElem?_append_left hi]
theorem first_then (x s : Bytes) {n : ℕ} (h : x.length = n) : first (thenOn x s) n = x :=
  List.ext_getElem (by simp [first, h]) fun i _ hi => by simp [first, thenOn, hi]
theorem first_length (s : ℕ → Fin 256) (n : ℕ) : (first s n).length = n := List.length_ofFn
theorem field_bitPack {n b : ℕ} (v : Fin n → ℕ) (hv : ∀ i, v i < 2 ^ b) (h8 : 8 ∣ n * b) (i : Fin n) : field b (bitPack b v) i = v i := by
  have lt : ∀ j : ℕ, (List.ofFn v)[j]! < 2 ^ b := fun j => by
    by_cases c : j < n
    · rw [ofFn_get v ⟨j, c⟩]; exact hv _
    · rw [getElem!_neg _ j (by simpa using c)]; exact Nat.two_pow_pos b
  have sum : ∀ m ≤ n, ∃ S, S < 2 ^ (b * m) ∧ S = ∑ j ∈ Finset.range m, (List.ofFn v)[j]! * 2 ^ (b * j) ∧
      ∀ j < m, S / 2 ^ (b * j) % 2 ^ b = (List.ofFn v)[j]! := fun m => by
    induction m with
    | zero => exact fun _ => ⟨0, by simp, by simp, nofun⟩
    | succ m ih =>
      intro hm
      obtain ⟨S, h1, h2, h3⟩ := ih (by omega)
      refine ⟨S + (List.ofFn v)[m]! * 2 ^ (b * m), ?_, by rw [Finset.sum_range_succ, h2], fun j hj => ?_⟩
      · have := Nat.mul_le_mul_right (2 ^ (b * m)) (Nat.succ_le_of_lt (lt m))
        rw [Nat.mul_succ, pow_add, mul_comm (2 ^ (b * m))]; rw [Nat.succ_mul] at this; omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [show b * m = b * (m - j - 1) + b + b * j by rw [← Nat.mul_succ, ← Nat.mul_add]; congr 1; omega, pow_add, ← mul_assoc,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), pow_add, ← mul_assoc, Nat.add_mul_mod_self_right, h3 j hj]
        · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h1, zero_add, Nat.mod_eq_of_lt (lt _)]
  obtain ⟨S, h1, h2, h3⟩ := sum n le_rfl
  have e : bitPack b v = le (n * b / 8) S := by
    rw [h2, Finset.sum_range]; simp only [ofFn_get]
    exact List.ext_getElem (by simp [bitPack]) fun j _ _ => by simp [bitPack, le]
  rw [field, e, number_le, Nat.mod_eq_of_lt (a := S) (by
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.mul_div_cancel' h8, mul_comm n]; exact h1), h3 i i.isLt, ofFn_get]
theorem padOf_pad {b : ℕ} (d : Dig) (p : Pad b) : padOf b ((List.ofFn d ++ padBytes p)[·]!) = p := by
  funext i
  rw [padOf, first_get _ (by simp [padBytes, bitPack]; omega), List.drop_left' List.length_ofFn, padBytes,
    field_bitPack _ (fun _ => ZMod.val_lt _) ⟨192 * b, by ring⟩, ZMod.natCast_zmod_val]
/-- The oracles of a call read commitments and draws as the tabled ones do. -/
theorem for_tabled (s : State Y) (κ l R x c) : let O := oraclesFor T a k s κ l R x c; let O' := tabled (based Y a) T κ x.sid
    O.h = O'.h ∧ O.gq (label "range-keys/commit") = O'.gq (label "range-keys/commit") ∧ O.g (label "range-keys/commit") = O'.g (label "range-keys/commit") ∧
      O.g (label "range-keys/draw") = O'.g (label "range-keys/draw") ∧
      O.values (label "range-keys/draw") = O'.values (label "range-keys/draw") :=
  for_cases (P := fun O => O.h = _ ∧ O.gq _ = _ ∧ O.g _ = _ ∧ O.g _ = _ ∧ O.values _ = _) s κ l R x c ⟨rfl, rfl, rfl, rfl, rfl⟩
    fun _ h => ⟨rfl, (guarded_off _ (h _ (by decide) (by decide))).2.1, (guarded_off _ (h _ (by decide) (by decide))).1,
      (guarded_off _ (h _ (by decide) (by decide))).1, (guarded_off _ (h _ (by decide) (by decide))).2.2⟩
theorem commits_tabled (hY : Y.Ok) (κ) (sid : Bytes) (i : Fin Y.n) (b : Fin Y.G.Λ) (op : Op) :
    let y : Dig × Cover Y.G := T (.g (κ, i, b) op); let O := tabled (based Y a) T κ sid
    commitKey O sid (i.val + 1) b.val (opBytes op) = (List.ofFn y.1, y.2.1) ∧
      commitNonce O Y.G.b sid (i.val + 1) b.val (opBytes op) = (List.ofFn y.1, y.2.2) := by
  simp only [commitKey, commitNonce, tabled, if_pos, named_stem hY, Option.elim_some, padOf_pad, true_and]
  rw [first_append _ _ List.length_ofFn]
theorem reads_for (h : Ready T a k grp) (W : World (frame Y (groupOf a k))) (hW : W.T = T) (s : State Y) (κ l R x c) :
    Reads W κ (oraclesFor T a k s κ l R x c) x.sid := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := for_tabled (T := T) (a := a) (k := k) s κ l R x c
  have p := plain_for (T := T) (a := a) (k := k) s κ l R x c
  generalize oraclesFor T a k s κ l R x c = O at *
  generalize x.sid = sid at *
  subst hW
  refine ⟨fun x => congrFun e1 x, fun i b op _ => ?_, fun i b op _ => ?_, fun i b σ => ?_,
    p.values _ (by decide) (by decide) (by decide), p.g _ (by decide) (by decide) (by decide) (by decide)⟩
  · simp only [commitKey, e2]; exact (commits_tabled h.ok κ sid i b op).1
  · simp only [commitNonce, e3]; exact (commits_tabled h.ok κ sid i b op).2
  · have dr : ∀ w₁ w₂, (w₁, w₂) = Y.scales b.val →
        draw O sid (i.val + 1) b.val (opBytes σ) w₁ w₂ =
          (List.ofFn (W.T (.draw (κ, i, b) σ) : Bits × Op).2, Y.sam b (W.T (.draw (κ, i, b) σ) : Bits × Op).1) := fun w₁ w₂ e => by
      refine Prod.ext ?_ ?_
      · simp only [draw, vals, e5, tabled, if_pos, named_stem h.ok, Option.elim_some, first, List.length_ofFn, Setting.reads, ← e]
        exact List.ext_getElem (by simp) fun j _ hj => by rw [List.getElem_map, List.getElem_range, getElem!_pos _ j hj]
      · simp only [draw, Setting.sam, Setting.reads, ← e, e4, tabled, if_pos, if_neg (show label "range-keys/draw" ≠ label "range-keys/commit" by decide),
          named_stem h.ok, Option.elim_some, first_then _ _ (first_length ..)]
    unfold form
    split
    · rename_i c; have e := dr _ _ (if_pos c).symm; exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩
    · rename_i c; have e := dr _ _ (if_neg c).symm; exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩
theorem draws : Draws := fun Y hY b => by
  obtain ⟨-, h1, h2, h3, h4, -⟩ := hY.w
  have key : ∀ (w₁ w₂ : Std.Array I32 6#usize) ws ws', Refine.Nilas.inUse w₁ = ws.map (↑) → Refine.Nilas.inUse w₂ = ws'.map (↑) →
      (unif (Fin 270336 → Fin 256)).map (fun D => let n := 4096 * Refine.Nilas.used (weights w₁) * 5
        let x := first ((List.ofFn D)[·]!) (n + 4096 * Refine.Nilas.used (weights w₂) * 6)
        (Refine.Nilas.drawnVec 5 (weights w₁) x 0, Refine.Nilas.drawnVec 6 (weights w₂) x n)) = ShortLived.Draw.pair ws ws' :=
    fun w₁ w₂ ws ws' a1 a2 => by
      obtain ⟨u1, l1, -⟩ := Refine.Nilas.Code.weights_of a1
      obtain ⟨u2, l2, -⟩ := Refine.Nilas.Code.weights_of a2
      have e := congrArg (PMF.map Prod.fst) (Refine.Nilas.Code.blocks_law (N := 270336) (a := 0) 5 6 ws ws' l1 l2 (by omega))
      rw [PMF.map_comp] at e
      refine Eq.trans (congrArg (PMF.map · _) (funext fun D => ?_)) (e.trans ?_)
      · simp only [u1, u2]
        rw [Refine.Nilas.Code.drawnVec_first a1 _ (by omega), Refine.Nilas.Code.drawnVec_first a2 _ le_rfl]
        simp only [comp_def, Refine.Nilas.Code.stream, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, zero_add]; rfl
      · rw [← PMF.bind_pure (ShortLived.Draw.pair ws ws'), Refine.Nilas.Code.pair_bind]
        simp only [PMF.map_bind, PMF.map_comp, comp_def]
        exact congrArg _ (funext fun s => congrArg _ (funext fun s' => PMF.map_const ..))
  show (unif Bits).map (Y.sam b) = _
  unfold Setting.sam Setting.reads Setting.scales _root_.RangeKeys.lotLaw
  split
  · exact key _ _ _ _ h1 h2
  · exact key _ _ _ _ h3 h4
/-- The call that makes the group returns, and a group that it gives holds the listed keys. -/
theorem group_made (hY : Y.Ok) (a : Rho × Mat) (k : Fin Y.n → Bytes × Y.SK) (hk : ∀ i, k i ∈ Y.keygen.support) :
    ∃ r, value (@shape.Group.new (Y.X (based Y a)) Y.domain
    ((value (vec (encodeList Y.no (groupOf a k).L))).getD (alloc.vec.Vec.new U8)).deref) = some r ∧
    ∀ grp, r = .Ok grp → GroupIs grp (groupOf a k) := by
  have n := hY.size
  have len : ∀ i, (Y.listed a (fun i => (k i).1) i).length = if Y.no = 65 then 1952 else 2592 := fun i => by
    unfold Setting.listed; split
    · exact hY.own ..
    · exact hY.keys _ (hk i)
  have fl := flatten_length _ len
  obtain ⟨v, hv, e⟩ := spec_imp_exists (vec_spec (encodeList Y.no (groupOf a k).L) (by
    have w : 2 ^ 62 ≤ Usize.max := hY.wide
    simp only [encodeList, nilas_le, List.length_append, le_length, Setting.group, fl]
    split <;> omega))
  rw [Refine.Nilas.Code.value_ok hv, Option.getD_some]
  obtain ⟨r, hr, h⟩ := spec_imp_exists ((groups (based Y a)).1 (X := Y.X (based Y a)) Y.domain v.deref hY.wide
    (hY.runs _ (plain_based.lengths hY)))
  refine ⟨r, Refine.Nilas.Code.value_ok hr, fun grp eg => ?_⟩
  have no : Y.no < 256 := by rcases hY.set with c | c <;> omega
  have lo : Refine.Nilas.listOf (encodeList Y.no (groupOf a k).L) = ((groupOf a k).L, Y.no) := by
    have g0 : ∀ x, x < 256 → (Fin.ofNat 256 x).val = x := fun x h => Nat.mod_eq_of_lt h
    have one : ∀ x, le 1 x = [Fin.ofNat 256 x] := fun x => by simp [le]
    simp only [Refine.Nilas.listOf, encodeList, nilas_le, Setting.group, one, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, g0 _ no, g0 Y.n (by omega), g0 (Y.f + 1) (by unfold Setting.f; omega),
      List.take_left' (le_length 8 _), number_le, Nat.mod_eq_of_lt (show Y.last < 256 ^ 8 from hY.last)]
    refine Prod.ext ?_ rfl
    simp only [Nilas.Committee.mk.injEq, true_and]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, show 11 + _ * j = _ + 1 + 1 + 1 from
      (by omega : 11 + (if Y.no = 65 then 1952 else 2592) * j = 8 + (if Y.no = 65 then 1952 else 2592) * j + 1 + 1 + 1)]
    simp only [List.drop_succ_cons]
    rw [← List.drop_drop, List.drop_left' (le_length 8 _)]
    exact cut_flatten _ len ⟨j, by simpa using hj⟩
  simp only [deref_val, e, lo, eg] at h
  split_ifs at h
  obtain ⟨_, eg', row, -, is⟩ := h
  cases eg'
  have : grp.row = Y.w := by have := hY.code _ is.t; rw [row] at this; simpa using this
  have ρ : fix 32 (short (based Y a) "range-keys/rho" (bytes Y.domain.val)) = a.1 := by
    simp only [short, based, if_pos]; rw [first_get _ List.length_ofFn, fix_ofFn]
  have li : dig (based Y a) "range-keys/list" = dig Y.O "range-keys/list" := funext fun x => by
    simp only [dig, based, if_neg (show label "range-keys/list" ≠ label "range-keys/rho" by decide)]
  rw [ρ, li, this, show (based Y a).mat a.1 = a.2 from if_pos rfl] at is
  exact is
open Polynomial in
/-- Each value of a holding lies on a polynomial of degree f, whose value at zero is the dealt one. -/
theorem holding_poly {G : _root_.RangeKeys.Setting} {sam : Sampler G} (T : Table sam) (κ : Fin G.U) (l : Party G) : ∃ P : ℕ → Fq[X],
    (∀ j, (P j).natDegree ≤ G.f) ∧ (∀ j < 1314 * G.Λ + 8, (flat (fun b => (seedOf T (κ, l, b)).1)
      (fun b => ((coins T (κ, l, b)).op, modq (coins T (κ, l, b)).x.1)) ++ List.ofFn (T (.mask κ l) : (Fin 8 → Fq) × _).1)[j]! =
        (P j).eval 0) ∧ ∀ m : Party G, ∀ j < 1314 * G.Λ + 8, (holding T κ l m)[j]! = (P j).eval ((m.val + 1 : ℕ) : Fq) := by
  let row (σ : Fin G.Λ → Op) (v : Fin G.Λ → Share) (u : Fin 8 → Fq) (j : ℕ) : Fq := (flat σ v ++ List.ofFn u)[j]!
  have lin : ∀ j < 1314 * G.Λ + 8, ∃ φ : ((Fin G.Λ → Op) × (Fin G.Λ → Share) × (Fin 8 → Fq)) →ₗ[Fq] Fq,
      ∀ σ v u, row σ v u j = φ (σ, v, u) := fun j hj => by
    by_cases c : j < 1314 * G.Λ
    · have e : ∀ σ v u, row σ v u j = (List.ofFn (σ ⟨j / 1314, by omega⟩) ++ List.ofFn (v ⟨j / 1314, by omega⟩).1 ++
          List.ofFn (v ⟨j / 1314, by omega⟩).2)[j % 1314]! := fun σ v u => by
        rw [← flat_get σ v (List.ofFn u) ⟨j / 1314, by omega⟩ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]
      simp only [e, append_get!, List.length_append, List.length_ofFn]
      split_ifs with c1 c2
      · exact ⟨.proj ⟨j % 1314, c2⟩ ∘ₗ .proj _ ∘ₗ .fst .., fun _ _ _ => ofFn_get _ ⟨_, c2⟩⟩
      · exact ⟨.proj ⟨j % 1314 - 17, by omega⟩ ∘ₗ .fst .. ∘ₗ .proj _ ∘ₗ .fst .. ∘ₗ .snd .., fun _ _ _ => ofFn_get _ ⟨j % 1314 - 17, by omega⟩⟩
      · exact ⟨.proj ⟨j % 1314 - (17 + 17), by omega⟩ ∘ₗ .snd .. ∘ₗ .proj _ ∘ₗ .fst .. ∘ₗ .snd ..,
          fun _ _ _ => ofFn_get _ ⟨j % 1314 - (17 + 17), by omega⟩⟩
    · have hb : j - 1314 * G.Λ < 8 := by omega
      exact ⟨.proj ⟨_, hb⟩ ∘ₗ .snd .. ∘ₗ .snd .., fun σ v u => by
        simp only [row, append_get!, flat_length, if_neg c]; exact ofFn_get _ ⟨_, hb⟩⟩
  choose! φ hφ using lin
  let m : (Fin 8 → Fq) × (Fin G.f → Fin 8 → Fq) := T (.mask κ l)
  refine ⟨fun j => C (φ j (fun b => (seedOf T (κ, l, b)).1, fun b => ((coins T (κ, l, b)).op, modq (coins T (κ, l, b)).x.1), m.1)) +
    ∑ k : Fin G.f, C (φ j (fun b => (seedOf T (κ, l, b)).2 k, fun b => (coins T (κ, l, b)).coef k, m.2 k)) * X ^ (k.val + 1),
    fun j => ?_, fun j hj => ?_, fun p j hj => ?_⟩
  · refine (natDegree_add_le ..).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_))
    exact (natDegree_C_mul_X_pow_le ..).trans k.isLt
  · exact (hφ j hj _ _ _).trans (by simp [eval_finsetSum, m])
  · refine (hφ j hj _ _ _).trans ?_
    simp only [eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
    rw [Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans ((smul_eq_mul ..).symm.trans (map_smul (φ j) ..).symm), ← map_sum, ← map_add]
    congr 1
    ext <;> simp [_root_.RangeKeys.Full.poly, _root_.RangeKeys.Coins.share, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, m]
theorem dealer_coins {s : State Y} {κ l} {R : Fresh Y} {x : Joined} {req z} (pre : List.ofFn R.1 <+: z) :
    first ((oraclesFor T a k s κ l R (.joined x) (.deal req)).g (label "range-keys/dealer") z) (32 * (groupOf a k).n) = R.coins := by
  simp only [oraclesFor, dealerOf, guarded, pre, and_self, if_true, Option.elim_some]
  exact first_then _ _ List.length_ofFn
/-- A dealer reads the model's coins, and each of its streams is the listed one. -/
theorem dealtBy_for (h : Ready T a k grp) (W : World (frame Y (groupOf a k))) (hW : W.T = T) (s : State Y) (κ l R req) {x : Joined}
    (hs : x.sid.length = 64) (sh : x.shape = shapeOf Y.sh) (me : x.me = l.val + 1) {P lasting} {d : Dealing} :
    let O := oraclesFor T a k s κ l R (.joined x) (.deal req); let g := groupOf a k
    x.admit O g (bytes req.val) = .ok P → dealing O g x.shape x.sid x.me P ((bytes req.val).drop g.n) (.ofFn R.1) lasting = .ok d →
    DealtBy W κ l d ∧ sealAll (based Y a) g P ((bytes req.val).drop g.n) R.coins = .ok d.keys ∧
      ∀ j : Fin Y.n, stream O x.sid (l.val + 1) (j.val + 1) d.keys[j.val]!.2 ((shapeOf Y.sh).values g) =
        streamsOf T a κ l R (j.val + 1) := by
  intro O g hP hd
  have hF := frame_ok h
  have p : Plain Y a O := plain_for s κ l R _ _
  have rd : Reads W κ O x.sid := reads_for h W hW s κ l R (.joined x) (.deal req)
  rw [sh, me] at hd
  obtain ⟨h0, h1, -, h2⟩ := dealing_ok hd
  obtain ⟨len, rows⟩ := rows_facts hF.1 hd
  subst hW
  have n := h.ok.size
  have pre : List.ofFn R.1 <+: List.ofFn R.1 ++ lasting := List.prefix_append ..
  have ks : sealAll (based Y a) g P ((bytes req.val).drop g.n) R.coins = .ok d.keys := by
    rw [← h0, dealer_coins pre]; simp only [sealAll, sealFor, p.encaps]; rfl
  have ad : x.admit (based Y a) g (bytes req.val) = .ok P := by
    have : JoinedBy O = JoinedBy (based Y a) := by
      funext _ _ _ _ _
      simp only [JoinedBy, Group.Signed, joinDig, keyDig, dig, p.g _ (by decide : label "range-keys/join" ≠ _) (by decide) (by decide) (by decide),
        p.g _ (by decide : label "range-keys/ek" ≠ _) (by decide) (by decide) (by decide), p.verify]; rfl
    rw [← hP]; unfold Joined.admit; rw [this]
  have st : ∀ j : Fin Y.n, stream O x.sid (l.val + 1) (j.val + 1) d.keys[j.val]!.2 ((shapeOf Y.sh).values g) =
      streamsOf W.T a κ l R (j.val + 1) := fun j => by
    have e : (x.sid ++ le 1 (l.val + 1) ++ le 1 (j.val + 1) ++ d.keys[j.val]!.2)[65]!.val = j.val + 1 := by
      have := j.isLt
      rw [append_get!, if_pos (by simp [hs]), append_get!, if_neg (by simp [hs])]
      simp [hs, le]; omega
    have sl : (streamsOf W.T a κ l R (j.val + 1)).length = (shapeOf Y.sh).values g := by
      rw [streamsOf, dif_pos (show j.val + 1 - 1 < Y.n from j.isLt)]
      split
      · exact holding_length hF ..
      · exact List.length_ofFn
    have c : (x.sid ++ le 1 (l.val + 1) ++ le 1 (j.val + 1) ++ d.keys[j.val]!.2).take 64 = x.sid ∧
        (x.sid ++ le 1 (l.val + 1) ++ le 1 (j.val + 1) ++ d.keys[j.val]!.2).drop 66 = secretsOf a k x (bytes req.val) R (j.val + 1) :=
      ⟨by simp only [List.append_assoc]; exact List.take_left' hs, by
        rw [List.drop_left' (by simp [hs])]; simp only [secretsOf]; rw [ad]; exact (congrArg (fun r => (r.toOption.getD [])[j.val]!.2) ks).symm⟩
    simp only [O, stream, vals, oraclesFor, dealerOf, guarded, Option.elim_some, List.length_nil, show label "range-keys/stream" ≠ label "range-keys/dealer" by decide, false_and,
      if_false, e, c, and_self, if_true, ← sl]
    exact (map_eq_range _ id).symm.trans (List.map_id _)
  generalize hf : vals _ "range-keys/dealer" _ _ _ = fresh at h1 h2
  have fl : (List.ofFn fun b => List.ofFn (seedOf W.T (κ, l, b)).1).flatten.length = 17 * Y.G.Λ :=
    flatten_length _ fun _ => List.length_ofFn
  have fr : fresh = (List.ofFn fun b => List.ofFn (seedOf W.T (κ, l, b)).1).flatten ++
      List.ofFn (W.T (.mask κ l) : (Fin 8 → Fq) × _).1 := by
    simp only [← hf, O, vals, oraclesFor, freshOf, dealerOf, guarded, Option.elim_some, pre, and_self, if_true,
      show 32 * g.n = R.coins.length from List.length_ofFn.symm]
    rw [show 17 * (shapeOf Y.sh).lots (groupOf a k) + 8 = List.length (_ ++ List.ofFn (W.T (.mask κ l) : (Fin 8 → Fq) × _).1) by
      rw [List.length_append, fl, List.length_ofFn]; rfl]
    exact (map_eq_range _ id).symm.trans (List.map_id _)
  have sd : ∀ b : Fin Y.G.Λ, cut fresh (17 * b.val) 17 = List.ofFn (seedOf W.T (κ, l, b)).1 := fun b => by
    have := b.isLt
    rw [fr, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact cut_flatten _ (fun _ => List.length_ofFn) b
  refine ⟨⟨fun b => ⟨_, by rw [h1, formLots, List.getElem?_map, List.getElem?_range (show b.val < (shapeOf Y.sh).lots (groupOf a k) from b.isLt)]; rfl, ?_⟩, fun m => ?_⟩, ks, st⟩
  · rw [(form_lengths hF.1 ..).1, sd]; exact funext fun j => by rw [opAt, Nat.zero_add, ofFn_get]
  · obtain ⟨E, hE, hS, -⟩ := uniform Y.G (groupOf a k) hF.1 rfl l
    obtain ⟨P, hP, zero, val⟩ := holding_poly W.T κ l
    have r0 : d.rows[0]! = flat (fun b => (seedOf W.T (κ, l, b)).1) (fun b => ((coins W.T (κ, l, b)).op, modq (coins W.T (κ, l, b)).x.1)) ++
        List.ofFn (W.T (.mask κ l) : (Fin 8 → Fq) × _).1 := by
      rw [h2, baseRows, List.getElem!_cons_zero, h1, lots_eq]
      refine congrArg₂ _ (congrArg _ (congrArg _ (funext fun b : Fin Y.G.Λ => ?_))) ?_
      · have dr := rd.draw l b (seedOf W.T (κ, l, b)).1
        rw [sd, Lot.values, (form_lengths hF.1 ..).1]
        exact congrArg₂ _ (congrArg _ dr.2) (congrArg (fun x : Pair => List.ofFn (modq x.1)) dr.1)
      · rw [fr, cut, List.drop_left' (i := 17 * (shapeOf Y.sh).lots (groupOf a k)) fl, List.take_of_length_le (by rw [List.length_ofFn])]
    have l0 := rows 0 (by omega)
    refine list_ext! (by rw [pointsAt, blend_length, l0, holding_length hF]; rfl) fun j hj => ?_
    rw [pointsAt, blend_length] at hj
    rw [pointsAt_poly hF.1 _ _ P hP (fun i hi j hj => ?_) _ hj, val m j (l0 ▸ hj)]
    rw [hE]
    cases i with
    | zero => rw [r0, zero j (l0 ▸ hj)]; simp
    | succ i =>
      have hi : i < Y.G.f := Nat.lt_of_succ_lt_succ hi
      have e : d.rows[i + 1]! = holding W.T κ l (E ⟨i, hi⟩) := by
        rw [h2, baseRows, List.getElem!_cons_zero] at l0
        rw [h2, baseRows, hE, List.getElem!_cons_succ, List.tail_cons, List.map_ofFn, ofFn_get _ ⟨i, hi⟩, comp_apply, l0]
        refine (st _).trans ?_
        rw [streamsOf, dif_pos (show (E ⟨i, hi⟩).val + 1 - 1 < Y.n from (E _).isLt)]
        exact if_pos ((hS _).2 ⟨_, rfl⟩)
      rw [e, List.getElem!_cons_succ, ofFn_get _ ⟨i, hi⟩, val _ j (l0 ▸ hj)]

end Refine.RangeKeys.Code
