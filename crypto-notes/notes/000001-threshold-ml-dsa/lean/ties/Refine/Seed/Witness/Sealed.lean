import Refine.Seed.Witness.Rounds
import Refine.Seed.Witness.Returns
import Refine.Seed.Proof.Links
import Refine.Seed.Proof.KeyForms

/-! # The keys of an honest batch open, and unseal what was sealed under them -/

noncomputable section
namespace Refine.Seed.Witness.Keyed

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Batch Refine.Seed.Batch.Proof Classical Finset
open _root_.Seed.Phase (Low Member Step Slot colAt view context)
open _root_.Refine.Seed.Session (rising parties present following packF unpackF words octets numbers)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came round new finish tells reads_back
  one_plan plan_fits one_to_one stops claim
open Goes (stepAt)
attribute [local irreducible] rising
open _root_.Seed.Keys (InRange app)

/-- Each of the 32 blocks of 48 bytes that open a key of 1,568 bytes holds a byte other than zero. The crate kem refuses
other keys. -/
def Filled (k : List ℕ) : Prop := ∀ b < 32, ∃ i < 48, k.getD (48 * b + i) 0 ≠ 0
/-- Each key that the batch makes is filled. -/
def Full (H : Calls) (st : setup.Setup) (G : Given) : Prop :=
  ∀ u, ∀ x ∈ Batch.keyAt (goes H st G).y (goes H st G).ω (goes H st G).opened u, Filled x.1

section Code
variable [varve_keys.Ext]
/-- The input check passes each filled key of 1,568 bytes whose first 1,536 bytes unpack (FIPS 203, section 7.2). -/
def Takes : Prop := ∀ k : Slice U8, k.length = 1568 → (unpack12 (nats (k.val.take 1536)) 1024).isSome →
  Filled (nats k.val) → ext.kem_key_valid k = ok true
/-- The key x is that of a short pair y under the matrix of its last 32 bytes, the candidate packs y 0, and o holds
FIPS 203's decapsulation key of y 0, with H(reject; ·) of the candidate as its seed of implicit rejection. -/
def Pinned (x : varve_keys.key.Key) (cand : Slice U16) (o : varve_keys.key.Opened) : Prop :=
  ∃ (L : Locks) (A : _root_.Seed.Keys.Mat) (y : Fin 2 → _root_.Seed.Keys.Vec), LocksAre L ∧ (∀ t, InRange 2 (y t)) ∧
    (∀ (rho : Slice U8) (i j : Usize), rho.val = x.ek.val.drop 1536 → varve_keys.hash.matrix_entry rho i j ⦃ e =>
      ∀ i' j' : Fin 4, i'.val = i.val → j'.val = j.val → block (fvs e.val) 0 = nttOne (A i' j') ⦄) ∧
    (∃ v ∈ unpack12 (nats (x.ek.val.take 1536)) 1024, ∀ i : Fin 4,
      block (v.map fun a => (a : F)) i = nttOne ((app A (y 0) + y 1) i)) ∧
    fvs cand.val = List.ofFn (_root_.Seed.Keys.pack (y 0)) ∧ o.key = x ∧
    nats o.dk.val = dkBytes L (nats x.ek.val) (y 0) (L.reject (keyRun x) x.view.val (pack12 (nats cand.val)))
/-- The value that ends in the tail releases a candidate that opens the key x to its own decapsulation key. Before the
view opens, each message under a label of at most 2^20 bytes is sealed under x and the setup st, and the opened key unseals it if Decaps
gives the key that Encaps gave. -/
def Unlocks (st : setup.Setup) (x : varve_keys.key.Key) (value : Slice U16) : Prop :=
  ∃ cand o, varve_keys.key.Key.released x value = ok (some cand) ∧ varve_keys.key.Key.open x cand.slice = ok (some o) ∧
    Pinned x cand.slice o ∧ ∀ (l : Slice U8) m (up : U64) coins, l.length ≤ 2 ^ 20 → up.val < x.view.val →
      ∃ c κ b, ext.encapsulate x.ek.slice coins = ok (some (c, κ)) ∧ varve_keys.key.Key.seal x st l m up coins = ok (some b) ∧
        (ext.decapsulate o.dk.slice c.slice = ok (some κ) → varve_keys.key.Opened.unseal o l b.slice = ok (some m))
/-- All members hold one list of keys of the table's run, with an entry for each keyed view and a key at the ranks R. A
sender reads each entry from its leaf and path under the keys' root. -/
def Listed (st : setup.Setup) (tb : ℕ → table.Table) (R : List ℕ) (ks : ℕ → varve_keys.key.Keys) : Prop :=
  ∃ k top, (∀ j, Of st j → ks j.val = k ∧ k.run = (tb j.val).head.run) ∧ k.keys.length = st.plan.count.val ∧
    varve_keys.key.Keys.root k = ok top ∧ ∀ (u : Usize) (view : U64), view.val = viewOf st u.val →
      ∀ e ∈ k.keys.val[u.val]?, (e.isSome ↔ u.val ∈ R) ∧ (∀ x ∈ e, x.run = k.run ∧ x.view.val = view.val) ∧
        ∃ b p, varve_keys.key.leaf e = ok b ∧ varve_keys.key.Keys.path k u = ok p ∧
          varve_keys.key.from_path st top k.run view b.slice p.slice = ok (some e)
end Code

variable {H : Calls} {st : setup.Setup} {G : Given}

theorem chunk_lt {c u K i : ℕ} (hu : u < K) (hi : i < c) : c * u + i < K * c := by nlinarith
theorem keysList_eq (y : Slot (types st) → F) (ω x) : keysList H y ω x = (ranks y).flatMap fun r => keyPoints H (rhoBytes ω r)
    ((secretWith ((List.ofFn x.1).drop (8224 * r)) ((squaresList y).drop (8224 * r))).getD []) ((List.ofFn x.2).drop (205 * r)) := by
  simp only [keysList, keyPoints, getD_drop]

/-- The key of rank u comes from a short pair: its vector is A s + e in NTT form, and its offset is pack(s) less the tail.
If each shared value is 1, each coefficient of e is 2 / root(1). -/
theorem key_form (hs : SetupOk st) {u : ℕ} {x} (h : Batch.keyAt (goes H st G).y (goes H st G).ω (goes H st G).opened u = some x) :
    ∃ y : Fin 2 → _root_.Seed.Keys.Vec, (∀ t, InRange 2 (y t)) ∧
      x.1 = packF ((List.finRange 4).flatMap fun i => List.ofFn (∑ j : Fin 4,
        baseMul (block (H.matrix (rhoBytes (goes H st G).ω u) i.val j.val) 0) (nttOne (y 0 j)) + nttOne (y 1 i))) ++
        rhoBytes (goes H st G).ω u ∧
      (x.2 = List.ofFn fun g : Fin 205 => _root_.Seed.Keys.pack (y 0) g - (G.tails 0).getD (205 * u + g.val) 0) ∧
      ((∀ v, (goes H st G).values 0 v = 1) → ∀ i c, y 1 i c = 2 / _root_.Seed.Keys.root 1) := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨lt, ek, -⟩ := List.idxOf?_eq_some_iff.1 hk
  have mem : u ∈ ranks (goes H st G).y := ek ▸ List.getElem_mem lt
  obtain ⟨m1, m2⟩ := List.mem_filter.1 mem
  replace m1 : u < keys st := List.mem_range.1 m1
  set a := List.ofFn (n := keys st * 8268) ((goes H st G).values 0) with ha
  have sq : secretWith (a.drop (8224 * u)) ((squaresList (goes H st G).y).drop (8224 * u)) =
      secretWith ((a.drop (8224 * u)).take 8224) (((a.drop (8224 * u)).take 8224).map fun x => x * x) :=
    secretWith_congr (fun i hi => (slice_getD _ _ _ hi).symm) fun i hi => by
      rw [getD_drop, squares_at hs (chunk_lt m1 hi), ← ha, ← getD_drop, ← slice_getD _ _ 8224 hi, pow_two,
        ← List.getD_map _ _ fun x : F => x * x, mul_zero]
  have form := Refine.Seed.Proof.VarveKeys.secretWith_squares ((a.drop (8224 * u)).take 8224)
  obtain ⟨y, hy⟩ : ∃ y, _root_.Seed.Keys.secret (fun v => ((a.drop (8224 * u)).take 8224).getD v.val 0) = some y := by
    rw [← Option.isSome_iff_exists, ← Option.isSome_map, ← form, ← sq, secretWith_some _ []]
    simpa using m2
  rw [hy, Option.map_some, ← sq] at form
  obtain ⟨b, form, hb⟩ : ∃ b : List F, secretWith (a.drop (8224 * u)) ((squaresList (goes H st G).y).drop (8224 * u)) = some b ∧
      ∀ c : Fin 2048, b.getD c.val 0 = y ⟨c.val / 1024, by omega⟩ ⟨c.val % 1024 / 256, by omega⟩ ⟨c.val % 256, by omega⟩ :=
    ⟨_, form, fun c => Params.getD_of (Params.ofFn_at' _ c)⟩
  have at' : ∀ (t : Fin 2) (i : Fin 4) (c : Fin 256), b.getD (256 * (4 * t.val + i.val) + c.val) 0 = y t i c := fun t i c => by
    have := t.isLt
    have := i.isLt
    have := c.isLt
    refine (hb ⟨_, by omega⟩).trans ?_
    have key : ∀ (t' : Fin 2) (i' : Fin 4) (c' : Fin 256), t'.val = t.val → i'.val = i.val → c'.val = c.val →
        y t' i' c' = y t i c := fun _ _ _ a b c => by rw [Fin.ext a, Fin.ext b, Fin.ext c]
    exact key _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have v : (listAt (keysWidth (goes H st G).y) ((ranks (goes H st G).y).length * 1229) (goes H st G).opened).drop (1229 * k) =
      keyPoints H (rhoBytes (goes H st G).ω u) b ((List.ofFn ((goes H st G).T 0)).drop (205 * u)) ++
        ((ranks (goes H st G).y).drop (k + 1)).flatMap fun r => keyPoints H (rhoBytes (goes H st G).ω r)
          ((secretWith (a.drop (8224 * r)) ((squaresList (goes H st G).y).drop (8224 * r))).getD [])
          ((List.ofFn ((goes H st G).T 0)).drop (205 * r)) := by
    rw [Goes.opened_eq (slots hs), show (goes H st G).keys 0 = _ from affine H st G.γ _ _ _ _ _,
      KeyForms.Proof.listAt_keysAt]
    rw [keysList_eq, ← List.take_append_drop k (ranks (goes H st G).y), List.flatMap_append, List.drop_left' (by
      rw [flatMap_const _ _ 1229 fun r _ => keyPoints_length .., List.length_take_of_le lt.le]), List.take_append_drop,
      List.drop_eq_getElem_cons lt, ek, List.flatMap_cons, ← ha, form, Option.getD_some]
  have l4 : ∀ g : Fin 4 → Fin 256 → F, ((List.finRange 4).flatMap fun i => List.ofFn (g i)).length = 1024 := fun g =>
    flatMap_const _ _ 256 fun _ _ => List.length_ofFn
  refine ⟨y, _root_.Seed.Keys.secret_range _ y hy, ?_, ?_, fun one i c => ?_⟩
  · dsimp only
    rw [v, keyPoints, List.append_assoc, List.take_left' (l4 _)]
    have e0 : ∀ j : Fin 4, block b j.val = y 0 j := fun j => funext fun c => by
      simpa only [block, kvec, Fin.val_zero, Nat.mul_zero, Nat.zero_add] using at' 0 j c
    have e1 : ∀ i : Fin 4, block b (4 + i.val) = y 1 i := fun i => funext fun c => by
      simpa only [block, Fin.val_one, Nat.mul_one] using at' 1 i c
    simp only [e0, e1]
  · dsimp only
    rw [v, keyPoints, List.append_assoc, List.drop_left' (l4 _), List.take_left' List.length_ofFn]
    refine congrArg List.ofFn (funext fun g => ?_)
    have : 205 * u + g.val < keys st * 205 := chunk_lt m1 g.isLt
    rw [show kvec b = y 0 from funext fun i => funext fun c => by
      simpa only [block, kvec, Fin.val_zero, Nat.mul_zero, Nat.zero_add] using at' 0 i c, getD_drop,
      Params.getD_of (Params.ofFn_at' _ ⟨_, this⟩)]
    rfl
  · have all : (fun v : Fin 8224 => ((a.drop (8224 * u)).take 8224).getD v.val 0) = fun _ => 1 := funext fun v => by
      have lt := (chunk_lt m1 v.isLt).trans_le (Nat.mul_le_mul_left _ (show 8224 ≤ 8268 by norm_num))
      rw [slice_getD _ _ _ v.isLt, getD_drop, ha, Params.getD_of (Params.ofFn_at' _ ⟨_, lt⟩), one]
    rw [all, _root_.Seed.Keys.secret] at hy
    split_ifs at hy
    rw [← Option.some.inj hy]
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have two : (2 : F) ≠ 0 := by decide
    field_simp
    norm_num

theorem pack12_holds : ∀ (k : ℕ) (l : List ℕ), (∀ a ∈ l, 0 < a ∧ a < 4096) → 2 * k + 2 ≤ l.length →
    (pack12 l).getD (3 * k) 0 ≠ 0 ∨ (pack12 l).getD (3 * k + 1) 0 ≠ 0
  | 0, a :: b :: l, h, _ => by
    have := h a List.mem_cons_self
    show a % 256 ≠ 0 ∨ a / 256 % 16 + b % 16 * 16 ≠ 0
    omega
  | k + 1, a :: b :: l, h, hl =>
    pack12_holds k l (fun x hx => h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      (by simp only [List.length_cons] at hl; omega)
  | _, [], _, hl => by simp at hl
  | _, [_], _, hl => by simp only [List.length_cons, List.length_nil] at hl; omega

/-- The transform of a constant other than zero has no zero. -/
theorem ntt_const {κ : F} (h : κ ≠ 0) (m : Fin 256) : nttOne (fun _ => κ) m ≠ 0 := by
  have g := Refine.Seed.Proof.Conv.gam_pow (m.val / 2)
  have s := geom_sum_mul (Refine.Seed.Proof.gam (m.val / 2)) 128
  rw [g, Finset.sum_range] at s
  have e : nttOne (fun _ => κ) m = κ * ∑ j : Fin 128, Refine.Seed.Proof.gam (m.val / 2) ^ j.val := by
    simp only [nttOne, Refine.Seed.Proof.gam, ← pow_mul, Finset.mul_sum]
  rw [e]
  refine mul_ne_zero h fun z => ?_
  rw [z, zero_mul] at s
  exact absurd s (by decide)

/-- If each shared value is 1 and the matrix is zero, each key is filled. -/
theorem full (hs : SetupOk st) (one : ∀ v, (goes H st G).values 0 v = 1)
    (zero : ∀ u (i j : Fin 4), block (H.matrix (rhoBytes (goes H st G).ω u) i.val j.val) 0 = 0) :
    Full H st G := fun u x hx b hb => by
  obtain ⟨y, -, z1, -, z3⟩ := key_form hs hx
  have root : _root_.Seed.Keys.root 1 ≠ 0 := fun e => by
    have := (epsilon_spec (p := fun r : F => 1 ≤ r.val ∧ r.val ≤ 1664 ∧ r * r = 1) ⟨1, by decide⟩).2.2
    rw [show epsilon _ = _ from e, zero_mul] at this
    exact zero_ne_one this
  obtain ⟨T, hT, lT, nz⟩ : ∃ T : List F, x.1 = packF T ++ rhoBytes (goes H st G).ω u ∧ T.length = 1024 ∧ ∀ a ∈ T, a ≠ 0 := by
    refine ⟨_, z1, flatMap_const _ _ 256 fun _ _ => List.length_ofFn, fun a ha => ?_⟩
    obtain ⟨i, -, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 ha
    have b0 : ∀ w, baseMul 0 w = 0 := fun w => funext fun m => by simp [baseMul]
    simp only [zero, b0, sum_const_zero, zero_add, show y 1 i = _ from funext (z3 one i)]
    exact ntt_const (div_ne_zero (by decide) root) c
  have lp : (packF T).length = 1536 := by rw [packF_length, lT]; rfl
  rcases pack12_holds (16 * b) (residues T) (fun a ha => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    exact ⟨ZMod.val_pos.2 (nz w hw), w.val_lt.trans (by norm_num)⟩) (by rw [Params.residues_length]; omega) with c | c
  · exact ⟨0, by omega, by rwa [hT, List.getD_append _ _ _ _ (by omega), show 48 * b + 0 = 3 * (16 * b) by omega]⟩
  · exact ⟨1, by omega, by rwa [hT, List.getD_append _ _ _ _ (by omega), show 48 * b + 1 = 3 * (16 * b) + 1 by omega]⟩

/-- Each key of the batch is unlocked by a value whose tail is that of the key's rank. -/
theorem unlocks [varve_keys.Ext] (hH : CallsAre H) {L} (hL : LocksAre L) (tk : Takes) (fl : Full H st G) (hs : SetupOk st) {j m ks}
    (has : (goes H st G).Has 10 j m) (h : KeysAre H st G.γ m ks) {u : ℕ} {x} (hx : ks.keys.val[u]? = some (some x))
    (value : Slice U16) (h1 : value.length = 226) (h2 : Reduced value.val)
    (h3 : ∀ g < 205, (fvs (value.val.drop 21)).getD g 0 = (G.tails 0).getD (205 * u + g) 0) :
    x.view.val = viewOf st u ∧ Unlocks st x value := by
  have k3 := congrArg (·[u]?) h.2.2.1
  simp only [List.getElem?_map, hx, Option.map_some, has.squares (by omega), has.digits (by omega), has.opened le_rfl,
    Option.getD_some] at k3
  obtain ⟨u', hu, k4⟩ := Option.map_eq_some_iff.1 k3.symm
  obtain rfl : u' = u := by
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hu
    rw [← e, List.getElem_range]
  clear k3
  obtain ⟨z, hz, k3⟩ := Option.map_eq_some_iff.1 k4
  simp only [Prod.mk.injEq] at k3
  obtain ⟨⟨sid, -⟩, ev, ek, eo⟩ := k3
  replace sid := sid.symm
  obtain ⟨lk, lo⟩ := key_lengths hz
  obtain ⟨y, hy, z1, z2, -⟩ := key_form hs hz
  have io : Is x.offset.val z.2 := eo.symm
  have le : x.ek.val.length = 1568 := by rw [← nats_length]; exact (congrArg List.length ek).symm.trans lk
  obtain ⟨o, e1, r1, r2⟩ := spec_imp_exists (Refine.Seed.Proof.releases x value (io.len.trans lo) h2)
  rw [if_pos h1] at r2
  obtain ⟨cand, rfl, r2'⟩ := Option.map_eq_some_iff.1 r2
  have lv : (fvs (value.val.drop 21)).length = 205 := by rw [fvs, List.length_map, List.length_drop, show value.val.length = _ from h1]
  have ec : fvs cand.val = List.ofFn (_root_.Seed.Keys.pack (y 0)) := by
    rw [r2', io.eq, z2]
    refine List.ext_getElem (by rw [List.length_zipWith, lv, List.length_ofFn, List.length_ofFn, min_self]) fun g a b => ?_
    have g' : g < 205 := by rwa [List.length_ofFn] at b
    rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn, ← h3 g g', List.getD_eq_getElem _ _ (by omega), sub_add_cancel]
  have cl : cand.val.length = 205 := by
    have := congrArg List.length ec
    rwa [fvs, List.length_map, List.length_ofFn] at this
  have es : ∀ g : Fin 205, fv cand.val[g.val]! = _root_.Seed.Keys.pack (y 0) g := fun g => by
    have := List.getElem_of_eq ec (i := g.val) (by rw [fvs, List.length_map, cl]; exact g.isLt)
    simp only [fvs, List.getElem_map, List.getElem_ofFn] at this
    rw [getElem!_pos cand.val g.val (by omega), this]
  have ev' : ∀ g : Fin 205, cand.val[g.val]!.val = (_root_.Seed.Keys.pack (y 0) g).val := fun g => by
    rw [← es, fv, val_cast]
    rw [getElem!_pos cand.val g.val (by omega)]
    exact r1 cand rfl _ (List.getElem_mem _)
  choose A hA using fun i j : Fin 4 => Refine.Seed.Proof.Locks.nttOne_surj
    (block (H.matrix (rhoBytes (goes H st G).ω u') i.val j.val) 0)
  let rho : Slice U8 := .from (x.ek.val.drop 1536) (by rw [List.length_drop, le]; have := usize_big; omega)
  have er : rho.val = x.ek.val.drop 1536 := by simp [rho]
  have l4 : ∀ g : Fin 4 → Fin 256 → F, ((List.finRange 4).flatMap fun i => List.ofFn (g i)).length = 1024 := fun g =>
    flatMap_const _ _ 256 fun _ _ => List.length_ofFn
  obtain ⟨T, hT, bT⟩ : ∃ T : List F, z.1 = packF T ++ rhoBytes (goes H st G).ω u' ∧ T.length = 1024 ∧
      ∀ i : Fin 4, block T i.val = nttOne ((app A (y 0) + y 1) i) := by
    refine ⟨_, z1, l4 _, fun i => funext fun c => ?_⟩
    rw [Pi.add_apply, show nttOne (_ + _) = nttOne _ + nttOne _ from Refine.Seed.Proof.Locks.nttL.map_add _ _,
      ← Refine.Seed.Proof.convolution A (y 0) i]
    simp only [hA, block]
    obtain ⟨R, hR⟩ := flatMap_drop (fun i : Fin 4 => List.ofFn (∑ j : Fin 4,
      baseMul (block (H.matrix (rhoBytes (goes H st G).ω u') i.val j.val) 0) (nttOne (y 0 j)) + nttOne (y 1 i)))
      (Fin.ofNat 4) (256 * ·) 4 rfl (fun k _ => by rw [List.length_ofFn]; omega) i.isLt []
    rw [List.append_nil, show (List.range 4).map (Fin.ofNat 4) = List.finRange 4 from rfl, Fin.ofNat_val_eq_self] at hR
    rw [← getD_drop]
    refine (congrArg (·.getD c.val 0) hR).trans ?_
    rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact c.isLt), Params.getD_of (Params.ofFn_at' _ c)]
  have lp : (packF T).length = 1536 := by rw [packF_length, bT.1]; rfl
  have e0 : nats (x.ek.val.take 1536) = packF T := by
    rw [nats, List.map_take, show List.map _ x.ek.val = _ from ek.symm, hT, List.take_left' lp]
  have e2 : nats rho.val = rhoBytes (goes H st G).ω u' := by
    rw [er, nats, List.map_drop, show List.map _ x.ek.val = _ from ek.symm, hT, List.drop_left' lp]
  have un : unpack12 (packF T) 1024 = some (residues T) := by
    have := Refine.Seed.Proof.unpack12_pack12 (residues T) fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact b.val_lt
    rwa [Params.residues_length, bT.1] at this
  have bl : ∀ i : Fin 4, block ((residues T).map fun a => (a : F)) i = nttOne ((app A (y 0) + y 1) i) := fun i => by
    rw [← bT.2 i]
    congr 1
    simp [residues, List.flatMap_map]
  obtain ⟨o, e3, r3, r4⟩ := spec_imp_exists (Refine.Seed.Proof.key_opens L hL x cand.slice (app A (y 0) + y 1) A rho le
    (by rw [er]) (fun v hv i => by
      rw [e0, un] at hv
      rw [← Option.some.inj hv]
      exact bl i)
    fun i j hi hj => spec_mono (hH.2.2.2.2.2.2.2 rho i j) fun e ⟨a, b⟩ => ⟨a, (is_iff.1 b).1, fun i' j' c d => by
      rw [(is_iff.1 b).2, e2, hA, c, d]⟩)
  obtain ⟨o, rfl⟩ := Option.isSome_iff_exists.1 (r3.2 ⟨cl, fun g hg => (ev' ⟨g, by omega⟩).trans_lt
    (Nat.lt_succ_of_le (_root_.Seed.Keys.pack_le (hy 0) _)), (ev' 204).trans_lt (_root_.Seed.Keys.pack_last (hy 0)),
    by rw [e0, un]; rfl, by
      rw [show (fun g : Fin 205 => fv cand.slice.val[g.val]!) = _ from funext es, _root_.Seed.Timelock.unpack_pack (hy 0),
        add_sub_cancel_left]
      exact hy 1⟩)
  refine ⟨ev.symm, cand, o, e1, e3, ⟨L, A, y, hL, hy, fun w i j ew => ?_, ⟨_, e0 ▸ un, bl⟩, ec, (r4 o rfl).1, ?_⟩,
    fun l msg up coins hl hu => ?_⟩
  · obtain rfl : w = rho := Slice.ext _ _ (ew.trans er.symm)
    exact spec_mono (hH.2.2.2.2.2.2.2 rho i j) fun e ⟨_, b⟩ i' j' c d => by rw [(is_iff.1 b).2, e2, hA, c, d]
  · rw [(r4 o rfl).2, show (fun g : Fin 205 => fv cand.slice.val[g.val]!) = _ from funext es,
      _root_.Seed.Timelock.unpack_pack (hy 0), dkBytes, encoded]
  have valid : H.S.kemValid (nats x.ek.slice.val) = true :=
    (post (CallsAre.kemValid_is hH.1 x.ek.slice) (tk x.ek.slice le (by rw [show x.ek.slice.val = x.ek.val from rfl, e0, un]; rfl)
      (by rw [show nats x.ek.slice.val = z.1 from ek.symm]; exact fl _ z hz))).symm
  obtain ⟨_ | ⟨c, κ⟩, e4, q4⟩ := spec_imp_exists (CallsAre.encaps_is hH.1 x.ek.slice coins valid)
  · cases q4
  clear q4
  have p4 : some (nats c.val, key κ.val) = L.encaps (nats x.ek.val) (key coins) := by
    have := post (hL.2.2.2.2.2.2.1 x.ek.slice coins) e4
    exact this
  have lc : (nats c.val).length = 1568 := hL.2.2.2.2.2.2.2.2.2 _ _ _ p4.symm
  obtain ⟨b, e6, r6⟩ := spec_imp_exists ((Refine.Seed.Proof.seals L hL).2.2 x st l msg up coins hl)
  rw [if_neg (not_or.2 ⟨not_not.2 sid, not_le.2 hu⟩), show L.encaps (nats x.ek.val) _ = _ from p4.symm] at r6
  obtain ⟨b, rfl, r8⟩ := Option.map_eq_some_iff.1 r6
  clear r6
  obtain ⟨n, e7, r7⟩ := spec_imp_exists ((Refine.Seed.Proof.unseals L hL).2 o l b.slice hl)
  refine ⟨c, κ, b, e4, e6, fun e5 => ?_⟩
  have p5 : some (key κ.val) = L.decaps (nats o.dk.val) (nats c.val) := by
    have := post (hL.2.2.2.2.2.2.2.1 o.dk.slice c.slice) e5
    exact this
  obtain ⟨t, ht⟩ : ∃ t, L.tag (keyRun x) x.view.val (key κ.val) (nats l.val) (nats c.val) (key msg) = t := ⟨_, rfl⟩
  have r6 : nats b.val = sealedBytes (nats c.val) t (xorKey (L.mask (key κ.val) (List.ofFn fun i => (t i).val)) (key msg)) := by
    rw [← ht]; exact r8
  have lb : b.val.length = 1632 := by rw [← nats_length, r6]; simp [sealedBytes, lc]
  have c1 : nats (b.val.take 1568) = nats c.val := by
    rw [nats, List.map_take, show List.map _ b.val = _ from r6, sealedBytes, List.append_assoc, List.take_left' lc]
  have at' : ∀ a, a < 1632 → (Rust.byte (b.val.getD a 0#u8)).val = (nats b.val).getD a 0 := fun a ha => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [nats_length]; omega)]
    simp only [nats, List.getElem_map]; rfl
  have c2 : (fun i : Fin 32 => Rust.byte (b.val.getD (1568 + i.val) 0#u8)) = t := funext fun i => Fin.ext (by
    rw [at' _ (by omega), r6, sealedBytes, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), lc,
      List.getD_append _ _ _ _ (by simp), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  have c3 : (fun i : Fin 32 => Rust.byte (b.val.getD (1600 + i.val) 0#u8)) =
      xorKey (L.mask (key κ.val) (List.ofFn fun i => (t i).val)) (key msg) := funext fun i => Fin.ext (by
    rw [at' _ (by omega), r6, sealedBytes, List.getD_append_right _ _ _ _ (by simp [lc]), List.length_append, lc,
      List.length_ofFn, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  have xx : ∀ a b : Key, xorKey a (xorKey a b) = b := fun a b => funext fun i => Fin.ext (by simp [xorKey])
  rw [if_pos (show b.slice.length = 1632 from lb), show nats (b.slice.val.take 1568) = _ from c1,
    show L.decaps (nats o.dk.val) (nats c.val) = _ from p5.symm] at r7
  simp only [Option.bind_some, show b.slice.val = b.val from rfl, c2, fun i => congrFun c2 i, c3, xx, (r4 o rfl).1, ht, if_true] at r7
  obtain ⟨n, rfl, r9⟩ := Option.map_eq_some_iff.1 r7
  rw [e7, ← ka_eq n, r9, ka_eq]

theorem vec_nats {ty} {a b : alloc.vec.Vec (UScalar ty)} (h : nats a.val = nats b.val) : a = b :=
  congrArg alloc.vec.Vec.mk (Slice.ext a.slice b.slice (Refine.Seed.Proof.nats_injective h))
theorem key_inj {x y : varve_keys.key.Key} (h0 : x.sid = y.sid) (h1 : dig x.run = dig y.run) (h2 : x.view.val = y.view.val)
    (h3 : nats x.ek.val = nats y.ek.val) (h4 : nats x.offset.val = nats y.offset.val) : x = y := by
  obtain ⟨s, a, b, c, d⟩ := x
  obtain ⟨s', a', b', c', d'⟩ := y
  obtain rfl : s = s' := h0
  obtain rfl : a = a' := dig_inj h1
  obtain rfl : b = b' := UScalar.eq_of_val_eq h2
  obtain rfl : c = c' := vec_nats h3
  obtain rfl : d = d' := vec_nats h4
  rfl

/-- The members of a batch hold one list of keys, and each entry reads back from its leaf and path. -/
theorem listed [varve_keys.Ext] (hH : CallsAre H) {L} (hL : LocksAre L) (hT : Takes) (fl : Full H st G) (hs : SetupOk st)
    {m : F → Member F (types st)} {tb : ℕ → table.Table} {ks : ℕ → varve_keys.key.Keys}
    (has : ∀ j ∈ party st, (goes H st G).Has 10 j (m j)) (h : ∀ j ∈ party st, KeysAre H st G.γ (m j) (ks j.val))
    (ht : ∀ j ∈ party st, dig (tb j.val).head.run = G.γ.run) : Listed st tb (ranks (goes H st G).y) ks := by
  have one : (1 : F) ∈ party st := (mem_committee hs.2.1).2 (by have := hs.1; rw [ZMod.val_one]; omega)
  have are : ∀ j ∈ party st, (ks j.val).sid = st.sid ∧ dig (ks j.val).run = G.γ.run ∧
      (ks j.val).keys.val.map (·.map fun x => ((x.sid, dig x.run), x.view.val, octets x.ek, words x.offset)) =
        (List.range (keys st)).map (fun r => (Batch.keyAt (goes H st G).y (goes H st G).ω (goes H st G).opened r).map
          fun x => ((st.sid, G.γ.run), viewOf st r, x.1, residues x.2)) ∧
      (ks j.val).tree.val.map dig = nodesOf H.S.node (keyLeaves H G.γ.run (goes H st G).y (goes H st G).ω (goes H st G).opened) :=
    fun j hj => by
      have := h j hj
      unfold KeysAre at this
      simpa only [(has j hj).squares (by omega), (has j hj).digits (by omega), (has j hj).opened le_rfl, Option.getD_some] using this
  obtain ⟨k, hk⟩ : ∃ k, ks (1 : F).val = k := ⟨_, rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := hk ▸ are 1 one
  obtain ⟨top, et, ht'⟩ := spec_imp_exists (root_model hH (h 1 one))
  rw [hk] at et
  rw [(has 1 one).squares (by omega), (has 1 one).digits (by omega), (has 1 one).opened le_rfl] at ht'
  simp only [Option.getD_some] at ht'
  have lk : k.keys.val.length = keys st := by simpa using congrArg List.length a3
  set lv := keyLeaves H G.γ.run (goes H st G).y (goes H st G).ω (goes H st G).opened with hlv
  have ll : lv.length = keys st := by simp [hlv, keyLeaves]
  have lt : k.tree.val.length = 2 * widthOf (keys st) := by simpa [nodesOf, ll] using congrArg List.length a4
  have lw := Refine.Seed.Proof.Trees.le_widthOf (keys st)
  refine ⟨k, top, fun j hj => ?_, lk, et, fun u view ev e he => ?_⟩
  · obtain ⟨p, e⟩ := of_pt hs hj
    obtain ⟨b1, b2, b3, b4⟩ := e ▸ are _ p
    refine ⟨?_, dig_inj (a2.trans (e ▸ ht _ p).symm)⟩
    generalize ks j.val = k' at b1 b2 b3 b4
    obtain ⟨s, r, v, t⟩ := k
    obtain ⟨s', r', v', t'⟩ := k'
    obtain rfl : s' = s := b1.trans a1.symm
    obtain rfl : r' = r := dig_inj (b2.trans a2.symm)
    obtain rfl : v' = v := congrArg alloc.vec.Vec.mk (Slice.ext v'.slice v.slice (List.map_injective_iff.2
      (Option.map_injective fun x y c => by
        simp only [Prod.mk.injEq] at c
        exact key_inj c.1.1 c.1.2 c.2.1 c.2.2.1 c.2.2.2) (b3.trans a3.symm)))
    obtain rfl : t' = t := congrArg alloc.vec.Vec.mk (Slice.ext t'.slice t.slice (List.map_injective_iff.2
      (fun _ _ c => dig_inj c) (b4.trans a4.symm)))
    rfl
  have hu : u.val < keys st := lk ▸ (List.getElem?_eq_some_iff.1 he).1
  have k3 := congrArg (·[u.val]?) a3
  simp only [List.getElem?_map, show k.keys.val[u.val]? = some e from he, List.getElem?_range hu, Option.map_some,
    Option.some.injEq] at k3
  obtain ⟨z, hz⟩ : ∃ z, Batch.keyAt (goes H st G).y (goes H st G).ω (goes H st G).opened u.val = z := ⟨_, rfl⟩
  rw [hz] at k3
  have each : ∀ x ∈ e, ∃ w ∈ z, (x.sid = st.sid ∧ dig x.run = G.γ.run) ∧ x.view.val = viewOf st u.val ∧ nats x.ek.val = w.1 ∧
      nats x.offset.val = residues w.2 := fun x hx => by
    rw [Option.mem_def.1 hx, Option.map_some] at k3
    obtain ⟨w, hw, c⟩ := Option.map_eq_some_iff.1 k3.symm
    simp only [Prod.mk.injEq] at c
    exact ⟨w, hw, ⟨c.1.1.symm, c.1.2.symm⟩, c.2.1.symm, c.2.2.1.symm, c.2.2.2.symm⟩
  have small : ∀ w : List F, ∀ a ∈ residues w, a < 3329 := fun w a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact b.val_lt
  have shape : ∀ x ∈ e, x.ek.length = 1568 ∧ x.offset.length = 205 ∧ ∀ y ∈ x.offset.val, y.val < 4096 := fun x hx => by
    obtain ⟨w, hw, -, -, c, d⟩ := each x hx
    obtain ⟨l1, l2⟩ := key_lengths (hz.trans hw)
    refine ⟨(nats_length _).symm.trans (c ▸ l1), (nats_length _).symm.trans (by rw [d, Params.residues_length, l2]), fun y hy => ?_⟩
    exact (small w.2 _ (d ▸ List.mem_map_of_mem hy)).trans (by norm_num)
  obtain ⟨t1, -, t3, t4⟩ := Refine.Seed.Proof.key_tree L H.S.toDigests hL (CallsAre.digests_is hH.1)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (t1 e shape)
  obtain ⟨p, ep, hp⟩ := spec_imp_exists (t3 k u (by show k.tree.val.length % 2 = 0; omega)
    (by show k.keys.val.length ≤ k.tree.val.length / 2; omega))
  obtain ⟨r, er, hr⟩ := spec_imp_exists (t4 st top k.run view b.slice p.slice hs)
  refine ⟨?_, fun x hx => ?_, b, p, eb, ep, ?_⟩
  · have := congrArg Option.isSome k3
    simp only [Option.isSome_map] at this
    rw [this, ← hz, Batch.keyAt, Option.isSome_map]
    exact List.isSome_idxOf?
  · obtain ⟨w, -, c, d, -⟩ := each x hx
    exact ⟨dig_inj (c.2.trans a2.symm), d.trans ev.symm⟩
  obtain ⟨-, -, l3, l4, -⟩ := Refine.Seed.Proof.layout _ hs.2.2.2.2
  have rk : rankOf st.plan view.val = some u.val := (l3 _ _).2 ⟨hu, ev⟩
  have bb : nats b.val = Batch.leafBytes z := by
    rw [hb]
    rcases e with _ | x
    · rcases z with _ | w
      · rfl
      · cases k3
    · obtain ⟨w, hw, -, -, c, d⟩ := each x rfl
      rw [Option.mem_def.1 hw]
      show _ ++ pack12 _ = w.1 ++ pack12 _
      rw [c, d]
  have small' : view.val < 2 ^ UScalarTy.Usize.numBits := by
    have := (l4 _ _ rk).2
    have := st.plan.views.hBounds
    omega
  have leaf : L.keyLeaf (dig k.run) view.val (nats b.slice.val) = lv.getD u.val 0 := by
    obtain ⟨d, ed, hd⟩ := spec_imp_exists (hL.2.2.2.2.1 k.run (UScalar.ofNatCore view.val small') b.slice)
    have := post (hH.2.2.2.2.1 k.run (UScalar.ofNatCore view.val small') b.slice) ed
    rw [UScalar.ofNatCore_val_eq] at hd this
    rw [← hd, this, a2, ev, show nats b.slice.val = _ from bb, ← hz, hlv, keyLeaves,
      List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, List.getElem_range]
  have path : p.slice.val.map dig = siblings (nodesOf H.S.node lv) (widthOf lv.length + u.val) := by
    rw [show p.slice.val = p.val from rfl, hp, if_pos (show u.val < k.keys.val.length by omega), a4, ll,
      show k.tree.length / 2 = widthOf (keys st) by show k.tree.val.length / 2 = _; omega]
  have climb := (Refine.Seed.Proof.paths H.S.node lv u.val (by rw [ll]; omega)).2.1
  rw [← path, ← leaf, ll] at climb
  have root : L.keysRoot (dig st.sid) (dig k.run) (nodeAt H.S.node lv 1) = dig top := by
    obtain ⟨n, en⟩ : ∃ a, dig a = nodeAt H.S.node lv 1 := ⟨_, Refine.Seed.Proof.Games.dig_digArr _⟩
    obtain ⟨d, ed, hd⟩ := spec_imp_exists (hL.2.2.2.2.2.1 st.sid k.run n)
    rw [← en, ← hd, post (hH.2.2.2.2.2.1 st.sid k.run n) ed, a2, en, ht']
  rw [keyOf, if_pos (l4 _ _ rk).2] at hr
  simp only [rk] at hr
  rw [show climbOf H.S.toDigests.node st.plan.count.val _ _ _ = _ from climb, Option.bind_some, if_pos root] at hr
  rw [er]
  rcases e with _ | x
  · have : b.slice.val = [] := List.map_eq_nil_iff.1 hb
    rw [if_pos this] at hr
    rcases r with _ | _ | _ <;> first | rfl | cases hr
  obtain ⟨w, hw, c1, c2, c3, c4⟩ := each x rfl
  obtain ⟨s1, s2, -⟩ := shape x rfl
  replace hb : nats b.slice.val = nats x.ek.val ++ pack12 (nats x.offset.val) := hb
  have l1 : (nats x.ek.val).length = 1568 := (nats_length _).trans s1
  have lb : 1568 ≤ b.slice.val.length := by rw [← nats_length, hb, List.length_append]; omega
  have t1 : nats (b.slice.val.take 1568) = nats x.ek.val := by
    rw [nats, List.map_take, show List.map _ b.slice.val = _ from hb, List.take_left' l1]
  have t2 : nats (b.slice.val.drop 1568) = pack12 (nats x.offset.val) := by
    rw [nats, List.map_drop, show List.map _ b.slice.val = _ from hb, List.drop_left' l1]
  have valid : L.kemValid (nats x.ek.val) = true := by
    obtain ⟨y, -, z1, -⟩ := key_form hs (hz.trans hw)
    obtain ⟨T, hT', lT⟩ : ∃ T : List F, w.1 = packF T ++ rhoBytes (goes H st G).ω u.val ∧ T.length = 1024 :=
      ⟨_, z1, flatMap_const _ _ 256 fun _ _ => List.length_ofFn⟩
    have un := Refine.Seed.Proof.unpack12_pack12 (residues T) (small T)
    rw [Params.residues_length, lT] at un
    refine (post (hL.2.2.2.2.2.2.2.2.1 x.ek.slice) (hT x.ek.slice s1 ?_
      (by rw [show nats x.ek.slice.val = w.1 from c3]; exact fl _ w (hz.trans hw)))).symm
    rw [show x.ek.slice.val = x.ek.val from rfl, nats, List.map_take, show List.map _ x.ek.val = _ from c3, hT',
      List.take_left' (by rw [packF_length, lT]; rfl), packF, un]
    rfl
  have un := Refine.Seed.Proof.unpack12_pack12 (nats x.offset.val) (c4 ▸ small w.2)
  rw [nats_length, show x.offset.val.length = 205 from s2] at un
  rw [if_neg (fun c => by rw [c] at lb; simp at lb), t1, t2, if_pos ⟨lb, valid⟩, un, Option.map_some] at hr
  rcases r with _ | _ | x' <;> try cases hr
  simp only [Option.map_some, Option.some.injEq, keyView, Prod.mk.injEq] at hr
  obtain ⟨q0, q1, q2, q3, q4⟩ := hr
  rw [key_inj (x := x') (y := x) ((dig_inj q0).trans c1.1.symm) (by
    rw [← Refine.Seed.Proof.Locks.nats_dig] at q1
    rw [Std.Array.ext _ _ (Refine.Seed.Proof.nats_injective q1), a2, c1.2]) (by rw [q2, ev, c2]) q3 q4]

end Refine.Seed.Witness.Keyed
