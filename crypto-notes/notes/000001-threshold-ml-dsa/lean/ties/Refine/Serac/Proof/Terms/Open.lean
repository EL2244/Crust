import Refine.Serac.Proof.Terms.Give
import Refine.Serac.Proof.Terms.Own
/-! # Open and Answer -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (deg Ident)
open Refine.SeedEngine.Batch (listed)
open Refine.SeedEngine.Proof (digits_one)
open Refine.Serac.Terms.First
open Common (Bytes Vec)
open Common.KeyOnly (High)
open _root_.SeedEngine (signed)
open _root_.MoulinCores (Name View Chal)
open _root_.MoulinCores.Wire.First (Table Named Hidden twinPoint twinWeight joined)
open _root_.MoulinCores.Run.First (ownProducts ownSend)
variable {π : Model} {sh : key.Share} {c : π.Crew} {S : ℕ} {j : π.Party} {M : Tools sh.group.profile π}
  {T : (z : Table (R sh M)) → z.Val} {C' : Finset π.Party} {m : Named (R sh M)} {layer : List Bytes}

theorem signed_K (j l : π.Party) (x : K) : signed j l x = x := by unfold signed; split_ifs <;> simp [neg_K]
theorem sign_smul (h : At π sh c S j) (d : Bytes) {β : Type} [AddCommGroup β] (l : π.Party) (x : β) :
    (padsOf sh layer S d).sign l.val • x = signed j l x := by
  rw [signed_eq, h.me]; rfl
theorem _root_.Refine.Serac.Terms.At.others (h : At π sh c S j) (d : Bytes) :
    Lists ((π.signers c \ ∅).erase j) (padsOf sh layer S d).others := by
  have := h.signers.others j
  rwa [h.me] at this

/-! ## Hand pads -/
theorem hands_tab (h : At π sh c S j) (pool : Bytes) (y : Lot) (z : π.Party → Both)
    (hz : ∀ l : π.Party, ¬ S.testBit l.val → handed (sealedKid sh.group) layer[l.val]! pool y l.val j.val (.zeros (y.sizes (Serac.T sh.group.profile))) = some (z l)) :
    hands sh layer S pool y = some (tab (y.sizes (Serac.T sh.group.profile))
      (fun i => ∑ l ∈ (univ \ π.signers c) \ ∅, (z l).p[i]!) fun i => ∑ l ∈ (univ \ π.signers c) \ ∅, (z l).k[i]!) := by
  have := (h.signers.helpers h.models.sizes.1).shifts (fun l => (handTapes (sealedKid sh.group) layer[l]! pool y l sh.me.val).1)
    (fun l => (handTapes (sealedKid sh.group) layer[l]! pool y l sh.me.val).2) (fun _ => 1) z
    (fun l hl => by rw [← h.me]; exact hz l (by simpa [h.signers.2.2] using hl)) 0 0
  simp only [one_smul, Pi.zero_apply, zero_add] at this
  unfold hands handed
  rw [zeros_eq, this]
theorem kit_hands (h : At π sh c S j) {κ : Name} {kit : Ident}
    (hh : ∀ l : π.Party, ¬ S.testBit l.val → KitHands sh M S T κ kit layer[l.val]! l j) :
    ∃ X Y, hands sh layer S kit.1 .pool = some X ∧ hands sh layer S kit.1 (.kit kit.2) = some Y ∧
      IsPool X (∑ l ∈ (univ \ π.signers c) \ ∅, T (.hands (.pool κ.1)) l j) ∧ IsKit S X Y (∑ l ∈ (univ \ π.signers c) \ ∅, T (.hands (.kit κ)) l j) := by
  choose! X Y hX hY pX pY using hh
  have out : ∀ l ∈ (univ \ π.signers c) \ ∅, ¬ S.testBit l.val := fun l hl => by simpa [h.signers.2.2] using hl
  refine ⟨_, _, hands_tab h _ _ X hX, hands_tab h _ _ Y hY, ?_, ?_⟩
  · show IsPool (tab (129, 1) _ _) _
    convert isPool_tab _ _ using 1
    rw [sum_congr rfl fun l hl => (pX l (out l hl)).2.2, spread_sum]
    exact Prod.ext Prod.fst_sum (Prod.ext (by rw [Prod.snd_sum, Prod.fst_sum]) (by rw [Prod.snd_sum, Prod.snd_sum]))
  · have parts := fun l hl => (pY l (out l hl)).parts
    rw [← h.count]
    show IsKit S _ (tab (1 + _, 63 + _) _ _) _
    convert isKit_tab _ _ _ (∑ l ∈ (univ \ π.signers c) \ ∅, (T (.hands (.kit κ)) l j).2.2) fun i hi => ?_ using 1
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [Prod.fst_sum, sum_congr rfl fun l hl => (parts l hl).1]
      · rw [Prod.snd_sum, Prod.fst_sum, sum_congr rfl fun l hl => (parts l hl).2.1, ← cells_sum]
        refine cells_congr fun a _ => ?_
        simp only [withPool, tab, Lot.sizes]
        split_ifs
        · rw [range_get _ (by omega)]
        · rfl
      · rw [Prod.snd_sum, Prod.snd_sum]
    · obtain ⟨lt, -⟩ := lt_of_listed h.signers (l := (listed S)[i]!) (by simp [hi])
      have t := fun l hl => (parts l hl).2.2 i hi
      simp only [entry_of_lt _ lt] at t ⊢
      rw [Finset.sum_apply, sum_congr rfl t]
      exact Prod.ext Prod.fst_sum Prod.snd_sum
theorem nonce_hands (h : At π sh c S j) {ν : Name} {pool : Bytes} {nonce : Ident}
    (hh : ∀ l : π.Party, ¬ S.testBit l.val → NonceHands sh M T ν pool nonce layer[l.val]! l j) :
    ∃ Z, hands sh layer S pool (.nonce nonce.1 nonce.2) = some Z ∧ IsNonce Z (∑ l ∈ (univ \ π.signers c) \ ∅, T (.hands (.nonce ν)) l j) := by
  choose! Z hZ pZ using hh
  refine ⟨_, hands_tab h _ _ Z hZ, ?_⟩
  show IsNonce (tab (256, 0) _ _) _
  convert isNonce_tab _ _ using 1
  funext i
  rw [Finset.sum_apply]
  exact sum_congr rfl fun l hl => (pZ l (by simpa [h.signers.2.2] using hl)).get i

/-! ## The weights of a view -/
theorem dot_front {n : ℕ} (a b : List Six) (hb : b.length = n) (ha : n ≤ a.length) : dot (List.ofFn fun i : Fin n => a[i.val]!) b = dot a b := by
  unfold dot
  congr 1
  exact List.ext_getElem (by simp; omega) fun i h1 h2 => by simp at h1 h2; simp [h2.1]
theorem mask_eq {v : View} {D : ℕ} (h : v.mask.val = D) : (R sh M).upMask v.mask = inSix D := by
  rw [← h]; exact congrArg inSix (ZMod.natCast_zmod_val v.mask).symm
theorem weigh_joined (h : At π sh c S j) {X Y Z : Both} {x y z} (hx : IsPool X x) (hy : IsKit (π := π) S X Y y) (hz : IsNonce Z z) {v : View} {D : ℕ}
    (hD : v.mask.val = D) : (joined (R := R sh M) x y z).weigh v = weigh sh.group.profile.scale.val v.chal D X Y Z := by
  obtain ⟨lp, -, rfl⟩ := hx
  refine Prod.ext ?_ ?_
  · have e := masked_spread π.k v.chal z (X.p[·]!)
    rw [dot_front _ _ (by rw [List.length_map, onGamma, List.length_ofFn]) (by omega), show List.ofFn z = Z.p by rw [hz]] at e
    have e' : (joined (R := R sh M) (spread (X.p[·]!), X.p[128]!, X.k[0]!) y z).outputs.masked v.chal = _ := congrArg (· + y.1) e
    refine (congrArg₂ (· - · * X.p[128]!) e' (mask_eq hD)).trans ?_
    simp only [weigh, hy.parts.1, h.models.sizes.2.2.2.1]; ring
  · have e := passes_cells h.models.ok.scale v.mask ((X.k[0]! :: Y.k)[·]!)
    rw [← hy.2.2.2, hD] at e
    exact e
theorem own_weigh (h : At π sh c S j) (k : sh.group.profile.kind = .First) {α : Name} {β : Twin} (hb : Blinded sh M j T C' m α β)
    (a x) (u : List Fp) (κ : items.Kit) (hu : u.length = 256) (one : (nats κ.products.val)[0]! = 1) {v : View} {s : Shown}
    (hc : v.chal = chal s.c) (hD : v.mask.val = s.d) : let p := sh.group.profile; let L := weights sh (everyone p)
    (ownProducts C' univ m (hiddenOf M T α) (points sh M atRoots a x u κ) j).weigh v =
      (β.1 * inSix ((statistic p.scale.val (chal s.c) u (resPs sh.gamma.val) + resP κ.mask - s.d) * L.1), β.2 * failing (deg p.cores) κ s.d * L.2) := by
  intro p L
  obtain ⟨e1, e2, e3, e4, e5⟩ := products_eq h k hb (points sh M atRoots a x u κ)
  have f := (forms_holds π sh M _ atRoots a x u κ s.c h.share h.models.sizes.2.2.2.1 hu).1
  refine Prod.ext ?_ ?_
  · have e : (ownProducts C' univ m (hiddenOf M T α) (points sh M atRoots a x u κ) j).outputs.masked v.chal =
        inSix L.1 * β.1 * (points sh M atRoots a x u κ).masked v.chal := by
      simp only [MoulinCores.Wire.Rings.Outputs.masked, e1, e2, e3, mul_add, mul_sum, mul_left_comm]
      rfl
    refine (congrArg₂ (· - ·) e (congrArg₂ (· * ·) (mask_eq hD) (congrArg Prod.fst e5))).trans ?_
    rw [hc, f]
    simp only [inSix, map_mul, map_sub]; ring
  · have e : (ownProducts C' univ m (hiddenOf M T α) (points sh M atRoots a x u κ) j).outputs.passes v.mask =
        L.2 * β.2 * (points sh M atRoots a x u κ).passes v.mask := by
      simp only [MoulinCores.Wire.Rings.Outputs.passes, e4, mul_sum]
      rfl
    have g := passes_cells h.models.ok.scale v.mask fun a => inE (deg p.cores) (nats κ.products.val)[a]!
    rw [hD, one, inE, digits_one] at g
    refine (congrArg₂ (· - ·) (congrArg Prod.snd e5) e).trans ?_
    rw [failing, ← g]
    show L.2 * β.2 - L.2 * β.2 * _ = β.2 * (1 - _) * L.2
    rw [mul_comm _ L.2, ← mul_assoc, mul_sub, mul_one]; rfl

/-- The sums of a signer's hand pads. -/
abbrev handOf (T : (z : Table (R sh M)) → z.Val) (c : π.Crew) (j : π.Party) (κ ν : Name) : MoulinCores.Wire.First.Products (R sh M) :=
  joined (∑ l ∈ (univ \ π.signers c) \ ∅, T (.hands (.pool κ.1)) l j) (∑ l ∈ (univ \ π.signers c) \ ∅, T (.hands (.kit κ)) l j)
    (∑ l ∈ (univ \ π.signers c) \ ∅, T (.hands (.nonce ν)) l j)
theorem open_core (h : At π sh c S j) (k : sh.group.profile.kind = .First) {κ : items.Kit} (hS : κ.signers.val = S) (s₂ ζ a x y₀) (u : List Fp)
    (α ν : Name) (d : Bytes) {s : Shown} {lead : High} {μ : Vec 6 Fq} {v : View} (hv : Views s lead μ v) {kit : Ident}
    (one : (nats κ.products.val)[0]! = 1) (hs : Screened sh M S j T C' m v.kit κ)
    (hk : ∀ l : π.Party, ¬ S.testBit l.val → KitHands sh M S T v.kit kit layer[l.val]! l j) (nonce : Ident) (β : Twin) (hu : u.length = 256)
    (hb : Blinded sh M j T C' m v.kit β) (hn : ∀ l : π.Party, ¬ S.testBit l.val → NonceHands sh M T ν kit.1 nonce layer[l.val]! l j)
    (hp : Padded c j (T (.pads (.open α v))) (OpenPad sh layer d)) :
    ∃ y, Returns T (ownSend (fun _ => univ) ∅ C' c m s₂ (points sh M atRoots a x u κ) ζ y₀ ν j (.open α v)) y ∧
      openMessage sh layer κ kit d nonce (chal s.c) s.d β u = some (Both.write ⟨[y.1], [y.2]⟩) := by
  obtain ⟨X, Y, hX, hY, pX, pY⟩ := kit_hands h hk
  obtain ⟨Z, hZ, pZ⟩ := nonce_hands h hn
  have w := weigh_joined (M := M) h pX pY pZ hv.2.2.1
  have o := own_weigh h k hb a x u κ hu one hv.1 hv.2.2.1
  have t := twinWeight_eq M h.signers h.me
  refine ⟨(ownProducts C' univ m (hiddenOf M T v.kit) (points sh M atRoots a x u κ) j).weigh v -
    twinWeight (R := R sh M) (π.signers c) j 0 * twinPoint (R := R sh M) C' j 0 m.screen (T (.screens v.kit)).1 - (handOf T c j v.kit ν).weigh v +
    ∑ l ∈ (π.signers c \ ∅).erase j, signed j l (T (.pads (.open α v)) s(j, l)), fun _ => rfl, ?_⟩
  rw [w, o, t, hs.1, hv.1]
  have f := fun P Q => (h.others (layer := layer) d).shifts (n := (1, 1)) (pairTape sh layer d "serac/open-p") (pairTape sh layer d "serac/open-k")
    (padsOf sh layer S d).sign (fun l => ⟨[(T (.pads (.open α v)) s(j, l)).1], [(T (.pads (.open α v)) s(j, l)).2]⟩)
    (fun l hl => hp l (by simpa using (mem_erase.1 hl).2) (mem_erase.1 hl).1) (fun _ => P) fun _ => Q
  simp only [openMessage, hS, hX, hY, hZ, among, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  refine (congrArg (Both.write <$> ·) (f _ _)).trans (congrArg (some <| Both.write ·) (Both.ext ?_ ?_))
  · refine congrArg ([·]) ?_
    rw [Prod.fst_add, Prod.fst_sum]
    refine congrArg₂ (· + ·) (by simp only [Prod.fst_sub, Prod.fst_mul, mul_comm]) (sum_congr rfl fun l _ => ?_)
    rw [signed_fst]; exact sign_smul h d l _
  · refine congrArg ([·]) ?_
    rw [Prod.snd_add, Prod.snd_sum]
    refine congrArg₂ (· + ·) (by simp only [Prod.snd_sub, Prod.snd_mul, sub_K, mul_comm]) (sum_congr rfl fun l _ => ?_)
    rw [signed_snd, signed_K]; rfl

/-! ## Answer -/
theorem pad_ofFn {n : ℕ} {t : Tape} {y : Fin n → Fq} (h : (padQ t 1 (.replicate n 0)).run' 0 = some (List.ofFn y)) (σ : ℤ) (x : Fin n → Fq) :
    (padQ t σ (List.ofFn x)).run' 0 = some (List.ofFn (x + σ • y)) := by
  simp only [StateT.run', Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, e⟩ := h
  show (padQ t σ (List.ofFn x) 0).map _ = _
  rw [padQ_eq, List.length_ofFn, hr, Option.map_some, Option.map_some, e]
  exact congrArg some (List.ext_getElem (by simp) (by simp))
theorem zip_ofFn {n : ℕ} (x y : Fin n → Fq) : List.zipWith (· + ·) (List.ofFn x) (List.ofFn y) = List.ofFn (x + y) :=
  List.ext_getElem (by simp) (by simp)
theorem mapIdx_range {β γ : Type} [Inhabited β] (l : List β) (g : ℕ → β → γ) : l.mapIdx g = (List.range l.length).map fun i => g i l[i]! :=
  List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]
theorem zip_both {β : Type} (g g' : ℕ → β) (op : β → β → β) (n : ℕ) :
    List.zipWith op ((List.range n).map g) ((List.range n).map g') = (List.range n).map fun i => op (g i) (g' i) := by
  rw [List.zipWith_map, List.zipWith_self]
theorem ofFn_congr {n : ℕ} {β : Type} {g g' : Fin n → β} (h : ∀ i, g i = g' i) : List.ofFn g = List.ofFn g' := congrArg _ (funext h)
/-- The weighted points of j among O. -/
def mine {R : MoulinCores.Wire.Rings π} (h : R.Holds) (x : R.Values) (O : Finset π.Party) (j : π.Party) : R.Values :=
  h.zip x fun t s y => (R.pts t).weight (R.slot t s.1) O j * y
/-- The weighted c s₁ and the noise give the response. -/
theorem shift_own (h : At π sh c S j) (k : sh.group.profile.kind = .First) (a : attempts.Attempt) (ha : a.y.val.length = 1280) (x u κ) (r : Fips204.Rq) :
    response sh S r a = List.ofFn ((fun i : Fin (5 * 256) => (resQ a.y.val)[i.val]!) + 
      (mine m.holds (points sh M atRoots a x u κ) (π.signers c) j).shift (chal r)) := by
  rw [response_eq sh S r a ha M.prF M.back.2.1]
  refine ofFn_congr fun i => congrArg (_ + M.prF ·) (congrArg (Common.scale (chal r) · i) (funext fun l => ?_))
  show _ = M.ptsF.weight ((R sh M).slot .low (m.holds.s₁ l).1) _ j * _
  rw [slot_zero M h.row k (m.holds.s₁ l).1, ← h.me, ← weightF M h.signers]
  rfl

theorem answer_core (h : At π sh c S j) (k : sh.group.profile.kind = .First) {κ : items.Kit} (hS : κ.signers.val = S) (s₂ ζ x)
    {a : attempts.Attempt} (ha : a.y.val.length = 1280) (u : List Fp) (α ν : Name) (d : Bytes) {s : Shown} {v : View} (hc : v.chal = chal s.c)
    {kit : Ident} (hs : Screened sh M S j T C' m v.kit κ) (hk : ∀ l : π.Party, ¬ S.testBit l.val → KitHands sh M S T v.kit kit layer[l.val]! l j)
    (reply : Bytes) (e : Both) (hp : Padded c j (T (.pads (.answer α v (e.p[0]!, e.k[0]!)))) (AnswerPad sh layer S (second d reply)))
    (hw : Covers sh M S (second d reply) j T α v (e.p[0]!, e.k[0]!)) :
    ∃ y, Returns T (ownSend (fun _ => univ) ∅ C' c m s₂ (points sh M atRoots a x u κ) ζ (fun i => (resQ a.y.val)[i.val]!) ν j
        (.answer α v (e.p[0]!, e.k[0]!))) y ∧
      answerMessage sh layer κ kit d reply e (response sh S s.c a) = some (Both.write ⟨toward S y.1, toward S y.2.1⟩ ++ qBytes (List.ofFn y.2.2)) := by
  obtain ⟨X, Y, -, hY, -, pY⟩ := kit_hands h hk
  obtain ⟨k1, k2, k3, k4⟩ := hw
  set e' : Twin := (e.p[0]!, e.k[0]!)
  set ξ : Twin := T (.keys α v e') j
  set pads := T (.pads (.answer α v e'))
  let G (i : π.Party) : Twin := e' * twinWeight (R := R sh M) (π.signers c) j 0 * twinPoint (R := R sh M) C' j 0 (m.factor i) ((T (.screens v.kit)).2 i) +
    (ownProducts C' univ m (hiddenOf M T v.kit) (points sh M atRoots a x u κ) j).screened i - (handOf T c j v.kit ν).screened i + if i = j then ξ else 0
  let z : Vec 5 Fq := (fun i : Fin (5 * 256) => (resQ a.y.val)[i.val]!) + 
    (mine m.holds (points sh M atRoots a x u κ) (π.signers c) j).shift v.chal
  let P : (π.Party → Six) × (π.Party → K) × Vec 5 Fq := ∑ l ∈ (π.signers c \ ∅).erase j, signed j l (pads s(j, l))
  refine ⟨(fun i => if i ∈ π.signers c then (G i).1 + P.1 i else 0, (fun i => if i ∈ π.signers c then (G i).2 + P.2.1 i else 0) +
    fun i => if i ∈ π.signers c then T (.hash (.wrap α v e' j ξ.1)) i else 0, z + P.2.2 + T (.hash (.lock α v e' j ξ))), fun _ => rfl, ?_⟩
  have O := h.others (layer := layer) (second d reply)
  have mem : ∀ l ∈ (π.signers c \ ∅).erase j, l ∈ π.signers c ∧ l ≠ j := fun l hl => ⟨by simpa using (mem_erase.1 hl).2, (mem_erase.1 hl).1⟩
  have f := O.shifts (n := ((listed S).length, (listed S).length)) (pairTape sh layer (second d reply) "serac/answer-p")
    (pairTape sh layer (second d reply) "serac/answer-k") (padsOf sh layer S (second d reply)).sign
    (fun l => ⟨toward S (pads s(j, l)).1, toward S (pads s(j, l)).2.1⟩) fun l hl => (hp l (mem l hl).1 (mem l hl).2).1
  have g := O.fold (fun y l => (padQ (pairTape sh layer (second d reply) "serac/answer-mask" l) ((padsOf sh layer S (second d reply)).sign l) y).run' 0)
    (List.ofFn (n := 5 * 256)) (fun l => (padsOf sh layer S (second d reply)).sign l.val • (pads s(j, l)).2.2)
    fun l hl x => pad_ofFn (hp l (mem l hl).1 (mem l hl).2).2 _ x
  rw [h.me] at k3 k4
  have each : ∀ i < (listed S).length, ∃ l : π.Party, l.val = (listed S)[i]! ∧ l ∈ π.signers c ∧ G l = twin κ.factors.val[i]! *
      (e.p[0]! * inSix (weights sh S).1 + (twin κ.screens).1 * inSix (weights sh (everyone sh.group.profile)).1,
        e.k[0]! * (weights sh S).2 + (twin κ.screens).2 * (weights sh (everyone sh.group.profile)).2) - (Y.p[1 + i]!, Y.k[63 + i]!) +
      if (listed S)[i]! = sh.me.val then ξ else 0 := fun i hi => by
    obtain ⟨lt, hl⟩ := lt_of_listed h.signers (l := (listed S)[i]!) (by simp [hi])
    obtain ⟨s1, s2⟩ := screened_eq h hs (points sh M atRoots a x u κ) hi
    have s3 := pY.parts.2.2 i hi
    rw [entry_of_lt _ lt] at s1 s2 s3
    refine ⟨⟨_, lt⟩, rfl, hl, ?_⟩
    simp only [G]
    rw [s1, s2, twinWeight_eq M h.signers h.me, ← s3, if_congr (Fin.ext_iff.trans (by rw [h.me])) rfl rfl]
    refine congrArg (· + _) (congrArg₂ (· - ·) (Prod.ext ?_ ?_) rfl)
    · simp only [Prod.fst_add, Prod.fst_mul, e']; ring
    · simp only [Prod.snd_add, Prod.snd_mul, e']; ring
  simp only [answerMessage, hS, k1, k2, Prod.mk.eta, hY, among, Option.pure_def, Option.bind_eq_bind, Option.bind_some, mapIdx_range, List.map_map]
  refine (congrArg (Option.bind · _) (f _ _)).trans ?_
  rw [Option.bind_some, k3, Option.bind_some, shift_own (M := M) (m := m) h k a ha x u κ, zip_ofFn, ← hc, g, Option.bind_some, wrapped, xor_kBytes]
  simp only [tab, List.length_map, List.length_range, ← k4, Both.write, toward_eq, zip_both]
  refine congrArg some (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg sixesBytes ?_) (congrArg (List.flatMap kBytes) ?_)) (congrArg (qBytes <| List.ofFn ·) ?_))
  · refine List.map_congr_left fun i hi => ?_
    obtain ⟨l, el, hl, eG⟩ := each i (List.mem_range.1 hi)
    simp only [Function.comp, ← eG, range_get _ (List.mem_range.1 hi)]
    simp only [← el, entry_val, if_pos hl, P, Prod.fst_sum, Finset.sum_apply, signed_fst, signed_apply, sign_smul h]
  · refine List.map_congr_left fun i hi => ?_
    obtain ⟨l, el, hl, eG⟩ := each i (List.mem_range.1 hi)
    simp only [Function.comp, ← eG, range_get _ (List.mem_range.1 hi)]
    simp only [← el, entry_val, Pi.add_apply, if_pos hl, P, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, signed_fst, signed_snd, signed_apply, signed_K]
  · simp only [P, Prod.snd_sum, signed_snd, sign_smul h]
    exact (add_assoc ..).trans (add_comm ..)

end Refine.Serac.Terms.Proof
