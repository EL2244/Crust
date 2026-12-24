import Ml87.Nilas.Proof.CorrectOutputs
import Ml87.Nilas.Proof.BlameKeeps
-- A copy of `Nilas.Proof.Correct` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Honest parties and an honest coordinator agree on the key and on each challenge -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Function
variable {α β : Type}

theorem zip_map_self (S : List ℕ) (f : ℕ → α) : S.zip (S.map f) = S.map fun i => (i, f i) := by
  simpa using List.zip_map' (f := id) (g := f) (l := S)
theorem getElem?_map_idxOf {S : List ℕ} {i : ℕ} (hi : i ∈ S) (f : ℕ → α) : (S.map f)[S.idxOf i]? = some (f i) := by
  rw [List.getElem?_map, List.getElem?_idxOf hi]; rfl
theorem idxOf_of_mem_zipIdx {S : List ℕ} (hS : S.Nodup) {x : ℕ × ℕ} (hx : x ∈ S.zipIdx) : x.1 ∈ S ∧ S.idxOf x.1 = x.2 := by
  have h := List.mem_zipIdx_iff_getElem?.1 hx
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨List.mem_of_getElem? h, by rw [← he]; exact hS.idxOf_getElem _ hl⟩
/-- Each opening gives its digest, so nobody is blamed. -/
theorem firstBad_honest (S : List ℕ) (X : ℕ → Dig × α) :
    firstBad S (S.map X) (fun j x => (S.map fun i => (X i).1)[j]? = some x.1) = none :=
  firstBad_none.2 fun j p x _ h => by
    rw [List.getElem?_map] at h ⊢
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hi]; rfl
theorem pure_inj {x y : α} (h : (PMF.pure x : PMF α) = .pure y) : x = y := by
  have := congrArg PMF.support h
  simpa using this

/-! ## Each step of a party, where its tests pass -/
section Steps
variable {IK : Type} (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) {r : Run IK P.b} {o : Opened}
theorem open_passes {S : List ℕ} {ds : List Dig} (salt : Salt) (sum : Vec 8 Fq) {terms : Terms} (hn : r.opened = none)
    (h1 : SignerSet P.T r.L S r.i) (h2 : ds.length = P.T) (h3 : ds[r.place S]? = some r.cm)
    (h4 : terms.notBefore ≤ terms.notAfter ∧ terms.notAfter ≤ r.L.last ∧ terms.free.length ≤ 255) :
    let kid : Dig := O (.key r.h S ds salt terms)
    Gives O («open» P S ds salt sum terms r) (.ok r.op, { r with opened := some ⟨S, ds, salt, sum, terms, kid, O (.turn kid)⟩ }) := by
  intro kid
  rw [Gives, «open», if_neg (by simp [hn]), if_neg (not_not.2 ⟨h1, h2⟩), if_neg (not_not.2 h3), if_neg (not_not.2 h4)]
  rfl
theorem finish_passes {ops : List Seed} {got : List (Dig × Vec 8 Fq)} {t : Vec 8 Fq} (ho : r.opened = some o) (hk : r.key = none)
    (hl : ops.length = P.T) (hg : ((o.S.zip ops).map fun x => (O (.share r.h x.1 x.2) : Dig × Vec 8 Fq)) = got)
    (hd : got.map (·.1) = o.ds) (ht : o.sum - turned o.r (got.map (·.2)) = t) :
    Gives O (finish P a ops r)
      (.ok (formatted vouchContext (Vouch.bytes ⟨r.h, o.S, PK.of a t, o.terms⟩)), { r with key := some t }) := by
  obtain ⟨p, L, h, i, s, op, cm, opened, key, nonces, made, count, answered, ledger, spent⟩ := r
  cases ho; cases hk
  simp only [Gives, finish] at hg ⊢
  rw [if_neg (not_not.2 hl), sure_bind (sure_mapM _ (fun x => O (.share h x.1 x.2)) _ fun x _ => sure_call O _), hg,
    if_neg (not_not.2 hd), ht]
  rfl
theorem commit_passes (y : Pair) (op : Seed) (ho : r.opened = some o) (hm : r.made < P.cap) :
    let x : Dig × Pad P.b := O (.nonce o.kid r.i op)
    Gives O (commit P a y op r) (.ok (x.1, enc P.b (Common.image a.2 y) + x.2),
      { r with nonces := update r.nonces r.made (some ⟨y, op, x.1, none⟩), made := r.made + 1 }) := by
  obtain ⟨p, L, h, i, s, op', cm, opened, key, nonces, made, count, answered, ledger, spent⟩ := r
  cases ho
  simp only [Gives, commit]
  rw [if_pos hm]
  rfl
theorem reveal_passes {n : ℕ} (salt : Salt) {ds : List Dig} (sum : Pad P.b) {ctx : Bytes} (M : Bytes) {t : Vec 8 Fq}
    {e : Nonce P.b} (ho : r.opened = some o) (hk : r.key = some t) (he : r.nonces n = some e) (hl : ds.length = P.T)
    (hb : e.bound = none) (hd : ds[r.place o.S]? = some e.cm) (hn : r.count < P.cap) (hc : ctx.length ≤ 255) :
    let mu := take 64 (hashOf O (take 64 (hashOf O (PK.of a t).encode) ++ formatted ctx M))
    let e' : Nonce P.b := { e with bound := some ⟨mu, salt, ds, sum, O (.spin o.kid mu salt ds)⟩ }
    Gives O (reveal P a n salt ds sum ctx M r) (.ok e.op, { r with nonces := update r.nonces n (some e'), count := r.count + 1 }) := by
  obtain ⟨p, L, h, i, s, op', cm, opened, key, nonces, made, count, answered, ledger, spent⟩ := r
  cases ho; cases hk
  intro mu e'
  simp only [Gives, reveal] at he ⊢
  rw [he]
  simp only
  rw [if_neg (not_not.2 hl), if_neg (not_not.2 ⟨hb, hd⟩), if_neg (not_le.2 hn), if_neg (not_lt.2 hc)]
  rfl
theorem answer_gives {n : ℕ} {ops : List Seed} {y : Pair} {op : Seed} {cm : Dig} {β : Binding P.b}
    {got : List (Dig × Pad P.b)} {x : Pad P.b} (ho : r.opened = some o) (he : r.nonces n = some ⟨y, op, cm, some β⟩)
    (hl : ops.length = P.T) (ha : r.answered < r.count)
    (hg : ((o.S.zip ops).map fun x => (O (.nonce o.kid x.1 x.2) : Dig × Pad P.b)) = got) (hd : got.map (·.1) = β.ds)
    (hx : β.sum - turned β.g (got.map (·.2)) = x) :
    let c := sampleInBall (hashOf O (take 64 (hashOf O (β.mu ++ w1Encode (steered P.R a.2 (ShortLived.dec x))))))
    let r' : Run IK P.b := { r with nonces := update r.nonces n none, spent := ⟨y, op, cm, some β⟩ :: r.spent }
    Gives O (answer P a n ops r)
      (if ∀ j, r.ledger j + worst * (r.count - r.answered - 1) + charge c j ≤ P.B * 2 ^ 32 then
        (.ok (response β.g o.r c y r.s (r.place o.S)),
          { r' with ledger := fun j => r.ledger j + charge c j, answered := r.answered + 1 })
      else (.error .budget, r')) := by
  obtain ⟨p, L, h, i, s, op', cm', opened, key, nonces, made, count, answered, ledger, spent⟩ := r
  cases ho
  intro c r'
  simp only [Gives, answer] at he ⊢
  rw [he]
  simp only
  rw [if_neg (not_not.2 hl), if_neg (not_not.2 ha),
    sure_bind (sure_mapM _ (fun x => O (.nonce o.kid x.1 x.2)) _ fun x _ => sure_call O _), hg, if_neg (not_not.2 hd), hx,
    sure_bind (x := (take 64 (hashOf O (β.mu ++ w1Encode (steered P.R a.2 (ShortLived.dec x)))), c)) (Eq.refl _)]
  by_cases hf : ∀ j, ledger j + worst * (count - answered - 1) + charge c j ≤ P.B * 2 ^ 32
  · rw [if_neg (not_not.2 hf), if_pos hf, sure_pure, response]
    simp only [r', Run.place]
  · rw [if_pos hf, if_neg hf]; rfl
end Steps

/-! ## Key generation -/
theorem honestKey : HonestKey := by
  intro IK P O a L S who s op salt terms r₀ offers hS hR hT h₀
  let h : Dig := O (.list L)
  let X (i : ℕ) : Dig × Vec 8 Fq := O (.share h i (op i))
  let R₀ (i : ℕ) : Run IK P.b := ⟨who i, L, h, i, s i, op i, (X i).1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
  have e₀ : ∀ i ∈ S, r₀ i = R₀ i ∧ offers i = ((X i).1, Common.image a.2 (s i) + (X i).2) := fun i hi =>
    Prod.mk.inj (pure_inj (h₀ i hi)).symm
  have eo : S.map offers = S.map fun i => ((X i).1, Common.image a.2 (s i) + (X i).2) :=
    List.map_congr_left fun i hi => (e₀ i hi).2
  let ds := S.map fun i => (X i).1
  let bodies := S.map fun i => Common.image a.2 (s i) + (X i).2
  let kid : Dig := O (.key h S ds salt terms)
  let g : Fin 128 → ZMod 512 := O (.turn kid)
  let t := turned g (S.map fun i => Common.image a.2 (s i))
  let shares := S.zipIdx.map fun x => rot (turn g x.2) (Common.image a.2 (s x.1))
  let o : Opened := ⟨S, ds, salt, turned g bodies, terms, kid, g⟩
  have got : ((S.zip (S.map op)).map fun x => (O (.share h x.1 x.2) : Dig × Vec 8 Fq)) = S.map X := by
    rw [zip_map_self, List.map_map]; rfl
  refine ⟨⟨S, terms, kid, ds, bodies⟩, ds, turned g bodies, ⟨S, terms, kid, shares, t, 0⟩,
    fun i => { R₀ i with opened := some o }, fun i => { R₀ i with opened := some o, key := some t },
    ?_, fun i hi => ?_, ?_, fun i hi => ⟨?_, ⟨rfl, rfl, rfl, o, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Opening.new]
    rw [if_neg (not_not.2 ⟨hS, hR⟩), if_neg (not_not.2 hT), if_neg (not_not.2 (List.length_map _)), eo, List.map_map, List.map_map]
    rfl
  · rw [(e₀ i hi).1]
    exact open_passes P O (r := R₀ i) salt _ rfl ⟨hS, hR.1, hR.2, hi⟩ (by simp [ds, hS]) (getElem?_map_idxOf hi _) hT
  · simp only [Opening.finish]
    rw [if_neg (not_not.2 (List.length_map _)), got, firstBad_honest]
    have hs : (((bodies.zip (S.map X)).zipIdx).map fun x => rot (turn g x.2) (x.1.1 - x.1.2.2)) = shares := by
      simp only [bodies, shares, List.zip_map', List.zipIdx_map, List.map_map]
      exact List.map_congr_left fun x _ => by simp only [Function.comp, Prod.map, id, add_sub_cancel_right]
    have ht : shares.sum = t := (turned_map g S fun i => Common.image a.2 (s i)).symm
    simp only
    rw [hs, ht]
    rfl
  · refine finish_passes P O a (r := { R₀ i with opened := some o }) (o := o) rfl rfl (by simp [hS]) got (List.map_map ..) ?_
    rw [List.map_map]
    exact turned_add_sub g S (fun i => Common.image a.2 (s i)) fun i => (X i).2

/-! ## A session -/
theorem honestSession : HonestSession := by
  intro IK P O a k s y op salt ctx M r₀ hS hN hc h₀
  let X (i : ℕ) : Dig × Pad P.b := O (.nonce k.kid i (op i))
  let w (i : ℕ) := enc P.b (Common.image a.2 (y i))
  let ds := k.S.map fun i => (X i).1
  let bodies := k.S.map fun i => w i + (X i).2
  let mu := take 64 (hashOf O (take 64 (hashOf O (PK.of a k.t).encode) ++ formatted ctx M))
  let g : Fin 128 → ZMod 512 := O (.spin k.kid mu salt ds)
  let W := ShortLived.dec (turned g (k.S.map w))
  let ct := take 64 (hashOf O (mu ++ w1Encode (steered P.R a.2 W)))
  let c := sampleInBall (hashOf O ct)
  let β : Binding P.b := ⟨mu, salt, ds, turned g bodies, g⟩
  let r₁ (i : ℕ) : Run IK P.b :=
    { r₀ i with nonces := update (r₀ i).nonces (r₀ i).made (some ⟨y i, op i, (X i).1, none⟩), made := (r₀ i).made + 1 }
  let r₂ (i : ℕ) : Run IK P.b :=
    { r₁ i with nonces := update (r₁ i).nonces (r₀ i).made (some ⟨y i, op i, (X i).1, some β⟩), count := (r₀ i).count + 1 }
  let r' (i : ℕ) : Run IK P.b :=
    { r₂ i with nonces := update (r₂ i).nonces (r₀ i).made none, spent := ⟨y i, op i, (X i).1, some β⟩ :: (r₂ i).spent }
  let fits (i : ℕ) := ∀ j, (r₀ i).ledger j + worst * ((r₀ i).count - (r₀ i).answered) + charge c j ≤ P.B * 2 ^ 32
  let r₃ (i : ℕ) : Run IK P.b := if fits i then
    { r' i with ledger := fun j => (r₀ i).ledger j + charge c j, answered := (r₀ i).answered + 1 } else r' i
  have got : ((k.S.zip (k.S.map op)).map fun x => (O (.nonce k.kid x.1 x.2) : Dig × Pad P.b)) = k.S.map X := by
    rw [zip_map_self, List.map_map]; rfl
  have hW : turned g bodies - turned g ((k.S.map X).map (·.2)) = turned g (k.S.map w) := by
    rw [List.map_map]; exact turned_add_sub g k.S w fun i => (X i).2
  refine ⟨fun i => ((X i).1, w i + (X i).2), ⟨mu, ds, bodies, g, turned g bodies⟩, ds, turned g bodies,
    ⟨k.S.map w, g, pick P.R a.2 W, steered P.R a.2 W, ct, c⟩, r₁, r₂, r₃, fun i hi => ?_, ?_, fun i hi => ?_, ?_, fun x hx => ?_,
    rfl, by simp only [W, and_self]⟩
  · obtain ⟨⟨hi', -, -, o, ho, -, hk, -⟩, hm, -⟩ := h₀ i hi
    have := commit_passes P O a (y i) (op i) ho hm
    rw [hk, hi'] at this
    simpa only [r₁, hi'] using this
  · simp only [KeyState.reveal]
    rw [if_neg (not_not.2 (List.length_map _)), if_neg (not_lt.2 hc), List.map_map, List.map_map]
    rfl
  · obtain ⟨⟨hi', -, ht, o, ho, hoS, hk, -⟩, -, hn, -⟩ := h₀ i hi
    have := reveal_passes P O a (r := r₁ i) (n := (r₀ i).made) (ds := ds) salt (turned g bodies) M
      (e := ⟨y i, op i, (X i).1, none⟩) ho ht (update_self ..) (by simp [ds, hS]) rfl
      (by simp only [r₁, Run.place, hi', hoS]; exact getElem?_map_idxOf hi _) hn hc
    rw [hk] at this
    exact this
  · simp only [Session.answer]
    rw [if_neg (not_not.2 (List.length_map _)), got, firstBad_honest]
    have hs : ((bodies.zip (k.S.map X)).map fun x => x.1 - x.2.2) = k.S.map w := by
      simp only [bodies, List.zip_map', List.map_map]
      exact List.map_congr_left fun x _ => by simp only [Function.comp, add_sub_cancel_right]
    simp only
    rw [hs, hW]
  · obtain ⟨hi, hj⟩ := idxOf_of_mem_zipIdx hN hx
    obtain ⟨⟨hi', hs, ht, o, ho, hoS, hk, hr⟩, -, -, ha⟩ := h₀ x.1 hi
    refine ⟨?_, ?_⟩
    · have := answer_gives P O a (r := r₂ x.1) (n := (r₀ x.1).made) (ops := k.S.map op) (β := β) (got := k.S.map X) ho
        (update_self ..) (by simp [hS]) (Nat.lt_succ_of_le ha) (by rw [hoS, hk]; exact got) (List.map_map ..) hW
      have hp : (r₂ x.1).place o.S = x.2 := by simp only [r₂, r₁, Run.place, hi', hoS, hj]
      have hcnt : (r₂ x.1).count - (r₂ x.1).answered - 1 = (r₀ x.1).count - (r₀ x.1).answered := by
        simp only [r₂, r₁]; omega
      have hs' : (r₂ x.1).s = s x.1 := hs
      simp only at this
      rw [hp, hcnt, hr] at this
      by_cases hf : fits x.1
      · rw [if_pos hf] at this
        simp only [r₃, if_pos hf]
        rw [if_pos hf, ← hs']; exact this
      · rw [if_neg hf] at this
        simp only [r₃, if_neg hf]
        rw [if_neg hf]; exact this
    · simp only [r₃]
      split_ifs <;> exact ⟨hi', hs, ht, o, ho, hoS, hk, hr⟩

/-! ## One honest party among any others -/
theorem idxOf_of_getElem? {S : List ℕ} (hS : S.Nodup) {i j : ℕ} (h : S[j]? = some i) : i ∈ S ∧ S.idxOf i = j :=
  idxOf_of_mem_zipIdx (x := (i, j)) hS (List.mem_zipIdx_iff_getElem?.2 h)
/-- If no opening is false, the digests that the openings give are the digests sent. -/
theorem digests_eq {S : List ℕ} {got : List (Dig × α)} {ds : List Dig} (h1 : got.length = S.length) (h2 : ds.length = S.length)
    (h : firstBad S got (fun j x => ds[j]? = some x.1) = none) : got.map (·.1) = ds := by
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < S.length
  · have hg : got[j]? = some (got[j]'(h1 ▸ hj)) := List.getElem?_eq_getElem _
    rw [List.getElem?_map, hg, firstBad_none.1 h j _ _ (List.getElem?_eq_getElem hj) hg]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_map]; omega), List.getElem?_eq_none (by omega)]
theorem turnedFrom_sub {R : Type} [CommRing R] (g : Fin 128 → ZMod 512) (l : List (Vec 8 R)) (got : List (Dig × Vec 8 R))
    (h : l.length = got.length) (n : ℕ) : turnedFrom g l n - turnedFrom g (got.map (·.2)) n =
      (((l.zip got).zipIdx n).map fun x => rot (turn g x.2) (x.1.1 - x.1.2.2)).sum := by
  induction l generalizing got n with
  | nil => cases got with
    | nil => exact sub_self _
    | cons => cases h
  | cons v l ih => cases got with
    | nil => cases h
    | cons x got =>
      rw [List.map_cons, turnedFrom_cons, turnedFrom_cons, List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
        ← ih got (Nat.succ.inj h), rot_sub, add_sub_add_comm]

theorem oneHonestKey : OneHonestKey := by
  intro IK P O a L S S' offers salt salt' terms o ds sum who i j s op r₀ x h₀ hj hx hn
  let X : Dig × Vec 8 Fq := O (.share (O (.list L)) i op)
  let R₀ : Run IK P.b := ⟨who, L, O (.list L), i, s, op, X.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
  obtain ⟨rfl, rfl⟩ : R₀ = r₀ ∧ (X.1, Common.image a.2 s + X.2) = x := Prod.mk.inj (pure_inj h₀)
  simp only [Opening.new] at hn
  split_ifs at hn with h1 h2 h3
  cases hn
  obtain ⟨hi, hp⟩ := idxOf_of_getElem? (h1.2.1.imp ne_of_lt) hj
  have hl : offers.length = S.length := not_not.1 h3
  have hd : (offers.map (·.1))[j]? = some (O (.share (O (.list L)) i op)).1 := by rw [List.getElem?_map, hx]; rfl
  let kid : Dig := O (.key (O (.list L)) S (offers.map (·.1)) salt terms)
  let o : Opened := ⟨S, offers.map (·.1), salt, turned (O (.turn kid)) (offers.map (·.2)), terms, kid, O (.turn kid)⟩
  refine ⟨{ R₀ with opened := some o }, open_passes P O (r := R₀) salt _ rfl ⟨h1.1, h1.2.1, h1.2.2, hi⟩
    (by rw [List.length_map, hl, h1.1]) (by simp only [R₀, Run.place, hp]; exact hd) h2, hd, fun ops k ops' hf ho => ?_⟩
  simp only [Opening.finish] at hf
  split_ifs at hf with h4
  split at hf
  · cases hf
  next hb =>
  cases hf
  have hl' : ops.length = S.length := not_not.1 h4
  have hg : ((S.zip ops).map fun x => (O (.share (O (.list L)) x.1 x.2) : Dig × Vec 8 Fq)).length = S.length := by
    rw [List.length_map, List.length_zip, hl', min_self]
  refine ⟨?_, fun r ⟨eh, ei, es, eo, ek⟩ => ?_⟩
  swap
  · have eh : r.h = O (.list L) := eh
    have := finish_passes P O a (r := r) (o := o) eo ek (hl'.trans h1.1) (by rw [eh])
      (digests_eq hg (by rw [List.length_map, hl]) hb) (turnedFrom_sub _ _ _ (by rw [List.length_map, hl, hg]) 0)
    rw [eh] at this
    exact ⟨_, this, ei, es, rfl, o, eo, rfl, rfl, rfl⟩
  have : ((offers.map (·.2)).zip ((S.zip ops).map fun x => (O (.share (O (.list L)) x.1 x.2) : Dig × Vec 8 Fq)))[j]? =
      some (Common.image a.2 s + (O (.share (O (.list L)) i op)).2, O (.share (O (.list L)) i op)) :=
    List.getElem?_zip_eq_some.2 ⟨by rw [List.getElem?_map, hx]; rfl,
      by rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (i, op))).2 ⟨hj, ho⟩]; rfl⟩
  simp only [List.getElem?_map, List.getElem?_zipIdx, this, Option.map_some, zero_add, add_sub_cancel_right]

theorem oneHonestSession : OneHonestSession := by
  intro IK P O a k cms salt salt' ctx M e ds sum i j n s y op x β hS hN hj hx hr
  simp only [KeyState.reveal] at hr
  split_ifs at hr with h1 h2
  cases hr
  obtain ⟨hi, hp⟩ := idxOf_of_getElem? hN hj
  have hl : cms.length = k.S.length := not_not.1 h1
  have hd : (cms.map (·.1))[j]? = some x.1 := by rw [List.getElem?_map, hx]; rfl
  refine ⟨fun r ⟨hi', hs, ht, o, ho, hoS, hk, hr⟩ hn hc => ?_, hd, fun ops q ops' ha hop => ?_⟩
  · have := reveal_passes P O a (r := r) (ds := cms.map (·.1)) salt β.sum M ho ht hn (by rw [List.length_map, hl, hS]) rfl
      (by simp only [Run.place, hi', hoS, hp]; exact hd) hc (not_lt.1 h2)
    rw [hk] at this
    exact ⟨_, this, update_self ..⟩
  simp only [Session.answer] at ha
  split_ifs at ha with h4
  split at ha
  · cases ha
  next hb =>
  cases ha
  have hl' : ops.length = k.S.length := not_not.1 h4
  have hg : ((k.S.zip ops).map fun x => (O (.nonce k.kid x.1 x.2) : Dig × Pad P.b)).length = k.S.length := by
    rw [List.length_map, List.length_zip, hl', min_self]
  refine ⟨?_, fun r ⟨hi', hs, ht, o, ho, hoS, hk, hr⟩ hn hc => ?_⟩
  · have : ((cms.map (·.2)).zip ((k.S.zip ops).map fun x => (O (.nonce k.kid x.1 x.2) : Dig × Pad P.b)))[j]? =
        some (enc P.b (Common.image a.2 y) + x.2, x) :=
      List.getElem?_zip_eq_some.2 ⟨by rw [List.getElem?_map, hx]; rfl,
        by rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (i, op))).2 ⟨hj, hop⟩]; rfl⟩
    simp only [List.getElem?_map, this, Option.map_some, add_sub_cancel_right]
  · have := answer_gives P O a (r := r) (ops := ops) (got := (k.S.zip ops).map fun x => O (.nonce k.kid x.1 x.2)) ho hn
      (hl'.trans hS) hc (by rw [hoS, hk]) (digests_eq hg (by rw [List.length_map, hl]) hb) rfl
    have hpl : r.place o.S = j := by simp only [Run.place, hi', hoS, hp]
    simp only [β] at this
    rw [hpl, hr] at this
    subst hs
    split_ifs at this with hf
    · simp only [if_pos hf]; exact ⟨_, this, rfl⟩
    · simp only [if_neg hf]; exact ⟨_, this, rfl⟩

theorem commits : Commits := fun _ P O a _ y op _ ho hm => ⟨_, commit_passes P O a y op ho hm, update_self ..⟩

theorem turned_sub {R : Type} [CommRing R] (g : Fin 128 → ZMod 512) (l : List (Vec 8 R)) (got : List (Dig × Vec 8 R))
    (h : l.length = got.length) :
    turned g l - turned g (got.map (·.2)) = turned g ((l.zip got).map fun y => y.1 - y.2.2) :=
  (turnedFrom_sub g l got h 0).trans (turned_map g (l.zip got) fun y => y.1 - y.2.2).symm

theorem forms : Forms := by
  intro IK P O a L
  refine ⟨fun S offers salt terms o x hn => ?_, fun k cms salt ctx M e x ops q ops' hr ha => ?_⟩
  · simp only [Opening.new] at hn
    split_ifs at hn with h1 h2 h3
    cases hn
    refine ⟨rfl, h1.1, h1.2.1.imp ne_of_lt, h1.2, h2, fun ops k ops' hf => ?_⟩
    simp only [Opening.finish] at hf
    split_ifs at hf with h4
    split at hf
    · cases hf
    cases hf
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    simp only [List.length_map, List.length_zipIdx, List.length_zip, not_not.1 h3, not_not.1 h4, min_self, h1.1]
  · simp only [KeyState.reveal] at hr
    split_ifs at hr with h1 h2
    cases hr
    simp only [Session.answer] at ha
    split_ifs at ha with h4
    split at ha
    · cases ha
    cases ha
    have hl : (cms.map (·.2)).length = ((k.S.zip ops).map fun x => (O (.nonce k.kid x.1 x.2) : Dig × Pad P.b)).length := by
      simp only [List.length_map, List.length_zip, not_not.1 h1, not_not.1 h4, min_self]
    refine ⟨?_, ?_⟩
    · simp only [List.length_map, List.length_zip, not_not.1 h1, not_not.1 h4, min_self]
    · simp only [turned_sub _ _ _ hl, and_self]

theorem correct_all : Correct :=
  ⟨honestKey, certificatePasses, honestSession, honestSum, rounding, combineSucceeds, combineVerifies, sessionSigns, wireFits⟩
theorem fairBlame_all : FairBlame :=
  ⟨forms, blames, names, anySum, honestGap, honestKept, oneHonestKey, commits, oneHonestSession, stepsKeep, room⟩
end Nilas
