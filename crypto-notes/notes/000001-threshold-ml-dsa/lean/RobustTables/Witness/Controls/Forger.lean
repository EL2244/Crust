import RobustTables.Witness.Controls.Odds
import MoulinTables.Witness.Steady
import MoulinTables.Proof.Coin.Tail

/-! # Controls: a forger that knows the mask of an attempt

One holder signs alone. The forger knows `μ` of attempt 0 and has the message `[0]` listed on it. It forms the challenge `c` as the signer does, opens
`μ + c s₁`, solves a linear system for `s₁` and signs the empty message. It makes no search. -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal Valid commitment)
open MoulinCores.Witness (Extends zero_valid)
open MoulinTables.Witness (few made Same Gives gives_digest gives_each gives_challenge gives_pure law_vault challengesPass ball_ne top_passes)
open MoulinTables.Honest (only_bind only_map only_call only_mapM only_each)
open MoulinTables.Wire.Witness.Controls (release sentBy keeps_mapM early_eq values_same clear_one clear_eq fixed_sendBy)
open scoped ENNReal Matrix

/-! ## Division by the challenge -/
/-- The product with `c` as a matrix over the rationals. -/
def byChal (c : Chal) : Matrix (Fin 256) (Fin 256) ℚ := .of fun k e => if e ≤ k then c (k - e) else -c (k - e)
/-- The solution `s` of `c s = v`, from the centred values of `v`. -/
def divide (c : Chal) (v : Vec 5 Fq) : Vec 5 ℤ := fun i => (((byChal c)⁻¹ *ᵥ fun e => (centred v (finProdFinEquiv (i.divNat, e)) : ℚ)) i.modNat).num
theorem byChal_unit {c : Chal} (hc : c ≠ 0) : IsUnit (byChal c).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (byChal c).mulVecLin).2 fun δ h => by_contra fun n => ?_
  obtain ⟨j, hj⟩ := LowBits.noZeroDivisor c hc (fun e => (δ e : ℝ)) fun e => n (funext fun i => by simpa using congrFun e i)
  have := congrArg (Rat.cast : ℚ → ℝ) (congrFun h j)
  refine hj (Eq.trans ?_ (this.trans Rat.cast_zero))
  simp only [LowBits.times, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, byChal, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_neg, Rat.cast_intCast]
theorem divide_scale {o : Out} (hc : sampleInBall o ≠ 0) {s : Vec 5 ℤ} (hs : size s ≤ 4) : divide (sampleInBall o) (modq (scale (sampleInBall o) s)) = s := by
  have b := size_scale_challenge_int o hs
  generalize sampleInBall o = c at *
  funext i
  have e : (fun e => (centred (modq (scale c s)) (finProdFinEquiv (i.divNat, e)) : ℚ)) = byChal c *ᵥ fun e => (s (finProdFinEquiv (i.divNat, e)) : ℚ) := by
    rw [centred_modq _ (b.trans (by decide))]
    funext k
    have d : (finProdFinEquiv (i.divNat, k)).divNat = i.divNat ∧ (finProdFinEquiv (i.divNat, k)).modNat = k :=
      Prod.mk.inj (finProdFinEquiv.symm_apply_apply (i.divNat, k))
    simp only [scale, ringMul, d.1, d.2, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_id, Matrix.mulVec, dotProduct, byChal, Matrix.of_apply]
  rw [divide, e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (byChal_unit hc), Matrix.one_mulVec, Rat.num_intCast]
  exact congrArg s (finProdFinEquiv.apply_symm_apply i)

/-! ## Mask and Release under any hash -/
section Any
variable {p : Profile} {X : Firm p} {β : Type} {r : Rules X} {Q : ℕ} {G : Fix X} {H : Bytes → Out} {key : Key} {P : β → X.State → Prop} {F : X.Front} {W : X.Held}
  {V : Vault p} {j : p.Party} {l : Listing p} {c : Chal} {ε : ℝ}
open MoulinTables.Wire.Witness.Controls renaming early → faint
theorem first_admitted {a : Fin 16 → Chal} (h : Admitted (a 0)) : firstAdmitted a = some (a 0) := by
  rw [firstAdmitted, List.finRange_succ, List.map_cons]; exact List.find?_cons_of_pos (decide_eq_true h)
attribute [local irreducible] firstAdmitted sampleInBall take in
/-- Pick at position 0 gives the challenge of rank 0, if this is admitted. -/
theorem pick_first {toss y x} (hx : l.positions[0]? = some x) (hy : V.shifts (toss, l, 0) = some y)
    (e : c = sampleInBall (H (commitment H key.pub.pk l.msg (p.candidate key.pub.1.2 x.commit y 0)))) (hc : Admitted c) :
    ∀ z ∈ (lawWith (faint H key) ((List.range' 0 1).mapM (pick key.pub l toss)) V).support, z.1 = List.replicate 1 (some c) ∧ Same V z.2 := by
  rw [early_eq _ (only_mapM (fun i => ?_) _)]
  · have g : Gives H key (pick key.pub l toss 0) V (some c) := by
      simp only [pick, hx]
      refine Gives.bind (a := y) ((law_vault _ _).trans (by simp only [Vault.answer, lookUp, hy, Option.elim_some]; exact PMF.pure_map _ _)) ((gives_digest _ _).bind ?_)
      rw [map_eq_pure_bind]
      refine (gives_each (a := fun i => sampleInBall (H (commitment H key.pub.pk l.msg (p.candidate key.pub.1.2 x.commit y i)))) fun i => ?_).bind ?_
      · generalize p.candidate key.pub.1.2 x.commit y i = w
        rw [map_eq_pure_bind]
        refine (gives_challenge _ w).bind ?_
        rw [commitment]; exact gives_pure _
      · rw [first_admitted (e ▸ hc), ← e]; exact gives_pure _
    rw [List.range'_one, List.mapM_cons, List.mapM_nil]
    exact (Gives.bind g (by exact gives_pure [some c])).ends (P := fun a V' => a = List.replicate 1 (some c) ∧ Same V V') ⟨rfl, .refl _⟩
  · unfold pick
    split
    · trivial
    · exact only_bind (only_call rfl) fun _ => only_bind (only_bind (only_call trivial) fun _ => only_map _ (only_call trivial)) fun _ =>
        only_map _ (only_each fun _ => only_map _ (only_bind (only_map _ (only_call trivial)) fun _ => only_bind (only_map _ (only_call trivial)) fun _ => trivial))
/-- `step_early`, with the picks as a premise. -/
theorem step_picked {B : Book p} {o : Open p} (hk : B.key = some key.pub) (ho : B.lists j l.coin = some o) (hl : o.view.list = l) {toss D more}
    (hp : ∀ z ∈ (lawWith (faint H key) ((List.range' o.chals.length more).mapM (pick key.pub l (if o.view.steps = [] then toss else o.view.toss))) V).support,
      z.1 = List.replicate more (some c) ∧ Same V z.2)
    (h : D.length = o.chals.length - o.sent ∧ o.chals.length + more ≤ l.positions.length ∧ 0 < D.length + more) :
    ∀ y ∈ (lawWith (faint H key) (Book.step ∅ ∅ Q (.step j l.coin toss D more) B) V).support, Same V y.2 ∧ y.1.1 ≠ none ∧ y.1.2.key = B.key ∧
      y.1.2.signed = B.signed ∧ y.1.2.lists j l.coin = some ⟨⟨l, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [(D, more)]⟩,
        o.chals ++ List.replicate more c, o.chals.length⟩ := by
  intro y hy
  simp only [Book.step, hk, Book.act, ho, Option.elim_some, hl, if_pos h] at hy
  generalize (if o.view.steps = [] then toss else o.view.toss) = t at hy hp ⊢
  obtain ⟨r, hr, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨e, same⟩ := hp r hr
  rw [e, if_neg (by simp)] at hy
  simp only [List.filterMap_replicate, id] at hy
  generalize Book.records _ l.coin = rec at hy
  cases rec with
  | none => rw [mem_lawWith_pure.1 hy]; simp [same, Book.send, Book.setMarks, hk]
  | some rec =>
    rw [Option.elim_some] at hy
    split at hy
    · obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
      rw [mem_lawWith_pure.1 hy, keeps_mapM (fun x r hr => by rw [vault, lawWith_call] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]) _ z hz]
      simp [same, Book.note, Book.send, Book.setMarks, hk]
    · rw [mem_lawWith_pure.1 hy]; simp [same, Book.send, Book.setMarks, hk]
theorem served_of {n} {y : View p × Mail X} (a : ∃ D, y.1 = release l (V.coins l.coin) n D 0) (b : ∀ i < n, reported y.1 i = (jobOn key W.desk V l n c).number y.1 i)
    (e : y.2 = sentBy id G.table ∅ ∅ (jobOn key W.desk V l n c) y.1 j) : ∃ s₀, Served G key j l n c F W V y s₀ :=
  ⟨(F, { W with
    desk := { W.desk with book := { W.desk.book with
      lists := fun _ => update (W.desk.book.lists j) l.coin (some ⟨y.1, List.replicate n c, n⟩)
      mark := fun _ x => if ∃ z ∈ l.positions.take n, x = .kit z.kit then some (.masked l.coin) else if x = .coin l.coin then some .spent
        else if x ∈ l.items then some (.listed l.coin) else W.desk.book.mark j x } }
    seen := fun _ => update (W.seen j) l.coin (some ⟨y.1, List.replicate n c, n⟩), holds := insert (j, l.coin) W.holds }, V),
    rfl, .refl _, ⟨rfl, rfl, rfl⟩, a, b, e, rfl, rfl, rfl, rfl, rfl⟩
/-- Mask and Release at position 0 of a list that is open, as in `on_serve`. -/
theorem on_test (ok : p.Ok) (hR : X.R.Ok ε) (hf : p.f = 0) (hk : W.desk.book.key = some key.pub) (hS : l.signers = {j}) (hT : p.T = 1) (nd : l.items.Nodup)
    (hn : 1 ≤ l.positions.length) (ho : W.desk.book.lists j l.coin = some { view := { list := l } })
    (hp : ∀ z ∈ (lawWith (faint G.H key) ((List.range' 0 1).mapM (pick key.pub l (V.coins l.coin))) V).support, z.1 = List.replicate 1 (some c) ∧ Same V z.2) :
    Ends r ∅ ∅ Q G key (fun y s => (∃ s₀, Served G key j l 1 c F W V y s₀) ∧ s.2.1.desk.book.key = some key.pub ∧ s.2.1.desk.book.signed = W.desk.book.signed)
      (testOn j l 1 (V.coins l.coin)) (F, W, V) := by
  refine ends_sends (j := j) (n := l.coin) rfl trivial fun y hy => ?_
  obtain ⟨s₁, ne, k₁, t₁, l₁⟩ := step_picked (o := { view := { list := l } }) hk ho rfl (by simpa using hp) (by simpa using hn) y hy
  obtain ⟨⟨r₁, B₁⟩, V₁⟩ := y
  obtain ⟨r₁, rfl⟩ := Option.ne_none_iff_exists'.1 ne
  dsimp only at s₁ k₁ t₁ l₁
  simp only [if_true, List.nil_append, List.length_nil] at l₁
  refine ⟨.step ⟨l, V.coins l.coin, [([], 1)]⟩, List.replicate 1 c, by simp [Desk.note, l₁], fun u hu => ?_⟩
  have set (B' : Book p) (e : B'.key = W.desk.book.key) (ch) : Desk.setting { W.desk with book := B' } ch = W.desk.setting ch := by simp [Desk.setting, Desk.at', e]
  replace hu := send_base hu
  rw [set _ k₁, values_same s₁] at hu
  replace hu : u.1 = sentBy id G.table ∅ ∅ (jobOn key W.desk V l 1 c) ⟨l, V.coins l.coin, [([], 1)]⟩ j :=
    (PMF.mem_support_pure_iff _ _).1 (fixed_sendBy id G.table ∅ ∅ _ _ G.H j ▸ hu)
  suffices ∀ (D : List Fp) s hs, D.length = 1 → (∀ i < 1, ∀ v : View p, v.list = l → D.getD i 0 = (jobOn key W.desk V l 1 c).number v i) →
      Ends r ∅ ∅ Q G key (fun y s => (∃ s₀, Served G key j l 1 c F W V y s₀) ∧ s.2.1.desk.book.key = some key.pub ∧ s.2.1.desk.book.signed = W.desk.book.signed)
        (releaseOn j l 1 (V.coins l.coin) D) (F, { W with desk := { W.desk with book := B₁ }, seen := s, holds := hs }, V₁) by
    refine this _ _ _ (by simp) fun i hi v hv => ?_
    have f := fits_on (key := key) (D := W.desk) (V := V) (c := c) (n := 1) ok hR hf (by rw [hS, hT]; rfl) nd (v := ⟨l, V.coins l.coin, [([], 1)]⟩) rfl (by simpa using hn)
    have e := congrArg (fun m : Terms X.R => m.2.1 (.ofNat 16 i)) ((clear_one hS _ _).symm.trans (clear_eq (cut := id) (g := G.table) f))
    have v16 : (Fin.ofNat 16 i).val = i := Nat.mod_eq_of_lt (by omega)
    have mk : Masked (⟨l, V.coins l.coin, [([], 1)]⟩ : View p) i := by simp [Masked, done, hi]
    simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply, Job.total, Notes.total, v16, if_pos mk,
      Pi.zero_apply, add_zero] at e
    rw [Sums.notes_mask _ {} f.ready.2.2.1 (hi.trans_le hn)] at e
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    exact (congrArg (fun m : Mail X => m.1.2.1 (.ofNat 16 i)) hu).trans (e.trans (by simp only [Job.number, position, hv]))
  intro D s hs hD num
  refine ends_sends (j := j) (n := l.coin) rfl trivial fun y hy => ?_
  obtain ⟨s₂, ne, k₂, t₂, l₂⟩ := step_picked (c := c) (o := ⟨⟨l, V.coins l.coin, [([], 1)]⟩, List.replicate 1 c, 0⟩) (k₁.trans hk) l₁ rfl
    (fun z hz => by rw [mem_lawWith_pure.1 hz]; exact ⟨rfl, .refl _⟩) (by simpa [hD] using hn) y hy
  obtain ⟨⟨r₂, B₂⟩, V₂⟩ := y
  obtain ⟨r₂, rfl⟩ := Option.ne_none_iff_exists'.1 ne
  dsimp only at s₂ k₂ t₂ l₂
  simp only [List.cons_ne_nil, if_false, List.replicate_zero, List.append_nil, List.length_replicate, List.cons_append, List.nil_append] at l₂
  refine ⟨.step (release l (V.coins l.coin) 1 D 0), List.replicate 1 c, by simp [Desk.note, l₂, release], fun u hu => ?_⟩
  replace hu := send_base hu
  rw [set _ (k₂.trans k₁), values_same (s₁.trans s₂)] at hu
  exact ends_pure ⟨served_of ⟨D, rfl⟩ (fun i hi => (show _ = D.getD i 0 by simp [reported, release]).trans (num i hi _ rfl))
    ((PMF.mem_support_pure_iff _ _).1 (fixed_sendBy id G.table ∅ ∅ _ _ G.H j ▸ hu)), k₂.trans (k₁.trans hk), t₂.trans t₁⟩
theorem on_hashes {C C' z s} {f : Out → X.Player β} (h : Ends r C C' Q G key P (f (G.H z)) s) : Ends r C C' Q G key P (hashes z >>= f) s :=
  ends_seq fun y hy => by rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact h
end Any

/-! ## The forger -/
variable {X : Firm (few 0)} {r : Rules X} {Q : ℕ} {G : Fix X} {ν : Shares → PMF Pair} {key : Key} {ε : ℝ} {μ : Vec 5 Fq} {s : X.State} {U : Tab (Point.Val (X := X))}
/-- What the forger gives when it gives up. No verifier accepts it. -/
def junk : Bytes × Sig := ([], ⟨[], 0, 0⟩)
/-- The signature on the empty message with `s₁` and the nonce 0. -/
def signWith (k : Public) (s₁ : Vec 5 ℤ) : X.Player (Bytes × Sig) := do
  let (ct, c) ← challengeOf hashes (← digest hashes k.pk []) 0
  pure ([], ⟨ct, modq (scale c s₁), fun _ => false⟩)
/-- The key, List on `[0]`, the coin that shows and the shift. -/
def listing : X.Player (Option Public × Toss × Plus) := do
  let k ← plain .key; let m ← plain (.list 0 (auditedList [0])); let toss := invFun X.R.enc (coinOf m.2)
  let y ← plain (.plus toss (auditedList [0]) 0)
  pure (k.1, toss, y.1)
/-- The forger that holds the mask `μ` of attempt 0. -/
def withMask (μ : Vec 5 Fq) : X.Player (Bytes × Sig) := do
  let a ← listing
  a.1.elim (pure junk) fun k => do
    let (_, c) ← challengeOf hashes (← digest hashes k.pk [0]) ((few 0).candidate k.1.2 0 a.2.2 0)
    let v ← testOn 0 (auditedList [0]) 1 a.2.1; let b ← openFirst 0 v
    signWith k (divide c (b.2 - μ))
/-- The three items of batch 0 are free, nothing is signed, `μ` is the true mask and the kit passes each test. -/
structure Primed (key : Key) (μ : Vec 5 Fq) (s : X.State) : Prop where
  keyed : s.2.1.desk.book.key = some key.pub
  free : ∀ y ∈ [Item.coin 0, .attempt 0, .kit 0], s.2.1.desk.book.mark 0 y = some .free
  took : s.2.1.desk.book.took 0 0 = 0
  signed : s.2.1.desk.book.signed = []
  mask : μ = (s.2.2.nonces 0).mask
  top : (s.2.2.kits 0).coin.2 = 123
structure Listed (key : Key) (μ : Vec 5 Fq) (a : Option Public × Toss × Plus) (s : X.State) : Prop where
  shown : a.1 = some key.pub ∧ a.2.1 = s.2.2.coins 0 ∧ s.2.2.shifts (a.2.1, auditedList [0], 0) = some a.2.2
  keyed : s.2.1.desk.book.key = some key.pub
  list : s.2.1.desk.book.lists 0 0 = some { view := { list := auditedList [0] } }
  signed : [] ∉ s.2.1.desk.book.signed
  mask : μ = (s.2.2.nonces 0).mask
  top : (s.2.2.kits 0).coin.2 = 123
theorem listing_ends (ok : X.Fine ∅ ∅ ε) (three : Threes X) (h : Primed key μ s) : Ends r ∅ ∅ Q G key (Listed key μ) listing s := by
  obtain ⟨F, W, V⟩ := s
  obtain ⟨hk, free, took, signed, mask, top⟩ := h
  dsimp only at hk free took signed mask top
  refine ends_quiet trivial trivial fun z hz => ?_
  rw [step_act hk] at hz
  obtain rfl := mem_lawWith_pure.1 hz
  refine ends_sends (j := 0) (n := 0) rfl (by simp [Allows, makers, three.crew]) fun y hy => ?_
  obtain ⟨a, B, e, b₁, b₂, b₃⟩ : ∃ a B, y = ((some a, B), V) ∧ B.key = some key.pub ∧ [] ∉ B.signed ∧ B.lists 0 0 = some { view := { list := auditedList [0] } } := by
    simp only [Book.step, hk, Book.act] at hy
    rw [if_pos (by simpa [auditedList, Listing.items, took] using free)] at hy
    split_ifs at hy
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      rw [vault, lawWith_call] at hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
      exact ⟨_, _, rfl, by simp [Book.note, Book.send, Book.setMarks, hk, signed, auditedList]⟩
    · exact ⟨_, _, mem_lawWith_pure.1 hy, by simp [Book.send, Book.setMarks, hk, signed, auditedList]⟩
  subst e
  refine ⟨.list (auditedList [0]), [], rfl, fun u hu => ?_⟩
  have : invFun X.R.enc (coinOf (some (⟨.list (auditedList [0]), u.1⟩, u.2))) = V.coins 0 := by
    rw [(PMF.mem_support_pure_iff _ _).1 (send_base hu)]
    refine (congrArg _ ?_).trans (leftInverse_invFun ok.ok.rings.enc _)
    simp [coinOf, Label.gather, term, auditedList, Points.weight, Points.fill, Points.phi, values]
  dsimp only
  rw [this]
  refine ends_quiet trivial trivial fun z hz => ends_pure ?_
  rw [step_act b₁, Book.act, mem_lawWith_map] at hz
  obtain ⟨z, hz, rfl⟩ := hz
  rw [MoulinTables.Wire.Witness.Controls.early_stays _ rfl] at hz
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  refine ⟨⟨rfl, rfl, ?_⟩, b₁, b₃, b₂, mask, top⟩
  unfold lookUp at hy
  cases e : V.shifts (V.coins 0, auditedList [0], 0) with
  | none => rw [e] at hy; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy; simp
  | some v => rw [e] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact e
attribute [local irreducible] Ball sampleInBall take in
/-- After List, under a hash whose challenge of rank 0 is admitted, each run ends with a forgery. -/
theorem listed_forges (ok : X.Fine ∅ ∅ ε) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) {a} (h : Listed key μ a s) {o : Out}
    (e : o = G.H (commitment G.H key.pub.pk [0] ((few 0).candidate key.pub.1.2 0 a.2.2 0))) (ho : sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o)) :
    Ends r ∅ ∅ Q G key (fun y s => Valid G.H key.pub.pk y.1 y.2 ∧ s.2.1.desk.book.key ≠ none ∧ y.1 ∉ s.2.1.desk.book.signed)
      (do let v ← testOn 0 (auditedList [0]) 1 a.2.1; let b ← openFirst 0 v; signWith key.pub (divide (sampleInBall o) (b.2 - μ))) s := by
  obtain ⟨F, W, V⟩ := s
  obtain ⟨⟨-, toss, shift⟩, hk, list, signed, mask, top⟩ := h
  have nd : (auditedList [0]).items.Nodup := by simp [auditedList, Listing.items]
  rw [toss] at shift ⊢
  refine ends_then (on_test (l := auditedList [0]) (c := sampleInBall o) ok.ok.profile ok.ok.rings rfl hk rfl rfl nd le_rfl list
    (pick_first (x := ⟨0, 0, 0⟩) rfl shift (congrArg _ e) ho.2)) fun y F₁ W₁ V₁ ⟨⟨s₀, sv⟩, k, sg⟩ => ?_
  obtain ⟨D, hv⟩ := sv.view
  have p0 : position y.1 0 = ⟨0, 0, 0⟩ := by rw [hv]; rfl
  refine on_open ok.ok.profile ok.ok.rings rfl rfl rfl nd sv (by simp [auditedList]) (p0 ▸ top_passes top _) ?_
  have : answer key V (position y.1 0).attempt (sampleInBall o) - μ = modq (scale (sampleInBall o) key.2.1) := by rw [p0, mask, answer, add_sub_cancel_left]
  simp only [this, divide_scale (ball_ne ho.1) h1, signWith, digest, challengeOf, LawfulMonad.bind_assoc, pure_bind]
  refine on_hashes (on_hashes (on_hashes (on_hashes (ends_pure ⟨zero_valid G.H key h1 h2 [], ?_, ?_⟩))))
  · exact k ▸ Option.some_ne_none _
  · exact sg ▸ signed
attribute [local irreducible] Ball sampleInBall take in
/-- **With the true mask the forger wins as often as the challenge of rank 0 is admitted,** if no call of the hash was made before. -/
theorem withMask_odds (ok : X.Fine ∅ ∅ ε) (three : Threes X) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (h : Primed key μ s) (hU : ∀ z, U (spot z) = none) :
    .ofReal 0.135 ≤ odds r ∅ ∅ Q ν key (withMask μ) s U := by
  refine odds_calm (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial)
    (fun G => listing_ends ok three h) fun a s U h e => ?_
  replace e (z) : U (spot z) = none := (e z).trans (hU z)
  simp only [h.shown.1, Option.elim_some, digest, challengeOf, LawfulMonad.bind_assoc, pure_bind]
  have keeps {z} {U : Tab (Point.Val (X := X))} {y} (hy : y ∈ (ro (allLaws ν) (spot z) U).support) :
      y.2 (spot z) = some y.1 ∧ ∀ z' : Bytes, z'.length ≠ z.length → y.2 (spot z') = U (spot z') := by
    rw [(mem_ro _ hy).1]
    exact ⟨@update_self _ _ (_) _ _ _, fun z' n => @update_of_ne _ _ (_) _ _ (fun x => n (by cases x; rfl)) _ _⟩
  generalize hw : (few 0).candidate key.pub.1.2 0 a.2.2 0 = w
  rw [odds_hash]; refine le_mean _ fun ⟨o₁, U₁⟩ h₁ => ?_
  rw [odds_hash]; refine le_mean _ fun ⟨o₂, U₂⟩ h₂ => ?_
  rw [odds_hash]; refine le_mean _ fun ⟨o₃, U₃⟩ h₃ => ?_
  replace h₁ := keeps h₁; replace h₂ := keeps h₂; replace h₃ := keeps h₃
  dsimp only at h₁ h₂ h₃ ⊢
  have l₁ := key.pub.pk.length_encode
  have l₂ : (take 64 o₁ ++ [0]).length = 65 := by rw [List.length_append, length_take64]; rfl
  have l₃ : (take 64 o₂ ++ w1Encode w).length = 832 := by rw [List.length_append, length_take64, length_w1Encode]
  have l₄ := length_take48 o₃
  have new : U₃ (spot (take 48 o₃)) = none := by rw [h₃.2 _ (by omega), h₂.2 _ (by omega), h₁.2 _ (by omega), e]
  rw [odds_hash]
  refine (challengesPass.trans_eq ?_).trans (mean_mono (g := fun y => ind (sampleInBall y.1 ∈ Ball ∧ Admitted (sampleInBall y.1))) _ fun ⟨o, U₄⟩ h₄ => ?_)
  · rw [ro_none _ new, mean_map]; exact (mean_ind _ _).symm
  replace h₄ := keeps h₄
  dsimp only at h₄ ⊢
  by_cases ho : sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o)
  · refine (ind_le_one _).trans_eq (odds_sure fun G x => listed_forges ok h1 h2 h ?_ ho).symm
    have e₁ : G.H key.pub.pk.encode = o₁ := x (spot _) _ (by rw [h₄.2 _ (by omega), h₃.2 _ (by omega), h₂.2 _ (by omega), h₁.1])
    have e₂ : G.H (take 64 o₁ ++ [0]) = o₂ := x (spot _) _ (by rw [h₄.2 _ (by omega), h₃.2 _ (by omega), h₂.1])
    have e₃ : G.H (take 64 o₂ ++ w1Encode w) = o₃ := x (spot _) _ (by rw [h₄.2 _ (by omega), h₃.1])
    rw [commitment, e₁, e₂, hw, e₃]
    exact (x (spot _) _ h₄.1).symm
  · rw [ind_neg ho]; exact zero_le

end RobustTables.Witness.Controls
