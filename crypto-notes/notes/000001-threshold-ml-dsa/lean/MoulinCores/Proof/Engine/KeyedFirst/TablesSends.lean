import MoulinCores.Proof.Engine.KeyedFirst.TablesAlong

/-! # First kind on keys: messages and deposits agree in both games -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled
open MoulinCores.Wire (Rings Tested)
open MoulinCores.Wire.First (Label Lot Twin Tag Named Hidden Table With look cover joined tagOf tagKey testing)
open Frame.Supply (Port Post moves quiet)
open Run.Keyed (Below passed starPr)
open Run.Stack (keysOf)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts)

variable {panel X L Z w} {hs : First.Home F C C'} {nt : Notes F C C'} {log : List (Title F.rings F.Dg)} {f : Below X}
theorem law_comp {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [Nonempty W] {i₁ i₂} {g : J → I} (inj : Injective g) :
    (@unif (I → W) i₁ _).map (· ∘ g) = @unif (J → W) i₂ _ := by convert unif_comp (W := W) inj
theorem law_add {W : Type} [AddGroup W] {i₁ i₂} (a : W) : (@unif W i₁ ⟨0⟩).map (· + a) = @unif W i₂ ⟨0⟩ := by
  cases Subsingleton.elim i₁ i₂
  exact @unif_map_equiv W W i₁ ⟨0⟩ i₁ ⟨0⟩ (Equiv.addRight a)
theorem law_pads (c) (d : F.Dg) (l : Label F.rings) : (rowLaw _ _).map (padRow c d l) = Table.law (.pads l) := by
  cases l <;> exact law_comp (I := Seat p) (W := Label.Msg _) Sum.inl_injective
theorem law_hands (c g n) (y : Lot) : (rowLaw _ _).map (handRow (R := F.rings) (D := F.Dg) c g n y) = Table.law (.hands y) := by
  have e (W : Type) [Fintype W] [Nonempty W] {i₁ i₂} :
      (@unif (Seat p → W) i₁ _).map (fun ρ i j => ρ (.inr (.inl (i, j)))) = @unif (p.Party → p.Party → W) i₂ _ := by
    rw [← @unif_map_equiv _ _ _ _ i₂ _ (Equiv.curry _ _ W), ← law_comp (I := Seat p) (i₁ := i₁) (Sum.inr_injective.comp Sum.inl_injective),
      PMF.map_comp]; rfl
  cases y
  exacts [e ((Lot.pool 0).Msg F.rings), e ((Lot.kit 0).Msg F.rings), e ((Lot.nonce 0).Msg F.rings)]
theorem law_own (d : F.Dg) (a v e) : (rowLaw (Seated F.rings F.Dg) (.own d)).map (fun ρ j => ρ (.inr (.inr j))) = Table.law (.keys a v e) :=
  law_comp (I := Seat p) (W := Twin F.rings) (Sum.inr_injective.comp Sum.inr_injective)
theorem mem_quiet {i j : p.Party} : s(j, i) ∈ quiet C ↔ j ∉ C ∧ i ∉ C ∧ j ≠ i := by simp [quiet, and_assoc]
theorem keysOf_ne (m : K.Memory Z) {j i : p.Party} (h : i ≠ j) : L.pad (keysOf Z w L.toLayer m j i) = keyAt L Z w m j i := by
  rw [keysOf, if_neg h]; rfl
/-- Each slot differs from the point of each holder by a unit. -/
def Slotted (R : Rings p) : Prop := ∀ t s, (R.pts t).Slot (R.slot t s)
theorem part_name {n} (h : Known nt n) : nt.name n = some (ridOf nt n) := by
  obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 h.2.1
  rw [ridOf, e]; rfl
theorem dug_signer {j n} (h : digests hs j n ≠ none) : ∃ x, digests hs j n = some x ∧ Dug hs n x :=
  let ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h; ⟨x, e, j, .inl e⟩
theorem dug_helper {j n} (h : helps hs j n ≠ none) : ∃ x, helps hs j n = some x ∧ Dug hs n x :=
  let ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h; ⟨x, e, j, .inr e⟩
theorem handFor_congr (k : (z : Pad p F.Dg) → z.Val F.rings) (a b c) {g g' : ℕ → Option F.Dg} {n} (y : Lot) (e : g n = g' n) (e' : ∀ m, y = .nonce m → g m.1 = g' m.1) :
    handFor (m := Id) k a b c g n y = handFor (m := Id) k a b c g' n y := by
  cases y
  · exact congrArg (fun x => k (.hand a b c x none (.pool 0))) e
  · exact congrArg (fun x => k (.hand a b c x none (.kit _))) e
  · exact congrArg₂ (fun x y => k (.hand a b c x y (.nonce _))) e (e' _ rfl)
theorem padsOf_eq (m : K.Memory Z) (c d) (l : Label F.rings) (ρ) {j i} (h : j ∉ C) (o : i ≠ j) :
    padsOf L Z w m j c d l ρ i = if i ∈ C then padFor (m := Id) (keyAt L Z w m j i) s(j, i) c d l else ρ s(j, i) := by
  rw [padsOf, keysOf_ne _ o]
  by_cases q : i ∈ C
  exacts [by rw [if_pos q, if_neg fun y => (mem_quiet.1 y).2.1 q], by rw [if_neg q, if_pos (mem_quiet.2 ⟨h, q, o.symm⟩)]]
theorem handsOf_eq (m : K.Memory Z) (c) (y : Lot) (ρ) {j i a b} (h : j ∉ C) (o : i ≠ j) (ab : s(a, b) = s(j, i)) {g g' n} (e : g n = g' n)
    (e' : ∀ m, y = .nonce m → g m.1 = g' m.1) :
    handsOf L Z w m j i a b c g n y ρ = if i ∈ C then handFor (m := Id) (keyAt L Z w m j i) a b c g' n y else ρ a b := by
  rw [handsOf, keysOf_ne _ o, ab]
  by_cases q : i ∈ C
  · rw [if_pos q, if_neg fun y => (mem_quiet.1 y).2.1 q]
    exact handFor_congr _ _ _ _ y e e'
  · rw [if_neg q, if_pos (mem_quiet.2 ⟨h, q, o.symm⟩)]

/-! ## Points -/
theorem pool_zero (n) : knownPool X nt n C' = 0 := by
  unfold knownPool; split
  exacts [if_pos rfl, rfl]
theorem ofKit_zero (i) : ofKit (0 : F.Pool) i = 0 := by unfold ofKit; split <;> rfl
theorem points_eq {n} (h : Known nt n) (i) : let b := held fun U => ofKit (knownPool X nt n U) i
    nt.points X n i = { blind a l := (b l).blind a, screen l := (b l).screen, factor v l := (b l).factor v } := by
  obtain ⟨o, a⟩ := Option.ne_none_iff_exists'.1 h.1
  obtain ⟨r, b⟩ := Option.ne_none_iff_exists'.1 h.2.1
  obtain ⟨k, c⟩ := Option.ne_none_iff_exists'.1 h.2.2
  simp only [Notes.points, knownPool, a, b, c, apply_ite (ofKit · i), ofKit_zero]
variable (k : Facts X hs nt) (slots : Slotted F.rings)
include k slots
theorem fits {κ : Name} (h : hs.more.named κ.1 ≠ none) (r a n j T bl sc) : Fits C' (held (piecesAt X nt j κ (bl, sc)) j) (hs.named r a n κ)
    ⟨T, bl + blindSum X nt κ.1, (sc + kitSum X nt κ).1, (sc + kitSum X nt κ).2⟩ j := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨rfl, q⟩ := k.marked _ _ e
  have z (i) : ofKit (knownPool X nt κ.1 C') i = 0 := by rw [pool_zero, ofKit_zero]
  have m (i) : (desk hs.base.toFront hs.more).at' κ.1 i = nt.points X κ.1 i := by
    show (hs.more.named κ.1).elim {} (· i) = _
    rw [e]; rfl
  have piece {β : Type} (g : Twin F.rings × Twin F.rings × (p.Party → Twin F.rings) → β) (U : Sets p.Party p.f) (o : j ∉ U.1) :
      g (piecesAt X nt j κ (bl, sc) U) = if U = C' then g (bl, sc) else g (ofKit (knownPool X nt κ.1 U) κ.2) := by rw [piecesAt, if_neg o, apply_ite g]
  refine ⟨fun a => ?_, ?_, fun i => ?_⟩
  · refine (twin_hidden slots (P₀ := fun U => (knownPool X nt κ.1 U).1) (by rw [pool_zero]; rfl) (piece (·.1)) a).trans ?_
    show _ = MoulinCores.Wire.First.twinPoint _ _ _ (((desk hs.base.toFront hs.more).at' κ.1 0).blind a) _
    rw [m, points_eq q]; rfl
  · refine (twin_hidden slots (P₀ := fun U => (ofKit (knownPool X nt κ.1 U) κ.2).2.1) (by rw [z]; rfl) (piece (·.2.1)) default).trans ?_
    show _ = MoulinCores.Wire.First.twinPoint _ _ _ ((desk hs.base.toFront hs.more).at' κ.1 κ.2).screen _
    rw [m, points_eq q, kitSum, Prod.fst_add, Prod.fst_sum]; rfl
  · refine (twin_hidden slots (P₀ := fun U => (ofKit (knownPool X nt κ.1 U) κ.2).2.2 i) (by rw [z]; rfl) (piece (·.2.2 i)) default).trans ?_
    show _ = MoulinCores.Wire.First.twinPoint _ _ _ (((desk hs.base.toFront hs.more).at' κ.1 κ.2).factor i) _
    rw [m, points_eq q, kitSum, Prod.snd_add, Prod.snd_sum]
    exact congrArg _ (congrArg (sc.2 i + ·) (Finset.sum_apply ..).symm)
omit slots
theorem along_blind {n} (h : hs.more.named n ≠ none) :
    Along L hs nt log f (blindAt (ridOf nt n)) (blindsR X n) fun a b => b = a + blindSum X nt n := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h
  have q := (k.marked _ _ e).2
  exact along_part k (r := (none, _)) (z := .blinds n) ⟨part_name q, q⟩ (fun v : Twin F.rings => v + blindSum X nt n) (fun _ => rfl)
    (law_add _)
theorem along_screen {κ : Name} (h : hs.more.named κ.1 ≠ none) (small : κ.2 < F.most) :
    Along L hs nt log f (screenAt (ridOf nt κ.1) κ.2) (screensR X κ) fun a b => b = a + kitSum X nt κ := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h
  have q := (k.marked _ _ e).2
  rw [screenAt, dif_pos small]
  exact along_part k (r := (some ⟨_, small⟩, _)) (z := .screens κ) ⟨rfl, part_name q, q⟩
    (fun v : Twin F.rings × (p.Party → Twin F.rings) => v + kitSum X nt κ) (fun _ => rfl) (law_add _)
variable (clean : ¬ Clash L log)
include clean
theorem along_pads {l c d} (h : Labelled L hs log l c d) : Along L hs nt log f (padsAt c d l) (padsR X l) Eq :=
  along_row k clean (z := .pads l) ⟨c, d, rfl, h⟩ _ (fun _ => by cases l <;> rfl) (law_pads c d l)
theorem along_hands {y c g n} (h : Sheeted hs y (handSheet c g n y)) : Along L hs nt log f (handsAt c g n y) (handsR X y) Eq :=
  along_row k clean (z := .hands y) h _ (fun _ => by cases y <;> rfl) (law_hands c g n y)
theorem along_keys {l c d} (h : Labelled L hs log l c d) (j) : Along L hs nt log f (keysFor ((· j) <$> ownAt d) l) (keysR X j l) Eq := by
  cases l
  case answer a v e =>
    exact (along_row k clean (z := .keys a v e) ⟨c, d, rfl, h⟩ _ (fun _ => rfl) (law_own d a v e)).seq fun _ => .pure rfl
  all_goals exact .pure rfl
omit k clean
theorem along_shaped (c t j l ρ g₁ g₂ g₃ ξ) :
    Along L hs nt log f (shaped panel C c t j l ρ g₁ g₂ g₃ ξ) (shaped panel C c t j l ρ g₁ g₂ g₃ ξ) Eq := by
  have (m : Label.Msg l) : Along L hs nt log f (cover c ξ j l m) (cover c ξ j l m) Eq := by
    cases l
    case answer => exact Along.code (cover c ξ j _ m) ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    all_goals exact .pure rfl
  exact this _
theorem along_tags : Along L hs nt log f (look .tagKeys) (look .tagKeys) Eq :=
  Along.code (look .tagKeys) ⟨le_rfl, fun _ => trivial⟩ ⟨le_rfl, fun _ => trivial⟩

/-! ## Messages -/
variable {u : Full Z} {r : MoulinCores.Request p} {j : p.Party}
theorem Due.own {l} (d : Due Z u.1 r j l) : digests u.1.1 j l.attempt.1 ≠ none ∧ (WithKit l → digests u.1.1 j l.kit.1 ≠ none) := by
  obtain ⟨j', e, a, b, -⟩ := titled_iff.1 d.titled
  have e₁ : digests u.1.1 j l.attempt.1 = digests u.1.1 j' l.attempt.1 := by cases l <;> exact congrArg (·.1) e
  refine ⟨e₁ ▸ a, fun q => ?_⟩
  have e₂ : digests u.1.1 j l.kit.1 = digests u.1.1 j' l.kit.1 := by
    cases l
    exacts [q.elim, (if_pos q).symm.trans ((congrArg (·.2.1) e).trans (if_pos q)), congrArg (·.2.1) e, congrArg (·.2.1) e]
  exact e₂ ▸ b q
theorem Due.ends {l} (d : Due Z u.1 r j l) (e : Ends l) : (l.kit.2 < F.most ∧ digests u.1.1 j l.kit.1 ≠ none ∧
    digests u.1.1 j (r.nonce l.attempt.2).1 ≠ none ∧ Keyed.pooled u.1.1 (r.nonce l.attempt.2).1 = some l.kit.1 ∧ u.1.1.more.named l.kit.1 ≠ none) ∧
    u.1.1.base.desk.book.requests[l.kit.1]? ≠ none := by
  cases l <;> first | exact e.elim | exact ⟨d.kit nofun, d.pool nofun⟩
theorem extra_known {l} (d : Due Z u.1 r j l) : let c := (desk u.1.1.base.toFront u.1.1.more).crew r l
    extra panel L Z w u.1.2 j l = known panel C c (r.nonce l.attempt.2) j l
      (fun i => padFor (m := Id) (keyAt L Z w u.1.2.1 j i) s(j, i) c (L.digest (title (digests u.1.1 j) l)) l)
      fun i => handFor (m := Id) (keyAt L Z w u.1.2.1 j i) i j c (u.1.2.2.digest j) l.kit.1 := by
  have e : extra panel L Z w u.1.2 j l = u.1.2.2.added panel L (keyAt L Z w u.1.2.1 j) j l := by
    cases l <;> try rfl
    rw [extra, d.opened _ _ _ rfl]
  rw [e, Notes.added, d.request, Option.elim_some, d.crew, title_congr l (d.digest _ d.own.1) fun q => d.digest _ (d.own.2 q)]
/-- **A message that is due is the same in both games.** -/
theorem along_send (k : Facts X u.1.1 u.1.2.2) (slots : Slotted F.rings) (clean : ¬ Clash L log) (key) {l}
    (d : Due Z u.1 r j l) (m : title (digests u.1.1 j) l ∈ log) :
    Along L u.1.1 u.1.2.2 log f (sendT panel X L Z w key u r j l) (sendI panel X Z key u r j l) Eq := by
  have lab : Labelled L u.1.1 log l _ _ := ⟨⟨r, d.listed, fun q => (d.ends q).2, rfl⟩, _, m, d.titled, rfl⟩
  have pads (ρ i) (o : i ≠ j) := padsOf_eq (L := L) (w := w) u.1.2.1 ((desk u.1.1.base.toFront u.1.1.more).crew r l) (L.digest (title (digests u.1.1 j) l)) l ρ d.honest o
  refine along_tags.seq fun T => ?_
  by_cases e : Ends l
  swap
  · rw [if_neg e, if_neg e]
    refine (along_pads k clean lab).seq fun ρ => ?_
    rw [extra_known d, formed_eq panel C (t' := ownOf panel key u.1.1 r j l ⟨T, 0, 0, 0⟩)
      (fun hand O => term_eq panel (s := ⟨T, 0, 0, 0⟩) (m := u.1.1.named r _ _ _) _ _ _ _ _ hand _ l (absurd · e) O) (pads ρ) (absurd · e)]
    exact along_shaped _ _ _ _ _ _ _ _ _
  obtain ⟨small, pool, nonce, pooled, marked⟩ := (d.ends e).1
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (d.ends e).2
  have crew : q.crew = (desk u.1.1.base.toFront u.1.1.more).crew r l := by
    have : (((desk u.1.1.base.toFront u.1.1.more).program l.kit.1).map (·.2)).getD r.crew = q.crew := by
      show ((u.1.1.base.desk.book.requests[l.kit.1]?.map fun r => (r.program, r.crew)).map (·.2)).getD r.crew = _
      rw [hq]; rfl
    cases l <;> first | exact this.symm | exact e.elim
  have hand (y ρ i) (o : i ∈ panel ((desk u.1.1.base.toFront u.1.1.more).crew r l) \ p.signers ((desk u.1.1.base.toFront u.1.1.more).crew r l))
      (n : ∀ x, y = .nonce x → x = r.nonce l.attempt.2) :=
    handsOf_eq (L := L) (w := w) u.1.2.1 ((desk u.1.1.base.toFront u.1.1.more).crew r l) y ρ d.honest (fun q : i = j => (mem_sdiff.1 o).2 (q ▸ d.signer))
      (a := i) (b := j) Sym2.eq_swap (d.digest _ pool).symm fun x z => n x z ▸ (d.digest _ nonce).symm
  rw [if_pos e, if_pos e]
  refine (along_blind k marked).bind fun bl _ e₁ => (along_screen k marked small).bind fun sc _ e₂ =>
    (along_hands k clean (y := .pool _) ⟨_, _, _, rfl, dug_signer pool, ⟨q, hq, crew⟩, rfl⟩).seq fun ρ₁ =>
    (along_hands k clean (y := .kit _) ⟨_, _, _, rfl, dug_signer pool, ⟨q, hq, crew⟩, rfl⟩).seq fun ρ₂ =>
    (along_hands k clean (y := .nonce _) ⟨_, _, _, rfl, dug_signer pool, ⟨q, hq, crew⟩, pooled, dug_signer nonce⟩).seq fun ρ₃ =>
    (along_keys k clean lab j).seq fun ξ => (along_pads k clean lab).seq fun ρ => ?_
  subst e₁ e₂
  rw [extra_known d, formed_eq panel C (t' := ownOf panel key u.1.1 r j l ⟨T, _, _, _⟩)
    (fun hand O => term_eq panel _ _ _ _ _ hand _ l (fun _ => fits k slots marked r _ _ j T bl sc) O) (pads ρ)
    fun _ i o => ⟨hand _ ρ₁ i o nofun, hand _ ρ₂ i o nofun, hand _ ρ₃ i o fun _ z => (Lot.nonce.inj z).symm⟩]
  exact along_shaped _ _ _ _ _ _ _ _ _
theorem part_own {R : Rings p} {b : Held R} {m : Named R} {s s' : Hidden R} {j} (h : Fits C' b m s j) (e : s'.blind = s.blind) (O x) {y : Lot}
    (k : (∃ κ, y = .kit κ) → s'.screen = s.screen ∧ s'.factor = s.factor) : (products O m.holds b x j).part y = (ownProducts C'.1 O m s' x j).part y := by
  rw [products_eq h]
  cases y <;> simp only [ownProducts, MoulinCores.Wire.First.products, MoulinCores.Wire.First.Products.part, e]
  rw [(k ⟨_, rfl⟩).1, (k ⟨_, rfl⟩).2]
/-- **A deposit is the same in both games.** -/
theorem along_give {v : St Z} {x c y} (k : Facts X (gave X Z v j y).1 v.2.2) (slots : Slotted F.rings) (clean : ¬ Clash L log) (key)
    (g : Gives X Z v c j y) (h : j ∉ C) (helper : j ∉ p.signers c) :
    Along L (gave X Z v j y).1 v.2.2 log f (giveT panel X L Z w key (gave X Z v j y, x) c j y) (giveI panel X Z key (gave X Z v j y, x) c j y) Eq := by
  have sheet : Sheeted (gave X Z v j y).1 y (handSheet c (helps v.1 j) (lot (desk v.1.base.toFront v.1.more) y).2.1 y) := by
    refine ⟨_, _, _, rfl, dug_helper g.pool, g.crew, ?_⟩
    cases y
    exacts [rfl, rfl, ⟨g.pooled _ rfl, dug_helper g.batch⟩]
  have same : lot (desk (gave X Z v j y).1.base.toFront (gave X Z v j y).1.more) y = lot (desk v.1.base.toFront v.1.more) y := by cases y <;> rfl
  have sc : Along L (gave X Z v j y).1 v.2.2 log f (forKit (fun κ => screenAt (ridOf v.2.2 κ.1) κ.2) y) (forKit (screensR X) y) fun a b =>
      (∃ κ, y = .kit κ) → b = a + kitSum X v.2.2 (lot (desk v.1.base.toFront v.1.more) y).2 := by
    cases y
    case kit κ => exact fun s t e => (along_screen k g.marked (g.small _ rfl) s t e).mono (fun _ _ e => ⟨fun _ => e.1, e.2⟩) le_rfl le_rfl
    all_goals exact .pure nofun
  simp only [giveT, giveI, same]
  refine (along_blind k g.marked).bind fun bl _ e₁ => sc.bind fun a b e₂ => (along_hands k clean sheet).seq fun ρ => .pure ?_
  subst e₁
  obtain ⟨r, hr, rfl⟩ := g.request
  have e := sum_apart C (p.signers r.crew) fun l (m : l ∈ p.signers r.crew) =>
    handsOf_eq (L := L) (w := w) v.2.1 r.crew y ρ h (by rintro rfl; exact helper m) (a := j) (b := l) rfl (g.digest _ g.pool).symm
      fun x z => (g.digest x.1 (by subst z; exact g.batch)).symm
  have e' : gift L Z w v.2 j y = Finset.sum (M := y.Msg F.rings) (p.signers r.crew ∩ C) fun l => handFor (m := Id) (keyAt L Z w v.2.1 j l) j l r.crew
      (v.2.2.digest j) (lot (desk v.1.base.toFront v.1.more) y).2.1 y := by rw [gift, hr, g.lot]; rfl
  refine (congrArg₂ (fun a b => a + b - _) (part_own (fits k slots g.marked _ 0 (lot (desk v.1.base.toFront v.1.more) y).1 j (Classical.arbitrary _) bl a) rfl _ _
    (s' := ⟨Classical.arbitrary _, _, b.1, b.2⟩) fun q => by rw [e₂ q]; exact ⟨rfl, rfl⟩) e).trans ?_
  show _ - gift L Z w v.2 j y = _
  rw [e', ← add_assoc]
  exact add_sub_cancel_right ..

end MoulinCores.Run.First.Keyed
