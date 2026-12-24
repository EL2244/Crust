import Ogive.Proof.Three.HideRun
import Ogive.Proof.Three.HideVal
import Ogive.Proof.Three.BaseReads
/-! # Three signers on the box of terms: prices -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
open scoped ENNReal
variable {Γ : Setting} {β : Books Γ} {e : Extra Γ} {F : List (box Γ).Fact} {h h' d : Hd Γ} {v : Vals Γ} {z : Cell Γ}

/-! ## Faces -/
theorem face_point (s : h.Shape) {f : Face Γ} (m : h.face = some f) : faceAt (h.point v) = some f := by
  cases h <;> cases m <;> try rfl
  · rename_i pid G x
    by_cases c : Γ.u ∈ G
    · obtain ⟨d, j, rfl⟩ := s c; rfl
    · cases x <;> simp only [Hd.point, faceAt, if_neg c]
  · exact congrArg some (if_pos s)
  · exact congrArg some (if_pos s)
theorem face_none (m : h.face = none) : faceAt (h.point v) = none := by cases h <;> cases m <;> rfl
theorem not_tame (s : h.Shape) (k : ¬ h.Known) (m : h.face = none) : ¬ Tame (h.point v) := by
  cases h <;> cases m <;> first | exact s | exact k
/-- Two handles at one point are one handle, have one face, or are values sd on one token. -/
theorem point_cases (s : h.Shape) (s' : h'.Shape) (m : h.point v = h'.point v) : h = h' ∨ (∃ f ∈ h.face, f ∈ h'.face) ∨
    ∃ pid a K i pid' a' K', h = .sd pid a K i ∧ h' = .sd pid' a' K' i ∧ v (.tok pid a K i) = v (.tok pid' a' K' i) := by
  cases f : h.face with
  | some f₀ =>
    cases f' : h'.face with
    | some f₁ => exact .inr (.inl ⟨f₀, rfl, ((face_point s' f').symm.trans (m ▸ face_point s f))⟩)
    | none => have := (face_point (v := v) s f).symm.trans (m ▸ face_none f'); cases this
  | none =>
    cases f' : h'.face with
    | some f₁ => have := (face_point (v := v) s' f').symm.trans (m ▸ face_none f); cases this
    | none =>
      cases h <;> cases f <;> cases h' <;> cases f' <;> first | exact s.elim | exact s'.elim | skip
      all_goals simp only [Hd.point, Cell.ora.injEq, Cell.toss.injEq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Point.token.injEq, Keyed.tag.injEq,
        Keyed.pool.injEq, Keyed.gate.injEq, Keyed.seal.injEq, Keyed.common.injEq] at m
      all_goals first | (simp only [m, true_or]; done) | (obtain ⟨rfl, m⟩ := m; exact .inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl, m⟩))
/-- A bound κ on a price is a bound by the tariff. -/
theorem price_ask (s : h.Shape) (k : ¬ h.Known) (t : Tame z) (b : h.face ≠ none → price F (h.point · = z) ≤ κ) : price F (h.point · = z) ≤ tariff.ask z h := by
  show _ ≤ ite _ _ _
  split_ifs with c
  · exact b fun m => by simp [m] at c
  · refine price_le_of_zero fun a _ m => ?_
    cases f : h.face with
    | none => exact not_tame s k f (m ▸ t)
    | some f₀ => exact c ⟨f₀, f, m ▸ face_point s f⟩

/-! ## Marks -/
theorem peak_bits {n : ℕ} (i : Bits n → Hash ⊕ Bytes) (hi : Injective i) : peak (𝒯 := box Γ) (unif (Bits n)) (fun d => some (i d)) ≤ 1 / 2 ^ n :=
  (peak_unif (𝒯 := box Γ) i hi fun _ => rfl).trans_eq (inv_card_bits n)
theorem peak_mark (z : Cell Γ) : peak (𝒯 := box Γ) (Cell.law false z) (mark z) ≤ 1 / 2 ^ 512 := by
  have d := peak_bits (Γ := Γ) (n := 512) Sum.inl Sum.inl_injective
  have n {β : Type} {ρ : PMF β} {p : ℝ≥0∞} : peak (𝒯 := box Γ) ρ (fun _ => none) ≤ p := (peak_none fun _ => rfl).trans_le zero_le
  rcases z with (y | x | x) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  rotate_left 2
  iterate 14 exact n
  · refine peak_le_of_map (Common.take 64) Sum.inr Sum.inr_injective (fun _ => rfl) fun c => ?_
    refine le_trans (le_of_eq ?_) ((mean_take_set 64 (by omega) {c} 1 (by simp)).trans_eq (by simp only [Nat.cast_one]))
    rw [PMF.map_apply]
    refine tsum_congr fun o => ?_
    by_cases m : Common.take 64 o = c
    · exact (if_pos m.symm).trans ((mul_one _).symm.trans (congrArg _ (ind_pos m).symm))
    · exact (if_neg (Ne.symm m)).trans ((mul_zero _).symm.trans (congrArg _ (ind_neg m).symm))
  · cases x
    case token | content | list | opened | asked | stage | claim | call => exact d
    case commit =>
      refine peak_le_of_map Prod.fst Sum.inl Sum.inl_injective (fun _ => rfl) fun c => le_of_eq ?_
      have : (commitLaw Γ).map Prod.fst = unif Hash := by
        show PMF.map _ (PMF.bind _ fun a => PMF.bind _ fun b => PMF.pure (a, b)) = _
        simp only [PMF.map_bind, PMF.pure_map, PMF.bind_const, PMF.bind_pure]
      exact (congrFun (congrArg _ this) c).trans ((PMF.uniformOfFintype_apply c).trans (inv_card_bits 512))
    all_goals exact n
theorem peak_stamp (h : Hd Γ) : peak (𝒯 := box Γ) h.law h.stamp ≤ 1 / 2 ^ 512 := by
  cases h
  case tok pid a K i => exact peak_mark (atH (.token pid a K i))
  case cmt pid a K i => exact peak_mark (atH (.commit pid a K i 0))
  all_goals exact (peak_none fun _ => rfl).trans_le zero_le

/-! ## Values that have not shown -/
variable (β e F) in
/-- What the facts may read. -/
def Facts : Prop := ∀ φ ∈ F, (∀ h ∈ φ.reads, Open β e h) ∨ ∃ b y, φ = .seen b y ∧ Seen β b
theorem Facts.unread (f : Facts β e F) (n : ¬ Open β e d) (k : ∀ b : Gated Γ, Seen β b → d ∉ b.reads) : ∀ φ ∈ F, d ∉ φ.reads := fun φ m r =>
  (f φ m).elim (fun o => n (o d r)) fun ⟨b, _, c, s⟩ => k b s (by subst c; exact r)
theorem bits_le {n : ℕ} (l : 256 ≤ n) : (Fintype.card (Bits n) : ℝ≥0∞)⁻¹ ≤ κ := by
  rw [inv_card_bits, κ]; gcongr; norm_num
theorem not_gated {b : Gated Γ} (k : (∀ pid a K i, d ≠ .sd pid a K i) ∧ ∀ l m ct, d ≠ .gate l m ct) : d ∉ b.reads := by
  simp only [Gated.reads, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨k.1 _ _ _ _, k.2 _ _ _, k.2 _ _ _⟩
theorem price_str (f : Facts β e F) {pid G x} (n : Γ.u ∉ G) : price F ((Hd.str pid G x).point · = z) ≤ κ :=
  (price_point_hidden (𝒯 := box Γ) (x := .str pid G x) (.key G pid) (flat_unif Key) (f.unread n fun _ _ => not_gated ⟨nofun, nofun⟩)
    (fun a x y m => by simpa [Hd.point] using m) z).trans (bits_le le_rfl)
theorem price_bld (f : Facts β e F) {S pid lb} : price F ((Hd.bld S pid lb).point · = z) ≤ κ :=
  (price_point_hidden (𝒯 := box Γ) (x := .bld S pid lb) (.cmn (univ.image S) pid) (flat_unif Key) (f.unread id fun _ _ => not_gated ⟨nofun, nofun⟩)
    (fun a x y m => by simpa [Hd.point] using m) z).trans (bits_le le_rfl)
theorem price_coins (f : Facts β e F) {pid G j} (n : β.pools pid = none) : price F ((Hd.coins pid G j).point · = z) ≤ κ :=
  (price_point_hidden (𝒯 := box Γ) (x := .coins pid G j) (.toss pid) (flat_unif Hash) (f.unread (by simp [Open, n]) fun _ _ => not_gated ⟨nofun, nofun⟩)
    (fun a x y m => by simpa [Hd.point] using m) z).trans (bits_le (by norm_num))
theorem price_noise (f : Facts β e F) {pid G j} (n : β.pools pid = none) : price F ((Hd.noise pid G j).point · = z) ≤ κ :=
  (price_point_hidden (𝒯 := box Γ) (x := .noise pid G j) (.toss pid) (flat_unif Hash) (f.unread (by simp [Open, n]) fun _ _ => not_gated ⟨nofun, nofun⟩)
    (fun a x y m => by simpa [Hd.point] using m) z).trans (bits_le (by norm_num))
/-- A seal with a key from a party that has not sent Release. -/
theorem price_seal (f : Facts β e F) {S : Seats Γ} {p q : Fin 3} {lb : Hash} (s : Seated .three S) (hp : S p ≠ Γ.u) (ne : q ≠ p) (hq : S q ≠ Γ.u)
    (n : ¬ Sent e (S q) lb) {E : Vals Γ → Prop} (y : Key) (k : ∀ a, E a → sealAt a S p lb = y) : price F E ≤ κ := by
  have inj : Injective S := StrictMono.injective s
  refine (price_hidden (𝒯 := box Γ) (.seal (S p) (S q) lb) (flat_unif Key) (f.unread (by simp [Open, hp, hq, n]) fun _ _ => not_gated ⟨nofun, nofun⟩)
    fun a _ x x' m m' => ?_).trans (bits_le le_rfl)
  have := (k _ m).trans (k _ m').symm
  have o : (p + 1 : Fin 3) ≠ p + 2 := (by decide : ∀ p : Fin 3, p + 1 ≠ p + 2) p
  rcases (by decide : ∀ p q : Fin 3, q ≠ p → q = p + 1 ∨ q = p + 2) p q ne with rfl | rfl <;> simpa [sealAt, inj.eq_iff, o, o.symm] using this
/-- A piece of the coin with a half that has not been sent. -/
theorem price_coin (f : Facts β e F) {pid : Hash} {S : Seats Γ} {d₁ : Hash} {g q : Fin 3} (s : Seated .three S) (hg : Hidden S g) (hq : q = g ∨ q = g + 1)
    (n : β.lists (S q, d₁) = none) {E : Vals Γ → Prop} (y : Key) (k : ∀ a, E a → coinAt a pid S d₁ g = y) : price F E ≤ κ := by
  have inj : Injective S := StrictMono.injective s
  refine (price_hidden (𝒯 := box Γ) (.half pid S d₁ g q) (flat_unif Key) (f.unread (by simpa [Open, n, Hidden] using hg) fun _ _ => not_gated ⟨nofun, nofun⟩)
    fun a _ x x' m m' => ?_).trans (bits_le le_rfl)
  have := (k _ m).trans (k _ m').symm
  have o : g ≠ g + 1 := (by decide : ∀ p : Fin 3, p ≠ p + 1) g
  rcases hq with rfl | rfl <;> simpa [coinAt, inj.eq_iff, o, o.symm] using this
theorem seat_some {i pid P} (h : β.seat i pid = some P) : ∃ P' ∈ β.pools pid, P.S = P'.S ∧ ((∃ p, P'.S p = i) → P.S P.p = i) := by
  obtain ⟨P', m, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨P', m, rfl, fun c => by simp only [dif_pos c]; exact c.choose_spec⟩
/-- sd is hidden until its content is complete. -/
theorem price_cmt (f : Facts β e F) (bl : Blocks β e) {pid a K i} (n : ¬ ∃ w, e.plan (pid, a) = some (K, w)) : price F ((Hd.cmt pid a K i).point · = z) ≤ κ := by
  by_cases c : ∃ b : Gated Γ, Seen β b ∧ Hd.sd pid a K i ∈ b.reads
  swap
  · exact (price_point_hidden (𝒯 := box Γ) (x := .cmt pid a K i) (.sd pid a K i) (flat_unif Salt) (f.unread n fun b s m => c ⟨b, s, m⟩)
      (fun a x y m => by simpa [Hd.point] using m) z).trans (bits_le (by norm_num))
  obtain ⟨⟨i', S, p, pid', a', K', ct⟩, ⟨o, P, ho, hP, hK, hc, hS, hp⟩, m⟩ := c
  simp only [Gated.reads, List.mem_cons, Hd.sd.injEq, reduceCtorEq, List.not_mem_nil, or_false] at m
  obtain ⟨rfl, rfl, rfl, rfl⟩ := m
  dsimp only at ho hP hK hc hS hp
  subst hK hc hS hp
  obtain ⟨P', hP', eS, at'⟩ := seat_some hP
  obtain ⟨P'', hP'', sits⟩ := bl.opens _ _ _ _ ho
  obtain rfl : P' = P'' := Option.mem_unique hP' hP''
  have at' := at' sits.2
  have inj : Injective P.S := eS ▸ StrictMono.injective (bl.pools _ _ hP')
  obtain ⟨l, hl, miss⟩ : ∃ l, P.S l ≠ Γ.u ∧ β.opens (P.S l, pid, a) ≠ some o := by
    by_contra k; push Not at k
    exact n (bl.planned pid a P' o.K o.cm o.sum hP' fun l hl => ⟨o, by rw [← eS] at hl ⊢; exact k l hl, rfl, rfl, rfl⟩)
  have lp : l ≠ P.p := fun c => miss (by rw [c, at']; exact ho)
  have shut : ¬ Open β e (.gate (P.S l) i o.ct) := by
    rintro ((c | c) | ⟨pid', a', o', ho', c⟩)
    exacts [hl c, sits.1 c, by obtain ⟨x, rfl⟩ := bl.contents _ _ _ _ ho' ho c; cases x; exact miss ho']
  let U (h : Hd Γ) : Prop := h = .sd pid a o.K i ∨ h = .gate (P.S l) i o.ct
  have ty (h : Hd Γ) (m : U h) : (box Γ).V h = Salt := by rcases m with rfl | rfl <;> rfl
  have act₁ (δ a') : (Move.add (𝒯 := box Γ) U ty δ).act a' (.sd pid a o.K i) = a' (.sd pid a o.K i) + δ :=
    Move.act_add_of_mem (𝒯 := box Γ) (U := U) (ty := ty) (h := .sd pid a o.K i) (Or.inl rfl) a'
  have act₂ (δ a') : (Move.add (𝒯 := box Γ) U ty δ).act a' (.gate (P.S l) i o.ct) = a' (.gate (P.S l) i o.ct) + δ :=
    Move.act_add_of_mem (𝒯 := box Γ) (U := U) (ty := ty) (h := .gate (P.S l) i o.ct) (Or.inr rfl) a'
  refine (price_add (𝒯 := box Γ) U ty (by rintro _ (rfl | rfl) <;> exact flat_unif Salt) (fun φ m => ?_) fun a' _ δ δ' x y => ?_).trans (bits_le (by norm_num))
  · rcases f φ m with k | ⟨b, y, rfl, ⟨o', Q, ho', hQ, hK, hc, hS, hp⟩⟩
    · exact .inl (by rintro _ r (rfl | rfl); exacts [n (k _ r), shut (k _ r)])
    by_cases r : ∀ d ∈ b.reads, ¬ U d
    · exact .inl r
    refine .inr fun δ => Move.spares_seen y fun a' => ?_
    obtain ⟨i', S, p, pid', a'', K', ct⟩ := b
    have same : i' = i ∧ pid' = pid ∧ a'' = a := by
      simp only [Gated.reads, U, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, reduceCtorEq, false_or, Hd.sd.injEq, Hd.gate.injEq,
        not_and_or] at r
      have g (c : i' = i) (c' : ct = o.ct) : i' = i ∧ pid' = pid ∧ a'' = a := by
        have := (bl.contents _ _ _ _ ho' ho (hc.trans c')).1; simp only [Prod.mk.injEq] at this; exact ⟨c, this⟩
      tauto
    obtain ⟨rfl, rfl, rfl⟩ := same
    dsimp only at ho' hQ hK hc hS hp
    obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
    obtain rfl : Q = P := Option.some.inj (hQ.symm.trans hP)
    subst hK hc hS hp
    have two : δ + δ = 0 := funext fun _ => CharTwo.add_self_eq_zero _
    have o₁ : (Q.p + 1 : Fin 3) ≠ Q.p + 2 := (by decide : ∀ p : Fin 3, p + 1 ≠ p + 2) _
    show Gated.view _ _ = Gated.view _ _
    rcases (by decide : ∀ p q : Fin 3, q ≠ p → q = p + 1 ∨ q = p + 2) _ l lp with rfl | rfl
    · simp only [Gated.view, act₁, act₂]
      rw [Move.act_add_of_not (by simp [U, inj.eq_iff, o₁.symm])]
      linear_combination two
    · simp only [Gated.view, act₁, act₂]
      rw [Move.act_add_of_not (by simp [U, inj.eq_iff, o₁])]
      linear_combination two
  · have := x.trans y.symm
    simpa [Hd.point, act₁] using this
/-- **Each shut handle is priced by the tariff.** -/
theorem price_shut (f : Facts β e F) (bl : Blocks β e) (s : h.Shape) (k : ¬ h.Known) (n : Hid e h) (t : Tame z) : price F (h.point · = z) ≤ tariff.ask z h := by
  refine price_ask s k t fun m => ?_
  cases h <;> first | exact (m rfl).elim | exact n.elim | skip
  · exact price_cmt f bl n
  · exact price_str f k
  · obtain ⟨q, a, b, c⟩ := n
    rename_i pb S p lb
    by_cases x : ∃ y, z = atH (.mask pb (S p) y)
    · obtain ⟨y, rfl⟩ := x
      exact price_seal f s.1 s.2 a b c y fun a m => by simpa [Hd.point] using m
    · exact price_le_of_zero fun a _ m => x ⟨_, m.symm⟩
  · exact price_bld f
end Ogive.Three.Proof.Hide
