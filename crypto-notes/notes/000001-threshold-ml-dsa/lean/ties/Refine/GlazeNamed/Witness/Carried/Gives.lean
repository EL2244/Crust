import Refine.GlazeNamed.Witness.Carried.Hash
/-! # The hash gives the values of the table -/
noncomputable section
namespace Refine.Glaze.Play.Reader
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup}

theorem word_kept {x : Word 192} (h : x ∈ normalWord.support) : x.Kept :=
  Common.given_passes (Common.event_ne_zero_iff.2 ⟨(⟨2 ^ 96, by norm_num⟩ : Word 192), by norm_num [Word.Kept],
    PMF.mem_support_uniformOfFintype _⟩) h
theorem each_mem {α : Type} {n : ℕ} {p : Fin n → PMF α} {v} (h : v ∈ (Common.each n p).support) (t) : v t ∈ (p t).support := by
  rw [PMF.mem_support_iff, Common.each_apply, Finset.prod_ne_zero_iff] at h
  exact h t (Finset.mem_univ _)
theorem pure_mem {α : Type} {a b : α} (h : a ∈ (pure b : PMF α).support) : a = b := (PMF.mem_support_pure_iff _ _).1 h
theorem bind_mem {α β : Type} {p : PMF α} {f : α → PMF β} {b} (h : b ∈ (p >>= f).support) : ∃ a ∈ p.support, b ∈ (f a).support :=
  (PMF.mem_support_bind_iff _ _ _).1 h

theorem hash_over (t : Fin 22 → Bytes → Flow) (H₀ : Hash) : ∃ H : Hash, (∀ k, H (labels k) = t k) ∧ ∀ l, (∀ k, labels k ≠ l) → H l = H₀ l :=
  ⟨Function.extend labels t H₀, fun k => (show Injective labels by decide +kernel).extend_apply _ _ k,
    fun l h => Function.extend_apply' _ _ l fun ⟨k, e⟩ => h k e⟩
/-- The hash is H₀ at all other labels. -/
theorem exists_over (hN : Y.ρ.N < 2 ^ 16) (g : Y.Tables) (hg : Y.Drawn g) (B : Order Y.G) (hK : B.K < 2 ^ 16) (H₀ : Hash) : ∃ H : Hash,
    (∀ l, (∀ k, labels k ≠ l) → H l = H₀ l) ∧
    (∀ ct (s : Common.Seed), digest H "glaze/pick-view" [str ct, str s] = str (g (.inr (.view ct (Common.sampleInBall (hashed g (str s))))))) ∧
    ∀ X : Outer, X.H = H → (∀ x, str (g (.inl (.inl (.inl x)))) = read (X.shake x) 0 256) →
    (∀ (b : Name Y.G) k x salt, b.2.2 < 2 ^ 16 → k < 2 ^ 16 →
      X.leafDigest (named b) k (leafList x) (str salt) = str (widen (argued g (.entries b k x salt)))) → ∀ z, Gives X B z (g (.inl z)) := by
  let o (z : Ora Y.G) : z.Ans := g (.inl (.inl (.inr (.inl (.inl z)))))
  let p (z : Ora₂ Y.G) : z.Ans := g (.inl (.inl (.inr (.inl (.inr z)))))
  obtain ⟨t0, h0⟩ := named_parts hN (fun a f => str (o (.padCommit a.2.1 a.2.2.1 a.2.2.2 a.1)) = read f 0 64) (fun _ => ex_str _) true
  obtain ⟨t1, h1⟩ := exists_table (fun a : Name Y.G × B32 × ℕ => a.1.2.2 < 2 ^ 16 ∧ a.2.2 < 2 ^ 64)
    (fun a => Glaze.strings [str a.1.1, two a.1.2.1, two a.1.2.2, str a.2.1, eight a.2.2])
    (fun a f => padList B.rules.ten (o (.cellPad a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2)) =
      (List.range 1536).map fun x => number (read f (2 * x) 2) % 2 ^ width B.rules.ten)
    (fun a b ha hb e => by
      have := parts e
      simp only [List.cons.injEq, and_true] at this
      exact Prod.ext (Prod.ext (str_same this.1) (Prod.ext (party_same (G := Y.G) hN this.2.1) (two_same ha.1 hb.1 this.2.2.1)))
        (Prod.ext (str_same this.2.2.2.1) (eight_same ha.2 hb.2 this.2.2.2.2))) fun _ _ => ex_cells _ _
  obtain ⟨t2, h2⟩ := content_parts hN B hK (Y.Δ.row B.row).T'
    (fun a f => str (o (.content a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)) = read f 0 64) fun _ => ex_str _
  obtain ⟨t3, h3⟩ := exists_table (fun a : B32 × Dig × ℕ => a.2.2 < 2 ^ 64) (fun a => Glaze.strings [str a.1, str a.2.1, eight a.2.2])
    (fun a f => ∀ x, o (.mask a.1 a.2.1 a.2.2) x = ((number (read f (10 * x.val) 10) : ℕ) : Fq)) (fun a b ha hb e => by
      have := parts e
      simp only [List.cons.injEq, and_true] at this
      exact Prod.ext (str_same this.1) (Prod.ext (str_same this.2.1) (eight_same ha hb this.2.2))) fun _ _ => ex_mask _
  obtain ⟨t4, h4⟩ := three_parts hN (fun a f => str (p (.tossCommit a.2.1 a.2.2 a.1)) = read f 0 64) (fun _ => ex_str _) true
  obtain ⟨t5, h5⟩ := three_parts hN (fun a f => str (p (.checkCommit a.2.1 a.2.2 a.1)) = read f 0 64) (fun _ => ex_str _) true
  obtain ⟨t6, h6⟩ := listed_parts hN (w := 4) (by norm_num) (fun (j, x) => [two j, str x.1, str x.2.1, str x.2.2] : ℕ × Dig × Dig × B32 → _)
    (fun _ => rfl) (fun _ => by simp) (fun x y hx hy e => by
      simp only [List.cons.injEq, and_true] at e
      exact Prod.ext (two_same hx hy e.1) (Prod.ext (str_same e.2.1) (Prod.ext (str_same e.2.2.1) (str_same e.2.2.2))))
    (B.sn.map nameBytes).toList (fun y hy => by
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hy)
      simp [nameBytes])
    (fun a f => ∀ id, a.2.1 = str id → str (p (.toss a.1 B.sn id a.2.2)) = read f 0 64) fun a => by
      by_cases c : ∃ id : B32, a.2.1 = str id
      · obtain ⟨id, e⟩ := c
        obtain ⟨f, hf⟩ := ex_str (p (.toss a.1 B.sn id a.2.2))
        exact ⟨f, fun id' e' => str_same (e.symm.trans e') ▸ hf⟩
      · exact ⟨default, fun id e => (c ⟨id, e⟩).elim⟩
  have one (W : Dig → Flow → Prop) (ex : ∀ a, ∃ f, W a f) : ∃ t : Bytes → Flow, ∀ a, W a (t (Glaze.strings [str a])) := by
    obtain ⟨t, h⟩ := exists_table (fun _ : Dig => True) (fun a => Glaze.strings [str a]) W
      (fun a b _ _ e => str_same (List.head_eq_of_cons_eq (parts e))) fun a _ => ex a
    exact ⟨t, fun a => h a trivial⟩
  obtain ⟨t7, h7⟩ := one (fun a f => (drawF f 4 0).map (fun x => Glaze.four x.1) = some (four (p (.link a)))) fun _ => ex_link _
  obtain ⟨t8, h8⟩ := turn_parts hN (fun a f => ((p (.tossOut a.1 a.2.1 a.2.2)).shift.val, (p (.tossOut a.1 a.2.1 a.2.2)).shift'.val) =
    (number (read f 0 8) % 32, number (read f 8 8) % 32)) (fun _ => ex_shifts _ _) false
  have kept (s i n) : (p (.tossOut s i n)).word ∈ Rotation.spec.law.support := by
    obtain ⟨w, hw, h⟩ := bind_mem (hg (.inl (.inl (.inr (.inl (.inr (.tossOut s i n)))))))
    obtain ⟨_, -, h⟩ := bind_mem h
    obtain ⟨_, -, h⟩ := bind_mem h
    obtain ⟨_, -, h⟩ := bind_mem h
    exact (congrArg Twist.word (pure_mem h)).symm ▸ hw
  obtain ⟨t9, h9⟩ := turn_parts hN _ (fun a => ex_rotation _ (kept a.1 a.2.1 a.2.2)) false
  obtain ⟨t10, h10⟩ := turn_parts hN _ (fun a => ex_matrix (p (.tossOut a.1 a.2.1 a.2.2))) true
  obtain ⟨t11, h11⟩ := listed_parts hN (w := 3) (by norm_num) (fun (j, x) => [two j, str x.1, str x.2] : ℕ × Dig × B32 → _)
    (fun _ => rfl) (fun _ => by simp) (fun x y hx hy e => by
      simp only [List.cons.injEq, and_true] at e
      exact Prod.ext (two_same hx hy e.1) (Prod.ext (str_same e.2.1) (str_same e.2.2)))
    [] nofun (fun a f => ∀ id seed, a.1 = str id → a.2.1 = str seed → str (p (.checkSeed id seed a.2.2)) = read f 0 64) fun a => by
      by_cases c : ∃ (id : B32) (seed : Dig), a.1 = str id ∧ a.2.1 = str seed
      · obtain ⟨id, seed, e, e2⟩ := c
        obtain ⟨f, hf⟩ := ex_str (p (.checkSeed id seed a.2.2))
        exact ⟨f, fun id' seed' e' e2' => str_same (e.symm.trans e') ▸ str_same (e2.symm.trans e2') ▸ hf⟩
      · exact ⟨default, fun id seed e e2 => (c ⟨id, seed, e, e2⟩).elim⟩
  obtain ⟨t12, h12⟩ := one _ fun a => ex_weights fun n => p (.weights a n)
  obtain ⟨t13, h13⟩ := exists_table (fun a : Dig × Dig × List Glaze.Game.Four => a.2.2.length < 2 ^ 16)
    (fun a => Glaze.strings [str a.1, str a.2.1, putFours (a.2.2.map four)])
    (fun a f => str (p (.view a.1 a.2.1 a.2.2)) = read f 0 64) (fun a b ha hb e => by
      have := parts e (by simp [fours_len]; omega) (by simp [fours_len]; omega)
      simp only [List.cons.injEq, and_true] at this
      exact Prod.ext (str_same this.1) (Prod.ext (str_same this.2.1) (fours_same this.2.2))) fun _ _ => ex_str _
  obtain ⟨t14, h14⟩ := exists_table (fun _ : B32 × B32 × Dig × Party Y.ρ × Party Y.ρ => True)
    (fun a => Glaze.strings [str a.1, str a.2.1, str a.2.2.1, two a.2.2.2.1, two a.2.2.2.2])
    (fun a f => (drawF f 3 0).map (fun x => three x.1) = some (ext (p (.checkPad a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)))) (fun a b _ _ e => by
      have := parts e
      simp only [List.cons.injEq, and_true] at this
      exact Prod.ext (str_same this.1) (Prod.ext (str_same this.2.1) (Prod.ext (str_same this.2.2.1)
        (Prod.ext (party_same (G := Y.G) hN this.2.2.2.1) (party_same (G := Y.G) hN this.2.2.2.2))))) fun _ _ => ex_pad _
  obtain ⟨t15, h15⟩ := exists_table (fun _ : B32 × Party Y.ρ × Ext × B32 => True)
    (fun a => Glaze.strings [str a.1, two a.2.1, putF3 (ext a.2.2.1), str a.2.2.2])
    (fun a f => str (p (.shareCommit a.1 a.2.1 a.2.2.1 a.2.2.2)) = read f 0 64) (fun a b _ _ e => by
      have := parts e (by simp [putF3, putF_len]) (by simp [putF3, putF_len])
      simp only [List.cons.injEq, and_true] at this
      exact Prod.ext (str_same this.1) (Prod.ext (party_same (G := Y.G) hN this.2.1) (Prod.ext (ext_same this.2.2.1) (str_same this.2.2.2))))
    fun _ _ => ex_str _
  obtain ⟨t16, h16⟩ := exists_table (fun _ : Dig × Dig => True) (fun a => str a.1 ++ str a.2)
    (fun a f => str (argued g (.tree a.1 a.2)) = read f 0 64) (fun a b _ _ e => by
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
      exact Prod.ext (str_same e1) (str_same e2)) fun _ _ => ex_str _
  obtain ⟨t17, h17⟩ := three_parts hN (fun a f => ∃ j, pooled B.blocks _ f 0 = some (g (.inl (.inr (.pool a.1 a.2.1 a.2.2 B.blocks B.K))), j)) (fun a =>
    ex_pool _ _ _ fun n t => by
      obtain ⟨w, hw, h⟩ := bind_mem (hg (.inl (.inr (.pool a.1 a.2.1 a.2.2 B.blocks B.K))))
      obtain ⟨_, -, h⟩ := bind_mem h
      obtain ⟨_, -, h⟩ := bind_mem h
      obtain ⟨_, -, h⟩ := bind_mem h
      obtain ⟨u, hu, h'⟩ := bind_mem (each_mem hw n)
      obtain ⟨_, -, h'⟩ := bind_mem h'
      rw [pure_mem h]
      dsimp only
      rw [pure_mem h']
      exact word_kept (each_mem hu t)) false
  obtain ⟨t18, h18⟩ := three_parts hN (fun a f => str (g (.inl (.inr (.salt a.1 a.2.1 a.2.2)))) = read f 0 32) (fun _ => ex_str _) false
  obtain ⟨t19, h19⟩ := named_parts hN (fun a f => g (.inl (.inr (.commit a.1 a.2))) = string Y.L f 0) (fun _ => ex_tape _) false
  obtain ⟨t20, h20⟩ := named_parts hN (fun a f => ∃ j, draws (word f) B.K 0 = some (List.ofFn (g (.inl (.inr (.score a.1 a.2 B.K)))), j))
    (fun a => ⟨_, _, at_words _ (fun t => word_kept (each_mem (hg (.inl (.inr (.score a.1 a.2 B.K)))) t)) (at_opening _)⟩) false
  obtain ⟨t21, h21⟩ := exists_table (fun _ : Dig × Common.Seed => True) (fun a => Glaze.strings [str a.1, str a.2])
    (fun a f => str (g (.inr (.view a.1 (Common.sampleInBall (hashed g (str a.2)))))) = read f 0 64) (fun a b _ _ e => by
      have := parts e
      simp only [List.cons.injEq, and_true] at this
      exact Prod.ext (str_same this.1) (str_same this.2)) fun _ _ => ex_str _
  obtain ⟨H, hH, other⟩ := hash_over ![t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21] H₀
  have at' (k : Fin 22) (l) : stream H (labels k) l = _ := congrFun (hH k) (Glaze.strings l)
  refine ⟨H, other, fun ct s => (congrArg (read · 0 64) (at' 21 _)).trans (h21 (ct, s) trivial).symm, fun X e hs hl z => ?_⟩
  subst e
  rcases z with (x | (z | z) | z) | z
  · exact hs x
  · cases z with
    | padCommit id i b s => exact fun h => (h0 (s, id, i, b) h).trans (congrArg (read · 0 64) (at' 0 _).symm)
    | cellPad id i b s k =>
      exact fun h h' => (h1 ((id, i, b), s, k) ⟨h, h'⟩).trans (by rw [cellPad, show stream X.H "glaze/cell-pad" _ = _ from at' 1 _]; rfl)
    | content id tag b mu cms sums =>
      exact fun a b' c d => (h2 (id, tag, b, mu, cms, sums) ⟨a, b', c, d⟩).trans (congrArg (read · 0 64) (at' 2 _).symm)
    | mask key ct n =>
      exact fun h x => (h3 (key, ct, n) h x).trans (by rw [mask, show stream X.H "glaze/mask" _ = _ from at' 3 _]; rfl)
  · cases z with
    | tossCommit id i s => exact (h4 (s, id, i)).trans (congrArg (read · 0 64) (at' 4 _).symm)
    | checkCommit id i s => exact (h5 (s, id, i)).trans (congrArg (read · 0 64) (at' 5 _).symm)
    | toss tr sn id l =>
      rintro h rfl
      exact (h6 (tr, str id, l) ⟨h.le, by simp⟩ id rfl).trans (congrArg (read · 0 64) (at' 6 _).symm)
    | link seed => exact (congrArg (fun f => (drawF f 4 0).map fun x => Glaze.four x.1) (at' 7 _)).trans (h7 seed)
    | tossOut seed i n =>
      refine fun h => ⟨(h8 (seed, i, n) h).trans (by rw [shifts, show stream X.H "glaze/toss-out" _ = _ from at' 8 _]; rfl), ?_⟩
      obtain ⟨r, er, turn, len, tag⟩ := h9 (seed, i, n) h X.H _ _ _ (at' 9 _)
      exact ⟨r, er, turn, h10 (seed, i, n) h X.H r (tag ▸ at' 10 _) turn len⟩
    | checkSeed id seed l =>
      exact (h11 (str id, str seed, l) ⟨by simp, by simp⟩ id seed rfl rfl).trans (congrArg (read · 0 64) (at' 11 _).symm)
    | weights seed n =>
      intro count hc _
      rw [coefficients, show stream X.H "glaze/check-coefficients" _ = _ from at' 12 _]
      exact h12 seed n count hc
    | view seed seed' links => exact fun h => (h13 (seed, seed', links) h).trans (congrArg (read · 0 64) (at' 13 _).symm)
    | pads => trivial
    | checkPad key id view i l =>
      intro h
      have h' : i.val ≤ l.val := le_of_lt h
      rw [pairPad, min_eq_left h', max_eq_right h', show stream X.H "glaze/check-pad" _ = _ from at' 14 _]
      exact h14 (key, id, view, i, l) trivial
    | shareCommit id i x salt => exact (h15 (id, i, x, salt) trivial).trans (congrArg (read · 0 64) (at' 15 _).symm)
  · cases z with
    | entries b k x salt => exact hl b k x salt
    | tree l r => exact (h16 (l, r) trivial).trans (congrArg (read · 0 64) (congrFun (hH 16) _).symm)
    | _ => trivial
  · cases z with
    | pool seed id i B' K =>
      rintro ⟨⟩ -
      rw [show stream X.H "glaze/pool" _ = _ from at' 17 _]
      exact h17 (seed, id, i)
    | salt seed id i => exact (h18 (seed, id, i)).trans (congrArg (read · 0 32) (at' 18 _).symm)
    | commit seed b => exact fun h => (h19 (seed, b) h).trans (congrArg (string Y.L · 0) (at' 19 _).symm)
    | score seed b K =>
      rintro h rfl
      rw [show stream X.H "glaze/score" _ = _ from at' 20 _]
      exact h20 (seed, b) h
    | _ => trivial
theorem exists_gives (hN : Y.ρ.N < 2 ^ 16) (g : Y.Tables) (hg : Y.Drawn g) (B : Order Y.G) (hK : B.K < 2 ^ 16) : ∃ H : Hash,
    (∀ ct (s : Common.Seed), digest H "glaze/pick-view" [str ct, str s] = str (g (.inr (.view ct (Common.sampleInBall (hashed g (str s))))))) ∧
    ∀ X : Outer, X.H = H → (∀ x, str (g (.inl (.inl (.inl x)))) = read (X.shake x) 0 256) →
    (∀ (b : Name Y.G) k x salt, b.2.2 < 2 ^ 16 → k < 2 ^ 16 →
      X.leafDigest (named b) k (leafList x) (str salt) = str (widen (argued g (.entries b k x salt)))) → ∀ z, Gives X B z (g (.inl z)) :=
  (exists_over hN g hg B hK default).imp fun _ h => h.2

end Refine.Glaze.Play.Reader
