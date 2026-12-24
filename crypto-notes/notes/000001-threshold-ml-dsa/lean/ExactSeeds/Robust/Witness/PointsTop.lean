import ExactSeeds.Robust.Witness.PointsBase
/-! # Top on messages, and the control on the slots of a bundle

In the round of Top the bundles hold bits of `w₁` in forms of degree `f`. The points of all online parties decode to these bits. The rule
gives a bundle at most `T - 2f` slots among `T` online parties. With one slot more, and all bits in one slot, the points of `2f` online parties
give the bits, while the ideal engine shows Top only on a quorum of `2f + 1`. Under the rule these points are uniform. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof Polynomial
open SeedEngine (Points Sets lagrange Interp.zeros)
open SeedEngine.Points (Shares)
open RobustTools (Coeffs word basis only holding)
open RobustTools.Proof
open Shares (Rg Place)
variable {Γ : Profile} {G : Engine Γ}

/-- The place of bit `i` of coefficient `k` of the high bits, on the attempt at position `a`. -/
abbrev topAt (a : Fin G.most) (k : Fin (6 * 256)) (i : Fin 4) : Fin G.most × Place Γ.σ .two := (a, .top k i)
variable (G) in
/-- The rules on coordinates and on bundles of bits among `T` online parties, with at most `κ` slots for a bundle. -/
structure Bundled (T κ : ℕ) : Prop where
  coords : ∀ b < G.wide, ∀ b' < G.wide, ∀ v, G.coordE b (G.θ b' * G.bit v) = if b = b' then v else 0
  pos : ∀ D h, let k := T - 2 * Γ.f; (∀ n, #(G.zone .two k D h n) ≤ κ) ∧ ∀ y ∈ D, h y ∈ G.zone .two k D h (G.pos .two k D h y).1 ∧
    (G.pos .two k D h y).2 < G.wide ∧ ∀ y' ∈ D, h y = h y' → G.pos .two k D h y = G.pos .two k D h y' → y = y'
/-- A valid engine has them with `T - 2f` slots. -/
theorem bundled (V : G.Valid) {T : ℕ} (l : 2 * Γ.f < T) : Bundled G T (T - 2 * Γ.f) :=
  ⟨V.coords, fun D h => V.pos .two _ D h (Nat.sub_pos_of_lt l)⟩
/-- The engine whose bundles may have one slot more, and which is otherwise the same. -/
@[reducible] def wider (G : Engine Γ) : Engine Γ := { G with pos := fun c k => G.pos c (k + 1), zone := fun c k => G.zone c (k + 1) }
theorem bundled_wider (V : G.Valid) (T : ℕ) : Bundled (wider G) T (T - 2 * Γ.f + 1) :=
  ⟨V.coords, fun D h => V.pos .two _ D h (Nat.succ_pos _)⟩

section Read
variable (t₀ : Vec 6 Fq) (u : G.Sight) (a : Fin G.most) (y : G.H → G.Packet)
/-- The bundle of a place of Top. -/
abbrev bundleAt (k : Fin (6 * 256)) (i : Fin 4) : G.Elem .two := .packed (u.pos t₀ .two (topAt a k i)).1
/-- The bits that the points `y` of all online parties give at the places of Top. -/
def readAll (k : Fin (6 * 256)) (i : Fin 4) : ZMod 2 := G.coordE (u.pos t₀ .two (topAt a k i)).2
  (G.slotsE.decode u.O (y · .two (bundleAt t₀ u a k i)) (u.home .two (topAt a k i)))
/-- The bits that the points of `D` alone give, with zeros on all slots of the bundle but the home of the place. -/
def readEarly (D : Finset G.H) (k : Fin (6 * 256)) (i : Fin 4) : ZMod 2 := G.coordE (u.pos t₀ .two (topAt a k i)).2
  (lagrange (Sum.elim G.slotsE.a G.ptsE.x) (((u.zone t₀ (bundleAt t₀ u a k i)).erase (u.home .two (topAt a k i))).disjSum D)
    (Sum.elim 0 (y · .two (bundleAt t₀ u a k i))) (G.slotsE.a (u.home .two (topAt a k i))))
end Read

variable {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {a : Fin G.most} {n : Fin G.room} {κ : ℕ}
section Top
variable (h : u.step t₀ = .top) (p : Bundled G #u.O κ)
include h
theorem place_top {y} (hy : y ∈ u.places t₀ (.packed n : G.Elem .two)) : u.Active y.1 ∧ ∃ k i, y.2 = .top k i := by
  obtain ⟨b, ⟨k, i⟩ | x⟩ := y
  exacts [⟨(packs_of_mem hy).1.2, k, i, rfl⟩, (packs_of_mem hy).2.elim]
theorem top_mem (act : u.Active a) (k i) : topAt a k i ∈ u.places t₀ (bundleAt t₀ u a k i) :=
  mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨h, act⟩, trivial⟩, rfl⟩
/-- The joined forms of Top have degree `f`. -/
theorem shares_top (s) : Sh G.ptsE (G.slotsE.a s) Γ.f (fun j => joined A t₀ u (d.own t j) .two n s) (joined A t₀ u (d.flat t) .two n s) :=
  Shares.sum _ fun y hy => Shares.const_mul _ (by
    obtain ⟨-, k, i, e⟩ := place_top h (mem_filter.1 hy).1
    rw [e]
    exact Shares.add (.ite _ (.zero ..) (.zero ..)) ((d.spread t).less A _ .two _ 0 s))
include p
/-- The messages at a bundle are the values of one polynomial, which has the joined forms on the slots of the bundle. -/
theorem top_poly (l : κ + Γ.f ≤ #u.O) (q : u.Sends t₀ (.packed n : G.Elem .two)) : ∃ g : G.E[X], g.degree < #u.O ∧
    (∀ s ∈ u.zone t₀ (.packed n : G.Elem .two), g.eval (G.slotsE.a s) = joined A t₀ u (d.flat t) .two n s) ∧
    ∀ j ∈ u.O, speech A t₀ d t u j .two (.packed n) = g.eval (G.ptsE.x j) := by
  have homes : ∀ y ∈ u.places t₀ (.packed n : G.Elem .two), u.home .two y ∈ u.zone t₀ (.packed n : G.Elem .two) := fun y hy => by
    obtain ⟨k, rfl⟩ := mem_filter.1 hy
    exact ((p.pos _ _).2 y k).1
  have few : #(u.zone t₀ (.packed n : G.Elem .two)) ≤ κ := (p.pos _ _).1 n
  simp only [speech_packed q homes]
  generalize u.zone t₀ (.packed n : G.Elem .two) = σ at few ⊢
  choose Y deg val pt using shares_top (A := A) (d := d) (t := t) (n := n) h
  obtain ⟨w, dw, zw, -, pw⟩ := (Word.isWord_iff _).1 (Word.isWord_word (P := u.O) (σ := σ) G.slotsE (t.word (u.round + 1 : ℕ) u.g .two (.packed n)))
  refine ⟨∑ s ∈ σ, Interp.zeros G.slotsE.a (G.slotsE.a s) (σ.erase s) * Y s + w, (degree_add_le ..).trans_lt (max_lt ?_ dw), fun s hs => ?_,
    fun j hj => ?_⟩
  · refine (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun s hs => degree_le_natDegree.trans_lt (Nat.cast_lt.2 ?_))
    have := SeedEngine.Interp.natDegree_zeros G.slotsE.a (G.slotsE.a s) (σ.erase s)
    have := card_erase_lt_of_mem hs
    have := deg s
    exact natDegree_mul_le.trans_lt (by omega)
  · rw [eval_add, zw s hs, add_zero, eval_finsetSum, sum_eq_single_of_mem s hs fun s' _ ne => ?_, eval_mul, SeedEngine.Interp.eval_zeros,
      SeedEngine.Interp.prod_self _ _ _ fun s' k => G.slotsE.apart _ _ (ne_of_mem_erase k).symm, one_mul, val]
    rw [eval_mul, SeedEngine.Interp.eval_zeros, SeedEngine.Interp.prod_mem _ _ _ (mem_erase.2 ⟨ne.symm, hs⟩), zero_mul]
  · rw [eval_add, eval_finsetSum, ← pw j hj]
    refine congrArg₂ (· + ·) (sum_congr rfl fun s _ => ?_) rfl
    rw [eval_mul, SeedEngine.Interp.eval_zeros, pt s j trivial, basis]; congr!
/-- The coordinate of a place in the joined forms is its bit. -/
theorem coord_top (act : u.Active a) (k i) : G.coordE (u.pos t₀ .two (topAt a k i)).2
    (joined A t₀ u (d.flat t) .two (u.pos t₀ .two (topAt a k i)).1 (u.home .two (topAt a k i))) = d.val .two (.top (u.seen a).name k i) := by
  have one (b k' i') : (u.seen b).part A (d.flat t) u.full .two (.top k' i') ((u.seen b).home .two (.top k' i')) =
      G.bit (d.val .two (.top (u.seen b).name k' i')) := (part_flat (c := .two) (x := .top k' i') _ _ (.inl trivial)).trans (by
    show (0 : G.E) + G.bit _ + 0 - 0 = G.bit _
    rw [zero_add, add_zero, sub_zero])
  have me := top_mem h act k i
  have po := (p.pos _ (u.home .two)).2 _ (mem_filter.1 me).1
  rw [joined, map_sum, sum_eq_single_of_mem (topAt a k i) (by exact mem_filter.2 ⟨me, rfl⟩) fun y hy ne => ?_]
  · exact (congrArg (fun z => G.coordE _ (_ * z)) (one a k i)).trans ((p.coords _ po.2.1 _ po.2.1 _).trans (if_pos rfl))
  obtain ⟨hy, e⟩ := mem_filter.1 hy
  obtain ⟨b, x⟩ := y
  obtain ⟨-, k', i', rfl⟩ := place_top h hy
  have po' := (p.pos _ (u.home .two)).2 _ (mem_filter.1 hy).1
  rw [← e]
  exact (congrArg (fun z => G.coordE _ (_ * z)) (one b k' i')).trans ((p.coords _ po.2.1 _ po'.2.1 _).trans
    (if_neg fun z => ne (po'.2.2 _ (mem_filter.1 me).1 e (Prod.ext (mem_filter.1 hy).2 z.symm))))
/-- The messages of all online parties decode to the bits. -/
theorem read_all (act : u.Active a) (l : κ + Γ.f ≤ #u.O) {y : G.H → G.Packet} (hy : ∀ j ∈ u.O, y j = speech A t₀ d t u j) (k i) :
    readAll t₀ u a y k i = d.val .two (.top (u.seen a).name k i) := by
  have me := top_mem h act k i
  obtain ⟨g, dg, val, pt⟩ := top_poly (A := A) (d := d) (t := t) h p l ⟨_, me⟩
  rw [readAll, Word.decode_poly _ dg fun j hj => (congrFun₂ (hy j hj) _ _).trans (pt j hj), val _ ((p.pos _ _).2 _ (mem_filter.1 me).1).1]
  exact coord_top h p act k i
/-- If all bits stand in one slot, the messages of a part `D` of the online parties give them, where `D` and the other slots of each bundle
are as many as the online parties. -/
theorem read_early (act : u.Active a) (l : κ + Γ.f ≤ #u.O) {D : Finset G.H} (hD : D ⊆ u.O)
    (many : ∀ k i, #u.O < #D + #(u.zone t₀ (bundleAt t₀ u a k i))) {s : G.Sl} (one : ∀ b, u.Active b → ∀ k i, (u.seen b).lay.1.top k i = s)
    {y : G.H → G.Packet} (hy : ∀ j ∈ D, y j = speech A t₀ d t u j) (k i) : readEarly t₀ u a y D k i = d.val .two (.top (u.seen a).name k i) := by
  have me := top_mem h act k i
  have home := ((p.pos _ (u.home .two)).2 _ (mem_filter.1 me).1).1
  obtain ⟨g, dg, val, pt⟩ := top_poly (A := A) (d := d) (t := t) h p l ⟨_, me⟩
  rw [readEarly, Word.lagrange_eq _ _ (Word.apart _ _) (dg.trans_le (Nat.cast_le.2 ?_)) ?_, val _ home]
  · exact coord_top h p act k i
  · have := many k i
    have := pred_card_le_card_erase (s := u.zone t₀ (bundleAt t₀ u a k i)) (a := u.home .two (topAt a k i))
    rw [card_disjSum]; omega
  · rintro (s' | j) hs
    · obtain ⟨ne, hs⟩ := mem_erase.1 (inl_mem_disjSum.1 hs)
      refine ((val s' hs).trans (sum_eq_zero fun ⟨b, x⟩ hy => (ne ?_).elim)).symm
      obtain ⟨hy, e⟩ := mem_filter.1 hy
      obtain ⟨b', k', i', rfl⟩ := place_top h hy
      exact e.symm.trans ((one b b' k' i').trans (one a act k i).symm)
    · exact (congrFun₂ (hy j (inr_mem_disjSum.1 hs)) _ _).trans (pt j (hD (inr_mem_disjSum.1 hs)))
end Top

/-- **Control: one slot more for Top.** Take a valid engine, let its bundles have `T - 2f + 1` slots among `T` online parties, and let all bits of
`w₁` stand in one slot. Then the messages of Top from `2f` online parties, corrupt ones among them, give the bits, whatever the streams are.
Such bundles need `T ≤ 3f`, since there are `f + 1` slots. -/
theorem wider_top_early (V : G.Valid) (f : 0 < Γ.f) {u : (wider G).Sight} (h : u.step t₀ = .top) (act : u.Active a) (fit : 2 * Γ.f < #u.O)
    (full : ∀ k i, #(u.zone t₀ (bundleAt t₀ u a k i)) = #u.O - 2 * Γ.f + 1) {s : G.Sl}
    (one : ∀ b, u.Active b → ∀ k i, (u.seen b).lay.1.top k i = s) {D : Finset G.H} (hD : D ⊆ u.O) (two : #D = 2 * Γ.f)
    (A : Mat) (d : Dealt (wider G)) (t : (wider G).Streams) (k i) :
    readEarly t₀ u a (speech A t₀ d t u) D k i = d.val .two (.top (u.seen a).name k i) :=
  read_early h (bundled_wider V _) act (by omega) hD (fun k i => by rw [full]; omega) one (fun _ _ => rfl) k i

/-- The streams that hold `r n` at the words of each bundle `n` of one ring, and zeros elsewhere. -/
def atWords (c : Rg) (r : Fin G.room → Sets G.H Γ.f → Coeffs G.H (G.P c)) : G.Streams :=
  ⟨0, 0, fun _ _ => Pi.single c fun | .packed n => r n | _ => 0, 0, 0, 0⟩
theorem mask_atWords (d : Dealt G) (hid known : G.Streams) (c r l) :
    (d.own ((shift (atWords c r) hid).mix known) l).mask = (d.own (hid.mix known) l).mask := by
  simp [Dealt.own, store, Streams.mix, shift, atWords]
/-- **Contrast.** On an engine that fits, take `2f + 1` or more online parties and a set `E` of honest ones that number at most `2f` with the
corrupt online parties. Their messages at all bundles of a ring are uniform and independent over the hidden streams, whatever the values are. -/
theorem early_uniform (F : G.Fits) (fit : 2 * Γ.f < #u.O) {E : Finset G.H} (hE : E ⊆ u.O \ G.corrupt) (few : #E + #(G.corrupt ∩ u.O) ≤ 2 * Γ.f)
    (A : Mat) (d : Dealt G) (known : G.Streams) (c : Rg) :
    (unif G.Streams).map (fun hid (y : {n // u.Sends t₀ (.packed n : G.Elem c)} × E) => speech A t₀ d (hid.mix known) u y.2 c (.packed y.1)) =
      unif ({n // u.Sends t₀ (.packed n : G.Elem c)} × E → G.P c) := by
  have po := F.engine.pos c (#u.O - 2 * Γ.f) (u.among t₀ c (Packs c)) (u.home c) (Nat.sub_pos_of_lt fit)
  have homes (n) : ∀ y ∈ u.places t₀ (.packed n : G.Elem c), u.home c y ∈ u.zone t₀ (.packed n : G.Elem c) := fun y hy => by
    obtain ⟨k, rfl⟩ := mem_filter.1 hy
    exact (po.2 y k).1
  have hides := (allHide G.H Γ.f G.corrupt ((card_le_card F.corrupt).trans G.plus.2.le)
    (by rw [Fintype.card_fin, F.profile.holders]; omega)).1
  have reach (n) (y : G.H → G.P c) : ∃ r, ∀ l ∈ E, word (G.slots c) u.O (u.zone t₀ (.packed n : G.Elem c)) (only (holding Γ.f G.corrupt) r) l = y l := by
    have : #(u.zone t₀ (.packed n : G.Elem c)) ≤ #u.O - 2 * Γ.f := po.1 n
    refine Word.reach _ hides (by omega) (by convert hE) ?_ y
    unfold RobustTools.room
    exact (show #E ≤ #u.O - #(u.zone t₀ (.packed n : G.Elem c)) - #(G.corrupt ∩ u.O) by omega).trans_eq (by congr!)
  choose r hr using reach
  refine unif_of_shift _ (fun y => shift (atWords c fun n => r n fun l => if k : _ ∧ l ∈ E then y (⟨n, k.1⟩, ⟨l, k.2⟩) else 0)) fun y hid => ?_
  funext ⟨⟨n, q⟩, l, hl⟩
  rw [Pi.add_apply, speech_packed q (homes n), speech_packed q (homes n), add_assoc]
  refine congrArg₂ (· + ·) (sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun z _ => ?_)) ?_
  · exact congrArg (fun φ : Bool → (c : Rg) → Place Γ.σ c → G.Sl → G.P c => _ * φ u.full c z.2 s)
      (part_congr A (u.seen z.1) rfl (mask_atWords d hid known c _ l))
  · have e := (hr n (fun l => if k : u.Sends t₀ (.packed n : G.Elem c) ∧ l ∈ E then y (⟨n, k.1⟩, ⟨l, k.2⟩) else 0) l hl).trans (dif_pos ⟨q, hl⟩)
    refine Eq.trans ?_ ((Word.word_add ..).trans (congrArg _ e))
    refine congrArg (word _ _ _ · l) (funext fun U => ?_)
    by_cases k : G.corrupt ⊆ U.1 <;> simp [Streams.mix, shift, atWords, only, holding, k]
end ExactSeeds.Robust.Witness.Controls
