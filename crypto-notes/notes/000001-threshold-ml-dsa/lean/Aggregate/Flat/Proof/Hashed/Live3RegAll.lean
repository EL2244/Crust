import Aggregate.Flat.Proof.Hashed.Live3RegOpen
import Aggregate.Registered.Proof.Complete
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.WordReading

/-! # Survival run by run for the whole check of the registered form -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Complete Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Flat Aggregate.Hashed
open Aggregate.Flat3 (Plan SurvQ nine five sq_after δQ)
open Aggregate.Iop.Fields (K)
open Aggregate.Circuit.Compact (W)

variable {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)]
/-- **The runs of the registered form.** For valid signatures in filled slots and their digest, tree 0 holds the
registered rows, and some prover passes each run of the whole check, with commitments by rows, with chance at least
`oddsQ` of its grinding value. -/
def RunsAt : Prop := ∀ T (x : Claim) sig z, x.Signed sig → x.Filled T sig z → x.Sums T z →
  ∀ y ∈ c.systems.lookup (byte c x).val, let P := pubOf y #x.signers x.index x.ct
    ∃ rw : ℕ → ℕ → List Word, rw 0 = (x.listed T).leaf x.n ∧ (∀ r, (rw 1 r).length = (trees c y.1 P).width 1) ∧
      SurvQ (F := frame c) (trees c y.1 P) (fun _ => True) (listing c y.1 P (MessageClaim.sw x.message)) rw
        ((frontGrinds c y.1 P ++ backGrinds c y.1 P).map oddsQ)

namespace Live3

theorem sv_length {S : Type} {R : S → Prop} : ∀ {p : Prot S} {ks : List ℚ} {m : ℕ}, SurvBy R ks p → Iop.Rounds p m →
    (∀ x ∈ ks, 0 < x) → ks.length = m
  | .done none, _, _, h, _, _ => h.elim
  | .done (some _), _, _, h, hr, _ => by rw [h.1]; exact Eq.symm hr
  | .send _ _, _, _, ⟨x, h⟩, hr, hp => sv_length h (hr x) hp
  | .chal _ _ _, [], _, h, _, _ => h.elim
  | .chal _ μ k, x :: ks, m, h, hr, hp => by
    obtain ⟨c, hc⟩ : {c | SurvBy R ks (k c)}.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => by
      have : ENNReal.ofReal x ≤ Pr μ {c | SurvBy R ks (k c)} := h
      rw [e, Pr, MeasureTheory.measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
      exact this.not_gt (by exact_mod_cast hp x List.mem_cons_self)
    have := sv_length hc (hr.2 c) fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have := hr.1
    rw [List.length_cons]; omega

/-- The row of a table as words. -/
def wordRow (n m : ℕ) (a : Tab K) (x : ℕ) : List Word := List.ofFn fun j : Fin m => toWord (enc n (a j) (cm x))
theorem commits_wordRow (g : Inner.Group) (m : ℕ) (a : Tab K) :
    Commits cm g (range m) a fun r j => Fields.word ((wordRow g.logMsg m a r).getD j 0) := fun r _ j hj => by
  have hj := mem_range.1 hj
  beta_reduce
  rw [wordRow, List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
  exact word_toWord _

variable {c} [CharP E 2] {y : Sys} {P : Pub}

/-- What the classes meet beside their lines: each nonce has bits, each tree is read, and the first level leaves out
columns above both tables alone. -/
def Ready (c : Coins E) (y : Sys) : Prop :=
  (y.gr ≠ 0 ∧ y.gr ≤ 26) ∧ (y.top - c.less ≠ 0 ∧ y.top - c.less ≤ 26) ∧ 0 < y.tq ∧ (∀ g ∈ y.pow, g ≠ 0) ∧
    (∀ d ∈ y.treeCodes, 0 < d.queries) ∧
    ∀ lv ∈ y.levels.head?, y.width 1 0 3 * 2 ^ (y.first.n + 1 - lv.fold) = 2 ^ y.first.n + 2 ^ y.second.n

theorem ones : ∀ k : ℕ, List.Forall₂ (· ≤ ·) (List.replicate k δQ) (List.replicate k 1)
  | 0 => .nil
  | k + 1 => .cons (by norm_num) (ones k)

omit [CharP E 2] [Fact (c.hw ≤ 8)] in
attribute [local irreducible] Pub.first Pub.True in
theorem early_sv (ok : P.Ok) (g1 : c.g₂ ≤ 26) {L : Keys} {z : ℕ → ℕ → W} (hw : P.Holds L z) (spare : ∀ j, P.s ≤ j → Spare (z j)) :
    SurvBy (fun x => Sampled P.n (point x.1) x.2.1 z ∧ P.True nine five L z x.2.2)
      (δQ :: oddsQ c.g₂ :: List.replicate (WordReading.rounds (early c P) - 2) δQ)
      (draw (Fin (P.n + 13) → E) fun p₁ => .send E fun v₁ => (P.first nine five c.nonce).map fun o => (p₁, v₁, o)) := by
  have first := first_sv nine_ok five_ok rfl nine_onto five_onto ok (g := c.nonce) (fun g hg => by
    unfold Coins.nonce at hg; split at hg <;> cases hg; exact g1) hw fun j hj u => by
      have z0 (π : ℕ) (hπ : 100 ≤ π) : Decode.plane (Decode.blk (z j)) π u = 0 := by
        rw [Decode.plane, Decode.blk, spare j hj _ (by omega)]; simp [Circuit.Compact.bit]
      have b (π k : ℕ) (hπ : 100 ≤ π) : Decode.bits (Decode.blk (z j)) π k u = 0 :=
        sum_eq_zero fun e _ => by rw [z0 _ (by omega), mul_zero]
      exact ⟨fun k _ => by rw [Decode.yv, z0, z0, z0, z0, b, b] <;> omega, b _ _ (by omega)⟩
  generalize hk : List.replicate P.n (1 : ℚ) ++ _ = ks at first
  have k1 : ∀ x ∈ ks, x = 1 := by subst hk; simp +contextual [or_imp]
  choose v hv using fun p : ℕ → E => (⟨_, by unfold Sampled; rfl⟩ : ∃ v, Sampled P.n p v z)
  have all := sv_draw (C := Fin (P.n + 13) → E) (x := 1) (ks := passing c.nonce :: ks)
    (R := fun x => Sampled P.n (point x.1) x.2.1 z ∧ P.True nine five L z x.2.2)
    (k := fun p₁ => .send E fun v₁ => (P.first nine five c.nonce).map fun o => (p₁, v₁, o)) le_rfl fun p₁ =>
    sv_send (v (point p₁)) (sv_map (fun o ho => ⟨hv _, ho⟩) first)
  have od : 0 < oddsQ c.g₂ ∧ oddsQ c.g₂ ≤ passing c.nonce := by
    unfold oddsQ Coins.nonce
    split_ifs
    exacts [⟨by norm_num, by norm_num [passing]⟩, ⟨(by norm_num : (0 : ℚ) < _).trans (slim_pass g1), le_rfl⟩]
  have len := sv_length all (follows_rounds follows_early) (by
    simp only [List.forall_mem_cons]
    exact ⟨one_pos, od.1.trans_le od.2, fun x hx => k1 x hx ▸ one_pos⟩)
  refine sv_mono (fun _ h => h) (.cons (by norm_num) (.cons od.2 ?_)) all
  rw [← len, List.eq_replicate_iff.2 ⟨rfl, k1⟩, List.length_cons, List.length_cons, List.length_replicate]
  exact ones _

theorem back_sq (h : c.Ok) (hy : y ∈ c.classes) (hQ : δQ ≤ 1 - 3 / (Fintype.card E : ℚ)) (hd : 0 < c.d) (hz : c.limbs 0 = 0)
    (hp : ∀ g ∈ y.pow, g ≠ 0) (hq : ∀ d ∈ y.treeCodes, 0 < d.queries)
    (hm : ∀ lv ∈ y.levels.head?, y.width 1 0 3 * 2 ^ (y.first.n + 1 - lv.fold) = 2 ^ y.first.n + 2 ^ y.second.n)
    (en : P.n = y.n) (hs : P.slots ≤ 2 ^ y.n) {w} {L : Keys} {a b : Tab K} {rw : ℕ → ℕ → List Word}
    (hw : Witness c P L w (y.slot a)) (spare : ∀ j, P.s ≤ j → Spare (y.slot a j))
    (on : On y.t₁.group (range (y.cols P.slots)) a) (ne : a ≠ 0) (on' : On y.t₂.group (range (2 ^ y.t₂.kappa)) b)
    (com : Commits cm y.t₁.group (range (y.cols P.slots)) a fun r j => Fields.word ((rw 1 r).getD j 0))
    (com' : Commits cm y.t₂.group (range (2 ^ y.t₂.kappa)) b fun r j => Fields.word ((rw 2 r).getD j 0))
    {x : Carried E} (c₀ : OnBlock y.n x.link.1 (y.slot a)) (c₁ : Sampled y.n x.p₁ x.v₁ (y.slot a))
    (c₂ : y.Sampled₂ x.p₂ x.v₂ (y.entry b)) (c₃ : x.link.2.1.Holds (y.n + 6) (y.entry b))
    (c₄ : x.link.2.2.Holds (y.n + 6) (y.entry b)) :
    SurvQ (F := frame c) (trees c y P) (fun _ => True) (back c y P w x) rw
      (List.replicate (WordReading.rounds (booleanSteps y.n c.el c.list)) δQ ++ y.openGrinds.map oddsQ) := by
  obtain ⟨-, y1, y2, -⟩ := h.2 y hy
  rw [back, en]
  refine sq_after (F := frame c) (R' := fun o => o.Holds β y.t₁.group a) (fun o ho =>
    open_sq h hQ hd hz hy hp hq hm hs _ (fun i hi => if_neg (by omega)) on ne on' com com' ho c₂ c₃ c₄)
    (boolean_sv (by norm_num) (by norm_num) (elemOf_uniform _) (listOf_onto _) y.lo _ _ _ _ h.1
      ((Nat.le_add_right _ _).trans hs) (fun _ _ e => if_neg e.not_gt) c₀ c₁ (fun j _ => ?_)
      fun zo q => (y.holds_iff y1 y2 a zo q _).2 rfl)
  by_cases hj : j < P.s
  · exact hw.2 j hj
  · rw [show (bool8 c.Y P.s w).inSlot j = Each.remap Each.eachCirc (fun _ _ => 0) fun _ => 0 by
      simp [Bool8.inSlot, bool8, hj]]
    exact spare_each (spare j (not_lt.1 hj))

attribute [local irreducible] Pub.second Pub.first Rows.trees back Pub.True Sampled Sys.Sampled₂ OnBlock OnEntries.Holds in
theorem whole_sq (h : c.Ok) (hy : y ∈ c.classes) (hP : Fits y P) (hQ : δQ ≤ 1 - 3 / (Fintype.card E : ℚ)) (hd : 0 < c.d)
    (hz : c.limbs 0 = 0) (g1 : c.g₂ ≤ 26) (hr : Ready c y) {w} {L : Keys} {a : Tab K} {rw : ℕ → ℕ → List Word}
    (hw : Witness c P L w (y.slot a)) (spare : ∀ j, P.s ≤ j → Spare (y.slot a j))
    (on : On y.t₁.group (range (y.cols P.slots)) a) (ne : a ≠ 0) (tL : L.Tree P.n fun x j => ((rw 0 x).getD j 0).val)
    (com : Commits cm y.t₁.group (range (y.cols P.slots)) a fun r j => Fields.word ((rw 1 r).getD j 0)) :
    SurvQ (F := frame c) (trees c y P) (fun _ => True) (listing c y P w) rw
      ((frontGrinds c y P).map oddsQ ++ (backGrinds c y P).map oddsQ) := by
  obtain ⟨g2, g3, tq0, hp, hq, hm⟩ := hr
  obtain ⟨ok, en, er, et, eq⟩ := hP
  have hs : P.slots ≤ 2 ^ y.n := en ▸ ok.2.2.1
  obtain ⟨n, r, top, tq, s, rd, posn, shown⟩ := P
  obtain rfl : n = y.n := en
  obtain rfl : r = y.r := er
  obtain rfl : top = y.top := et
  obtain rfl : tq = y.tq := eq
  set P : Pub := ⟨y.n, y.r, y.top, y.tq, s, rd, posn, shown⟩
  obtain ⟨-, -, -, y3, -⟩ := h.2 y hy
  have sz : y.r + (P.e - 4) - 2 = y.n ∧ y.r + (P.e - 4) + 4 = y.n + 6 := by
    have := ok.1
    simp only [P, Pub.e, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this ⊢
    omega
  have q0 : oddsQ 0 = δQ := if_pos rfl
  have d0 : (0 : ℚ) ≤ δQ := by norm_num
  have d1 : δQ < 1 := by norm_num
  have card : (0 : ℚ) < 1 / Fintype.card E := by have := Fintype.card_pos (α := E); positivity
  rw [whole_eq, show (frontGrinds c y P).map oddsQ ++ (backGrinds c y P).map oddsQ =
      (δQ :: oddsQ c.g₂ :: List.replicate (WordReading.rounds (early c P) - 2) δQ) ++ ([δQ, Iop.pass y.gr] ++
      ((List.replicate (y.n + 6) δQ ++ Iop.pass (y.top - c.less) ::
        List.replicate (WordReading.rounds (treeSteps c.el y.r (P.e - 4)) - 1) δQ) ++
      (List.replicate (WordReading.rounds (booleanSteps y.n c.el c.list)) δQ ++ y.openGrinds.map oddsQ))) by
    simp only [frontGrinds, backGrinds, List.map_append, List.map_cons, List.map_replicate, q0, List.append_assoc,
      List.cons_append, List.nil_append, show oddsQ y.gr = Iop.pass y.gr from if_neg g2.1,
      show oddsQ (P.top - c.less) = Iop.pass (y.top - c.less) from if_neg g3.1]
    rfl]
  refine sq_after (F := frame c) (R' := fun x => Sampled P.n (point x.1) x.2.1 (y.slot a) ∧ P.True nine five L (y.slot a) x.2.2)
    (fun x hx => ?_) (early_sv (P := P) (z := y.slot a) ok g1 hw.1 spare)
  obtain ⟨p₁, v₁, o⟩ := x
  obtain ⟨hv, ho⟩ : Sampled y.n (point p₁) v₁ (y.slot a) ∧ P.True nine five L (y.slot a) o := hx
  obtain ⟨cc, hcc⟩ := second_sv' (L := L) (z := y.slot a) nine_ok five_ok rfl rfl nine_pow five_pow nine_onto five_onto ok o
  have k2 : y.t₂.kappa = 3 + (y.n + 6 - y.second.n) := by show y.n + 9 - y.second.n = _; omega
  have p0 : 0 < 2 ^ y.second.n := by positivity
  let b : Tab K := fun col k => if col < 2 ^ y.t₂.kappa ∧ k < 2 ^ y.second.n then
    Fields.word (cc (k + 2 ^ y.second.n * (col / 8)) (col % 8)).toNat else 0
  have eb (x) (hx : x ∈ range (2 ^ (y.n + 6))) (i) (hi : i ∈ range 8) : y.entry b x i = cc x i := by
    have hi := mem_range.1 hi
    have : x / 2 ^ y.second.n < 2 ^ (y.n + 6 - y.second.n) :=
      Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' y3]; exact mem_range.1 hx)
    rw [Sys.entry]
    simp only [b]
    rw [if_pos ⟨by rw [k2, pow_add]; omega, Nat.mod_lt _ p0⟩, show (i + 8 * (x / 2 ^ y.second.n)) / 8 = x / 2 ^ y.second.n by omega,
      show (i + 8 * (x / 2 ^ y.second.n)) % 8 = i by omega, Nat.mod_add_div]
    exact BoolProof.ofNat_wordNat _
  have held (k : OnEntries E) (e : k.Holds (y.r + (P.e - 4) + 4) cc) : k.Holds (y.n + 6) (y.entry b) := by
    rw [sz.2] at e
    unfold OnEntries.Holds at e ⊢
    exact (sum_congr rfl fun x hx => sum_congr rfl fun i hi => by rw [eb x hx i hi]).trans e
  refine ⟨wordRow y.t₂.group.logMsg (2 ^ y.t₂.kappa) b, fun _ => List.length_ofFn, fun _ => ?_⟩
  set rw' := Function.update rw 2 (wordRow y.t₂.group.logMsg (2 ^ y.t₂.kappa) b)
  have w0 : rw' 0 = rw 0 := Function.update_of_ne (by norm_num) _ _
  have w1 : rw' 1 = rw 1 := Function.update_of_ne (by norm_num) _ _
  have w2 : rw' 2 = wordRow y.t₂.group.logMsg (2 ^ y.t₂.kappa) b := Function.update_self _ _ _
  choose v₂ hv₂ using fun p : ℕ → E => (⟨_, by unfold Sys.Sampled₂; rfl⟩ : ∃ v, y.Sampled₂ p v (y.entry b))
  refine sq_after (F := frame c) (R' := fun x => y.Sampled₂ (point x.1) x.2.1 (y.entry b)) (fun x hx => ?_)
    (sv_draw d1.le fun p₂ => sv_send (v₂ (point p₂)) (sv_ground (by omega) fun _ => sv_ret (hv₂ _)))
  refine ⟨tq0, ?_⟩
  rw [w0]
  have late : SurvBy (fun l : Link E × OnEntries E × OnEntries E => OnBlock (y.r + (P.e - 4) - 2) l.1 (y.slot a) ∧
      l.2.1.Holds (y.r + (P.e - 4) + 4) cc ∧ l.2.2.Holds (y.r + (P.e - 4) + 4) cc)
      (List.replicate (y.n + 6) δQ ++ Iop.pass (y.top - c.less) :: List.replicate (WordReading.rounds (treeSteps c.el y.r (P.e - 4)) - 1) δQ)
      ((P.second nine five o x.2.2 fun i j => ((rw 0 (position (x.2.2.1 i))).getD j 0).val).bind fun u =>
        (P.rows nine five u).trees (y.top - c.less)) :=
    sv_bind (fun u hu => trees_sv (o := P.rows nine five u) d0 d1 c.el (elemOf_uniform _) (rows_ok nine_ok five_ok ok u) g3.2
      (by rw [div_eq_mul_one_div] at hQ; linarith) hu.2)
      (sv_mono (fun _ h => h) (by rw [List.append_nil]; exact ones _) (hcc _ tL ho x.2.2))
  refine sq_after (F := frame c) (fun l hl => ?_) late
  exact back_sq h hy hQ hd hz hp hq hm rfl hs hw spare on ne
    (fun col k e => if_neg fun g => e.elim (· (mem_range.2 g.1)) (·.not_gt g.2)) (w1 ▸ com) (w2 ▸ commits_wordRow _ _ b)
    (sz.1 ▸ hl.1) hv hx (held _ hl.2.1) (held _ hl.2.2)

theorem runsAt (hc : Good c) (hQ : δQ ≤ 1 - 3 / (Fintype.card E : ℚ)) (hd : 0 < c.d) (hz : c.limbs 0 = 0) (g1 : c.g₂ ≤ 26)
    (hr : ∀ y ∈ c.classes, Ready c y)
    (hb : ∀ n ∈ [6, 8, 10, 12, 14], ∀ r : Bool, (c.systems.lookup ((c.byte + n + if r then 0 else 32) % 256)).isSome) :
    RunsAt c := fun T x _ _ hx hf hs y hy => by
  obtain ⟨y', hy', m, n1, fit, a, -, wit, spare, on, ne⟩ := tabled (ct := x.ct) hc hb hx.1 hf hs
  obtain rfl : y = y' := Option.some.inj ((Option.mem_def.1 hy).symm.trans hy')
  refine ⟨fun i => if i = 0 then (x.listed T).leaf x.n else wordRow y.1.t₁.group.logMsg _ a, rfl,
    fun _ => List.length_ofFn, List.map_append ▸ whole_sq hc.ok m fit hQ hd hz g1 (hr _ m) wit spare on ne ?_
      (commits_wordRow _ _ a)⟩
  show Keys.Tree _ y.1.n _
  rw [n1]; exact tree_of_leaf _ _ fun _ _ _ => rfl
end Live3

theorem runs : RunsAt three ∧ RunsAt one :=
  ⟨Live3.runsAt three_good Flat3.δQ_le (by decide) Reader.Wit.e4_zero (by decide) (by unfold Live3.Ready; decide +kernel)
      (by decide +kernel),
    Live3.runsAt one_good (by rw [card3]; norm_num) (by decide) (by show of3 0 = 0; simp [of3, Fields.word]) (by decide)
      (by unfold Live3.Ready; decide +kernel) (by decide +kernel)⟩

end Aggregate.Registered
