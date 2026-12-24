import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.WalkPlays
import Aggregate.Trees.Proof.CoreArith
import Aggregate.Trees.Statement.Core
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Keccak

/-! # The Keccak layers in a circuit: the rows force the listing -/

open Finset hiding val
namespace Aggregate.Tree.Core
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths
open Aggregate.Iop.Fidelity.Walk hiding rounds
open Aggregate.Iop.Fields (K E4)
open Aggregate.More

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K} {α β S : Type}

theorem Plays.last {p : M R α} {Φ : α → Prop} {s : S} {pre : Mach K → Prop} {out : α → S → Mach K → Prop}
    (hp : Spec X σ p Φ) (h : σ (stmt 0) = 1 → ∀ a m, pre m → Φ a → out a s m) :
    Plays X σ (Transcript.lift p) (ret s) [] pre out :=
  monoT (liftT hp) fun e m a _ x hm => ⟨s, x.2 ▸ .ret _ _, x.2 ▸ h e a m hm x.1⟩

theorem Plays.loop {f : α → ℕ → T R α} {t : ℕ → Prot S} {g : ℕ → S → Prot S} {st : ℕ → List (Step K)}
    (I : ℕ → α → S → Prop) {a : α} {s₀ : S} {P : Prop} {n : ℕ} (t0 : t 0 = ret s₀) (ts : ∀ k, t (k + 1) = (t k).bind (g k))
    (h0 : σ (stmt 0) = 1 → P → I 0 a s₀)
    (h : ∀ k < n, ∀ b s, Plays X σ (f b k) (g k s) (st k) (fun _ => I k b s) fun c s' _ => I (k + 1) c s') :
    Plays X σ (eachFoldT X.O (List.range n) a f) (t n) ((List.range n).flatMap st) (fun _ => P)
      fun c s _ => P ∧ I n c s := by
  have turn : ∀ k < n, ∀ b, SpecT X σ (do Transcript.lift (flush X.O); f b k) fun m c m' =>
      ∀ s, I k b s → ∃ s', Runs X (g k s) (st k) m s' m' ∧ I (k + 1) c s' := fun k hk b =>
    monoT (bindT (liftT spec_flush) (Ψ := fun _ m c m' => ∀ s, I k b s → ∃ s', Runs X (g k s) (st k) m s' m' ∧
      I (k + 1) c s') fun _ u z y => ⟨(h k hk b s₀ u z y).1, fun s => (h k hk b s u z y).2⟩)
      fun _ _ _ _ ⟨_, _, x, y⟩ => x.2 ▸ y
  have all : ∀ l j, j + l ≤ n → ∀ b, SpecT X σ (turnsT (fun a i => do Transcript.lift (flush X.O); f a i) (List.range' j l) b)
      fun m c m' => ∀ m₀ s, Runs X (t j) ((List.range j).flatMap st) m₀ s m → I j b s →
        ∃ s', Runs X (t (j + l)) ((List.range (j + l)).flatMap st) m₀ s' m' ∧ I (j + l) c s' := by
    intro l
    induction l with
    | zero => exact fun j _ b => monoT (pureT b) fun _ _ _ _ x m₀ s r i => ⟨s, x.2 ▸ r, x.1 ▸ i⟩
    | succ l ih =>
      refine fun j hj b => monoT (bindT (turn j (by omega) b) (ih (j + 1) (by omega))) ?_
      rintro - m c m' ⟨d, m₁, h1, h2⟩ m₀ s r i
      obtain ⟨s', r', i'⟩ := h1 s i
      rw [← add_assoc, add_right_comm]
      refine h2 m₀ s' ?_ i'
      rw [ts, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact r.bind r'
  rw [List.range_eq_range' (n := n)]
  refine monoT (bindT (all n 0 (by omega) a) fun r => bindT (liftT spec_flush) fun _ => pureT r) ?_
  rintro e m c m' ⟨_, _, h1, _, _, ⟨-, rfl⟩, rfl, rfl⟩ hP
  obtain ⟨s, r, i⟩ := h1 m s₀ (t0 ▸ .ret _ _) (h0 e hP)
  rw [zero_add] at r i
  exact ⟨s, List.range_eq_range' ▸ r, hP, i⟩

/-- The forms `d` hold the claim and the coin `o` of a round. -/
def Both (φ : R →ₐ[K] E4) (σ : ℕ → K) (d : Lc R × Lc R) (o : E4 × E4) : Prop := val φ σ d.1 = o.1 ∧ val φ σ d.2 = o.2

theorem plays_cubic (a : Lc R) (c : E4) : Plays X σ (cubic X.O a) (Bare.cubic c) (turn X φ 3 triple)
    (fun _ => val φ σ a = c) fun d o _ => Both φ σ d o :=
  .read Transcript.steps fun m => .draw1 Transcript.steps fun x => Plays.last
    (bindM (V.mulAdd φ _ _ _) fun _ => bindM (V.mulAdd φ _ _ _) fun _ => bindM (V.mulAdd φ _ _ _) fun _ => pureM _) (by
      rintro - _ - ⟨rfl, -⟩ ⟨t, ht, u, hu, c, hc, rfl⟩
      refine ⟨?_, rfl⟩
      simp only [hc, hu, ht, V.val_add, val_nth, triple, ← V.vals_eq_pv]; ring)

theorem plays_column (a : Lc R) (c : E4) : Plays X σ (column X.O a) (Bare.column c) (turn X φ 2 pair)
    (fun _ => val φ σ a = c) fun d o _ => Both φ σ d o :=
  .read Transcript.steps fun m => .draw1 Transcript.steps fun x => Plays.last
    (bindM (V.mulAdd φ _ _ _) fun _ => bindM (V.mulAdd φ _ _ _) fun _ => pureM _) (by
      rintro - _ - ⟨rfl, -⟩ ⟨t, ht, c, hc, rfl⟩
      refine ⟨?_, rfl⟩
      simp only [hc, ht, V.val_add, val_nth, pair, ← V.vals_eq_pv]; ring)

theorem plays_eqRound {n : ℕ} (hn : n = 2 ∨ n = 3) (e a : Lc R) (o c : E4) :
    Plays X σ (eqRound X.O n e a) (Bare.eqRound n o c) (turn X φ n (vec n))
      (fun _ => val φ σ e = o ∧ val φ σ a = c) fun d o _ => Both φ σ d o :=
  .read Transcript.steps fun h => .draw1 Transcript.steps fun x => Plays.last
    (bindM (spec_turns_val (val φ σ) (fun t a => val φ σ x * t + val φ σ a) _ _ _ fun _ _ _ => V.mulAdd φ _ _ _) fun _ =>
      bindM (spec_dotAdd φ _ _ _) fun _ => pureM _) (by
      rintro - _ - ⟨⟨rfl, rfl⟩, hl⟩ ⟨t, ht, c, hc, rfl⟩
      refine ⟨?_, rfl⟩
      rcases hn with rfl | rfl
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
        simp [hc, ht, sum_range_succ, Fin.sum_univ_two, vec, ← V.vals_eq_pv]; ring
      · obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 hl
        simp [hc, ht, sum_range_succ, Fin.sum_univ_three, vec, ← V.vals_eq_pv]; ring)

/-- The forms `s` hold the claim and the first `k` coins. -/
def Upto (φ : R →ₐ[K] E4) (σ : ℕ → K) (k : ℕ) (s : Lc R × List (Lc R)) (o : E4 × (ℕ → E4)) : Prop :=
  val φ σ s.1 = o.1 ∧ vals φ σ s.2 = o.2 ∧ s.2.length = k

theorem Upto.snoc {k s o d c} (h : Upto φ σ k s o) (b : Both φ σ d c) :
    Upto φ σ (k + 1) (d.1, s.2 ++ [d.2]) (c.1, Function.update o.2 k c.2) :=
  ⟨b.1, by rw [vals_snoc, h.2.1, h.2.2, b.2], by simp [h.2.2]⟩

theorem plays_rounds {f : ℕ → Lc R → T R (Lc R × Lc R)} {round : ℕ → E4 → Prot (E4 × E4)} {st} {P : Prop} {n : ℕ}
    (h : ∀ k < n, ∀ a c, Plays X σ (f k a) (round k c) (st k) (fun _ => P ∧ val φ σ a = c) fun d o _ => Both φ σ d o)
    (a : Lc R) (c : E4) : Plays X σ (rounds X.O f a n) (Keccak.rounds round c n) ((List.range n).flatMap st)
      (fun _ => P ∧ val φ σ a = c) fun s o _ => P ∧ Upto φ σ n s o :=
  (Plays.loop (fun k s o => P ∧ Upto φ σ k s o) rfl (fun _ => rfl)
    (fun _ h => ⟨h.1, h.2, funext fun _ => V.vals_nil φ _, rfl⟩) fun k hk b s =>
      (Plays.bind (ts := []) (mid := fun d o _ => (P ∧ Upto φ σ k b s) ∧ Both φ σ d o)
        ((h k hk b.1 s.1).mono (fun _ _ h => ⟨h.1, h.2.1⟩) fun _ _ _ _ _ h h' => ⟨h, h'⟩)
        fun _ _ => .ret fun _ _ h => ⟨h.1.1, h.1.2.snoc h.2⟩).congr rfl (List.append_nil _)).mono
    (fun _ _ h => h) fun _ _ _ _ _ _ h => h.2

theorem plays_topRounds (k : Kind) (e : Lc R) (t : E4) : Plays X σ (topRounds X.O k e)
    (Keccak.rounds (fun i => Bare.eqRound (degree k.lu k.lf i) (powers t i)) 0 (9 + (k.lu + 1 + k.lf)))
    ((List.range (9 + (k.lu + 1 + k.lf))).flatMap fun i => turn X φ (degree k.lu k.lf i) (vec (degree k.lu k.lf i)))
    (fun _ => val φ σ e = t) fun s o _ => Upto φ σ (9 + (k.lu + 1 + k.lf)) s.1 o := by
  unfold topRounds
  generalize 9 + (k.lu + 1 + k.lf) = n
  exact (Plays.loop (t := Keccak.rounds (fun i => Bare.eqRound (degree k.lu k.lf i) (powers t i)) 0)
    (fun i (s : (Lc R × List (Lc R)) × Lc R) o => Upto φ σ i s.1 o ∧ val φ σ s.2 = powers t i) rfl (fun _ => rfl)
    (fun _ h => ⟨⟨V.val_nil φ, funext fun _ => V.vals_nil φ _, rfl⟩, by simpa [powers] using h⟩) fun i _ b s =>
      (Plays.bind (ts := []) (mid := fun d o _ => (Upto φ σ i b.1 s ∧ val φ σ b.2 = powers t i) ∧ Both φ σ d o)
        ((plays_eqRound (by unfold degree; split_ifs <;> simp) _ _ _ _).mono (fun _ _ h => ⟨h.2, h.1.1⟩)
          fun _ _ _ _ _ h h' => ⟨h, h'⟩)
        fun _ _ => .lift (V.sq φ _) fun _ => .ret fun _ _ h => ⟨h.1.1.1.snoc h.1.2, by
          rw [h.2, h.1.1.2, powers, powers, ← pow_mul, ← pow_succ]⟩).congr rfl (List.append_nil _)).mono
    (fun _ _ h => h) fun _ _ _ _ _ _ h => h.2.1

theorem spec_closed (a : Lc R) (w b ep : List (Lc R)) : Spec X σ (closed X.O a w b ep) fun c =>
    ∀ η W, TabV φ σ w 5 W → TabV φ σ ep 5 (fun i => η ^ (i + 1)) → b.length = 5 →
      let B := vec 5 (vals φ σ b)
      val φ σ c = val φ σ a + ∑ x : Fin 5, W x * (B x + B (x + 2) + B (x + 1) * B (x + 2)) +
        ∑ x : Fin 5, η ^ (x.1 + 1) * B x := by
  refine (V.seqTab φ 5 _ (fun x => vals φ σ b ((x + 1) % 5) * vals φ σ b ((x + 2) % 5) +
    (vals φ σ b x + vals φ σ b ((x + 2) % 5))) fun x _ => (V.mulAdd φ _ _ _).mono fun _ _ h => by simpa using h).bind
    fun chi => (spec_dotAdd φ _ _ _).mono fun c _ h hc η W hw he hb => ?_
  simp [h, hw.1, he.1, hc.1, sum_range_succ, V.vals_append, hw.2, he.2, hc.2, Fin.sum_univ_five, vec]
  ring

/-- The five values, the coin and the claim that close a layer. `rest` holds the rows after the planes. -/
theorem plays_close {r : List (Lc R)} {n : ℕ} (hn : n ≤ 8) {rest : _ → M R α} {Φ : _ → α → Prop}
    (h : ∀ x, Spec X σ (rest x) (Φ x))
    {W : Fin 5 → E4} {c : E4} {g : E4 × E4 → S} {P : Prop} {out : α → S → Mach K → Prop}
    (ho : σ (stmt 0) = 1 → P → ∀ b ep ey η a m, b.length = 5 → TabV φ σ ep 5 (fun i => η ^ (i + 1)) →
      TabV φ σ ey n (pl (vals φ σ r)) → Φ (b, ep, ey) a → let B := vec 5 (vals φ σ b)
      out a (g (c + ∑ x, W x * (B x + B (x + 2) + B (x + 1) * B (x + 2)) + ∑ x : Fin 5, η ^ (x.1 + 1) * B x, η)) m) :
    Plays X σ (ending X.O r n >>= fun x => Transcript.lift (rest x)) ((Bare.close W c).bind fun d => ret (g d))
      (turn X φ 5 (vec 5)) (fun _ => P) out := by
  rw [ending]
  simp only [bind_assoc]
  exact .read Transcript.steps fun b => .draw1 Transcript.steps fun e => .lift
    (bindM (spec_powers' φ e e 4) fun _ => bindM (spec_planes φ r hn) fun _ => pureM _) fun x => Plays.last (h x) (by
      rintro h1 a m ⟨⟨hP, hb⟩, ep, he, ey, hy, rfl⟩ ha
      exact ho h1 hP b ep ey _ a m hb (he.congr fun i _ => (pow_succ' _ _).symm) hy ha)

/-- The forms of a layer hold the listing's form, up to the carried words. -/
def Layer.Is (φ : R →ₐ[K] E4) (σ : ℕ → K) (s : Layer R) (f : Form E4) : Prop :=
  val φ σ s.claim = f.claim ∧ TabV φ σ s.ep 5 (fun i => f.η ^ (i + 1)) ∧ (∀ y < 5, vals φ σ s.ey y = pl f.r y) ∧
    vals φ σ s.r = f.r

/-- The numbers of a kind are those of the layout. -/
structure Laid (k : Kind) (ly : Layout) : Prop where
  eq : ly = ⟨k.mu, k.lu, 0, k.nb, k.na, k.mi, k.sl, k.cut⟩
  lf : ly.lf = k.lf
  nb : 0 < k.nb ∧ 0 < k.na ∧ k.nb + k.na < 2 ^ k.lf

theorem under_banks (n k : ℕ) (b : ℕ → E4) : under b (fun i => 1 + b i) k n = ∑ x ∈ Ico 0 n, eqv k b x := by
  rw [← range_eq_Ico]; rfl

theorem spec_topWeights {k : Kind} {ly : Layout} (L : Laid k ly) (a : Lc R) (r ey : List (Lc R)) :
    Spec X σ (topWeights X.O k a r ey) fun w => TabV φ σ ey 8 (pl (vals φ σ r)) →
      TabV φ σ w 5 fun x => topWeight ly (val φ σ a) (vals φ σ r) (Fin.ofNat 5 x) := by
  have two := V.two φ X
  have full (b : ℕ → E4) (i : ℕ) : ∏ j ∈ range i, (1 + b j + b j) = 1 := prod_eq_one fun j _ => by grind
  refine (spec_byBits (fun i => val φ σ (onB k r i)) (fun i => 1 + val φ σ (onB k r i)) (val φ σ) k.nb k.lf
    (fun h i _ => by rw [V.val_compl φ h, full, mul_one]) (fun i _ p => (V.mulAdd φ _ _ _).mono fun _ h e => by
      rw [e, V.val_compl φ h, full]; ring) fun i _ p => (V.mul φ _ _).mono fun _ h e => by rw [e, V.val_compl φ h]).bind
    fun cls => (spec_seq _ (fun s c => val φ σ c = val φ σ (onJ k r) * (val φ σ (cls.getD []) *
      val φ σ (sum X.O ((ey.take 5).drop (4 - s))) + val φ σ (sum X.O ((ey.take 5).drop (2 - s))))) _ fun s _ =>
      (V.mulAdd φ _ _ _).bind fun _ => (V.mul φ _ _).mono fun _ _ h h' => by rw [h, h']).bind fun m =>
    (spec_powers' φ a a 3).bind fun ap => (V.seqTab φ 4 _ _ fun i _ => V.mulAdd φ _ _ _).bind fun w =>
      .pure fun h1 hw hp hm hc hy => ?_
  rcases hm with _ | ⟨m0, _ | ⟨m1, _ | _⟩⟩
  have e : val φ σ (cls.getD []) = ∑ b ∈ banks ly 1, eqv ly.lf (Keccak.onB ly (vals φ σ r)) b := by
    rw [Nat.mod_eq_of_lt (by have := L.nb; omega), under_banks] at hc
    rw [L.lf, L.eq]; cases cls
    · exact (V.val_nil φ).trans hc
    · exact hc
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ : ∃ y0 y1 y2 y3 y4 y5 y6 y7, ey = [y0, y1, y2, y3, y4, y5, y6, y7] := by
    have := hy.1
    match ey, this with
    | [y0, y1, y2, y3, y4, y5, y6, y7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  have j : val φ σ (onJ k r) = Keccak.onJ ly (vals φ σ r) := by rw [L.eq]; rfl
  refine ⟨by simp [hw.1], fun x hx => ?_⟩
  simp only [topWeight, ← e, ← j, ← hy.2 1 (by omega), ← hy.2 2 (by omega), ← hy.2 3 (by omega), ← hy.2 4 (by omega)]
  interval_cases x <;> simp [hw.2, hp.2, V.val_compl φ h1, m0, m1, Fin.ofNat, -mul_eq_mul_left_iff] <;> ring

theorem spec_carried (w ep ey : List (Lc R)) : Spec X σ (carried X.O w ep ey) fun c =>
    let W := vals φ σ w; let Y := vals φ σ ey
    TabV φ σ c.1 25 (fun l => W (l % 5) * Y (l / 5)) ∧ TabV φ σ c.2 24 fun i =>
      (if i < 8 then W 1 + W 4 + vals φ σ ep 1 else if i < 16 then W 0 + W 2 + vals φ σ ep 2 else W 0) * Y (i % 8) := by
  refine spec_scope ((V.seqTab φ 25 _ _ fun _ _ => V.mul φ _ _).bind fun cc => (V.seqRange 24 _ (fun i c => val φ σ c =
    if 16 ≤ i ∧ i % 8 < 5 then vals φ σ cc (5 * (i % 8)) else vals φ σ [add X.O (add X.O (nth w 1) (nth w 4)) (nth ep 1),
      add X.O (add X.O (nth w 0) (nth w 2)) (nth ep 2), nth w 0] (i / 8) * vals φ σ ey (i % 8)) fun i _ => ?_).bind
    fun t => .pure fun _ ht hc => ⟨hc, ht.1, fun i hi => (ht.2 i hi []).trans ?_⟩)
  · split_ifs
    · exact .pure fun _ => rfl
    · exact V.mul φ _ _
  · interval_cases i <;> simp [hc.2]

/-- The words that the top layer carries on columns, from the coefficients of lanes and of AND slots. -/
def colWords (cc ands : ℕ → E4) : List (Carried E4) :=
  ((List.finRange 5).flatMap fun y => (List.finRange 5).flatMap fun x =>
    let l := Keccak.lane x y
    [(0, .inl (24 + l), cc l), (1, .inl (24 + l), cc l)] ++
    (if l < 7 then [(4, .inl (49 + l), cc l), (5, .inl (49 + l), cc l)] else []) ++
    (if 17 ≤ l then [(5, .inl (39 + l), cc l)] else [])) ++
  (List.range 8).flatMap fun y => [(2, .inl y, ands y), (2, .inl (8 + y), ands (8 + y)), (2, .inl (16 + y), ands (16 + y))]

theorem plays_top {k : Kind} {ly : Layout} (L : Laid k ly) : Plays X σ (top X.O k) (Bare.top ly)
    (drawE X φ 2 pair :: (((List.range (9 + ly.fv)).flatMap fun i =>
      turn X φ (degree ly.lu ly.lf i) (vec (degree ly.lu ly.lf i))) ++ turn X φ 5 (vec 5))) (fun _ => True)
    fun t f _ => t.1.Is φ σ f ∧
      f.car = colWords (vals φ σ t.2.1) (vals φ σ t.2.2) ++ Keccak.constants 5 (vals φ σ t.2.1 0) := by
  have e1 : ly.lu = k.lu := by rw [L.eq]
  have e2 : ly.fv = k.lu + 1 + k.lf := by rw [Layout.fv, e1, L.lf]
  rw [Bare.top, e2, e1, L.lf]
  refine .draw Transcript.steps fun p => .bind ((plays_topRounds k _ _).mono (fun _ _ _ => rfl) fun _ _ _ _ _ _ h => h) fun o s =>
    plays_close (le_refl 8) (fun x => bindM (spec_topWeights (φ := φ) L _ _ _) fun w =>
      bindM (spec_closed (φ := φ) _ w _ _) fun _ => bindM (spec_carried (φ := φ) w _ _) fun _ => pureM _) ?_
  rintro - ⟨h1, h2, -⟩ b ep ey η _ - hb he hy ⟨w, hw, c, hc, cc, ⟨hcc, ha⟩, rfl⟩ B
  have hw := hw hy
  rw [h2] at hw hy
  refine ⟨⟨?_, he, fun y h => hy.2 y (by omega), h2⟩, ?_⟩
  · rw [hc η _ hw he hb, h1]
    simp [B, pair, ← V.vals_eq_pv]
  · have na : 0 < ly.na := by rw [L.eq]; exact L.nb.2.1
    have lane (x y : Fin 5) : vals φ σ cc.1 (Keccak.lane x y) = topWeight ly (vals φ σ p 0) s.2 x * pl s.2 y := by
      have := x.2; have := y.2
      rw [hcc.eq _ (by unfold Keccak.lane; omega), show Keccak.lane x y % 5 = x by unfold Keccak.lane; omega,
        show Keccak.lane x y / 5 = y by unfold Keccak.lane; omega, hw.2 _ x.2, hy.2 _ (by omega)]
      simp
    have l0 := lane 0 0
    simp only [topCarried, if_pos na, colWords, lane, pair, ← V.vals_eq_pv]
    congr 2
    · refine List.flatMap_congr fun y h => ?_
      have h := List.mem_range.1 h
      rw [ha.eq y, ha.eq (8 + y), ha.eq (16 + y), if_pos h, if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), Nat.mod_eq_of_lt h, Nat.add_mod_left, Nat.mod_eq_of_lt h,
        show (16 + y) % 8 = y by omega, hy.2 y h]
      simp [hw.2, he.2, Fin.ofNat]
    · exact l0.symm

theorem rho_eq : ∀ x y : Fin 5, rho.getD (x + 5 * y) 0 = RHO x y ∧ (rho.getD (x + 5 * y) 0 + 1) % 64 = (RHO x y + 1 :) ∧
    pi (x + 5 * y) / 5 = (2 * x + 3 * y :) ∧ pi (x + 5 * y) % 5 = y ∧ pi (x + 5 * y) < 25 ∧
    (RHO x y).1 ∈ shifts ∧ (RHO x y + 1).1 ∈ shifts := by decide

theorem shifted_eq (f : Form E4) (s : ℕ → E4) (d : Fin 64) :
    shifted f (fun z => s z) d = ∑ z ∈ range 64, eqv 6 f.r ((z + d) % 64) * s z :=
  Fin.sum_univ_eq_sum_range (fun z => eqv 6 f.r ((z + d) % 64) * s z) 64

theorem spec_lowWeights (ep ey r en : List (Lc R)) (c : ℕ → Flagged R) :
    Spec X σ (lowWeights X.O ep ey r en c) fun w => ∀ f : Form E4, TabV φ σ ep 5 (fun i => f.η ^ (i + 1)) →
      (∀ y < 5, vals φ σ ey y = pl f.r y) → TabV φ σ en 5 (pl (vals φ σ r)) →
      (∀ d ∈ shifts, fv φ σ (c d) = ∑ z ∈ range 64, eqv 6 f.r ((z + d) % 64) * eqv 6 (vals φ σ r) z) →
      TabV φ σ w 5 fun x => lowWeight f (vals φ σ r) (Fin.ofNat 5 x) := by
  refine (V.seqTab φ 5 _ _ fun _ _ => V.mul φ _ _).bind fun k => (V.seqRange 5 _ _ fun _ _ => spec_times φ _ _ _).bind
    fun k' => (V.seqRange 50 _ _ fun _ _ => spec_times φ _ _ _).bind fun p =>
    (V.seqRange 5 _ _ fun _ _ => V.dot φ _ _).mono fun w _ hw hp hk' hk f he hy hn hc => ⟨hw.1, fun x hx => ?_⟩
  have ps := planes_sum (V.two φ X) (vals φ σ r)
  have a (y) (h : y < 5) : vals φ σ (k'.map (·.2)) y = f.η ^ (y + 1) * ∑ y ∈ range 5, pl (vals φ σ r) y := by
    have := hk'.2 y h (false, [])
    rw [V.vals_map φ _ _ _ (hk'.1 ▸ h), ← List.getD_eq_getElem _ (false, []), ← ps, ← hn.eq 4, ← he.eq y]
    have h2 := this.2
    rw [fv, this.1] at h2
    simpa [fv] using h2
  have q (d : Fin 2) (x y : Fin 5) : val φ σ (p.getD (25 * d + 5 * x + y) (false, [])).2 = pl f.r (2 * x + 3 * y :) *
      shifted f (fun z => eqv 6 (vals φ σ r) z) (if d = 0 then RHO x y else RHO x y + 1) := by
    have := x.2; have := y.2; have := d.2
    have h := hp.2 (25 * d + 5 * x + y) (by omega) (false, [])
    obtain ⟨r1, r2, r3, -, -, r4, r5⟩ := rho_eq x y
    rw [show (25 * d + 5 * x + y : ℕ) / 5 % 5 = x by omega, show (25 * d + 5 * x + y : ℕ) % 5 = y by omega,
      show (25 * d + 5 * x + y : ℕ) / 25 = d by omega, r3] at h
    rw [r1] at h r2
    rw [shifted_eq, ← hy _ (Fin.is_lt _), ← hc _ (by split_ifs <;> assumption)]
    have h2 := h.2
    rw [fv, h.1] at h2
    fin_cases d
    · simpa [fv, Nat.mod_eq_of_lt (RHO x y).2] using h2
    · simpa [fv, r2] using h2
  have e := (hw.2 x hx []).2
  have q0 := q 0 (Fin.ofNat 5 x); have q1 := q 0 (Fin.ofNat 5 x + 1); have q4 := q 1 (Fin.ofNat 5 x + 4)
  rw [V.val_getD] at e
  rw [e, List.length_append, hk.1, List.length_map, hk'.1, sum_range_add, ← sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range _ 5]
  refine sum_congr rfl fun y _ => ?_
  rw [V.vals_append, V.vals_append, V.vals_append, V.vals_append, hk.1, List.length_map, List.length_range, if_pos y.2,
    if_pos y.2, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, a _ y.2, hk.eq _ y.2, V.vals_map_range,
    V.vals_map_range, if_pos y.2, if_pos y.2, V.val_add, val_nth, val_nth, he.eq _ y.2, hn.eq _ y.2]
  have q0 := q0 y; have q1 := q1 y; have q4 := q4 y
  simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hx, Fin.val_zero, Fin.val_one, if_true, one_ne_zero,
    if_false] at q0 q1 q4
  erw [q0, q1, q4]
  simp only [Ga, Gb, gamPi, Fin.val_add]; ring

theorem plays_lower {k : Kind} {ly : Layout} (L : Laid k ly) (i : ℕ) (s : Layer R) (f : Form E4) :
    Plays X σ (lower X.O k s) (Bare.lower ly i f) (((List.range (9 + ly.fv)).flatMap fun j =>
      if j < 9 then turn X φ 3 triple else turn X φ 2 (vec 2)) ++ turn X φ 5 (vec 5)) (fun _ => s.Is φ σ f)
    fun x f' _ => x.1.Is φ σ f' ∧ f'.car = (f.car.map fun e => (e.1, e.2.1, e.2.2 * val φ σ x.2.1)) ++
      Keccak.constants i (val φ σ x.2.2) := by
  have e2 : ly.fv = k.lu + 1 + k.lf := by rw [Layout.fv, L.lf, L.eq]
  rw [Bare.lower, e2]
  refine .bind ((plays_rounds (P := s.Is φ σ f) (fun j _ a c => ?_) _ _).mono (fun _ _ h => ⟨h, h.1⟩)
    fun _ _ _ _ _ _ h => h) fun o t => plays_close (show 5 ≤ 8 by omega) (fun x => bindM (spec_correlation φ _ _) fun c =>
      bindM (spec_lowWeights (φ := φ) _ _ _ _ c) fun w => bindM (spec_times φ _ _ _) fun _ => bindM (V.mul φ _ _) fun _ =>
      bindM (spec_closed (φ := φ) _ w _ _) fun _ => pureM _) ?_
  · split_ifs
    · exact (plays_cubic a c).mono (fun _ _ h => h.2) fun _ _ _ _ _ _ h => h
    · exact (plays_eqRound (.inl rfl) _ a _ c).mono (fun _ _ h => ⟨congrFun h.1.2.2.2 j, h.2⟩) fun _ _ _ _ _ _ h => h
  rintro - ⟨hs, h1, h2, -⟩ b ep ey η _ - hb he hy ⟨c, hc, w, hw, kf, hk, rw', hr, cl, hcl, rfl⟩ B
  rw [hs.2.2.2] at hc
  have hw := hw f hs.2.1 hs.2.2.1 hy hc
  rw [h2] at hw hy hc
  refine ⟨⟨?_, he, hy.2, h2⟩, ?_⟩
  · rw [hcl η _ hw he hb, h1]
    simp [B]
  · have : val φ σ kf.2 = pl t.2 0 * shifted f (fun z => eqv 6 t.2 z) 0 := by
      rw [shifted_eq, ← hy.eq 0, Fin.val_zero, ← hc 0 (by decide)]
      simpa [fv, hk.1] using hk.2
    rw [this, hr, val_nth, val_nth, hw.2 0 (by omega), hy.2 0 (by omega), mul_comm (pl t.2 0) (lowWeight ..)]
    rfl

/-- The words carried below the layers: those of the top layer and the constants of each layer, with their factors. -/
noncomputable def bottomWords (cc ands own scale : ℕ → E4) : List (Carried E4) :=
  colWords (fun l => cc l * scale 5) (fun i => ands i * scale 5) ++
    [5, 4, 3, 2, 1, 0].flatMap fun o => Keccak.constants o (own o * scale o)

/-- The forms below the layers hold the listing's form. -/
def Bottom.Is (φ : R →ₐ[K] E4) (σ : ℕ → K) (b : Bottom R) (f : Form E4) : Prop :=
  b.last.Is φ σ f ∧ TabV φ σ b.gam 25 (fun l => f.η ^ (l % 5 + 1) * pl f.r (l / 5)) ∧
    f.car = bottomWords (vals φ σ b.cc) (vals φ σ b.ands) (vals φ σ b.own) (vals φ σ b.scale)

/-- The carried words after the lower layers with the factors `ks` and the coefficients `os`, newest first. -/
noncomputable def carriedAfter (top : List (Carried E4)) : List E4 → List E4 → List (Carried E4)
  | k :: ks, o :: os => ((carriedAfter top ks os).map fun e => (e.1, e.2.1, e.2.2 * k)) ++ Keccak.constants (4 - ks.length) o
  | _, _ => top

theorem colWords_mul (cc ands : ℕ → E4) (k : E4) : (colWords cc ands).map (fun e => (e.1, e.2.1, e.2.2 * k)) =
    colWords (fun l => cc l * k) fun i => ands i * k := by
  simp only [colWords, List.map_append, List.map_flatMap, apply_ite (List.map _), List.map_cons, List.map_nil]

theorem bind_ret' (p : Prot S) : p.bind ret = p := by
  induction p with
  | done o => cases o <;> rfl
  | send _ _ ih => exact congrArg _ (funext ih)
  | chal _ _ _ ih => exact congrArg _ (funext ih)
theorem bind_bind {A B : Type} (p : Prot S) (f : S → Prot A) (g : A → Prot B) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | done o => cases o <;> rfl
  | send _ _ ih => exact congrArg _ (funext ih)
  | chal _ _ _ ih => exact congrArg _ (funext ih)

theorem plays_layers {k : Kind} {ly : Layout} (L : Laid k ly) : Plays X σ (layers X.O k)
    ([4, 3, 2, 1, 0].foldl (fun p i => p.bind (Bare.lower ly i)) (Bare.top ly))
    ((drawE X φ 2 pair :: (((List.range (9 + ly.fv)).flatMap fun i =>
      turn X φ (degree ly.lu ly.lf i) (vec (degree ly.lu ly.lf i))) ++ turn X φ 5 (vec 5))) ++
      [4, 3, 2, 1, 0].flatMap fun _ => ((List.range (9 + ly.fv)).flatMap fun j =>
        if j < 9 then turn X φ 3 triple else turn X φ 2 (vec 2)) ++ turn X φ 5 (vec 5))
    (fun _ => True) fun b f _ => b.Is φ σ f := by
  have : Nonempty (Form E4) := ⟨⟨0, 0, 0, []⟩⟩
  let chain (f : Form E4) : ℕ → Prot (Form E4) := Nat.rec (ret f) fun n p => p.bind (Bare.lower ly (4 - n))
  have e : [4, 3, 2, 1, 0].foldl (fun p i => p.bind (Bare.lower ly i)) (Bare.top (E := E4) ly) =
      (Bare.top ly).bind fun f => (chain f 5).bind ret := by
    have c (f n) : chain f (n + 1) = (chain f n).bind (Bare.lower ly (4 - n)) := rfl
    simp only [bind_ret', c, List.foldl, bind_bind]; rfl
  rw [e]
  refine .lift spec_flush fun _ => .bind ((plays_top L).mono (fun _ _ _ => trivial) fun _ _ _ _ _ _ h => h) fun t f =>
    (Plays.bind (ts := []) (Plays.loop (t := chain f) (fun n (s : Layer R × List (Lc R) × List (Lc R)) g =>
      s.1.Is φ σ g ∧ s.2.1.length = n ∧ (∃ os, s.2.2 = os ++ [nth t.2.1 0] ∧ os.length = n ∧
        g.car = carriedAfter f.car (s.2.1.map (val φ σ)) (os.map (val φ σ)))) rfl (fun _ => rfl)
      (fun _ h => ⟨h.1, rfl, [], rfl, rfl, rfl⟩) fun n _ s g => (Plays.bind (ts := []) (g := ret)
        (mid := fun x g' _ => _ ∧ _) ((plays_lower L (4 - n) s.1 g).mono (fun _ _ h => h.1) fun _ _ _ _ _ h h' => ⟨h, h'⟩)
        fun x g' => .ret ?_).congr ?_ (List.append_nil _)) fun s g => Plays.last (bindM (V.seqTab φ 25 _ _ fun _ _ =>
          V.mul φ _ _) fun _ => bindM (spec_turns _ (fun d l => TabV φ σ l (d.length + 2) fun i =>
            ((nth s.2.1 0 :: s.2.1.tail).take i |>.map (val φ σ)).prod) _ ?_ _ [] _ rfl) fun _ =>
          bindM spec_flush fun _ => pureM _) ?_).congr rfl (List.append_nil _)
  · rintro - - ⟨⟨-, h1, os, h2, h3, h4⟩, h5, h6⟩
    exact ⟨h5, by simp [h1], x.2.2 :: os, by simp [h2], by simp [h3], by simp [carriedAfter, h6, h4, h1]⟩
  · exact bind_ret' _
  · refine fun d i rest l e => (V.mul φ _ _).bind fun x => .pure fun _ hx h => ?_
    rw [List.length_append]
    refine TabV.snoc φ h ?_
    rw [hx, vals_last, h.1, h.eq (d.length + 2 - 1), show s.2.1.tail = _ from e]
    rw [show d.length + 2 - 1 = d.length + 1 from rfl, List.take_succ_cons, List.take_succ_cons, List.take_left,
      List.take_append, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]
    simp [mul_assoc]
  rintro h1 _ - ⟨⟨-, ht⟩, hs, hl, os, ho, hl', hc⟩ ⟨gam, hg, sc, hsc, -, -, rfl⟩
  obtain ⟨s1, ks, own⟩ := s
  obtain rfl := ho
  refine ⟨hs, hg.congr fun l h => by rw [val_nth, val_nth, hs.2.1.eq (l % 5), hs.2.2.1 _ (by omega)], ?_⟩
  match ks, hl, os, hl' with
  | [k0, k1, k2, k3, k4], _, [o0, o1, o2, o3, o4], _ =>
    have hsc := hsc ⟨rfl, fun i (hi : i < 2) => by interval_cases i <;> simp [V.val_one φ h1]⟩
    simp only [hc, ht, carriedAfter, List.map_cons, List.map_nil, List.map_append, colWords_mul, bottomWords,
      Keccak.constants, List.flatMap_cons, List.flatMap_nil, hsc.eq 0 (by simp), hsc.eq 1 (by simp), hsc.eq 2 (by simp),
      hsc.eq 3 (by simp), hsc.eq 4 (by simp), hsc.eq 5 (by simp)]
    simp [mul_comm, mul_left_comm, mul_assoc]

end Aggregate.Tree.Core
