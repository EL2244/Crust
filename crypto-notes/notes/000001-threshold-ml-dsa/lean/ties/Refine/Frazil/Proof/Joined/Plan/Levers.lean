import Refine.Frazil.Proof.Joined.Plan.Magnitudes
import Refine.Frazil.Proof.Joined.Plan.Nonces
/-! # The nonces of a slot, with and without levers -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil.batch (Builder Lift Nonces Kits)
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.tables (Constants)
open Refine.Frazil.Batch (Builds ofNonces part nonces call gates fair sourcesOf magnitudes squared added anyPart newLift)
open Refine.Frazil.Tables (vector «alias» rows)
set_option maxRecDepth 8000
variable {p : Profile} {k : Constants} {o : Order} {b : Builder} {n : ℕ}

/-- The round after which part a stands, and the nonces. -/
@[irreducible] def anyDepth (p : Profile) (k : Constants) (short : Bool) (a : ℕ) : ℕ :=
  if ¬ Redraws p then partDepth k short a else if Pulls p 2 ∧ ¬ short then underDepth none (columnDepths p k a).2 (columnDepths p k a).2.length
  else underDepth (some 0) (magnitudeDepths p k short a) (4 + a + 1)
@[irreducible] def nonceDepth (p : Profile) (k : Constants) (short : Bool) : ℕ := max (anyDepth p k short 0) (anyDepth p k short 1)
/-- A part on these lanes, which stands after round D. -/
def PartAt (c : Program) (p : Profile) (lanes D : ℕ) (r : (List Lift × ℕ) × frazil.batch.levers.Added) : Prop :=
  r.1.1.length ≤ 6 ∧ (∀ l ∈ r.1.1, Lft c lanes r.1.2 l) ∧ r.1.2 = D ∧ 1 ≤ r.1.2 ∧
    (∀ e ∈ r.2.shown.val, Told c.plan e .Bit lanes r.1.2) ∧ ∀ u ∈ r.2.pieces.val.zipIdx, Piece c u.1 lanes (u.2 % p.n.val)
theorem added_eq (a lanes : ℕ) : added p k a lanes = (do
    let bits ← sourcesOf p k false a lanes
    let sign ← fair 1 lanes
    let pieces ← (List.range ((4 + a + 1) * p.n.val)).mapM fun c =>
      call fun _ P => Program.source P (.One (Script.set (2 ^ (c % p.n.val)))) .Bit (Script.word lanes)
    let y ← columns p k a bits sign pieces
    let first ← newLift (ringBits p a - half p - (4 + a) - 1) lanes
    let rest ← y.2.tail.mapM fun _ => newLift (ringBits p a - half p - (4 + a) - 1 - 1) lanes
    (·, ⟨vector pieces, vector y.1⟩) <$> Batch.under none y.2 (first :: rest)) := by
  simp only [added, columns, bind_assoc]
theorem ring_facts (p : Profile) {a : ℕ} (ha : a < 2) : half p ≤ 1 ∧ 16 ≤ ringBits p a - half p ∧ ringBits p a - half p ≤ 18 ∧ ringBits p a - half p ≤ ringBits p 0 := by
  have : half p ≤ 1 := by unfold half; split <;> omega
  have : 17 ≤ (rowOf p).n ∧ (rowOf p).n ≤ 18 := by unfold rowOf; cases p.row <;> decide
  unfold ringBits; omega
theorem empty_val {α : Type} : (vector ([] : List α)).val = [] := vector_val (by simp)

variable (E : Engine) (W : Words64) (hk : frazil.tables.constants p.row = ok k)
include E W hk
section
variable {a g lanes : ℕ} (ha : a < 2) (g0 : 0 < g) (e : lanes = 64 * g) (h : BSt b n)
include ha g0 e h
omit g0 in
theorem sources_ok (short) (hn : n + 144 * (lanes + 1024) < 2 ^ 31) : sourcesOf p k short a lanes b ⦃ x b' => BSt b' (n + 144 * (lanes + 1024)) ∧ BGo b b' ∧
    List.Forall₂ (Bits (64 * g) b') x.1 (List.replicate (sourceCounts p k short a).1 0) ∧
    List.Forall₂ (Bits (5 * g) b') x.2 (List.replicate (sourceCounts p k short a).2 0) ⦄ := by
  have le := counts_le hk short ha
  rcases sources_eq p k short a lanes with ⟨q, z⟩ | q <;> rw [q] <;> generalize sourceCounts p k short a = x at *
  · have : x.1 * (2 * (lanes + 1024)) ≤ 144 * (lanes + 1024) := by nlinarith
    exact map_spec (fair_ok E W _ h (by omega)) fun _ _ t => ⟨t.1.mono (by omega), t.2.1, e ▸ t.2.2, by rw [z]; exact .nil⟩
  · have : x.1 * (2 * (lanes + 1024)) + x.2 * (2 * (5 * g + 1024)) ≤ 144 * (lanes + 1024) := by nlinarith
    rw [show 5 * lanes / 64 = 5 * g by omega]
    exact then_spec (fair_ok E W _ h (by omega)) fun own b1 ⟨s1, g1, r1⟩ => map_spec (fair_ok E W _ s1 (by omega))
      fun _ _ t => ⟨t.1.mono (by omega), g1.trans t.2.1, e ▸ r1.imp fun _ _ => t.2.1.live, t.2.2⟩
omit hk ha g0 e h in
theorem count_ok {b : Builder} {w r m} (h : Bits m b w r) : ∃ u : Usize, u.val = m ∧ Program.count b.program w = ok u :=
  ⟨_, h.2.1.2.2, (made E W _).count w h.1.1⟩
theorem squared_ok (hn : n + 2700 * (lanes + 1024) < 2 ^ 31) : squared p k o a lanes b ⦃ r b' => BSt b' (n + 2700 * (lanes + 1024)) ∧ BGo b b' ∧
    PartAt b'.program p lanes (underDepth (some 0) (magnitudeDepths p k o.short a) (4 + a + 1)) r ∧ r.1.2 * 512 ≤ n + 2700 * (lanes + 1024) ⦄ := by
  obtain ⟨r0, r1, r2, -⟩ := ring_facts p ha
  have hw : half p * (4 + a) ≤ 5 := by nlinarith
  have F := sources_ok E W hk ha e h o.short
  have L := fun {b n} => newLifts_ok E W (b := b) (n := n) (k := lanes) (m := ringBits p a - half p) (count := 4 + a) (by omega)
  have L1 := fun {b n} => newLift_ok E W (b := b) (n := n) (k := lanes) (m := ringBits p a - half p - half p * (4 + a)) (by omega)
  have M := fun m hm {b} (s : BSt b (m + 0 * (lanes + 1024))) {x} => magnitudes_tr (lanes_ok E W (n := m) (N := 1900) 180 (congrArg (· + 1024) e.symm) hm) g0
    (fun _ => count_ok E W) hk ha s (x := x) o.short le_rfl
  have N := fun y z {forms s lifts b n} => under_ok E W (k := lanes) 16 (further := y) (y := z) (forms := forms) (s := s) (lifts := lifts) (b := b) (n := n)
  have hU : 1024 ≤ lanes + 1024 := by omega
  generalize lanes + 1024 = U at *
  have c2 : (4 + a) * (7 * U) ≤ 35 * U := by nlinarith
  have c3 : (4 + a) * ((16 + 5) * U) ≤ 105 * U := by nlinarith
  unfold squared
  dsimp only
  refine then_spec (F (by omega)) fun bits b1 ⟨s1, g1, x1, y1⟩ => ?_
  refine then_spec (L s1 (by omega)) fun lifts b2 ⟨s2, g2, l2, r2⟩ => ?_
  refine then_spec (L1 s2 (by omega)) fun sign b3 ⟨s3, g3, r3⟩ => ?_
  refine then_spec (tr_spec (M (n + 186 * U) (by omega) (s3.mono (by omega)) (x1.imp fun _ _ => (g2.trans g3).live)
    (y1.imp fun _ _ => (g2.trans g3).live))) fun forms b4 ⟨s4, g4, r4, l4, m4, _⟩ => ?_
  rw [← e] at r4
  obtain ⟨m, z, -⟩ := g4.lft r3
  refine then_spec (call_spec (f := fun _ => Script.low sign.drawn) (low_go E W s4 z (by omega))) fun w b5 ⟨s5, g5, r5, _⟩ => ?_
  have g := g4.trans g5
  refine map_spec (N (some w) (some 0) s5 (by rw [l4]; omega) (r4.imp fun _ _ q => ⟨q.1.imp fun _ _ z => ⟨g5.live z.1, g5.live z.2⟩,
    q.2.imp fun _ _ => g5.live, q.3⟩) (.some r5) (fun t ht => ⟨m4 t ht, .inr rfl⟩) fun l hl => ?_) fun r b6 ⟨s6, g6, a1, a2, a3, a4, a5⟩ => ?_
  · rcases List.mem_append.1 hl with hl | hl
    exacts [(g3.trans g).lft (r2 l hl), List.eq_of_mem_singleton hl ▸ g.lft r3]
  · rw [l4] at s6 a4
    have e : (lifts ++ [sign]).length = 4 + a + 1 := by simp [l2]
    exact ⟨s6.mono (by omega), ((g1.trans g2).trans g3).trans (g.trans g6), ⟨(a1.trans e).trans_le (by omega), a2, e ▸ a3, a5 (List.length_pos_iff.1 (by omega)) (by simp),
      by simp [empty_val], by simp [empty_val]⟩, a4.trans (by omega)⟩
theorem added_ok (hp : 1 ≤ p.n.val ∧ p.n.val ≤ 4) (hn : n + 2700 * (lanes + 1024) < 2 ^ 31) : added p k a lanes b ⦃ r b' => BSt b' (n + 2700 * (lanes + 1024)) ∧
    BGo b b' ∧ PartAt b'.program p lanes (underDepth none (columnDepths p k a).2 (columnDepths p k a).2.length) r ∧ r.1.2 * 512 ≤ n + 2700 * (lanes + 1024) ⦄ := by
  obtain ⟨r0, r1, r2, -⟩ := ring_facts p ha
  have F := sources_ok E W hk ha e h false
  have F1 := fun {b n} => fair_ok E W (b := b) (n := n) (k := lanes) 1
  have L := fun {m} hm {b n} => newLift_ok E W (b := b) (n := n) (k := lanes) (m := m) hm
  have M := fun m hm {b} (s : BSt b (m + 0 * (lanes + 1024))) {x sign pieces} => columns_tr (lanes_ok E W (n := m) (N := 2400) 180 (congrArg (· + 1024) e.symm) hm) g0
    (fun _ => count_ok E W) hk ha s (x := x) (sign := sign) (pieces := pieces) le_rfl hp
  have N := fun {forms s lifts b n} => under_ok E W (k := lanes) 1 (further := none) (y := none) (forms := forms) (s := s) (lifts := lifts) (b := b) (n := n)
  have P := fun {c n j K} s hj hk hn => piece_eq E W (c := c) (n := n) (k := lanes) (K := K) (j := j) s hj hk hn
  generalize hU : lanes + 1024 = U at hn F F1 L M N ⊢
  have np : (4 + a + 1) * p.n.val ≤ 24 := by nlinarith
  have c1 : (4 + a + 1) * p.n.val * (2 * U) ≤ 48 * U := by nlinarith
  rw [added_eq]
  refine then_spec (F (by omega)) fun bits b1 ⟨s1, g1, x1, y1⟩ => ?_
  refine then_spec (F1 s1 (by omega)) fun sign b2 ⟨s2, g2, r2⟩ => ?_
  refine then_spec (list_ok _ (2 * U) _ (fun c w d => Piece d.program w lanes (c % p.n.val)) s2 (by rw [List.length_range]; omega) (fun g => g.goes.piece)
    fun c _ d m _ s hm => ?_) fun pieces b3 ⟨s3, g3, r3⟩ => ?_
  · obtain ⟨q, t⟩ := P s (show c % p.n.val < 32 from (Nat.mod_lt _ (by omega)).trans_le (by omega)) (show _ ≤ 2 * U by omega) hm
    exact call_spec (f := fun _ P => Program.source P (.One (Script.set (2 ^ (c % p.n.val)))) .Bit (Script.word lanes))
      (P := fun w c' => St c' _ ∧ Go [] d.program c' ∧ Piece c' w lanes _) (of_eq q t)
  rw [List.length_range] at s3
  have l3 : pieces.length = (4 + a + 1) * p.n.val := by simpa using r3.length_eq.symm
  have pc : ∀ u ∈ pieces.zipIdx, Piece b3.program u.1 lanes (u.2 % p.n.val) := fun u hu => by
    obtain ⟨hi, q⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hu)
    simpa [q] using (List.forall₂_iff_get.1 r3).2 u.2 (r3.length_eq ▸ hi) hi
  refine then_spec (tr_spec (M (n + 200 * U) (by omega) (s3.mono (by omega)) (x1.imp fun _ _ => (g2.trans g3).live)
    (y1.imp fun _ _ => (g2.trans g3).live) (e ▸ r2.imp fun _ _ => g3.live) (List.forall₂_iff_get.2 ⟨by simpa, fun i h1 _ => by
      simpa [← e] using (pc (pieces[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [h1]))).1⟩))) fun y b4 ⟨s4, g4, q1, q2, q3, q4, top, more, q5, q6⟩ => ?_
  rw [← e] at q1 q3
  refine then_spec (L (by omega) s4 (by omega)) fun first b5 ⟨s5, g5, r5⟩ => ?_
  have lt : y.2.tail.length ≤ 2 := by rw [List.length_tail]; omega
  have c2 : y.2.tail.length * (7 * U) ≤ 14 * U := by nlinarith
  have c3 : y.2.length * ((1 + 5) * U) ≤ 18 * U := by nlinarith
  refine then_spec (list_ok _ (7 * U) _ (fun _ x d => Lft d.program lanes 0 x) s5 (by omega) Go.lft fun _ _ d m _ s hm => L (by omega) s hm)
    fun rest b6 ⟨s6, g6, r6⟩ => ?_
  have g46 := g5.trans g6
  have el : (first :: rest).length = (columnDepths p k a).2.length := by
    have := q3.length_eq; have := congrArg List.length q5; have := r6.length_eq
    simp only [List.length_cons, List.length_tail, Id.run] at *; omega
  refine map_spec (N s6 (by omega) (q3.imp fun _ _ q => ⟨q.1.1.1.imp fun _ _ z => ⟨g46.live z.1, g46.live z.2⟩, q.1.1.2.imp fun _ _ => g46.live, q.1.1.3⟩)
    .none (Depth.left_of q3 fun _ _ q => ⟨q.2.1, .inl q.2.2⟩) fun l hl => (List.mem_cons.1 hl).elim (· ▸ g6.lft r5) (Depth.right_of r6 (fun _ _ => id) l))
    fun r b7 ⟨s7, g7, a1, a2, a3, a4, a5⟩ => ?_
  have tp : top < r.2 := by
    rw [a3, show Id.run (columnDepths p k a) = columnDepths p k a from rfl] at *
    rw [q5]
    exact lt_of_lt_of_le (show top < most [most [top]] + 1 by simp [most]) (le_max_left ..)
  refine ⟨s7.mono (by omega), (((g1.trans g2).trans g3).trans g4).trans (g46.trans g7), ⟨a1.trans_le (by have := r6.length_eq; rw [List.length_cons]; omega), a2, el ▸ a3, Nat.zero_lt_of_lt tp, ?_, ?_⟩,
    a4.trans (by omega)⟩
  · rw [vector_val (by omega)]
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have := (List.forall₂_iff_get.1 q1).2 i hi (q1.length_eq ▸ hi)
    exact ((g46.trans g7).grows.told this.1).mono ((q6 _ (List.get_mem ..)).trans tp.le)
  · rw [vector_val (by omega)]
    exact fun u hu => (g4.trans (g46.trans g7)).goes.piece (pc u hu)
end
variable (hp : Eleven p)
include hp
theorem anyPart_ok {a g lanes : ℕ} (ha : a < 2) (g0 : 0 < g) (e : lanes = 64 * g) (h : BSt b n) (hn : n + 2700 * (lanes + 1024) < 2 ^ 31) :
    anyPart p k o a lanes b ⦃ r b' => BSt b' (n + 2700 * (lanes + 1024)) ∧ BGo b b' ∧ PartAt b'.program p lanes (anyDepth p k o.short a) r ∧
      r.1.2 * 512 ≤ n + 2700 * (lanes + 1024) ⦄ := by
  have l6 : 4 + a + 1 ≤ 6 := by omega
  have le : n + 1500 * (lanes + 1024) ≤ n + 2700 * (lanes + 1024) := by omega
  unfold anyPart
  by_cases c₀ : ¬ Redraws p
  · rw [if_pos c₀, anyDepth, if_pos c₀]
    exact map_spec (part_ok E W hk ha h (le.trans_lt hn)) fun r d ⟨s, g, l, x, y, z, w⟩ =>
      ⟨s.mono le, g, ⟨l.trans_le l6, x, y, w, fun _ q => by simp [empty_val] at q, fun _ q => by simp [empty_val] at q⟩, z.trans le⟩
  rw [if_neg c₀, anyDepth, if_neg c₀]
  by_cases c : Pulls p 2 ∧ ¬ o.short
  · have := hp.sizes
    have := (hp.levers fun z => by simp [Pulls, z] at c).2.2.2.2.2.2 c.1
    rw [if_pos c, if_pos c]
    exact added_ok E W hk ha g0 e h (by omega) hn
  · rw [if_neg c, if_neg c]
    exact squared_ok E W hk ha g0 e h hn
set_option maxHeartbeats 1600000 in
theorem nonces_ok {count : ℕ} (c0 : 0 < count) (h : BSt b n) (hn : n + (5420 * (1536 * count + 1024) + 2 ^ 23) < 2 ^ 31) :
    nonces p k o count b ⦃ x b' => BSt b' (n + (5420 * (1536 * count + 1024) + 2 ^ 23)) ∧
      Go [x.x.val, x.key.val, x.minus.val] b.program b'.program ∧ NoncesAt b'.program p (nonceDepth p k o.short) count x ⦄ := by
  have rb := Proof.ringBits_le p
  have ok := ring_ok (m := ringBits p 0) (by omega)
  generalize hT : n + (5420 * (1536 * count + 1024) + 2 ^ 23) = T at *
  unfold nonces
  refine then_spec (anyPart_ok E W hk hp (a := 0) (g := 20 * count) (by omega) (by omega) (by omega) h (by omega)) fun ⟨first, a₁⟩ b1 ⟨s1, g1, ⟨l1, r1, d1, p1, w1⟩, t1⟩ => ?_
  refine then_spec (anyPart_ok E W hk hp (a := 1) (g := 24 * count) (by omega) (by omega) (by omega) s1 (by omega)) fun ⟨second, a₂⟩ b2 ⟨s2, g2, ⟨l2, r2, d2, _, w2⟩, t2⟩ => ?_
  dsimp only at *
  refine call_spec (P := fun x c => St c T ∧ Go [x.x.val, x.key.val, x.minus.val] b.program c ∧ NoncesAt c p (nonceDepth p k o.short) count x) ?_
  have D : max first.2 second.2 = nonceDepth p k o.short := by rw [d1, d2, nonceDepth]
  rw [D]
  obtain ⟨m, em⟩ : ∃ m, m = n + 2700 * (1280 * count + 1024) + 2700 * (1536 * count + 1024) := ⟨_, rfl⟩
  obtain ⟨K1, K2, K3, K4, e1, e2, e3, e4⟩ : ∃ K1 K2 K3 K4, K1 = 2816 * count + 2 ^ 22 + 4 ∧ K2 = 2820 ∧ K3 = 256 * count + 4 ∧
    K4 = 3600 * count + 4000 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  rw [← em] at s2 t2
  refine then_spec (given_go E W s2 ok (k := 2816 * count) (r := nonceDepth p k o.short) (K := K1) (by omega) (by omega) (by omega))
    fun x c1 ⟨u1, h1, x1, y1⟩ => ?_
  refine then_spec (given_go E W u1 ok (k := 2816) (r := 0) (K := K2) (by omega) (by omega) (by omega)) fun key c2 ⟨u2, h2, x2, y2⟩ => ?_
  refine then_spec (given_go E W u2 ok (k := 256 * count) (r := 0) (K := K3) (by omega) (by omega) (by omega))
    fun minus c3 ⟨u3, h3, x3, y3⟩ => ?_
  have v : (Script.vec ([] : List (Wire × Wire))).val = [] := vec_val (by simp)
  have x1' := (h2.trans h3).live x1
  have x2' := h3.live x2
  have fw : formWires (Script.star x key minus) = [minus.val] := by simp [formWires, Script.star, v]
  have rd : reads (Script.star x key minus) = [minus.val, x.val, key.val] := by rw [reads, fw]; rfl
  have nm : Names c3 (Script.star x key minus) (.Z (Script.word (ringBits p 0))) (256 * count) :=
    ⟨by simp [fw], by simp [rd, x3.1, x1'.1, x2'.1], by simpa [fw] using x3.2.1⟩
  refine then_spec (opens_go E W u3 nm _ 0 (K := K4)
    (by simp [price, room_Z, starWires, Script.star, v, x1'.2.1.2.2, x2'.2.1.2.2]; omega) (by omega)) fun shown c4 ⟨u4, h4, t4, r4, _⟩ => ?_
  have g := (h1.trans (h2.trans h3)).trans h4
  refine .ret ⟨u4.mono (by omega), (g1.trans g2).trans g, ⟨(h4.live x1').2, ((h2.trans h3).trans h4).grows.isOp y1, r4 _ (by simp [rd])⟩,
    ⟨(h4.live x2').2.1, (h3.trans h4).grows.isOp y2⟩, ⟨(h4.live x3).2.1, h4.grows.isOp y3⟩, ⟨by omega, fun a ha l hl => ?_⟩, ⟨_, t4⟩, ⟨(h4.live x2').2, (h4.live x3).2⟩,
    fun a ha => ?_⟩
  all_goals obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · have : l ∈ first.1 := by simpa [ofNonces, Array.make, vector_val (show first.1.length < 2 ^ 32 by omega)] using hl
    exact ((g2.trans g).lft (r1 l this)).mono (by omega)
  · have : l ∈ second.1 := by simpa [ofNonces, Array.make, vector_val (show second.1.length < 2 ^ 32 by omega)] using hl
    exact (g.lft (r2 l this)).mono (by omega)
  · exact ⟨fun e he => ((g2.trans g).grows.told (w1.1 e he)).mono (by omega), fun u hu => (g2.trans g).goes.piece (w1.2 u hu)⟩
  · exact ⟨fun e he => (g.grows.told (w2.1 e he)).mono (by omega), fun u hu => g.goes.piece (w2.2 u hu)⟩

end Refine.Frazil.Joined
