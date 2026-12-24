import Refine.Serac.Proof.Turns.Gifts
import Refine.SeedEngine.Proof.Prime
import Refine.SeedEngine.Proof.Galois
import Refine.SeedEngine.Proof.Gr
import Refine.SeedEngine.Proof.WideRoots
/-! # The calls on values modulo 2^n and P -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.SeedEngine.Batch.Build (vec)
open Turn
open seed_engine (prime.add prime.sub prime.mul prime.up prime.P prime.Six prime.Six.of gr.mask gr.lagrange gr.first lifts.add roots.wide.bits
  roots.wide.trits small.Small)
variable {r r' : run.Run} {x : store.Data × ℕ} {w : Wire} {u : Public} {z : Except Abort Unit × run.Run}

/-- r' is r with the words l as the points of wire w. -/
def GivenWords (r r' : run.Run) (w : ℕ) (l : List ℕ) : Prop := ∃ u, nats u.val = l ∧
  r' = { r with store.points := r'.store.points } ∧ r'.store.points.val = r.store.points.val.set w (.Wide u)
theorem wide_eq (h : point w r = some (.ok x, r')) {v} (e : x.1 = .Wide v) : run.Run.wide r w = ok v.deref := by
  simp only [run.Run.wide, seed_engine.store.Store.point, cell_eq (point_some h).1, e, bind_tc_ok, store.Data.wide]
theorem public_wide_eq (h : told u r = some (.ok x, r')) {v} (e : x.1 = .Wide v) : run.Run.public_wide r u = ok v.deref := by
  simp only [run.Run.public_wide, seed_engine.store.Store.public, cell_eq (told_some h).1, e, bind_tc_ok, store.Data.wide]
theorem held_eq (P : Plan) (n : Usize) : Plan.held P n ⦃ x => x.val = held P n.val ⦄ := by
  unfold Plan.held Plan.held_loop
  refine spec_bind (Pₘ := fun x : Usize => x.val = if P.parties.folds then P.firm.elim 0 (·.wide.val) else 0) ?_ fun w hw => ?_
  · unfold seed_engine.program.firm.Plan.folded_bits seed_engine.program.firm.Plan.firm_bits
    cases P.parties.folds <;> cases P.firm <;> simp
  step as ⟨o, ho⟩
  refine index_loop _ (fun k (out : Usize) => out.val = (P.folds.val.take k).foldl (init := o.val) fun out f => match f.ring with
    | .L w => if P.parties.folds then max n.val w.val else out
    | _ => out) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' out hi en h
    have hi : i.val < P.folds.val.length := by simpa using hi
    simp only [Plan.held_loop.body, en, bind_tc_ok, Std.uncurry, cell_eq (List.getElem?_eq_getElem hi), List.take_succ_eq_append_getElem hi,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ← h]
    cases P.folds.val[i.val].ring <;> first | exact .ret ⟨_, rfl, rfl⟩ | skip
    dsimp only
    split
    · step as ⟨y, hy⟩
      exact ⟨_, rfl, hy⟩
    · exact .ret ⟨_, rfl, rfl⟩
  · intro it it' out en h
    simp only [Plan.held_loop.body, en, bind_tc_ok, Std.uncurry]
    exact .ret ⟨_, rfl, h.trans (by rw [List.take_of_length_le (by simp), ho, hw]; rfl)⟩
theorem give_primes_raw {c d} (h : give w .P c d r = some z) (v : alloc.vec.Vec U64) (hl : v.val.length = c) (hr : RedP v.val) :
    run.Run.give_primes r w v ⦃ r' => GivenWords r r' w.val (nats v.val) ⦄ := by
  have g := given_eq h
  obtain ⟨-, a, b, -, e, -⟩ := give_some h
  obtain ⟨y, p⟩ := put_eq r.store.points w b
  simp only [run.Run.give_primes, g, node_eq a, len_count (hl.trans e.symm), p, massert, if_true, bind_tc_ok, Std.uncurry,
    Batch.Proof.Range.reduced_ok (show Batch.InRange .P (.Wide v) by simpa [Batch.InRange] using hr)]
  exact .ret ⟨v, rfl, rfl, set_val ..⟩
theorem give_wide_raw {n c d} (h : give w (.Z n) c d r = some z) (v : alloc.vec.Vec U64) (hl : v.val.length = r.small.m.val * c)
    (hh : held r.plan n.val < 64) : run.Run.give_wide r w v ⦃ r' => GivenWords r r' w.val ((nats v.val).map (· % 2 ^ held r.plan n.val)) ⦄ := by
  have g := given_eq h
  obtain ⟨-, a, b, ring, e, -⟩ := give_some h
  obtain ⟨y, p⟩ := put_eq r.store.points w b
  obtain ⟨words, ew, hw⟩ := spec_imp_exists (show r.small.m * (node r.plan w.val).count ⦃ y => y.val = v.val.length ⦄ by
    have := v.property
    have : r.small.m.val * (node r.plan w.val).count.val = v.val.length := by rw [e, hl]
    step*)
  obtain ⟨⟨s, back⟩, e1, s1, s2⟩ := spec_imp_exists (Batch.Proof.Gifts.open_words v)
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (held_eq r.plan n)
  obtain ⟨t, et, ht⟩ := spec_imp_exists (SeedEngine.Proof.lifts_holds.1 s k (hk ▸ hh))
  simp only [run.Run.give_wide, node_eq a, ring, g, ew, len_count hw.symm, e1, ek, et, p, massert, if_true, bind_tc_ok, Std.uncurry]
  exact .ret ⟨back t, by rw [s2, ht, s1, hk], rfl, set_val ..⟩
theorem nats_u64 {l : List ℕ} {u : alloc.vec.Vec U64} (h : nats u.val = l) : vec (l.map u64) = u :=
  (Batch.Build.vec_eq (by rw [← h, nats, List.map_map]; exact (List.map_id _).symm.trans (List.map_congr_left fun x _ => (u64_val x).symm))).symm
theorem GivenWords.eq {s l} (h : GivenWords r s w.val l) : s = setPoint r w (.Wide (vec (l.map u64))) := by
  obtain ⟨u, a, b, c⟩ := h
  rw [b, nats_u64 a, setPoint, ← c, Batch.Build.vec_of_val]
theorem give_primes_eq {y} (h : givePrimes w y r = some z) (v : alloc.vec.Vec U64) (hr : RedP v.val) (e : v.val.map resP = y) :
    run.Run.give_primes r w v = ok z.2 := by
  subst e
  obtain ⟨s, f, g⟩ := spec_imp_exists (give_primes_raw h v (by simp) hr)
  rw [f, g.eq, (give_some h).1, nats, List.map_map, List.map_map]
  congr 4
  exact List.map_congr_left fun a ha => congrArg u64 (ZMod.val_cast_of_lt (hr a ha)).symm
theorem flat_index {T : Type} [Inhabited T] {m c : ℕ} {l : List T} (h : l.length = m * c) :
    ((List.range m).flatMap fun a => (List.range c).map fun i => l[a * c + i]!) = l := by
  induction m generalizing l with
  | zero => simpa using (List.length_eq_zero_iff.1 (by simpa using h)).symm
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    conv_rhs => rw [← List.take_append_drop (m * c) l]
    congr 1
    · rw [← ih (l := l.take (m * c)) (by simp [h, Nat.succ_mul])]
      refine List.flatMap_congr fun a ha => List.map_congr_left fun i hi => ?_
      have : a * c + i < m * c := by have := List.mem_range.1 ha; have := List.mem_range.1 hi; nlinarith
      simp [List.getElem!_eq_getElem?_getD, this]
    · refine List.ext_getElem (by simp [h, Nat.succ_mul]) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
      exact getElem!_pos ..
theorem coords_lane {m k c : ℕ} (hm : Degree m) (h1 : 1 ≤ k) (l : List U64) (i : ℕ) {a : ℕ} (ha : a < m) :
    (coordsG m k (laneG m k c l i))[a]! = (nats l)[a * c + i]! % 2 ^ k := by
  have e : laneG m k c l i = along (genG m k) m (((List.range m).map fun a => (nats l)[a * c + i]! % 2 ^ k)[·]!) := by
    rw [laneG, along, along]
    refine Finset.sum_congr rfl fun a ha => ?_
    have zero : ((2 ^ k : ℕ) : GR m k) = 0 := by rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]
    have ha := Finset.mem_range.1 ha
    rw [getElem!_pos ((List.range m).map _) _ (by simpa using ha), List.getElem_map, List.getElem_range]
    conv_lhs => rw [← Nat.mod_add_div (nats l)[a * c + i]! (2 ^ k), Nat.cast_add, Nat.cast_mul, zero, zero_mul, add_zero]
  rw [e, ((SeedEngine.Proof.galois_holds k h1).2.2.2.2.2.2 m hm).1 _ (by simp) fun x hx => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (Nat.two_pow_pos _)]
  simp [ha]
theorem give_wide_eq {m k n y} (h : giveRing m k w n y r = some z) (v : alloc.vec.Vec U64) (hl : v.val.length = m * y.length)
    (e : pointsG m k y.length v.val = y) : run.Run.give_wide r w v = ok z.2 := by
  obtain ⟨_, h0, h⟩ := (reads_look _).bind h
  cases look_some h0
  obtain ⟨⟨sm, rfl, h1, h2⟩, h⟩ := need_bind h
  obtain ⟨s, f, g⟩ := spec_imp_exists (give_wide_raw h v (sm.2.1 ▸ hl) h2)
  rw [f, g.eq, (give_some h).1]
  congr 4
  generalize y.length = c at hl e
  subst e
  conv_lhs => rw [← flat_index (m := m) (c := c) (l := nats v.val) (by simpa [nats] using hl)]
  simp only [List.map_flatMap, List.map_map, pointsG]
  exact List.flatMap_congr fun a ha => List.map_congr_left fun i _ => congrArg u64 (coords_lane sm.1 h1 _ _ (List.mem_range.1 ha)).symm

/-! ## Arithmetic, as the claims of the engine give it -/
theorem P_eq : ∃ p, prime.P = ok p ∧ p.val = wideP := spec_imp_exists SeedEngine.Proof.primeP_spec
theorem addP' {a b : U64} {x y} (ha : IsP a x) (hb : IsP b y) : prime.add a b ⦃ r => IsP r (x + y) ⦄ := SeedEngine.Proof.addP a b ha hb
theorem subP' {a b : U64} {x y} (ha : IsP a x) (hb : IsP b y) : prime.sub a b ⦃ r => IsP r (x - y) ⦄ := SeedEngine.Proof.subP a b ha hb
theorem mulP' {a b : U64} (h : a.val * b.val < 2 ^ 110) : prime.mul a b ⦃ r => IsP r (resP a * resP b) ⦄ := SeedEngine.Proof.mulP_spec a b h
theorem upP' {a : U64} (h : a.val < 2 ^ 17) : prime.up a ⦃ r => r.val = 330 * q * a.val + a.val / 2 ^ 16 ∧ r.val < wideP ⦄ := by
  exact SeedEngine.Proof.upP_spec a h
theorem ofSix' {v : Slice U64} (h : 6 ≤ v.val.length) : prime.Six.of v ⦃ r => r.val = v.val.take 6 ⦄ := SeedEngine.Proof.ofSix_spec v h
theorem maskG' {n : Usize} (h : n.val < 64) : gr.mask n ⦃ r => r.val = 2 ^ n.val - 1 ⦄ := by
  exact SeedEngine.Proof.inG_holds.1 n h
theorem lagrangeG' {e : small.Small} {m h : ℕ} (he : IsSmall e m) {U : U32} {a : U8} {j : Usize} (hh : h < 2 ^ m) (hU : U.val < 2 ^ h)
    (ha : a.val < 2 ^ m) (hj : j.val < h) (hj' : j.val < 32) :
    gr.lagrange e U j a ⦃ r => IsG m r fun n => weight (pointG m n) (inG m n a.val) U.val j.val ⦄ := by
  exact ((SeedEngine.Proof.inG_holds.2.2.2 e m he).2.2.2 h U a a j hh hU ha).2 hj hj'
theorem firstG' {e : small.Small} {m count : ℕ} (he : IsSmall e m) (x : Slice U64) (a : Array U64 8#usize) (hx : x.val.length = m * count) :
    gr.first e x a ⦃ r => r.val.length = count ∧
      ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < count, (nats r.val)[i]! % 2 ^ n = prG m n (elG m n a * laneG m n count x.val i) ⦄ := by
  exact (SeedEngine.Proof.scaledG_holds e m he count x x a hx).2
theorem liftsAdd' {m} (hm : Degree m) (into rho squares : Slice U64) (kept : Option (Slice U64)) (weight : U64) (h0 : 0 < squares.val.length)
    (h1 : into.val.length = m * squares.val.length) (h2 : rho.val.length = m * squares.val.length)
    (h3 : ∀ e, kept = some e → squares.val.length ≤ 64 * e.val.length) :
    lifts.add into rho squares kept weight ⦃ r out => if ∃ θ ∈ nats squares.val, Odd θ then r = .Err .Test ∧ out = into else
      r = .Ok () ∧ out.val.length = into.val.length ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < squares.val.length,
        laneG m n squares.val.length out.val i = laneG m n squares.val.length into.val i + (weight.val : GR m n) *
          liftedG (laneG m n squares.val.length rho.val i) ((nats squares.val)[i]! : ℕ) (kept.elim false (bit ·.val i)) ⦄ := by
  cases kept <;> exact SeedEngine.Proof.lifts_holds.2 m hm into rho squares _ weight h0 h1 h2 h3
theorem bitsP' (a opened : Slice U64) (count : Usize) (h0 : opened.val.length < 2 ^ 30) (h1 : count.val ≤ opened.val.length)
    (h2 : a.val.length = opened.val.length) (h3 : RedP a.val) : roots.wide.bits a opened count ⦃ r =>
      Matches (fun v l => nats v.val.val = l.map ZMod.val) r (bitsP (nats a.val) (nats opened.val) count.val) ⦄ := by
  exact (SeedEngine.Proof.wideRoots_holds a a opened count h0 h1 h2 h3).1
theorem tritsP' (a b opened : Slice U64) (count : Usize) (h0 : opened.val.length < 2 ^ 30) (h1 : count.val ≤ opened.val.length)
    (h2 : a.val.length = opened.val.length) (h3 : RedP a.val) (h4 : b.val.length = opened.val.length) (h5 : RedP b.val) :
    roots.wide.trits a b opened count ⦃ r =>
      Matches (fun v l => nats v.val.val = l.map ZMod.val) r (tritsP (nats a.val) (nats b.val) (nats opened.val) count.val) ⦄ := by
  exact (SeedEngine.Proof.wideRoots_holds a b opened count h0 h1 h2 h3).2 h4 h5

end Refine.Serac.Proof
