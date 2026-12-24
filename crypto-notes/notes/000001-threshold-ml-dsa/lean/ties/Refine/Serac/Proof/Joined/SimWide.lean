import Refine.Serac.Proof.Joined.Sim
import Refine.SeedEngine.Proof.Galois
/-! # Turns on values modulo 2^n and P -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch.Build (vec vec_val)
open Refine.SeedEngine.Batch.Proof.Safe
open Refine.NunatakCores (Source)
open Refine.NunatakCores.Prep.Sound (Ok source_free)
open Turn
variable {aes : Cipher} {r : run.Run} {x : Party} {w : Wire} {u : Public} {m k c : ℕ} {n : Usize} {d : store.Data} {v : Vec}

/-! ## Reads -/
theorem wides_finds (h : IsVec m k (.Z n) c d v) (t : v.There) (h0 : 0 < c) (hc : c < 2 ^ 32) :
    Finds (wides k (d, c)) r fun l => l.length = k * c ∧ (k = 1 → ∀ a ∈ l, a.val < 2 ^ n.val) := by
  cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false, and_false] at h <;> try exact absurd rfl t
  obtain ⟨⟨n', e, -, -, -, one⟩, l, under, -⟩ := h
  cases e
  exact .need ⟨l, h0, hc⟩ (.pure ⟨l, fun e a ha => one e ▸ under a ha⟩)
theorem ring_finds {h : ℕ} (i : IsVec m m (.Z n) c d v) (t : v.There) (h0 : 0 < c) (hc : c < 2 ^ 32) : Finds (ring m h (d, c)) r (·.length = c) :=
  .map ((wides_finds i t h0 hc).mono fun _ _ => by simp [pointsG])
theorem numbers_finds (i : IsVec m 1 (.Z n) c d v) (t : v.There) (h0 : 0 < c) (hc : c < 2 ^ 32) :
    Finds (numbers (d, c)) r fun l => l.length = c ∧ ∀ a ∈ l, a < 2 ^ n.val :=
  .map ((wides_finds i t h0 hc).mono fun l ⟨a, b⟩ => ⟨by simpa [nats] using a, fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact b rfl z hz⟩)
theorem primes_finds (h : IsVec m k .P c d v) (t : v.There) (h0 : 0 < c) (hc : c < 2 ^ 32) :
    Finds (primes (d, c)) r (·.length = c) := by
  cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false, and_false] at h <;> try exact absurd rfl t
  obtain ⟨-, l, red, -⟩ := h
  exact .bind (Q := (· = _)) (.need ⟨by simpa using l, h0, hc⟩ (.pure rfl)) fun _ q => q ▸ .need red (.pure (by simp [l]))
theorem lifted_finds {h : ℕ} {y : Wire × Public} {n' : Usize} {under : Option Public} (R : Batch.Runs r x) (hp : Plain x.plan)
    (a : IsWire x.plan y.1.val (.Z n) c) (ta : (x.mem.points y.1.val).There) (b : IsShown x.plan y.2.val (.Z n') c) (tb : (x.mem.publics y.2.val).There)
    (e : ∀ u ∈ under, IsShown x.plan u.val .Bit c ∧ (x.mem.publics u.val).There) : Finds (lifted (deg x.plan) h c y under) r (·.length = c) := by
  obtain ⟨h0, hc⟩ := wire_small hp a
  unfold lifted
  refine read_finds (point_finds R a) fun _ i => (ring_finds i ta h0 hc).bind fun ϱ l1 => ?_
  refine (told_finds R b).bind fun ⟨_, c'⟩ ⟨e2, j⟩ => ?_
  obtain rfl : c = c' := e2.symm
  refine (numbers_finds j tb h0 hc).bind fun θ l2 => Finds.bind (Q := (·.length = c)) ?_ fun z l3 => .need ⟨l1, l2.1, l3⟩ ?_
  · cases under with
    | none => exact .pure (by simp)
    | some u => exact read_finds (told_finds R (e u rfl).1) fun _ i => clear_finds i (e u rfl).2 hc
  · dsimp only
    split
    · exact (Finds.throw (Q := fun _ => False) _).bind fun _ f => f.elim
    · exact .pure (by simp)
/-- Points other than bits are there once their round is past. -/
theorem past_there (h : Ok x) {w : ℕ} (f : Free x.plan w) (o : (node x.plan w).ring ≠ .Bit) (t : (node x.plan w).ready.val < x.done) :
    (x.mem.points w).There := by
  have := rounds_lt h.W h.plain
  have := h.good.1.2.2.2
  have := read_other f.1 o
  exact h.at.1.points h.prepares _ f (.inl t) (by omega)
theorem drawn_there (h : Ok x) {ring f} (s : Source x.plan w ring c f) (o : ring ≠ .Bit) : (x.mem.points w.val).There := by
  obtain ⟨fr, dr⟩ := source_free h.good.1.2.1 s
  have := rounds_lt h.W h.plain
  have := h.good.1.2.2.2
  have := read_other fr.1 (s.1.1.2.1 ▸ o)
  exact h.at.1.points h.prepares _ fr (.inr (.inr dr)) (by omega)

/-! ## Gifts -/
theorem give_held (h : Sim aes r x) {ring} (m : x.MayGive w.val ring c) (i : IsVec (deg x.plan) (deg x.plan) ring c d v) (t : v.There)
    (hh : ∀ k l, v = .two k l → k = heldBits x.plan w.val) : Goes aes (give w ring c d) r x fun _ y => (y.mem.points w.val).There := by
  have R := h.runs
  obtain ⟨⟨a, rfl, rfl⟩, o, un⟩ := id m
  have R' : Batch.Runs { r with store.points := vec (r.store.points.val.set w.val d) } (x.give w.val v) :=
    R.staged.put (R.store.set_point i (set_val ..) hh)
  obtain ⟨s, l⟩ := h.next R' (.give _ _ _ d v m i t hh) (h.ok.grows (grows_points (by rintro ⟨_, _, e⟩; simp [o] at e) t
    (fun b => isK_of_isVec (b ▸ i) t) fun _ => un.2) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
  refine ⟨.ok (), _, _, if_pos ?_, s, l, fun _ _ => give_there t⟩
  rw [plan_eq R]
  exact ⟨a, R.store.points.1 ▸ a, rfl, rfl, (wire_small h.ok.plain m.1).2, o, until_of R un⟩
theorem held_eq {P : Plan} (hp : Plain P) (n : ℕ) : Turn.held P n = Batch.held P n ∧ checkBits P ≤ 41 := by
  obtain ⟨-, b, -, hb, sub⟩ := hp.rings
  have one : ∀ f ∈ P.folds.val, ∀ a, f.ring = .L a → a = b := fun f hf a e => by
    simpa [e] using sub.subset (List.mem_map_of_mem (f := (·.ring)) hf)
  unfold Turn.held Batch.held checkBits
  simp only [hp.kind.1, Option.elim, ite_self, Nat.max_zero]
  generalize P.folds.val = l at one
  have m (l : List ℕ) (a : ℕ) : (l ++ [a]).foldr max 0 = max (l.foldr max 0) a := by induction l <;> simp_all [max_assoc]
  refine And.imp_right (fun h => Nat.le_trans h hb) ?_
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l f ih =>
    obtain ⟨i1, i2⟩ := ih fun g hg => one g (by simp [hg])
    rw [List.foldl_append, List.map_append, List.map_singleton, m, i1]
    cases e : f.ring <;> simp only [List.foldl_cons, List.foldl_nil, e, Nat.max_zero, true_and, i2]
    cases one f (by simp) _ e
    rw [max_eq_right i2]
    exact ⟨by split <;> rfl, le_rfl⟩
theorem giveRing_goes {h : ℕ} (s : Sim aes r x) {y : List (GR (deg x.plan) h)} (m : x.MayGive w.val (.Z n) y.length) (e : h = Turn.held x.plan n.val) :
    Goes aes (giveRing (deg x.plan) h w n y) r x fun _ z => (z.mem.points w.val).There := by
  have hp := s.ok.plain
  have hy := (wire_small hp m.1).2
  have dl := @deg_le x.plan
  have d2 : deg x.plan ≠ 1 := by have := hp.degree; unfold Degree at this; omega
  obtain ⟨e1, e2⟩ := held_eq hp n.val
  have ok : 1 ≤ n.val ∧ n.val ≤ 41 := by
    have := (hp.nodes _ m.1.1).1
    rw [m.1.2.1] at this
    simpa [RingOk, PlainRing, WideRing, ShortRing] using this
  have hh : n.val ≤ h ∧ h ≤ 41 := by rw [e, e1]; unfold Batch.held; split <;> omega
  set L := (List.range (deg x.plan)).flatMap fun c => y.map fun a => u64 (coordsG (deg x.plan) h a)[c]! with hL
  have len : L.length = deg x.plan * y.length := by simp [hL, List.length_flatMap]
  have v : (vec L).val = L := by
    have : L.length ≤ Usize.max := by
      have := Nat.mul_le_mul_right y.length dl
      have : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, s.ok.W]
      omega
    simp [Build.vec, this]
  refine .after (.look rfl (Q := (· = r)) rfl) (fun _ q => ?_) s
  subst q
  refine .need ⟨s.runs.fixed.2.2.2.2, by rw [plan_eq s.runs, e], by omega, by omega⟩ (give_held s m (d := .Wide (vec L))
    (v := .two h (pointsZ _ h _ _ (vec L).val)) ⟨⟨n, rfl, ok.1, hh.1, hh.2, fun a => absurd a d2⟩, by rw [v, len], ?_, rfl⟩ (by simp [Vec.There]) ?_)
  · rw [v]
    intro a ha
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    have sp := SeedEngine.Proof.coordsOn_spec (SeedEngine.Proof.monic_G hp.degree h) (SeedEngine.Proof.degree_G hp.degree (by omega : 1 ≤ h)) b
    have lt : (coordsG (deg x.plan) h b)[c]! < 2 ^ h := by
      have hc' : c < (coordsG (deg x.plan) h b).length := (List.mem_range.1 hc).trans_eq sp.1.symm
      rw [getElem!_pos (coordsG (deg x.plan) h b) c hc']; exact sp.2.1 _ (List.getElem_mem hc')
    rw [val_u64, Nat.mod_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; exact lt
  · intro k l q
    cases q
    rw [heldBits, m.1.2.1]
    dsimp only
    rw [if_neg (by rintro ⟨_, _, q, -⟩; simp [m.2.1] at q), e, e1]
theorem givePrimes_goes (h : Sim aes r x) {y : List Fp} (m : x.MayGive w.val .P y.length) :
    Goes aes (givePrimes w y) r x fun _ z => (z.mem.points w.val).There := by
  have hy := (wire_small h.ok.plain m.1).2
  refine give_held h m (v := .big _) ⟨rfl, by rw [vec_val (by simpa)]; simp, ?_, rfl⟩ (by simp [Vec.There]) (by simp)
  rw [vec_val (by simpa)]
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  have := ZMod.val_lt b
  rw [val_u64, Nat.mod_eq_of_lt (this.trans (by decide))]; exact this

end Refine.Serac.Proof.Joined
