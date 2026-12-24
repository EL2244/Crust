import Refine.Frazil.Proof.Joined.Lays
import Refine.Frazil.Proof.Joined.Turns
import Refine.Frazil.Proof.Batch.Base
/-! # What the code reads in a state that is reached, and what it gives -/
noncomputable section
namespace Refine.Frazil.Joined
open Rust hiding words
open Aeneas Aeneas.Std Aeneas.Std.WP frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open frazil.batch (Lift)
open Refine.Frazil.Batch hiding node
variable {x : Party} {r : Run} {aes : Cipher} {m planes c : ℕ} {d : Data} {v : Vec}

theorem wide_of {n} (h : IsVec m planes (.Z n) c d v) (t : v.There) :
    ∃ l, d = .Wide l ∧ l.val.length = planes * c ∧ (planes = 1 → Under n.val l.val) := by
  cases d <;> cases v <;> simp [IsVec, Vec.There] at h t ⊢
  rename_i a y
  exact ⟨by tauto, fun c => (show y.1 = n.val by tauto) ▸ by tauto⟩
theorem words_of_bits (h : IsVec m planes .Bit c d v) (t : v.There) : ∃ l, d = .Words l ∧ l.val.length = planes * ((c + 63) / 64) := by
  cases d <;> cases v <;> simp [IsVec, Vec.There] at h t ⊢
  exact h.1
theorem point_vec (R : Runs r x) {w : Wire} {ring} (h : IsWire x.plan w.val ring c) :
    ∃ d, r.store.points.val[w.val]? = some d ∧ IsVec (Batch.deg x.plan) (Batch.deg x.plan) ring c d (x.mem.points w.val) := by
  have lt := R.store.points.1 ▸ h.1
  exact ⟨_, List.getElem?_eq_getElem lt, h.2.1 ▸ h.2.2 ▸ R.store.points.2 _ lt⟩
theorem public_vec (R : Runs r x) {u : Public} {ring} (h : IsShown x.plan u.val ring c) :
    ∃ d, r.store.publics.val[u.val]? = some d ∧ IsVec (Batch.deg x.plan) 1 ring c d (x.mem.publics u.val) := by
  have lt := R.store.publics.1 ▸ h.1
  exact ⟨_, List.getElem?_eq_getElem lt, h.2.1 ▸ h.2.2.1 ▸ (R.store.publics.2 _ lt).resolve_right (fun c => h.2.2.2 c.1)⟩

section
variable (E : Engine) (W : Words64) (h : Reached aes x) (R : Runs r x) (s : x.stage ≠ .Joined) (s' : x.stage ≠ .Stopped)
include E W h s s'
theorem told_there {u ring t} (T : Told x.plan u ring c t) (ht : t ≤ x.done) : (x.mem.publics u.val).There :=
  let ⟨_, p, a, b, e, f⟩ := T
  E.publics W aes x h s s' p a (e.trans ht) (f.imp_right .inr) u b
include R
theorem told_wide {u n t} (T : Told x.plan u (.Z n) c t) (ht : t ≤ x.done) : Sized c (2 ^ n.val) (numbers r.store.publics u) := by
  obtain ⟨d, e, i⟩ := public_vec R T.1
  obtain ⟨l, rfl, a, b⟩ := wide_of i (told_there E W h s s' T ht)
  simp only [numbers, e]
  exact ⟨by simpa using a, b rfl⟩
theorem told_large (L : Larger) {u t} (T : Told x.plan u .Large c t) (ht : t ≤ x.done) : Sized c Large.P (numbers r.store.publics u) := by
  obtain ⟨d, e, i⟩ := public_vec R T.1
  obtain ⟨l, rfl, a⟩ := L.reads _ _ _ _ _ i (told_there E W h s s' T ht)
  simpa only [numbers, e] using a
theorem told_bits {u t} (T : Told x.plan u .Bit c t) (ht : t ≤ x.done) : c ≤ 64 * (packedBits r.store.publics u).length := by
  obtain ⟨d, e, i⟩ := public_vec R T.1
  obtain ⟨l, rfl, a⟩ := words_of_bits i (told_there E W h s s' T ht)
  simp only [packedBits, e, a]; omega
theorem lifted_holds (p : x.Prepares) {t l} (T : Lifted x.plan c t l) (ht : t ≤ x.done) : Holds r (Batch.deg x.plan) c l := by
  obtain ⟨n, ⟨i, o, b, G, a, e⟩, sq, kp⟩ := T
  refine ⟨?_, fun u hu => (told_wide E W h R s s' (sq u hu) ht).1, fun u hu => told_bits E W h R s s' (kp u hu) ht⟩
  obtain ⟨d, e', j⟩ := point_vec R i
  obtain ⟨l, rfl, a, -⟩ := wide_of j (E.points W aes x h s s' p _ o ⟨b.1, b.2.1.trans (Nat.zero_le _), b.2.2⟩ (.inl ⟨G, a, e⟩)
    (.inl (by rw [i.2.1]; simp)))
  simpa only [numbers, e'] using a
theorem known_bits {w j} (T : Known x.plan w c j) (me : x.me < x.plan.terms.n.val ∧ x.me ≠ j) : c ≤ 64 * (packedBits r.store.values w).length := by
  obtain ⟨i, o, d, k⟩ := T
  have lt := R.store.values.1 ▸ i.1
  obtain ⟨l, e, a⟩ := words_of_bits (i.2.1 ▸ i.2.2 ▸ R.store.values.2 _ lt) (E.values W aes x h s s' _ o i.1 d (k _ me.1 me.2))
  simp only [packedBits, List.getElem?_eq_getElem lt, e, a]; omega
theorem output_bits (p : x.Prepares) {w} (T : Output x.plan w c) (ht : x.done = rounds x.plan) :
    (packedBits r.store.points w).length = Batch.deg x.plan * ((c + 63) / 64) := by
  obtain ⟨i, o, b, e, f⟩ := T
  obtain ⟨d, e', j⟩ := point_vec R i
  obtain ⟨l, rfl, a⟩ := words_of_bits j (E.points W aes x h s s' p _ o (ht ▸ b) (.inr e) (.inr f))
  simpa only [packedBits, e'] using a
end

/-! ## Gifts -/
/-- The plan takes these points after round t. -/
def Welcome (G : Plan) (t : ℕ) (g : Wire × List ℕ) : Prop := ∃ ring c v, IsWire G g.1.val ring c ∧ (node G g.1.val).op = .Given ∧
  t ≤ (node G g.1.val).ready.val ∧ IsVec (Batch.deg G) (Batch.deg G) ring c (.Wide (words g.2)) v ∧ v.There ∧
  ∀ h l, v = .two h l → h = Batch.heldBits G g.1.val
theorem gives (l : List (Wire × List ℕ)) (h : Reached aes x) (R : Runs r x) (s : x.stage = .Ready) (ok : ∀ g ∈ l, Welcome x.plan x.done g) :
    ∃ y, Reached aes y ∧ Runs (l.foldl give r) y ∧ Same x y ∧ y.stage = .Ready := by
  induction l generalizing r x with
  | nil => exact ⟨x, h, R, .refl x, s⟩
  | cons g l ih =>
    obtain ⟨ring, c, v, a, b, e, f, t, u⟩ := ok g (by simp)
    obtain ⟨h', R'⟩ := give_runs h R ⟨a, b, .inl s, e⟩ f t u
    exact ih (x := x.give g.1.val v) h' R' s fun g m => ok g (by simp [m])
theorem gives_all (l : List (Wire × List ℕ)) (h : Reached aes x) (R : Runs r x) (s : x.stage = .Ready) (ok : ∀ g ∈ l, Welcome x.plan x.done g) :
    ∃ y, Reached aes y ∧ Runs (l.foldl give r) y ∧ Same x y ∧ ∀ w, (x.mem.points w).There ∨ w ∈ l.map (·.1.val) → (y.mem.points w).There := by
  induction l generalizing r x with
  | nil => exact ⟨x, h, R, .refl x, fun w t => t.elim id nofun⟩
  | cons g l ih =>
    obtain ⟨ring, c, v, a, b, e, f, t, u⟩ := ok g (by simp)
    obtain ⟨h', R'⟩ := give_runs h R ⟨a, b, .inl s, e⟩ f t u
    obtain ⟨y, p, q, z, k⟩ := ih (x := x.give g.1.val v) h' R' s fun g m => ok g (by simp [m])
    refine ⟨y, p, q, z, fun w hw => k w ?_⟩
    by_cases c : w = g.1.val
    · exact .inl (by simpa [Party.give, c] using t)
    · exact hw.imp (fun i => by simpa [Party.give, Function.update_of_ne c] using i) fun i => by simpa [c] using i
theorem nats_words {l : List ℕ} (h : l.length < 2 ^ 32) (b : ∀ a ∈ l, a < 2 ^ 64) : nats (words l).val = l := by
  rw [Frazil.Batch.words, toVec_val (by simpa), nats, List.map_map]
  exact (List.map_congr_left fun a ha => Nat.mod_eq_of_lt (b a ha)).trans (List.map_id _)
theorem given_wire {G : Plan} {w ring} (h : Given G w ring c) : IsWire G w.val ring c ∧ (node G w.val).op = .Given := by
  obtain ⟨y, e, a, b, d⟩ := h
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  simp [IsWire, node, lt, a, b, d]
theorem node_eq {G : Plan} {w : ℕ} (h : w < G.nodes.val.length) : Frazil.Batch.node G w = node G w := by
  simp [Frazil.Batch.node, node, h]
theorem welcome_wide {G : Plan} {w n h t} (g : Given G w (.Z n) c) (hm : Degree m) (e : Batch.deg G = m) (hn : 1 ≤ n.val) (hh : h = Batch.held G n.val)
    (le : n.val ≤ h ∧ h ≤ 41) (hc : c ≤ 2 ^ 20) (ht : t ≤ (node G w.val).ready.val) (y : ℕ → GR m h) : Welcome G t (w, Frazil.planes c y) := by
  obtain ⟨i, o⟩ := given_wire g
  have m8 : 2 ≤ m ∧ m ≤ 8 := by rcases hm with e | e | e <;> omega
  have len := planes_length c y
  have lt := planes_lt hm (by omega) (count := c) y
  have small : (Frazil.planes c y).length < 2 ^ 32 := by rw [len]; nlinarith
  have val := nats_words small fun a ha => (lt a ha).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  refine ⟨_, c, .two h (pointsZ m h m c (words (Frazil.planes c y)).val), i, o, ht, ?_, by simp [Vec.There], fun h' l e => ?_⟩
  · rw [e]
    refine ⟨⟨n, rfl, hn, le.1, le.2, fun c => by omega⟩, by rw [words_length small, len], fun a ha => lt _ ?_, rfl⟩
    rw [← val]; exact List.mem_map_of_mem ha
  · cases e
    rw [Batch.heldBits, i.2.1]
    exact hh.trans (if_neg fun ⟨_, _, c, _⟩ => by rw [o] at c; cases c).symm
theorem welcome_large (L : Larger) {G : Plan} {w t} (g : Given G w .Large c) (hc : c ≤ 2 ^ 20) (ht : t ≤ (node G w.val).ready.val)
    (y : ℕ → ZMod Large.P) : Welcome G t (w, residues c y) := by
  obtain ⟨i, o⟩ := given_wire g
  have len : (residues c y).length = c := by simp [residues]
  have lt : ∀ a ∈ residues c y, a < Large.P := fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact ZMod.val_lt _
  have val := nats_words (l := residues c y) (by omega) fun a ha => (lt a ha).trans (by decide)
  obtain ⟨v, a, b, d⟩ := L.holds (Batch.deg G) (Batch.deg G) c (words (residues c y))
    ⟨by rw [words_length (by omega), len], fun a ha => lt _ (val ▸ List.mem_map_of_mem ha)⟩
  exact ⟨_, c, v, i, o, ht, a, b, fun h l e => absurd e (d h l)⟩

end Refine.Frazil.Joined
