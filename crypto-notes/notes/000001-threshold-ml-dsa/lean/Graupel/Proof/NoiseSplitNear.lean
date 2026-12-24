import Graupel.Proof.NoiseSplitMaps
import Graupel.Proof.NoiseSplitWide
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
open Graupel.RingOk (X)

def Near (h : Hidden) (sub : Bool) (c : RingSk × RingSk) (v : RingSk) (B : ℝ) : Prop :=
  ∃ N k, wide N ≤ B ∧ phase h sub c = v + N + Q * k
variable {h : Hidden} {sub : Bool} {c d : RingSk × RingSk} {v w : RingSk} {A B : ℝ} {sw : Switch}
theorem near_self (h : Hidden) (sub : Bool) (c : RingSk × RingSk) : Near h sub c (h.phase sub c) 0 :=
  ⟨0, 0, wide_zero.le, by simp [phase_eq]⟩
theorem Near.mono (H : Near h sub c v A) (e : v = w) (le : A ≤ B) : Near h sub c w B := by
  obtain ⟨N, k, a, b⟩ := H; exact ⟨N, k, a.trans le, e ▸ b⟩
theorem Near.add (H : Near h sub c v A) (K : Near h sub d w B) : Near h sub (c + d) (v + w) (A + B) := by
  obtain ⟨N, k, a, b⟩ := H; obtain ⟨N', k', a', b'⟩ := K
  exact ⟨N + N', k + k', (wide_add ..).trans (add_le_add a a'), by rw [map_add, b, b']; ring⟩
theorem Near.minus (H : Near h sub c v A) (K : Near h sub d w B) : Near h sub (c - d) (v - w) (A + B) := by
  obtain ⟨N, k, a, b⟩ := H; obtain ⟨N', k', a', b'⟩ := K
  exact ⟨N - N', k - k', (wide_sub ..).trans (add_le_add a a'), by rw [map_sub, b, b']; ring⟩
theorem Near.root (H : Near h sub c v B) {a : RingSk} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) : Near h sub (a • c) (a * v) B := by
  obtain ⟨N, k, p, q⟩ := H
  exact ⟨a * N, a * k, (wide_root N hn ha).trans p, by rw [map_smul, q, smul_eq_mul]; ring⟩
theorem Near.turn (H : Near h sub c v B) (s : ℕ) : Near h sub (RingSk.ofOk X ^ s • c) (RingSk.ofOk X ^ s * v) B :=
  H.root (n := 512) (by norm_num) (by rw [← pow_mul, mul_comm, pow_mul, X_one, one_pow])
theorem Near.five (H : Near h sub c v B) (s : ℕ) : Near h sub (RingSk.zeta5 ^ s • c) (RingSk.zeta5 ^ s * v) B :=
  H.root (n := 5) (by norm_num) (by rw [← pow_mul, mul_comm, pow_mul, zeta5_prim.pow_eq_one, one_pow])

def Acts (h : Hidden) (sw : Switch) (n : Name) (sub : Bool) : Prop :=
  ∀ ⦃c v B⦄, Near h false c v B → Near h sub (sw n c) (n.map v) (B + gain n)
theorem acts_of (hG : Gain) {G n} (hB : Bounded G h) (hn : n.shape.1 ≠ .square) (H : ∀ c, Applies G n 6 c (sw n c)) :
    Acts h sw n n.sub := by
  rintro c v B ⟨N, k, a, b⟩
  obtain ⟨N', a', b'⟩ := hG G h n c _ hB.toDealt (by cases n; exacts [hB.keys _, hB.made _]) (H c)
  obtain ⟨k', b'⟩ := (cong_iff ..).1 b'
  refine ⟨n.map N + N', n.map k + k', (wide_add ..).trans (add_le_add ((wide_map ..).trans_le a) a'), ?_⟩
  have e := congrArg n.map b
  rw [phase_apply, map_add, map_mul, map_add, map_add, map_mul, map_natCast, show key h false = h.S from rfl] at e
  rw [← phase_eq, b', Name.payload, if_neg hn]
  linear_combination e
def used : List Name := [frob, rs 0, rs 1, rs 3, rs 4, rs 5, rs 6, rs 7, rs 8, gol 1, gol 2, gol 3, gol 4, gol 5, z2, z4]
structure Ready (h : Hidden) (sw : Switch) : Prop where
  (main : ∀ n ∈ used, Acts h sw n false) (last : ∀ ⦃c v B⦄, Near h false c v B → Near h true (sw ks1 c) v (B + gain ks1))
theorem ready_of (hG : Gain) {G} (hB : Bounded G h) (H : Rounds G sw) : Ready h sw := by
  have f : ∀ n ∈ used, n.shape.1 ≠ .square ∧ n.sub = false := by decide +kernel
  exact ⟨fun n hn => (f n hn).2 ▸ acts_of hG hB (f n hn).1 (H n (List.mem_cons_of_mem _ hn)),
    acts_of hG hB (n := ks1) (by decide +kernel) (H _ List.mem_cons_self)⟩
theorem Ready.plus (S : Ready h sw) {ks : List Name} (hk : ∀ n ∈ ks, n ∈ used) (H : Near h false c v B) :
    Near h false (Noise.plus sw c ks) (added v ks) ((ks.length + 1) * B + (ks.map gain).sum) := by
  induction ks with
  | nil => simpa [Noise.plus, added] using H
  | cons n ks ih =>
    have := (ih fun m hm => hk m (List.mem_cons_of_mem _ hm)).add (S.main n (hk n List.mem_cons_self) H)
    simp only [Noise.plus, added, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    rw [add_comm (sw n c), ← add_assoc]
    exact this.mono (by ring) (le_of_eq (by push_cast; ring))
def early : ℝ := 6 * (gain (gol 1) + gain (gol 2) + gain (gol 3) + gain (gol 4)) + 3 * gain (gol 5) + (gain z2 + gain z4)
theorem Ready.sweep (S : Ready h sw) (H : Near h false c v B) : Near h false (Noise.sweep sw c) (swept v) (30 * B + early) :=
  (S.plus (ks := [z2, z4]) (by simp [used]) (S.plus (ks := [gol 5]) (by simp [used])
    (S.plus (ks := [gol 1, gol 2, gol 3, gol 4]) (by simp [used]) H))).mono rfl (le_of_eq (by simp [early]; ring))
theorem Ready.double (S : Ready h sw) {n} (hn : n ∈ used) (H : Near h false c v B) :
    Near h false (Noise.plus sw c [n]) (v + n.map v) (2 * B + gain n) :=
  (S.plus (ks := [n]) (by simpa) H).mono (by simp [added]) (le_of_eq (by simp [one_add_one_eq_two]))
theorem Ready.less (S : Ready h sw) {n} (hn : n ∈ used) (H : Near h false c v B) :
    Near h false (c - sw n c) (v - n.map v) (2 * B + gain n) := (H.minus (S.main n hn H)).mono rfl (le_of_eq (by ring))
def merged (n : Name) (s : ℕ) (a b : RingSk) : RingSk := a + RingSk.ofOk X ^ s * b + n.map (a - RingSk.ofOk X ^ s * b)
theorem Ready.merge (S : Ready h sw) {n} (hn : n ∈ used) (s : ℕ) (H : Near h false c v B) (K : Near h false d w B) :
    Near h false (Noise.merge sw n s c d) (merged n s v w) (4 * B + gain n) :=
  ((H.add (K.turn s)).add (S.main n hn (H.minus (K.turn s)))).mono rfl (le_of_eq (by ring))
end Graupel.Proof.Noise.Walk
