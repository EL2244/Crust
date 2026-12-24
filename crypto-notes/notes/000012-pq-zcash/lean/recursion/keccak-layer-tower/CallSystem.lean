import VirtualKeccakTrace
import Words.KeccakField

/-! Lemma 8 with chained calls, and its instance for Keccak-f[1600] with the rate of SHAKE128. -/
open Finset
namespace VirtualKeccak
open LayeredSumcheck.AndLayerRounds

/-- N calls; call c starts from the constant k c, or from the output of an earlier call -/
structure Calls (N : ℕ) (V : Type) where
  par : Fin N → Option (Fin N)
  lt : ∀ c c', par c = some c' → c' < c
  k : Fin N → V

namespace Calls
variable {N : ℕ} {V M : Type} [AddCommGroup V] (S : Calls N V) (f : V → V) (pad : M → V)

/-- the start state of call c, given the outputs o -/
def start (o : Fin N → V) (c : Fin N) : V := (S.par c).elim (S.k c) o

/-- the outputs of the calls on blocks m -/
def out (m : Fin N → M) (c : Fin N) : V :=
  f ((match h : S.par c with | none => S.k c | some c' => out m c') + pad (m c))
termination_by c
decreasing_by exact S.lt _ _ h

lemma out_eq (m c) : S.out f pad m c = f (S.start (S.out f pad m) c + pad (m c)) := by
  rw [out, start]
  split <;> rename_i h <;> simp [h]

lemma eq_out {m o} (h : ∀ c, o c = f (S.start o c + pad (m c))) : o = S.out f pad m := by
  funext c
  induction c using WellFoundedLT.induction with | _ c ih => ?_
  rw [h, out_eq]
  congr 2
  unfold start
  rcases e : S.par c with _ | c'
  · rfl
  · exact ih c' (S.lt _ _ e)

/-- From circuit read-outs for independent calls to chained ones. ok is the first group of equations, Cap the
second, Φ the third; msg reads the blocks from a witness. -/
lemma chain {W : Type} (ok : W → Prop) (vin vout : W → Fin N → V) (blk : V → M) (Cap : V → Prop)
    (hb : ∀ m, blk (pad m) = m) (hc : ∀ x, Cap x ↔ pad (blk x) = x)
    (h1 : ∀ w, ok w → ∀ c, vout w c = f (vin w c)) (h2 : ∀ x, ∃! w, ok w ∧ vin w = x)
    (Φ : (Fin N → M) → (Fin N → V) → Prop) :
    let msg := fun w c => blk (vin w c - S.start (vout w) c)
    Set.BijOn msg {w | ok w ∧ (∀ c, Cap (vin w c - S.start (vout w) c)) ∧ Φ (msg w) (vout w)}
      {m | Φ m (S.out f pad m)} := by
  intro msg
  have vi : ∀ w, (∀ c, Cap (vin w c - S.start (vout w) c)) → ∀ c,
      vin w c = S.start (vout w) c + pad (msg w c) := fun w h c => by
    rw [show pad (msg w c) = _ from (hc _).1 (h c)]; abel
  have vo : ∀ w, ok w → (∀ c, Cap (vin w c - S.start (vout w) c)) → vout w = S.out f pad (msg w) :=
    fun w a b => S.eq_out f pad fun c => by rw [h1 w a, ← vi w b]
  refine ⟨fun w ⟨a, b, c⟩ => by rwa [vo w a b] at c, fun w ⟨a, b, _⟩ w' ⟨a', b', _⟩ e => ?_, fun m hm => ?_⟩
  · refine (h2 (vin w)).unique ⟨a, rfl⟩ ⟨a', funext fun c => ?_⟩
    rw [vi w b, vi w' b', vo w a b, vo w' a' b', e]
  · obtain ⟨w, ⟨a, e⟩, -⟩ := h2 fun c => S.start (S.out f pad m) c + pad (m c)
    have o : vout w = S.out f pad m := funext fun c => by rw [h1 w a, e]; exact (S.out_eq f pad m c).symm
    have d : ∀ c, vin w c - S.start (vout w) c = pad (m c) := fun c => by rw [o, e]; simp
    have mm : msg w = m := funext fun c => by simp only [msg, d, hb]
    exact ⟨w, ⟨a, fun c => by rw [d, hc, hb], by rwa [mm, o]⟩, mm⟩
end Calls

/-- **Lemma 8.** One circuit of depth j, with linear read-outs, serves every system of N chained calls of R rounds
with c+1 committed states each. Its witnesses, those that meet the junctions, the equations Cap on the capacity and
any condition Φ on blocks and outputs, are in bijection with the blocks that meet Φ. -/
theorem call_system {Row I M : Type} [Fintype Row] [Fintype I] (Lin : (Row → R5) ≃ₗ[K] (Row → R5))
    (rc : ℕ → Row → R5) {N R j c n1 n2 a : ℕ} (hs : Split n1 n2) (hj : 1 ≤ j)
    (hR : R ≤ (c + 1) * (j + j / 2)) (n m2 : ℕ → ℕ)
    (hn : ∀ t, N * (c + 1) * Fintype.card Row * (3 + if t % 2 = 0 then n1 else n2) ≤ n t * Fintype.card I)
    (e : (Fin a → K) ≃ₗ[K] K × (Fin N × Fin (c+1) → Row → R5))
    (pad : M → Row → R5) (blk : (Row → R5) → M) (Cap : (Row → R5) → Prop)
    (hb : ∀ m, blk (pad m) = m) (hc : ∀ x, Cap x ↔ pad (blk x) = x) :
    ∃ (q : ℕ) (C : Circ K I a q) (one : (Fin q → K) →ₗ[K] K)
      (jun : (Fin q → K) →ₗ[K] (Fin N × Fin c → Row → R5)) (vin vout : (Fin q → K) →ₗ[K] (Fin N → Row → R5)),
      (∀ f, C.total f = ∑ t ∈ range j, f (n t) (m2 t)) ∧
      ∀ (S : Calls N (Row → R5)) (Φ : (Fin N → M) → (Fin N → Row → R5) → Prop),
        let d := fun w l => vin (C.eval w) l - S.start (vout (C.eval w)) l
        Set.BijOn (fun w l => blk (d w l))
          {w | (one (C.eval w) = 1 ∧ jun (C.eval w) = 0) ∧ (∀ l, Cap (d w l)) ∧
            Φ (fun l => blk (d w l)) (vout (C.eval w))}
          {m | Φ m (S.out (fwd Lin rc 0 R) pad m)} := by
  obtain ⟨q, C, one, jun, vin, vout, h0, h1, h2⟩ :=
    layer_circuit (Cl := Fin N) (I := I) Lin rc hs hj hR n m2 (by simpa using hn) e
  exact ⟨q, C, one, jun, vin, vout, h0, fun S Φ => S.chain _ pad _ (fun w => vin (C.eval w))
    (fun w => vout (C.eval w)) blk Cap hb hc (fun w h => h1 w h.1 h.2)
    (fun x => by simpa only [and_assoc] using h2 x) Φ⟩

/-! ### FIPS 202 -/

/-- the offsets of step rho, at (x, y) -/
def offs (x y : ZMod 5) : ZMod 64 :=
  (![![0, 36, 3, 41, 18], ![1, 44, 10, 45, 2], ![62, 6, 43, 15, 61], ![28, 55, 25, 21, 56],
    ![27, 20, 39, 8, 14]] : Fin 5 → Fin 5 → ZMod 64) x y
/-- the round constants of step iota -/
def RC : List ℕ := [0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081,
  0x8000000000008009, 0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b, 0x8000000000008089,
  0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081,
  0x8000000000008080, 0x80000001, 0x8000000080008008]
/-- the place of bit (x, y, z) in the string of 1600 bits -/
def place (r : ZMod 5 × ZMod 64) (x : ZMod 5) : ℕ := 64 * (5 * r.1.val + x.val) + r.2.val
def bit (n i : ℕ) : K := if n.testBit i then 1 else 0
/-- the state whose string is the binary expansion of n, lowest bit first -/
def ofNat (n : ℕ) : St := fun r x => bit n (place r x)
/-- the 24 rounds in layer form -/
noncomputable def Fast.keccakF : St → St := fwd (keccakLin offs) (fun r => ofNat (RC.getD r 0)) 0 24
/-- Keccak-f[1600] -/
def keccakF : St → St := Words.Field.keccakP 24

open Words.Field in
theorem keccakF_eq_fast : keccakF = Fast.keccakF := funext fun s => by
  have e (n : ℕ) : fwd (keccakLin offs) (fun r => ofNat (RC.getD r 0)) 0 n s = (List.range n).foldl
      (fun s i => rnd (keccakLin offs) (fun r => ofNat (RC.getD r 0)) (24 - 24 + i) s) s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl
  rw [keccakF, Fast.keccakF, e]
  refine (eq_keccakP (Agree.Keccak.rounds_eq cube (fun _ => True) (fun s i => rnd _ _ i s)
    (fun s _ i hi => ⟨trivial, ?_⟩) le_rfl s trivial).2).symm
  refine round_eq (t := theta s) (b := keccakLin offs s) (off := offs) hi (by decide) (fun y z x => ?_)
    (fun _ _ _ => rfl) fun y z x => ?_
  · simp [theta, par]
  · rw [add_comm _ 1]; rfl

/-- a block of 1344 bits followed by 256 zeros -/
def pad (m : Fin 1344 → K) : St := fun r x => if h : place r x < 1344 then m ⟨_, h⟩ else 0
/-- the first 1344 bits -/
def blk (s : St) (i : Fin 1344) : K := s ((i / 320 : ℕ), (i % 64 : ℕ)) (i / 64 % 5 : ℕ)

lemma place_blk (i : Fin 1344) : place ((i / 320 : ℕ), (i % 64 : ℕ)) (i / 64 % 5 : ℕ) = i := by
  have := i.2
  simp only [place, ZMod.val_natCast]; omega
lemma blk_pad (m) : blk (pad m) = m := funext fun i => by
  simp only [blk, pad, place_blk, i.2, dite_true]
lemma blk_place (s : St) (r x) (h : place r x < 1344) : blk s ⟨_, h⟩ = s r x := by
  have h1 := r.1.val_lt
  have h2 := r.2.val_lt
  have h3 := x.val_lt
  have a : place r x / 320 = r.1.val := by unfold place; omega
  have b : place r x % 64 = r.2.val := by unfold place; omega
  have c : place r x / 64 % 5 = x.val := by unfold place; omega
  simp only [blk, a, b, c, ZMod.natCast_zmod_val]
lemma cap_iff (s : St) : (∀ r x, 1344 ≤ place r x → s r x = 0) ↔ pad (blk s) = s := by
  refine ⟨fun h => funext fun r => funext fun x => ?_, fun h r x l => ?_⟩
  · unfold pad
    split_ifs with l
    exacts [blk_place s r x l, (h r x (by omega)).symm]
  · rw [← h, pad, dif_neg (by omega)]

/-- **Lemma 8 for the last layer.** Chained calls of Keccak-f[1600] on blocks of 1344 bits: 3200 committed bits a call,
depth 8, and 3200 left operands a call at each depth. -/
theorem keccak24_system {I : Type} [Fintype I] {N a : ℕ} (n : ℕ) (m2 : ℕ → ℕ)
    (hn : N * 3200 ≤ n * Fintype.card I) (e : (Fin a → K) ≃ₗ[K] K × (Fin N × Fin 2 → St)) :
    ∃ (q : ℕ) (C : Circ K I a q) (one : (Fin q → K) →ₗ[K] K)
      (jun : (Fin q → K) →ₗ[K] (Fin N × Fin 1 → St)) (vin vout : (Fin q → K) →ₗ[K] (Fin N → St)),
      (∀ f, C.total f = ∑ _t ∈ range 8, f n (m2 _t)) ∧
      ∀ (S : Calls N St) (Φ : (Fin N → Fin 1344 → K) → (Fin N → St) → Prop),
        let d := fun w l => vin (C.eval w) l - S.start (vout (C.eval w)) l
        Set.BijOn (fun w l => blk (d w l))
          {w | (one (C.eval w) = 1 ∧ jun (C.eval w) = 0) ∧ (∀ l r x, 1344 ≤ place r x → d w l r x = 0) ∧
            Φ (fun l => blk (d w l)) (vout (C.eval w))}
          {m | Φ m (S.out keccakF pad m)} :=
  keccakF_eq_fast ▸ call_system (c := 1) _ _ split22 (by norm_num) (by norm_num) (fun _ => n) m2
    (fun _ => by simp only [ite_self, Fintype.card_prod, ZMod.card]; omega) e pad blk _ blk_pad cap_iff
end VirtualKeccak
#print axioms VirtualKeccak.call_system
#print axioms VirtualKeccak.keccak24_system
