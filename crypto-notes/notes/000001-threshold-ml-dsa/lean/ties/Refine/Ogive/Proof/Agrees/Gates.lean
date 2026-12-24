import Refine.Ogive.Statement.Agrees.Blocks
import Refine.Ogive.Proof.Bytes.Frame
import Refine.Ogive.Proof.Sets.Math
/-! # The gates of Open cancel -/
noncomputable section
namespace Refine.Ogive
open Classical
open Common hiding part
open Fips204 (part)
namespace Gates

theorem bind_ok {α β : Type} {x : Step α} {f : α → Step β} {y : β} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error w => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem twice (a b : Bytes) (h : a.length ≤ b.length) : xor (xor a b) b = a := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => Fin.ext ?_
  have ha := a[i].isLt
  simp only [xor, List.getElem_zipWith, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) ha (b[i]'(by omega)).isLt), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
    Nat.mod_eq_of_lt ha]
theorem crossed (a b c : Bytes) (hb : a.length ≤ b.length) (hc : a.length ≤ c.length) : xor (xor (xor (xor a b) c) b) c = a := by
  rw [xor_assoc (xor a b) c b, xor_comm c b, ← xor_assoc, twice a b hb, twice a c hc]
theorem head_of (a t : Bytes) (h : a.length = 48) : (a ++ t).take 48 = a := List.take_left' h
theorem first_of (a b t : Bytes) (h : a.length = 48) (k : b.length = 48) : part (a ++ (b ++ t)) 48 48 = b := by
  rw [part, List.drop_left' h, List.take_left' k]
theorem second_of (a b c t : Bytes) (h : a.length = 48) (k : b.length = 48) (l : c.length = 48) : part (a ++ (b ++ (c ++ t))) 96 48 = c := by
  rw [part, ← List.append_assoc, List.drop_left' (by simp [h, k]), List.take_left' l]
theorem members_eq (S : ℕ) : members S = (List.range' 1 16).filter fun i => S.testBit (i - 1) :=
  List.filter_congr fun i hi => by
    have := List.mem_range'_1.1 hi
    rw [Bool.eq_iff_iff, decide_eq_true_eq, has]; simp [this.1, show i ≤ 16 by omega]
end Gates
open Gates

theorem locks : Locks := by
  intro φ K K' b r h
  unfold Keeper.open Keeper.onBlock at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i y rest ht
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i K₁ r₁ e
  obtain ⟨rfl, rfl⟩ : K₁ = K' ∧ r₁ = r := by simpa using h
  obtain ⟨n, hn, e⟩ := bind_ok e
  have needs {p : Prop} {w : Why} {u : Unit} (h : need p w = .ok u) : p := by
    unfold need at h; split at h
    · assumption
    · cases h
  obtain ⟨-, -, e⟩ := bind_ok e
  obtain ⟨_, len, e⟩ := bind_ok e
  obtain ⟨-, -, e⟩ := bind_ok e
  obtain ⟨_, fits, e⟩ := bind_ok e
  replace len := needs len
  replace fits := needs fits
  obtain ⟨v, hv, e⟩ := bind_ok e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  have lt' : n < K.pools.length ∧ K.pools[n]!.id = (readHead b).1 := by
    unfold Keeper.pool at hn
    cases c : List.findIdx? _ _ with
    | none => rw [c] at hn; cases hn
    | some m => rw [c] at hn; obtain rfl := Except.ok.inj hn; obtain ⟨a1, a2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 c; exact ⟨a1, by rw [getElem!_pos K.pools _ a1]; simpa using a2⟩
  obtain ⟨lt, hid⟩ := lt'
  obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 ht
  obtain rfl : z = y := (Prod.mk.inj e).1
  refine ⟨K.pools[n]!, by rw [getElem!_pos K.pools n lt]; exact List.getElem_mem _, z, List.mem_of_find?_eq_some hz, _,
    ⟨hid, by simpa using List.find?_some hz⟩, List.getLast?_concat, rfl, hv, fun f => ?_⟩
  dsimp only at len fits ⊢
  rw [if_neg f] at len
  refine ⟨by rw [List.length_drop, len]; omega, fun t => ⟨?_, if_neg fun q => t q.2⟩, fun t =>
    ⟨n, by rw [getElem!_pos K.pools n lt, List.getElem?_eq_getElem lt], if_pos ⟨f, t⟩⟩⟩
  rcases fits with a | a | a
  · exact absurd a f
  · exact absurd a.2 t
  · exact a.symm
theorem ungates : Ungates := by
  intro φ τ K x places ct sd h len p hp
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → Bytes, G = fun p l => φ.F ((K p).s.key places[l]!) GATE places[l]! ct 48 := ⟨_, rfl⟩
  have lG (p l) : (G p l).length = 48 := by simp only [hG, Fns.F, List.length_take, List.length_ofFn]; rfl
  have lock (l : ℕ) (hl : l < τ.width) (hm : ∀ m ∈ partners τ.form l, m < τ.width) : (K l).locked φ (x l) ct (sd l) =
      (partners τ.form l).foldl (fun z m => xor z (G l m)) (sd l) ++ (partners τ.form l).flatMap (G · l) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h l hl
    rw [Keeper.locked, h1, h3, h4, List.foldl_map, List.flatMap_map, hG]
    refine congrArg _ (List.flatMap_congr fun m k => ?_)
    rw [Keeper.gate, h2, h5 m (hm m k)]
  rcases τ.width_cases with ⟨f, w⟩ | ⟨f, w⟩ <;> rw [w] at hp len lock ⊢
  · have p0 : partners .three 0 = [1, 2] := by decide
    have p1 : partners .three 1 = [0, 2] := by decide
    have p2 : partners .three 2 = [0, 1] := by decide
    rw [f] at lock ⊢
    have e : (upTo 3 fun l => (K l).locked φ (x l) ct (sd l)) = [xor (xor (sd 0) (G 0 1)) (G 0 2) ++ (G 1 0 ++ (G 2 0 ++ [])),
        xor (xor (sd 1) (G 1 0)) (G 1 2) ++ (G 0 1 ++ (G 2 1 ++ [])), xor (xor (sd 2) (G 2 0)) (G 2 1) ++ (G 0 2 ++ (G 1 2 ++ []))] := by
      rw [show (upTo 3 fun l => (K l).locked φ (x l) ct (sd l)) = [(K 0).locked φ (x 0) ct (sd 0), (K 1).locked φ (x 1) ct (sd 1),
        (K 2).locked φ (x 2) ct (sd 2)] from rfl, lock 0 (by omega) (by decide), lock 1 (by omega) (by decide), lock 2 (by omega) (by decide),
        p0, p1, p2]
      rfl
    have l (p a b) (hp : p < 3) : (xor (xor (sd p) (G p a)) (G p b)).length = 48 := by simp [len p hp, lG]
    have u (A B C : Bytes) : Stocking.ungated [A, B, C] .three 0 = xor (xor (A.take 48) (part B 48 48)) (part C 48 48) ∧
        Stocking.ungated [A, B, C] .three 1 = xor (xor (B.take 48) (part A 48 48)) (part C 96 48) ∧
        Stocking.ungated [A, B, C] .three 2 = xor (xor (C.take 48) (part A 96 48)) (part B 96 48) := ⟨rfl, rfl, rfl⟩
    rw [e]
    obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    · rw [(u ..).1, head_of _ _ (l _ _ _ hp), first_of _ _ _ (l _ _ _ (by omega)) (lG ..),
        first_of _ _ _ (l _ _ _ (by omega)) (lG ..), crossed _ _ _ (by rw [len _ hp, lG]) (by rw [len _ hp, lG])]
    · rw [(u ..).2.1, head_of _ _ (l _ _ _ hp), first_of _ _ _ (l _ _ _ (by omega)) (lG ..),
        second_of _ _ _ _ (l _ _ _ (by omega)) (lG ..) (lG ..), crossed _ _ _ (by rw [len _ hp, lG]) (by rw [len _ hp, lG])]
    · rw [(u ..).2.2, head_of _ _ (l _ _ _ hp), second_of _ _ _ _ (l _ _ _ (by omega)) (lG ..) (lG ..),
        second_of _ _ _ _ (l _ _ _ (by omega)) (lG ..) (lG ..), crossed _ _ _ (by rw [len _ hp, lG]) (by rw [len _ hp, lG])]
  · have one (l : ℕ) : partners τ.form l = [l ^^^ 1] := by rw [partners, if_neg f]
    have flip : ∀ l < 4, l ^^^ 1 < 4 ∧ (l ^^^ 1) ^^^ 1 = l := by decide
    have lock (l : ℕ) (hl : l < 4) : (K l).locked φ (x l) ct (sd l) = xor (sd l) (G l (l ^^^ 1)) ++ (G (l ^^^ 1) l ++ []) := by
      rw [lock l hl (by rw [one]; simpa using (flip l hl).1), one]; rfl
    obtain ⟨q1, q2⟩ := flip p hp
    rw [Stocking.ungated, one, List.foldl_cons, List.foldl_nil, one, q2, List.idxOf_cons_self, upTo_get _ hp, upTo_get _ q1, lock p hp,
      lock _ q1, q2, head_of _ _ (by simp [len p hp, lG]), first_of _ _ _ (by simp [len _ q1, lG]) (lG ..), twice _ _ (by rw [len _ hp, lG])]

theorem blocksMet : BlocksMet := by
  intro φ f hf
  obtain ⟨τ, S, e, h1, h2, h3⟩ : ∃ (τ : Terms) (S : ℕ), τ.form = f ∧ τ.row ∈ rows ∧ τ.row.L = 0 ∧ τ.Serves S := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨⟨.three, rows[0], 3, 3, 0⟩, 7, rfl, List.getElem_mem _, rfl, by unfold Within; decide, by rw [size, members_eq]; decide, .inl rfl⟩
    · exact ⟨⟨.pairs, rows[12], 2, 4, 3⟩, 15, rfl, List.getElem_mem _, rfl, by unfold Within; decide, by rw [size, members_eq]; decide,
        .inr (by rw [size, members_eq]; decide)⟩
  let g : Group := ⟨τ, [], [], [], [], [], [], 0⟩
  refine ⟨?_, τ, fun p => ⟨⟨g, [1, 2, 3, 4][p]!, fun _ => [], fun _ => [], fun _ => 0⟩, [], [], [], [], []⟩,
    fun p => { (default : Pool) with places := [1, 2, 3, 4], p := p }, [1, 2, 3, 4], e, fun p _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  have pads (l : ℕ) : ∃ y, (commitment φ g [] 0 1 l (zeros 48)).2 = some y := by
    simp [commitment, Row.pads, Row.pad, Row.Even, g, h2]
  choose y hy using pads
  let c : Coordinator := ⟨g, S, [⟨⟨[], [], S, [], 1, 0⟩, 0, 0, []⟩], [], [[]]⟩
  generalize decide (f ≠ .three) = L
  refine ⟨c, { pid := [], first := 0, count := 1, links := L, cms := [], sums := [], taken := [], form := f }, fun _ => zeros 48,
    fun _ _ => List.replicate 768 0, fun p => (commitment φ g [] 0 1 c.places[p]! (zeros 48)).1 ++
      (upTo 1 fun j => τ.row.enc (plus τ.row.m (List.replicate 768 0) (y c.places[p]!)[j]!)).flatten ++ zeros (if L then 32 else 0), e, rfl, rfl, h1, h3, ?_, rfl,
    fun p _ => ⟨y _, zeros (if L then 32 else 0), hy _, by simp, by simp [zeros], fun _ _ => ⟨List.length_replicate, fun z hz => ?_⟩, rfl⟩⟩
  · simp [Stocking.known, Coordinator.pool, must, need, c]
  · rw [List.eq_of_mem_replicate hz, show c.g.τ.row.m = 1024 by simp [c, g, Row.m, h2]]; decide
end Refine.Ogive
