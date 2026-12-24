import MoulinCores.Proof.Engine.Counted.Tables
import MoulinCores.Proof.Engine.NonceKitCircuits

/-! # Counted circuits for nonces and kits -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Classical Circuits NonceKit Tables
open scoped ENNReal
namespace Small

/-! ## One place of a nonce -/
abbrev PlaceGate := Big 5 ⊕ Fin 60
def placeNames : Names (Option (Fin 65) ⊕ PlaceGate) 5 60 :=
  ⟨fun i => .inl (some (Fin.castAdd 60 i)), fun i => .inl (some (Fin.natAdd 5 i)), fun S => .inr (.inl S), fun i => .inr (.inr i)⟩
@[reducible] def placeGates (T : Table 31 60) : Circuit Unit (Option (Fin 65)) where
  Gate := PlaceGate
  layer | .inl S => #S.1 - 1 | .inr i => 5 + i
  depth := 64
  form | .inl S => placeNames.prodForm S | .inr i => placeNames.carryForm T i
theorem place_layered (T) : (placeGates T).Layered
  | .inl S => by
    have := Big.le S
    exact ⟨show 1 ≤ #S.1 - 1 by omega, show #S.1 - 1 ≤ 64 by omega,
      Names.reads_prod (fun _ => trivial) fun S' h => show #S'.1 - 1 < #S.1 - 1 by have := S'.2; omega⟩
  | .inr i => ⟨show 1 ≤ 5 + i.val by omega, show 5 + i.val ≤ 64 by omega, Names.reads_carry (fun _ => trivial)
      (fun S => show #S.1 - 1 < 5 + i.val by have := Big.le S; omega) (fun _ => trivial) fun j h => show 5 + j.val < 5 + i.val by omega⟩
@[reducible] def place (T : Table 31 60) : NonceCircuit := ⟨65, placeGates T, placeNames.chosenForm T (.var (.inl none))⟩
theorem place_out (T) (b : Option (Fin 65) → Bit) (i) :
    ((place T).out i).value () ((placeGates T).wires () b) = T.chosen (placeBits b).2 i + b none :=
  (Names.value_chosen (N := placeNames) (x := (placeGates T).wires () b) (fun S => Circuit.gate_value (place_layered T) () b (.inl S))
    (fun i => Circuit.gate_value (place_layered T) () b (.inr i)) _ i).trans (by rw [Lin.value_var]; rfl)

/-! ## The coin -/
abbrev CoinGate := Fin 10 × (Big 4 ⊕ Fin 47 ⊕ Fin 4) ⊕ Fin 47 ⊕ Fin 11
def digitNames (d : Fin 10) : Names (Fin 557 ⊕ CoinGate) 4 47 :=
  ⟨fun i => .inl (coinName (.inl (d, i))), fun i => .inl (coinName (.inr (.inl (d, i)))), fun S => .inr (.inl (d, .inl S)),
    fun i => .inr (.inl (d, .inr (.inl i)))⟩
/-- The gate that holds bit `j` of the ten digits. -/
def digitAt (j : ℕ) (h : j < 40) : Fin 557 ⊕ CoinGate := .inr (.inl (⟨j / 4, by omega⟩, .inr (.inr ⟨j % 4, by omega⟩)))
def topIn (i : Fin 47) : Fin 557 ⊕ CoinGate := .inl (coinName (.inr (.inr i)))
def topAt (i : Fin 47) : Fin 557 ⊕ CoinGate := .inr (.inr (.inl i))
variable (k : ℕ) (D : Fin 10 → Table 15 47)
@[reducible] def toss : Circuit Unit (Fin 557) where
  Gate := CoinGate
  layer
    | .inl (_, .inl S) => #S.1 - 1 | .inl (_, .inr (.inl i)) => 4 + i | .inl (_, .inr (.inr _)) => 51
    | .inr (.inl i) => 1 + i | .inr (.inr _) => 52
  depth := 52
  form
    | .inl (d, .inl S) => (digitNames d).prodForm S | .inl (d, .inr (.inl i)) => (digitNames d).carryForm (D d) i
    | .inl (d, .inr (.inr i)) => (digitNames d).chosenForm (D d) 0 i
    | .inr (.inl i) => belowForm topIn topAt (fun i => .con fun _ => bitAt (topMasses k 1) i) i
    | .inr (.inr j) => .mul (.var (digitAt (29 + j) (by omega))) (.con 1 + link topAt 47) 0
theorem toss_layered : (toss k D).Layered
  | .inl (_, .inl S) => by
    have := Big.le S
    exact ⟨show 1 ≤ #S.1 - 1 by omega, show #S.1 - 1 ≤ 52 by omega,
      Names.reads_prod (fun _ => trivial) fun S' h => show #S'.1 - 1 < #S.1 - 1 by have := S'.2; omega⟩
  | .inl (_, .inr (.inl i)) => ⟨show 1 ≤ 4 + i.val by omega, show 4 + i.val ≤ 52 by omega, Names.reads_carry (fun _ => trivial)
      (fun S => show #S.1 - 1 < 4 + i.val by have := Big.le S; omega) (fun _ => trivial) fun j h => show 4 + j.val < 4 + i.val by omega⟩
  | .inl (_, .inr (.inr i)) => ⟨show 1 ≤ 51 by omega, show 51 ≤ 52 by omega, Names.reads_chosen (fun _ => trivial)
      (fun S => show #S.1 - 1 < 51 by have := Big.le S; omega) (fun j => show 4 + j.val < 51 by omega) Lin.reads_zero i⟩
  | .inr (.inl i) => ⟨show 1 ≤ 1 + i.val by omega, show 1 + i.val ≤ 52 by omega,
      reads_below (fun _ => trivial) (Lin.reads_con _) fun j h => show 1 + j.val < 1 + i.val by omega⟩
  | .inr (.inr _) => ⟨show 1 ≤ 52 by omega, le_rfl, Quad.reads_mul.2 ⟨(Lin.reads_var _).2 (show 51 < 52 by omega),
      Lin.reads_add.2 ⟨Lin.reads_con _, reads_link fun j _ => show 1 + j.val < 52 by omega⟩, Lin.reads_zero⟩⟩
def coinOut (j : Fin 41) : Lin Unit (Fin 557 ⊕ CoinGate) :=
  if h : j.val < 29 then .var (digitAt j (by omega)) else if h' : j.val < 40 then .var (.inr (.inr (.inr ⟨j - 29, by omega⟩))) else link topAt 47
theorem coin_out (b : Fin 557 → Bit) (j : Fin 41) : (coinOut j).value () ((toss k D).wires () b) = coinBit k D (coinBits b) j := by
  have gate := Circuit.gate_value (toss_layered k D) () b
  have digit (j h) : (toss k D).wires () b (digitAt j h) = digitBit D (coinBits b) j := by
    rw [digitBit, dif_pos h]
    exact (gate _).trans ((Names.value_chosen (N := digitNames _) (x := (toss k D).wires () b) (fun S => gate (.inl (_, .inl S)))
      (fun i => gate (.inl (_, .inr (.inl i)))) _ _).trans (by rw [Lin.value_zero, add_zero]; rfl))
  have top : (link topAt 47).value () ((toss k D).wires () b) = topCarries k (coinBits b) 47 :=
    value_below (x := (toss k D).wires () b) (fun _ => Lin.value_con _) (fun i => gate (.inr (.inl i))) 47 le_rfl
  unfold coinOut coinBit
  split_ifs with h₁ h₂ h₃
  · rw [Lin.value_var, digit]
  · refine (Lin.value_var _).trans ((gate (.inr (.inr _))).trans (Quad.value_mul.trans ?_))
    rw [Lin.value_zero, add_zero, Lin.value_add, Lin.value_con, top, Lin.value_var, digit]
    show digitBit D _ (29 + (j.val - 29)) * _ = _
    rw [Nat.add_sub_cancel' (by omega)]; rfl
  · exact top
  · omega

/-! ## The two adders and the cells -/
abbrev AddGate := Fin 40 ⊕ Fin 40 ⊕ Big 6
abbrev AddBit := (Fin 41 ⊕ Fin 41) ⊕ AddGate
abbrev AddLin := Lin (ZMod (2 ^ 41)) AddBit
def replyBit (i : ℕ) : AddLin := .con fun e => bitAt e.val i
def leftBit : ℕ → AddLin := filled fun i => .inl (.inl i)
def rightBit : ℕ → AddLin := filled fun i => .inl (.inr i)
def first : ℕ → AddLin := link fun i => .inr (.inl i)
def second : ℕ → AddLin := link fun i => .inr (.inr (.inl i))
def maskBit (i : ℕ) : AddLin := replyBit i + leftBit i + first i
def sixBit (i : Fin 6) : AddLin := maskBit (35 + i) + rightBit (35 + i) + second (35 + i)
def sixName (S : Big 6) : AddBit := .inr (.inr (.inr S))
@[reducible] def adder : Circuit (ZMod (2 ^ 41)) (Fin 41 ⊕ Fin 41) where
  Gate := AddGate
  layer | .inl i | .inr (.inl i) => i + 1 | .inr (.inr S) => 39 + #S.1
  depth := 45
  form
    | .inl i => .maj (replyBit i) (leftBit i) (first i) | .inr (.inl i) => .maj (maskBit i) (rightBit i) (second i)
    | .inr (.inr S) => prodForm sixBit sixName S
theorem reads_parts {i r : ℕ} (h : i < r) : (maskBit i).Reads (Under adder.layer r) ∧ (leftBit i).Reads (Under adder.layer r) ∧
    (rightBit i).Reads (Under adder.layer r) ∧ (first i).Reads (Under adder.layer r) ∧ (second i).Reads (Under adder.layer r) := by
  have l : (leftBit i).Reads (Under adder.layer r) := reads_filled (fun _ => trivial) i
  have f : (first i).Reads (Under adder.layer r) := reads_link fun j e => show j.val + 1 < r by omega
  exact ⟨Lin.reads_add.2 ⟨Lin.reads_add.2 ⟨Lin.reads_con _, l⟩, f⟩, l, reads_filled (fun _ => trivial) i, f,
    reads_link fun j e => show j.val + 1 < r by omega⟩
theorem adder_layered : adder.Layered
  | .inl i => have h := reads_parts (Nat.lt_succ_self i.val)
    ⟨Nat.succ_pos _, show i.val + 1 ≤ 45 by omega, Quad.reads_maj (Lin.reads_con _) h.2.1 h.2.2.2.1⟩
  | .inr (.inl i) => have h := reads_parts (Nat.lt_succ_self i.val)
    ⟨Nat.succ_pos _, show i.val + 1 ≤ 45 by omega, Quad.reads_maj h.1 h.2.2.1 h.2.2.2.2⟩
  | .inr (.inr S) => by
    have := Big.le S
    refine ⟨show 1 ≤ 39 + #S.1 by omega, show 39 + #S.1 ≤ 45 by omega,
      reads_prodForm (fun i => ?_) fun S' h => show 39 + #S'.1 < 39 + #S.1 by omega⟩
    have h := reads_parts (show 35 + i.val < 39 + #S.1 by omega)
    exact Lin.reads_add.2 ⟨Lin.reads_add.2 ⟨h.1, h.2.2.1⟩, h.2.2.2.2⟩
def cellOut (c : Fin 64) : AddLin := anyLin (fun _ y => if c.val = number y then 1 else 0) (prodLin sixBit sixName)
theorem cell_out (e : ZMod (2 ^ 41)) (ω : Summands) (c : Fin 64) :
    (cellOut c).value e (adder.wires e ω) = if c.val = number (six e ω) then 1 else 0 := by
  have gate := Circuit.gate_value adder_layered e ω
  have z (i) : (replyBit i).value e (adder.wires e ω) = bitAt e.val i := Lin.value_con _
  have l (i) : (leftBit i).value e (adder.wires e ω) = left ω i := value_filled _ i
  have r (i) : (rightBit i).value e (adder.wires e ω) = right ω i := value_filled _ i
  have f : ∀ i ≤ 40, (first i).value e (adder.wires e ω) = carry (bitAt e.val) (left ω) i :=
    value_link rfl fun i h => (gate (.inl i)).trans (Quad.value_maj.trans (by rw [z, l, show (first i).value e _ = _ from h]; rfl))
  have m (i) (hi : i ≤ 40) : (maskBit i).value e (adder.wires e ω) = plus (bitAt e.val) (left ω) i := by
    rw [maskBit, Lin.value_add, Lin.value_add, z, l, f i hi]; rfl
  have s : ∀ i ≤ 40, (second i).value e (adder.wires e ω) = carry (plus (bitAt e.val) (left ω)) (right ω) i :=
    value_link rfl fun i h => (gate (.inr (.inl i))).trans
      (Quad.value_maj.trans (by rw [m i i.2.le, r, show (second i).value e _ = _ from h]; rfl))
  refine value_anyLin fun S => (value_prodLin (fun S => gate (.inr (.inr S))) S).trans (prod_congr rfl fun i _ => ?_)
  rw [sixBit, Lin.value_add, Lin.value_add, m _ (by omega), r, s _ (by omega)]; rfl
theorem len_parts (i) : (maskBit i).len ≤ 2 ∧ (leftBit i).len ≤ 1 ∧ (rightBit i).len ≤ 1 ∧ (first i).len ≤ 1 ∧ (second i).len ≤ 1 := by
  have l : (leftBit i).len ≤ 1 := len_filled ..
  have f : (first i).len ≤ 1 := len_link ..
  exact ⟨by simp only [maskBit, replyBit, Lin.len_add, Lin.len_con]; omega, l, len_filled .., f, len_link ..⟩
theorem len_six (i) : (sixBit i).len ≤ 4 := by
  have := len_parts (35 + i); simp only [sixBit, Lin.len_add]; omega
theorem len_cell (c) : (cellOut c).len ≤ 81 := by
  rw [cellOut, len_anyLin, ← show ∑ S : Finset (Fin 6), (if 2 ≤ #S then 1 else if #S = 1 then 4 else 0) = 81 by decide +kernel]
  refine sum_le_sum fun S _ => ?_
  unfold prodLin
  split_ifs with a b c c
  · exact le_rfl
  · exact len_six _
  · have := card_pos.2 b; omega
  · exact Nat.zero_le _
  · exact le_rfl
end Small
open Small

theorem nonceCircuit_small : ∃ c : NonceCircuit, c.Ok ∧ c.Counted := by
  obtain ⟨T, hT⟩ := tables.1
  refine ⟨place T, ⟨place_layered T, ext_mean fun g => ?_⟩, rfl, ⟨?_, le_rfl, ?_⟩,
    Names.small_chosen (N := placeNames) (Lin.len_var _).le⟩
  · have v (b) : (place T).value b = signed (placeBits b).1 (T.pick (placeBits b).2) := by
      have e : (fun i => ((place T).out i).value () ((place T).gates.wires () b)) = fun i => T.chosen (placeBits b).2 i + b none :=
        funext (place_out T b)
      rw [NonceCircuit.value, e, number_flip, signed, T.number_chosen (a := 5) rfl]; rfl
    simp only [mean_map, v, entry, mean_bind', mean_pure']
    refine (mean_unif_congr placeBits fun y => g (signed y.1 (T.pick y.2))).trans ?_
    rw [mean_unif_prod, mean_comm, ← hT, ← T.mean_pick (a := 5) rfl]
    refine mean_congr _ fun π _ => (mean_unif_congr signEquiv _).symm.trans (mean_congr _ fun b _ => ?_)
    cases b <;> rfl
  · refine (Fintype.card_congr (.refl PlaceGate)).trans_le ?_
    simp only [Fintype.card_sum, card_big, Fintype.card_fin]; norm_num
  · rintro (S | i)
    exacts [Names.small_prod (N := placeNames) S, Names.small_carry (N := placeNames) i]

theorem kitCircuit_small {k : ℕ} (hk : Scale k) : ∃ c : KitCircuit, c.Ok k ∧ c.Counted := by
  obtain ⟨D, hD⟩ := tables.2 k hk
  refine ⟨⟨557, toss k D, coinOut, adder, cellOut⟩, ⟨toss_layered k D, adder_layered, ext_mean fun g => ?_,
    fun x β E i => by rw [← number_six]; exact cell_out ..⟩, rfl, ⟨?_, le_rfl, ?_⟩, fun j => ?_, ⟨?_, le_rfl, ?_⟩, len_cell⟩
  · have v (b) : number (KitCircuit.coinBits ⟨557, toss k D, coinOut, adder, cellOut⟩ b) = low (coinBit k D (coinBits b)) 41 := by
      rw [← number_fun]; exact congrArg number (funext fun j => coin_out k D b j)
    simp only [mean_map, v]
    exact (mean_unif_congr coinBits fun ω => g (low (coinBit k D ω) 41)).trans (mean_coin D hk hD g)
  · refine (Fintype.card_congr (.refl CoinGate)).trans_le ?_
    simp only [Fintype.card_sum, Fintype.card_prod, card_big, Fintype.card_fin]; norm_num
  · rintro (⟨d, S | i | i⟩ | i | j)
    exacts [Names.small_prod (N := digitNames d) S, Names.small_carry (N := digitNames d) i,
      Names.small_chosen (N := digitNames d) (Nat.zero_le _) i, small_below (by simp),
      Quad.small_mul le_rfl (by simp) (by rw [Lin.len_add, Lin.len_con]; exact (Nat.zero_add _).trans_le ((len_link ..).trans (by norm_num))) (Nat.zero_le _)]
  · show (coinOut j).len ≤ 1
    unfold coinOut; split_ifs
    exacts [le_rfl, le_rfl, len_link ..]
  · refine (Fintype.card_congr (.refl AddGate)).trans_le ?_
    simp only [Fintype.card_sum, card_big, Fintype.card_fin]; norm_num
  · rintro (i | i | S)
    · have := len_parts i
      exact Quad.small_maj le_rfl (by rw [show (replyBit i).len = 0 from rfl]; omega) (by omega)
    · have := len_parts i
      exact Quad.small_maj le_rfl (by omega) (by omega)
    · exact small_prodForm le_rfl (by norm_num) len_six S

end MoulinCores.Run
