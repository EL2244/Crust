import Rime.Counted.Proof.Forgery.Low
open Cost
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Cost.Data (code)
open Rime.Counted.Outer
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {δ : ℝ≥0∞} {vk : Keys x.ρ x.W} {θ : Ghost x} {t : Val}

def widePort (θ : Ghost x) (φ : Fees) : Port (Ora x.T ⊕ Cell x.G) (Below x.T) := { lowPort θ φ with
  call := fun z u => ((lowPort θ φ).call z u ∧ ∀ y, z = .inl y → Routed y → (code y).size ≤ 2 ^ 14) ∨ ∃ P, z = .inl (.h (.publicValues P)) ∧ ¬ x.C.Own (.h (.publicValues P)) ∧
    u = .inl (pair (num 2) (code (Ora.h (.publicValues P) : Ora x.T))) }
theorem low_pub {P : Public x.G} (h : ¬ x.C.Own (.h (.publicValues P))) : low x (.inl (.h (.publicValues P))) =
    .ask (.inr (.long (code (0, (Ora.h (.publicValues P) : Ora x.T))))) fun o => .ret (x.C.reading (Whole.stream o) (.h (.publicValues P))) := by
  have : x.C.sort (x.C.code (.h (.publicValues P))) ≠ .h (.publicValues P) := fun e => by
    unfold Whole.Coding.sort at e
    split_ifs at e with g
    exacts [h (e ▸ g.choose_spec.1), nomatch e]
  simp only [low, boxWay, oraWay, this, if_false, Bool.false_eq_true, false_and]; rfl
def wideCode (x : Caps) : Code := .ite (ap .eq (.comp .fst .snd) (.num 2))
  (.comp (reading_made x).code (.pair (.comp .snd .snd) (.comp (.keep 3) (.pair (.num 0) (.pair (.num 0) (.comp .snd .snd)))))) (.comp (lowCode x) .snd)
instance : Sized (wideCode x) (2 ^ 22 + 2 ^ 15 + 300) := ⟨by
  have : (lowCode x).size ≤ _ := Sized.out; have : (reading_made x).code.size ≤ _ := Sized.out
  simp only [wideCode, Code.size, Nat.size_zero, show Nat.size 2 = 2 from rfl, show Nat.size 3 = 2 from rfl]; omega⟩
theorem wide_vias [h : Lends E x φ] [T : Tolled E φ] :
    Vias E δ (widePort ⟨1, vk⟩ (lowFees φ)) (below E x φ) t (low x) (wideCode x) := by
  refine Vias.of ?_ fun z u hc => ?_
  · rintro (z | z) _ (⟨hc, -⟩ | ⟨_, _, _, e⟩)
    exacts [(let ⟨_, e, _⟩ := hc; nomatch e), (nomatch e), (nomatch hc.1), (nomatch e)]
  rcases hc with ⟨hc, -⟩ | ⟨P, rfl, o, e⟩
  · have k : u.fst = num 0 ∨ u.fst = num 1 := by
      cases z
      · obtain ⟨_, e, _⟩ := hc; cases e; exact .inl rfl
      · cases hc.1; exact .inr rfl
    have l : 64 ≤ (lowPort ⟨1, vk⟩ (lowFees φ)).fee z := by
      have a : 64 ≤ (lowFees φ).cell ∧ 64 ≤ (lowFees φ).big ∧ 64 ≤ (lowFees φ).call := by simp only [lowFees]; omega
      generalize lowFees φ = ψ at a ⊢
      rcases z with z | z
      · change _ ≤ oraFee _ _ z; unfold oraFee; split_ifs <;> omega
      · cases z <;> simp only [lowPort, cellFee, Shown, if_true, if_false, Bool.false_eq_true] <;> first | omega | skip
        all_goals exact le_trans a.1 (Nat.le_mul_of_pos_left _ (by rename_i y; cases y <;> simp [blocks]))
    refine ⟨(lowPort ⟨1, vk⟩ (lowFees φ)).fee z - 30, ⟨?_⟩, by change _ ≤ (lowPort _ _).fee z; omega⟩
    change Sim _ _ _ _ (Prog.bind (if num (if u.fst = num 2 then 1 else 0) = num 0 then _ else _) _)
    rw [if_pos (by rcases k with k | k <;> simp [k])]
    refine ((low_ex (δ := δ) hc).after (c' := .snd) (v := pair t u) rfl).out.right _ fun a y g ⟨p, q⟩ => ⟨p, ?_⟩
    rcases k with k | k <;> simp only [Op.run, Val.fst, Val.snd, Val.size, show Nat.size 2 = 2 from rfl] <;> simp only [Val.fst] at k <;>
      rw [k] <;> simp only [Val.size, Nat.size_zero, Nat.size_one] <;> omega
  · cases e
    generalize hz : (Ora.h (.publicValues P) : Ora x.T) = z at *
    have := Witness.reach_le x h.row; have := T.long (code (0, z)); have := (h.str (pair (num 0) (pair (num 0) (code z)))).2
    refine ⟨2 ^ 29 + 2 ^ 23 + 100 + φ.call + φ.bit * (code (0, z)).size + 2 * (code z).size, ⟨?_⟩, ?_⟩
    · subst hz
      rw [low_pub o]
      change Sim _ _ _ _ (Prog.bind (if num (if num 2 = num 2 then 1 else 0) = num 0 then _ else _) _)
      rw [if_neg (by simp)]
      refine .ask rfl fun r w ⟨a, b⟩ => ?_
      change w ∈ (E.law 3 _).support at b
      rw [(h.str _).1] at b
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 b
      obtain rfl : r = o := a.trans (bytes_code o)
      obtain ⟨w, m, h1, h2, h3⟩ := ((reading_made x).spec E h.row (.h (.publicValues P)) r nofun).out
      change Sim _ _ _ _ (Prog.bind (Prog.bind (run E (reading_made x).code (pair (code (Ora.h (.publicValues P) : Ora x.T)) (code r))) _) _)
      rw [h1]
      refine .ret ⟨h2, ?_⟩
      change _ ≤ 2 ^ 29 at h3
      change _ + (0 + E.toll (.inr (3, pair (num 0) (code (0, (Ora.h (.publicValues P) : Ora x.T)))))) ≤ _
      simp only [Op.run, Val.fst, Val.snd, Val.size, Nat.size_zero, show Nat.size 2 = 2 from rfl, pieceAt, size_pair, size_nat] at *; omega
    · subst hz
      change _ ≤ (lowFees φ).big + (lowFees φ).bit * (code (Ora.h (.publicValues P) : Ora x.T)).size
      simp only [lowFees, size_pair, size_nat, Nat.size_zero, heavyWork, bitWork]; ring_nf; omega
def party (mute : Bool) (i : Party x.G) : (z : Ora x.T) → Keygen.Low x.T z.Ans
  | .h (.identity k) => if mute then pure (0 : Key) else priv i (.h (.identity k)) | z => priv i z
theorem party_false (i : Party x.G) : party false i = priv i := funext fun z => by
  rcases z with z | _ | _ | _
  cases z
  all_goals rfl
def textFees (φ : Fees) : Fees := { φ with
  call := φ.call + 2 ^ 10, big := φ.big + 2 ^ 10, op := 40 * φ.cell, bit := φ.bit + 1, long := φ.long + φ.β }
theorem lends_text [h : Lends E x φ] : Lends E x (textFees φ) :=
  { h with long := ⟨by have := h.long.1; simp only [textFees]; nlinarith, h.long.2⟩ }
abbrev baseCode : Code := .comp .ask (.pair (.num 0) .snd)
theorem base_ex {z u} (hc : oraCall θ φ z u) (hr : Routed z → (code z).size ≤ 2 ^ 14) : _root_.Cost.Ex E δ (widePort θ φ) (pair t u) (base z) exact baseCode (oraFee θ φ z + u.size + 6) :=
  ⟨.ask (.inl ⟨⟨u, rfl, hc⟩, fun _ e => by cases e; exact hr⟩) fun r w hr => .ret ⟨hr, by
    change _ + (0 + oraFee θ φ z) ≤ _; simp only [Val.size, Val.snd, Nat.size_zero]; omega⟩⟩
theorem fee_text (z : Ora x.T) : oraFee θ (textFees φ) z = oraFee θ φ z + (code (back θ z)).size + 2 ^ 10 := by
  simp only [oraFee, textFees]; split_ifs <;> ring
theorem fee_port (z : Ora x.T) : (textPort θ (textFees φ)).fee z =
    oraFee θ φ z + (code (back θ z)).size + 2 ^ 10 + if Routed z then 40 * φ.cell else 0 := congrArg (· + _) (fee_text z)
theorem base_vias : Vias E δ (textPort θ (textFees φ)) (widePort θ φ) t base baseCode :=
  Vias.of (fun _ _ ⟨⟨_, e, _⟩, _⟩ => by cases e) fun z u ⟨⟨_, e, hc⟩, hr⟩ => by
    cases e
    exact ⟨_, base_ex hc hr, by simp only [textPort, fee_text, hc.1.1]; omega⟩
abbrev cellCode (k : ℕ) (c : Code) : Code := .comp .ask (.pair (.num 1) (.pair (.num 0) (.pair .fst (.pair (.num k) c))))
abbrev restC : Code := .comp .snd (.comp .snd (.comp .snd .snd))
def hostCode (mute : Bool) : Code := if mute then .num (2 ^ 256) else cellCode 0 (.num 0)
def partyCode (mute : Bool) : Code := .ite (.comp .fst .snd) baseCode (pick (.comp .fst (.comp .snd .snd))
  ([hostCode mute, baseCode, baseCode, cellCode 1 restC] ++ List.replicate 10 baseCode ++ [cellCode 2 restC, cellCode 3 restC] ++
    List.replicate 11 baseCode) 0)
instance {mute} : Sized (partyCode mute) 1000 := ⟨by cases mute <;> decide +kernel⟩
theorem cell_ex [h : Fact (x.ρ ∈ Rime.rows)] {i : Party x.G} {y : SeedUse} {c u k m w} (hy : (code y).size ≤ 2 ^ 14)
    (e : run E c (pair (code i) u) = pure (w, m)) (e' : code y = pair (num k) w) (hk : k ≤ 3 ∧ m ≤ 7) :
    _root_.Cost.Ex E δ (widePort θ φ) (pair (code i) u) (Keygen.cell (.seed i y)) exact (cellCode k c) (40 * φ.cell + (code y).size + 40) := by
  have hi : (code i).size ≤ 4 := Nat.succ_le_succ (Nat.size_le.2 (i.2.trans_le ((rows_n h.out).trans (by decide))))
  have := (Nat.size_le_size hk.1).trans (show Nat.size 3 ≤ 2 by decide)
  refine ⟨?_⟩
  simp only [run, e]
  refine .ask (.inl ⟨⟨by change _ = Sum.inl (pair _ (pair _ (pair _ (code y)))); rw [e']; rfl,
    by change 1 + ((code i).size + (code y).size + 1) + 1 ≤ _; omega, trivial⟩, nofun⟩) fun r w hr => .ret ⟨hr, ?_⟩
  have s := congrArg Val.size e'
  change _ + (0 + 40 * φ.cell) ≤ _
  simp only [Val.size, Val.fst, Nat.size_zero, Nat.size_one] at *; omega
theorem zero_key : num (2 ^ 256) = code (0 : Key) := congrArg num (by decide +kernel)
theorem seed_le (k k' : ℕ) (a b : Val) (h : k ≤ 3 := by decide) : (pair (num k) b).size ≤ (pair (num 0) (pair (num k') (pair a b))).size := by
  have := (Nat.size_le_size h).trans (show Nat.size 3 ≤ 2 by decide); simp only [Val.size]; omega
theorem party_vias [h : Fact (x.ρ ∈ Rime.rows)] (mute : Bool) (i : Party x.G) :
    Vias E δ (textPort θ (textFees φ)) (widePort θ φ) (code i) (party mute i) (partyCode mute) := by
  refine Vias.of (fun _ _ ⟨⟨_, e, _⟩, _⟩ => by cases e) fun z u ⟨⟨_, e, hc⟩, hr⟩ => ?_
  cases e
  have hu := hc.1.1
  have pub : (code (back θ z)).fst ≠ num 0 → party mute i z = base z → ∃ n, _root_.Cost.Ex E δ (widePort θ φ) (pair (code i) u) (party mute i z)
      ((textPort θ (textFees φ)).reply z) (partyCode mute) n ∧ n + 7 ≤ (textPort θ (textFees φ)).fee z := fun a b => by
    refine ⟨oraFee θ φ z + u.size + 10, ⟨?_⟩, by rw [fee_port, hu]; omega⟩
    change Sim _ _ _ _ (Prog.bind (if u.fst = num 0 then _ else _) _)
    rw [if_neg (hu ▸ a), b]
    exact (base_ex (φ := φ) hc hr).out.right _ fun _ _ _ ⟨p, q⟩ => ⟨p, by simp only; omega⟩
  have tag : ∀ {k c n}, (code (back θ z)).fst = num 0 → (code (back θ z)).snd.fst = num k → k ≤ 26 →
      ([hostCode mute, baseCode, baseCode, cellCode 1 restC] ++ List.replicate 10 baseCode ++ [cellCode 2 restC, cellCode 3 restC] ++
        List.replicate 11 baseCode)[k]? = some c → _root_.Cost.Ex E δ (widePort θ φ) (pair (code i) u) (party mute i z) exact c n →
      n + 720 ≤ (textPort θ (textFees φ)).fee z → ∃ n, _root_.Cost.Ex E δ (widePort θ φ) (pair (code i) u) (party mute i z)
      ((textPort θ (textFees φ)).reply z) (partyCode mute) n ∧ n + 7 ≤ (textPort θ (textFees φ)).fee z := fun {k c n} a b l e p q => by
    have := (Nat.size_le_size l).trans (show Nat.size 26 ≤ 5 by decide)
    have : (k + 1) * (5 + 3 * k.size + 6) ≤ 27 * 26 := Nat.mul_le_mul (by omega) (by omega)
    refine ⟨n + 710, ⟨?_⟩, by omega⟩
    change Sim _ _ _ _ (Prog.bind (if u.fst = num 0 then _ else _) _)
    rw [if_pos (hu ▸ a)]
    exact (Ex.pick (k := k) (m := 5) (by rw [← b, ← hu]; rfl) e p).out.right _ fun _ _ _ ⟨p, q⟩ => ⟨p, by simp only; omega⟩
  rcases z with z | _ | _ | _
  swap; exact pub nofun rfl
  swap; exact pub nofun rfl
  swap; exact pub nofun rfl
  cases z with
  | identity k =>
    cases mute
    · exact tag rfl rfl (Nat.le_of_ble_eq_true rfl) rfl (cell_ex (y := .host) (by decide) rfl rfl (by decide)) (by
        simp only [fee_port, Routed, if_true, show (code SeedUse.host).size = 3 from rfl]; omega)
    · exact tag (n := 258) rfl rfl (Nat.le_of_ble_eq_true rfl) rfl ⟨.ret ⟨zero_key, by rw [Nat.size_pow]⟩⟩ (by rw [fee_port]; omega)
  | run a b c =>
    have l : (code (SeedUse.run b c)).size ≤ (code (Ora.h (.run a b c) : Ora x.T)).size := seed_le 1 3 (code a) (code (b, c))
    subst hu
    exact tag rfl rfl (Nat.le_of_ble_eq_true rfl) rfl (cell_ex (y := .run b c) (k := 1) (m := 7) (c := restC) (w := code (b, c))
      (u := pair (num 0) (pair (num 3) (pair (code a) (code (b, c))))) (l.trans (hr rfl)) rfl rfl (by decide)) (by
      simp only [fee_port, Routed, if_true, back]; omega)
  | mac a b c d =>
    have l : (code (SeedUse.mac b c d)).size ≤ (code (Ora.h (.mac a b c d) : Ora x.T)).size := seed_le 2 14 (code a) (code (b, c, d))
    subst hu
    exact tag rfl rfl (Nat.le_of_ble_eq_true rfl) rfl (cell_ex (y := .mac b c d) (k := 2) (m := 7) (c := restC) (w := code (b, c, d))
      (u := pair (num 0) (pair (num 14) (pair (code a) (code (b, c, d))))) (l.trans (hr rfl)) rfl rfl (by decide)) (by
      simp only [fee_port, Routed, if_true, back]; omega)
  | box a b =>
    have l : (code (SeedUse.box b)).size ≤ (code (Ora.h (.box a b) : Ora x.T)).size := seed_le 3 15 (code a) (code b)
    subst hu
    exact tag rfl rfl (Nat.le_of_ble_eq_true rfl) rfl (cell_ex (y := .box b) (k := 3) (m := 7) (c := restC) (w := code b)
      (u := pair (num 0) (pair (num 15) (pair (code a) (code b)))) (l.trans (hr rfl)) rfl rfl (by decide)) (by
      simp only [fee_port, Routed, if_true, back]; omega)
  | _ => exact tag rfl rfl (Nat.le_of_ble_eq_true rfl) rfl (base_ex (φ := φ) hc hr) (by rw [fee_port, hu]; omega)
instance viaBase {v} : Via E δ (widePort θ φ) v base (textPort θ (textFees φ)) (.num 0) baseCode 1 := ⟨_, _, rfl, le_rfl, base_vias⟩
instance viaParty [Fact (x.ρ ∈ Rime.rows)] {v mute b c n} {i : Party x.G} [h : Ev E v i (sized b) c n] :
    Via E δ (widePort θ φ) v (party mute i) (textPort θ (textFees φ)) c (partyCode mute) n := Via.of h fun _ e => e.1 ▸ party_vias mute i
end Rime.Counted.Forgery
