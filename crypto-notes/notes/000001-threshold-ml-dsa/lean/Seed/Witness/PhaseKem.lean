import Seed.Proof.PhaseKemPlant
import Seed.Proof.Hankel
import Seed.Statement.Keys
/-! # The phase with a real KEM: the premises can be met, the terms are small, and the reduction sees a weak KEM -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.PhaseKem
open Classical Finset Common Seed.Phase Seed.Phase.Real

/-- A KEM whose ciphertext is its key. -/
def plainKem (K : Type) : Kem Unit K Unit Unit K K := ⟨fun _ => ((), ()), fun _ c => (c, c), fun _ c => c⟩
theorem plain_kem (K : Type) [Fintype K] [Nonempty K] :
    Spread (plainKem K) (1 / Fintype.card K) ∧ (plainKem K).fails = 0 :=
  ⟨fun _ κ => le_of_eq (by
    rw [Seed.share]
    congr 1
    exact_mod_cast card_eq_one.2 ⟨κ, by ext; simp only [mem_filter, mem_univ, true_and, mem_singleton]; rfl⟩),
    by simp [Kem.fails, Seed.share, plainKem]⟩
/-- At 128 parties, 43 batches, 2^64 calls and 2^20 rounds, with a failure rate of 0.575 / 2^174 (above 2^-174.8), seeds
and keys of 32 bytes and γ = 2^-249, the added terms but the advantages are below 2^-155, and a jam is below 2^-46. -/
theorem added_small : let q : ℝ := 2 ^ 64; let n : ℝ := 2 ^ 20; let δ : ℝ := 0.575 / 2 ^ 174
    43 * 128 ^ 2 * (δ + 2 * (q + 2 * (128 + 1) ^ 2 * n) / 2 ^ 256) + 2 * q / 2 ^ 256 + q * (1 / 2 ^ 249) ≤ 1 / 2 ^ 155 ∧
      (q + (128 + 1) * n) * (q + (128 + 1) ^ 2 * n) * δ ≤ 1 / 2 ^ 46 := by
  norm_num

variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs : Type} {k f : ℕ} [Fintype Bs] [Fintype K] [Nonempty K]
  [Nonempty Bs]
section Small
open Seed.Keys Seed.Phase.Game
/-- A decoder that picks a polynomial on which three senders lie. -/
def pick {M : Type} [AddCommGroup M] [Module Zp M] (y : Zp → Option M) : Option (Zp → M) :=
  if h : ∃ W, Low 1 W ∧ ∃ J : Finset Zp, #J = 2 * 1 + 1 ∧ ∀ i ∈ J, y i = some (W i) then some h.choose else none
theorem pick_sound {M : Type} [AddCommGroup M] [Module Zp M] : Sound (F := Zp) (M := M) 1 pick := fun y W h => by
  unfold pick at h
  split_ifs at h with c
  cases h
  exact c.choose_spec
def four : Finset Zp := {1, 2, 3, 4}
theorem card_four : #four = 4 ∧ 0 ∉ four := by decide
theorem slots : ∀ l l' : Fin 2, (l.val : Zp) = l'.val → l = l' := by decide
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
variable (Bs K) in
/-- Four parties over Z_3329 with f = 1, Hankel checks of 36 rows, two squared values and a digit. Nothing else opens.
-/
def small : Game Zp (kinds Zp Bs Unit K 1) K (Fin 38 → Zp) Unit (Fin 3) (Fin 3) Unit Unit Unit 36 1 where
  base :=
    { committee := four, T := 3, timely := true, name := Prod.mk, run := Prod.mk, part := id
      id := fun r i d => (r, i, d), junk := fun r i _ => (r, i, fun _ => none, 0), junky := fun _ => False
      blank := choice ‹_›, counted := Prod.mk, slice := id, read := Prod.mk, go := Prod.mk, root := fun _ _ _ => ()
      kem := ⟨fun a => ((), a), fun _ _ => (choice ‹_›, choice ‹_›), fun _ c => c⟩
      check := fun _ _ g => hankel 36 g
      streamed := fun M d i => if h : d ≤ #(M.erase i) then (exists_subset_card_eq h).choose else ∅
      place := fun _ v => (v, 0), mask := fun _ s => (s.1.castSucc, 0)
      square := fun s => some (if s.1 = 0 then 0 else 2)
      digit := fun _ => 1, lin := fun _ _ => 0, const := fun _ _ => 0, decDigits := pick, decCol := fun _ => pick }
  seed _ _ := choice ‹_›
  kemSeed n i s := (n, i, s)
  coins r i s j := (r, i, s, j)
  tail _ := 0
  first := ∅
  holds := four
  limit := 1
  solve _ ω _ := (fun _ => ω (), 0)
  cover _ _ := 0
/-- A small game meets the premises, with a KEM that never fails and whose keys are uniform. -/
theorem kem_fits : (small K Bs).Ok 4 5 (1 / 3329 ^ 36) ∧ Spread (plainKem K) (1 / Fintype.card K) ∧
    (plainKem K).fails = 0 := by
  refine ⟨⟨⟨card_four.1.ge, card_four.1.le, by change #four + 1 < 6; rw [card_four.1]; decide, card_four.2, le_rfl,
    by decide, by decide⟩, ⟨by positivity, fun M κ d y h => le_of_eq ?_⟩, fun M d i hi h => ?_,
    fun M h => ⟨fun _ _ e => congrArg Prod.fst e, fun _ => by change 0 < _; omega,
      fun _ _ _ _ e => Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst e :)) rfl, fun _ =>
          by change 0 < _; omega⟩,
    slots, ⟨pick_sound, fun _ => pick_sound⟩, fun W J hW hJ => ?_, fun _ _ => ⟨fun _ => rfl, rfl⟩,
    fun _ _ _ => ⟨fun _ => rfl, rfl⟩, ⟨0, fun _ => by simp [small]⟩⟩, plain_kem K⟩
  · have := hankelUniversal Zp 36 38 3 le_rfl d y (by rintro rfl; cases κ <;> simp at h)
    rwa [ZMod.card, Nat.cast_ofNat] at this
  · have h' : d ≤ #(M.erase i) := by rw [card_erase_of_mem hi]; omega
    simp only [small]
    rw [dif_pos h']
    exact (exists_subset_card_eq h').choose_spec
  · obtain ⟨J', h1, h2⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hJ)
    change (pick _).isSome
    rw [pick, dif_pos ⟨W, hW, J', h2, fun i hi => if_pos (h1 hi)⟩]
    rfl
end Small

variable [Fintype F] [Fintype V] [Fintype Col] [Fintype G] [Nonempty G] [Fintype I] [Fintype Tl]
variable {w : Game F (kinds F Bs Unit K f) K G Col I V Dg Tl Root k f} {α : Type}
def joinCall (p : F) : KCall w.toCore := .act (.round p (fun _ _ => none, fun _ _ => none))
def joinAll (t : KAdversary w.toCore Unit K α) : List F → KAdversary w.toCore Unit K α
  | [] => t
  | p :: l => .ask (joinCall p) fun _ => joinAll t l
theorem val_joinAll (rep g) (t : KAdversary w.toCore Unit K α) (l : List F) (xs) :
    Tree.val rep g (joinAll t l) xs = Tree.val rep g t (l.reverse.map joinCall ++ xs) := by
  induction l generalizing xs with
  | nil => rfl
  | cons p l ih => simp [joinAll, Tree.val, ih]
theorem joined (W : World w Unit K) (h0 : w.first = ∅) (l : List F) (hl : l.Nodup)
    (hc : ∀ p ∈ l, p ∈ w.base.committee) :
    let σ := W.after (l.map joinCall)
    σ.corrupt = ∅ ∧ σ.wiped = ∅ ∧ σ.exposed = ∅ ∧ (∀ p, σ.mem p = { out := ∅, last := if p ∈ l then some .join else
        none }) ∧
      σ.log = l.map fun p => (p, .name (0, ∅), .join ()) := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl, fun _ => congrArg (fun o => ({ out := o } : Member F w.τ)) h0, rfl⟩
  | cons p l ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (List.nodup_cons.1 hl).2 fun a b => hc a (List.mem_cons_of_mem _ b)
    have e : W.out (W.after (l.map joinCall)) p (fun _ _ => none, fun _ _ => none) = some
        ({ out := ∅, last := some .join },
        some (.name (0, ∅), .join (), fun _ => none, fun _ => none)) := by
      rw [World.out, if_pos ⟨mem_sdiff.2 ⟨hc p List.mem_cons_self, h0 ▸ notMem_empty _⟩, h1 ▸ notMem_empty _,
        .inl (h2 ▸ notMem_empty _)⟩, h4, if_neg (List.nodup_cons.1 hl).1]
      change join _ _ _ _ = _
      rw [join, if_pos (by exact ⟨Nat.zero_le _, Nat.zero_le _, mem_sdiff.2 ⟨hc p List.mem_cons_self, notMem_empty _⟩⟩)]
      rfl
    intro σ
    have s : σ = Host.step (host w W.x.1 (W.kem (.act (.round p (fun _ _ => none, fun _ _ => none)))) W.z)
        (W.after (l.map joinCall))
      (.round p (fun _ _ => none, fun _ _ => none)) := rfl
    rw [Host.step, (host_out (W := W)).trans e] at s
    rw [s]
    refine ⟨h1, h2, h3, fun a => ?_, congrArg (List.cons _) h5⟩
    by_cases c : a = p
    · simp [c]
    · simp [c, h4]
/-- The joins of the whole committee. -/
def allJoins : Inbox F w.τ := (fun s p => if s = .join ∧ p ∈ w.base.committee then
  some (.name (0, ∅), .join (), none, none) else none, fun _ _ => none)
/-- All join, i deals, and the ciphertext to j goes to H as a key. -/
def reader (i j : F) : KAdversary w.toCore Unit K Unit :=
  joinAll (.ask (.act (.round i allJoins)) fun y => .ask (.hashStream ((0, ∅), fun _ => none) false i j
    (((Option.join y).bind fun p : Post F w.τ => (p.2.2.1 j).map (·.1)).getD (choice ‹_›))) fun _ => .ret ())
    w.base.committee.toList

/-- If ciphertexts show their keys, the reduction for a link of the first batch says true in the first world. -/
theorem reduction_sees (h0 : w.first = ∅) {i j : F} (hi : i ∈ w.base.committee) (hj : j ∈ w.base.committee)
    (hij : j ≠ i) : (plainKem K).cca (toCca (plainKem K) (0, i, j) (reader (w := w) i j)) true = 1 := by
  rw [cca_eq, Tree.prob_toReal]
  refine (Tree.mean_congr fun ω => ?_).trans (Tree.mean_const 1)
  set W := QW (plainKem K) (0, i, j) true ω
  obtain ⟨h1, h2, h3, h4, h5⟩ := joined W h0 w.base.committee.toList.reverse
    (List.nodup_reverse.2 (nodup_toList _)) fun p a => mem_toList.1 (List.mem_reverse.1 a)
  set σ := W.after (w.base.committee.toList.reverse.map joinCall)
  have ml : ∀ a ∈ w.base.committee, a ∈ w.base.committee.toList.reverse := fun a b => List.mem_reverse.2
      (mem_toList.2 b)
  have hm : σ.mem i = { out := ∅, last := some .join } := by rw [h4, if_pos (ml i hi)]
  have hJ : ∀ a ∈ w.base.committee, joinsIn (pl w) (σ.mem i) (hear σ i allJoins) a = some () := fun a ha => by
    have : hear σ i allJoins .join a = some (.join (), none, none) := by
      refine Option.map_eq_some_iff.2 ⟨(.name (0, ∅), .join (), none, none), Option.filter_eq_some_iff.2
        ⟨Option.filter_eq_some_iff.2 ⟨if_pos ⟨rfl, ha⟩, decide_eq_true ⟨rfl, trivial, .inr ?_⟩⟩, decide_eq_true ?_⟩,
            rfl⟩
      · rw [h5]; exact List.mem_map.2 ⟨a, ml a ha, rfl⟩
      · rw [hm]; rfl
    rw [joinsIn, if_pos (by rw [hm]; exact mem_sdiff.2 ⟨ha, notMem_empty _⟩), this]
  have hA : Allowed σ i := ⟨mem_sdiff.2 ⟨hi, h0 ▸ notMem_empty _⟩, h1 ▸ notMem_empty _, .inl (h2 ▸ notMem_empty _)⟩
  have hD : W.Deals σ i allJoins := ⟨by rw [hm], fun a ha b => (by
    cases (hJ a (mem_sdiff.1 ha).1).symm.trans b), hJ i hi⟩
  obtain ⟨m, e1, e⟩ := round_deals (x := fil σ allJoins) hD
  obtain ⟨a, b, e2⟩ := noted_eq (pl w) (σ.mem i) (fil σ allJoins)
  change m = { noted (pl w) (σ.mem i) (fil σ allJoins) with
    joins := some (joinsIn (pl w) (σ.mem i) (hear σ i allJoins)) } at e1
  rw [e2] at e1
  replace e := (show W.out σ i allJoins = _ from if_pos hA).trans e
  rw [reader, val_joinAll, List.append_nil]
  simp only [Tree.val]
  rw [if_pos, ENNReal.toReal_one]
  refine ⟨_, _, List.suffix_rfl, ?_, ?_⟩
  · rintro ⟨p, -, c | ⟨X, s, c⟩⟩
    · rw [after_cons, exposed_step nofun] at c
      exact notMem_empty _ (h3 ▸ c)
    · rcases new_reveal c with c | ⟨x, c1, c2, -⟩
      · obtain ⟨_, -, c⟩ := List.mem_map.1 (h5 ▸ c :)
        cases c
      · cases c1
        cases congrArg (Option.map fun o => o.1.last) (e.symm.trans ((show W.out σ i allJoins = _ from if_pos hA).trans
          (round_reveals (q := W.plan (.act (.round i allJoins))) (e := envOf w W.x.1 i) c2.2)))
  · have : W.ans (w.base.committee.toList.reverse.map joinCall) (.act (.round i allJoins)) =
        (W.out σ i allJoins).map Prod.snd := congrArg (Option.map Prod.snd) host_out
    rw [this, show W.out σ i allJoins = _ from e]
    refine congrArg (fun o : Option K => some (o.getD _)) (?_ : _ = some (challenge (plainKem K) true ω.1).2)
    change (parts _ _ _ _ _ j).map _ = _
    subst e1
    have hj' : j ∈ active (pl w) (σ.mem i) := by rw [hm]; exact mem_sdiff.2 ⟨hj, notMem_empty _⟩
    rw [parts, if_pos (by exact mem_erase.2 ⟨hij, hj'⟩), capsule]
    refine (congrArg (fun o : Option Unit => ((o.map _).map _).map _) (hJ j hj)).trans ?_
    have en : ∀ r : w.τ.Run, r.1.1 = 0 → W.enc () (r, i, ω.2.1.1 r.1 i, j) = challenge (plainKem K) true ω.1 :=
      fun r e => if_pos ⟨e, rfl, rfl⟩
    have := congrArg (fun y : K × K => some y.1) (en (nameOf (pl w) (σ.mem i),
      joinsIn (pl w) (σ.mem i) (hear σ i allJoins)) (congrArg Member.batch hm))
    exact this
end Seed.Witness.PhaseKem
