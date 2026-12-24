import MoulinUnaided.Proof.Names.Hot
import MoulinUnaided.Proof.Names.Rows
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout Shared.Games
open MoulinUnaided.Layout.Trail (nil takes shows)
variable {Ω : Type} {Z : States Ω} {V : View} {pre : Set Ω} {ω : Ω}

theorem nth_fin {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (i : Fin n) : nth v i = v i := dif_pos i.2
theorem whole_low (x : Both Lin) (c : Fin (5 * 256)) : whole x c = x.1 c := (if_pos c.2).trans (nth_fin _ c)
theorem whole_high (x : Both Lin) (c : Fin (6 * 256)) : whole x (1280 + c) = x.2 c := by
  rw [whole, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]
def eS (b : Fin 8) (x : Fin 11264 × Fin 14) : Sign := .e b x.1 x.2
def lS (b : Fin 8) (x : Fin 11264 × Fin 7) : Sign := .lc b x.1 x.2
def signsN (b : Fin 8) : Set Key := sN (eS b) ∪ (sN (lS b) ∪ sN (.sg b))
def signsT (b : Fin 8) : Set (Sign ⊕ Lab) := sT (eS b) ∪ (sT (lS b) ∪ sT (.sg b))
theorem shows_gate {i : Tn} (hb : V.k.Block i.1) (c : Fin 3201) (hc : c.val = 3200 → (V.taken i).isSome) :
    V.Shows (.tie (.mask (.gate i) c)) := by
  refine shows_mask (r := .gate i) hb ?_ fun _ h => ?_
  · simp only [RowId.at]; split_ifs <;> exact nofun
  · rcases h with ⟨h, h'⟩ | h <;> cases h; exact hc h'
theorem cross_eq (hω : ω ∈ Aux Z V) {i : Tn} (hb : V.k.Block i.1) {c : ℕ} (hc : c < 2816) :
    Z.φ V.k ω (V.twins (.mask (.gate i) (.ofNat 3201 c)) (.copy (Tn.slot i) (.ofNat 2816 c)) (.cross i (.ofNat 2816 c))) =
      Z.φ V.k ω (whole (slots (Moulin.Proof.slice (V.nx i.1) i.2)) c) *
        Z.φ V.k ω (whole (turned (ntts masks.s.1), turned (ntts masks.s.2)) c) := by
  have e1 : (Fin.ofNat 3201 c).val = c := Nat.mod_eq_of_lt (by omega)
  have e2 : (Fin.ofNat 2816 c).val = c := Nat.mod_eq_of_lt hc
  rw [twins_eq hω (shows_gate hb _ (by omega)) (shows_other (m := .copy _ _) ⟨i, hb, rfl⟩ nofun nofun) (by
    rw [Pr.sides, show Fin.castLE _ (Fin.ofNat 2816 c) = Fin.ofNat 3201 c from Fin.ext (e2.trans e1.symm)]),
    View.tiedTo, View.tiedTo, View.masked, e1, e2, if_pos hc]
variable (hp : pre ⊆ Aux Z V) (hq : V.Squares)
include hp hq
theorem plays_block (b : Fin 8) (hb : V.k.Block b) : Plays Z V pre Box.block (signsN b) (signsT b) (V.nx b) (.block V b) := by
  simp only [Trail.block, all_cons, all_nil, app_nil]
  unfold Box.block
  refine Plays.bind (plays_signs (eS b) (fun x y e => by cases x; cases y; cases e; rfl) (fun _ => hb) hq) ?_
    (by simp [sN, eS, lS, Set.disjoint_range_iff])
  refine Plays.bind (plays_bits (lS b) (fun x y e => by cases x; cases y; cases e; rfl) (fun _ => hb) hq) ?_
    (by simp [sN, lS, Set.disjoint_range_iff])
  refine Plays.last (plays_signs (.sg b) (fun x y e => by cases e; rfl) (fun _ => hb) hq) ?_
  refine Plays.then (plays_mul (fun g => V.twins (.left (.lc b g)) (.right (.lc b g)) (.twin (.lc b g))) fun ω hω g => ?_)
    (plays_mul (V.nx b) fun ω hω g => ?_)
  · exact twins_eq (hp hω.1.1.1) (shows_other (m := .left (.lc b g)) hb nofun nofun)
      (shows_other (m := .right (.lc b g)) hb nofun nofun) rfl
  · have e := tied_eq (m := .sg b g) (hp hω.1.1.1) (shows_other (m := .sg b g) hb nofun nofun)
    have e' := φ_prod Z (p := .sg b g) (k := V.k) ⟨hb, hb⟩ ω
    change Z.φ V.k ω (V.nx b g) = Z.φ V.k ω (V.sign (.sg b g)) * Z.φ V.k ω (V.tiedTo (.sg b g))
    rw [e]
    simp only [View.nx, View.sign, map_add, map_smul, smul_eq_mul, e', Pr.sides, cell]
    ring
def noiseN (i : Tn) : Set Key := (⋃ j, sN (numS (.U i j))) ∪ sN (.nb i)
def noiseT (i : Tn) : Set (Sign ⊕ Lab) := (⋃ j, sT (numS (.U i j))) ∪ sT (.nb i)
theorem plays_noise (i : Tn) (hb : V.k.Block i.1) : Plays Z V pre noise (noiseN i) (noiseT i) (V.gn i) (.noise V i) := by
  simp only [Trail.noise, all_cons, all_nil]
  unfold noise
  refine Plays.bind (plays_each (fun j => plays_num hp (.U i j) hb hq) fun j j' h => by
    simp [onFun, sN, numS, Set.disjoint_range_iff, h]) ?_ (by simp [sN, numS, Set.disjoint_range_iff])
  refine Plays.last (plays_bits (.nb i) (fun x y e => by cases e; rfl) (fun _ => hb) hq) ?_
  refine Plays.then (a := fun j => V.less (.th i j)) (Plays.mono (plays_each (R := fun _ => ∅) (T := fun _ => ∅) (fun j => ?_)
    fun _ _ _ => Set.disjoint_empty _) (by simp) (by simp)) (plays_pure _)
  exact plays_less (c := .th i j) (fun _ h => hp h.1.1) hb fun ω hω =>
    seg_start (sound_num (n := .U i _) (hp hω.1.1) hb hq fun y hy => hω.1.2 y (Set.mem_iUnion.2 ⟨_, hy⟩)) _
omit hq
def coverN (i : Tn) : Set Key := mN (fun l : Fin 3 => .mask (.cover i (l.castLE (by decide))) 0) ∪ kN (.cover i)
theorem plays_covering (i : Tn) (hb : V.k.Block i.1) :
    Plays Z V pre covering (coverN i) ∅ (liveFrom V.sh V.held i).cover (.covering V i) := by
  simp only [Trail.covering, all_cons, all_nil, app_nil]
  have hp' : pre ∩ Tr Z V ∅ ⊆ Aux Z V := fun _ h => hp h.1
  refine ((plays_fresh (fun l : Fin 3 => .inl (.mask (.mask (.cover i (l.castLE (by decide))) 0))) fun a b e => ?_).bind
    ((plays_ties (fun (g : Fin 426) (_ : Unit) => .mask (.cover i (g.natAdd 3)) 0) hp' (fun g _ => ?_) fun ω _ g _ => ?_).then
      ((plays_rows hp' (.cover i) (fun _ _ h => (RowId.cover.inj h).2) (fun _ => hb) (fun _ _ => 0) _ fun g _ => ?_).eq ?_))
    ?_).mono le_rfl (Set.empty_union _)
  · simpa [Fin.ext_iff] using e
  · refine shows_mask (r := .cover i _) hb ?_ fun _ h => by rcases h with ⟨h, -⟩ | h <;> cases h
    simp only [RowId.at]; rw [if_neg (by simp)]; exact nofun
  · rw [add_comm]; rfl
  · refine Fin.addCases (m := 3) (n := 426) (fun l => ?_) (fun l => ?_) g
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]
  · funext g
    rw [rowOf_eq (show RowId.cover _ _ ≠ .tag from nofun), liveFrom]
    refine congrArg _ (funext fun _ => Fin.addCases (m := 3) (n := 426) (fun l => ?_) (fun l => ?_) g)
    · rw [Fin.append_left]; exact (if_pos l.2).symm
    · rw [Fin.append_right]; exact (if_neg (by simp)).symm
  · simp [kN, Set.disjoint_range_iff]
def liveN (i : Tn) : Set Key := kN (fun _ : Unit => .gate i) ∪ (kN (fun _ : Unit => .cell i) ∪
  ((mN (fun x : Fin 256 × Fin 3 => .mask (.digit i x.1) x.2) ∪ kN (.digit i)) ∪ coverN i))
def tryN (i : Tn) : Set Key := noiseN i ∪ (sN (numS (.cand (.try i 0))) ∪ (sN (numS (.cand (.try i 1))) ∪ liveN i))
def tryT (i : Tn) : Set (Sign ⊕ Lab) := noiseT i ∪ (candT (.try i 0) ∪ (candT (.try i 1) ∪ ∅))
include hq
theorem plays_trying (i : Tn) (hb : V.k.Block i.1) : Plays Z V pre (attempt V.r masks (Moulin.Proof.slice (V.nx i.1) i.2)) (tryN i) (tryT i)
    ((V.taken i).map fun _ => liveFrom V.sh V.held i) (.trying V i) := by
  simp only [Trail.trying, all_cons, all_nil, app_nil]
  unfold attempt
  refine Plays.bind (plays_noise hp hq i hb) ?_ (by simp [sN, numS, noiseN, liveN, kN, mN, coverN, Set.disjoint_range_iff])
  refine Plays.bind (plays_candidate (fun _ h => hp h.1) (.try i 0) hb hq) ?_
    (by simp [sN, numS, liveN, kN, mN, coverN, Set.disjoint_range_iff])
  refine Plays.bind (plays_candidate (fun _ h => hp h.1.1) (.try i 1) hb hq) ?_
    (by simp [sN, numS, liveN, kN, mN, coverN, Set.disjoint_range_iff])
  have e : (if V.sh (.good (.try i 0)) = 1 then some (V.num (.cand (.try i 0))) else none).or
      (if V.sh (.good (.try i 1)) = 1 then some (V.num (.cand (.try i 1))) else none) =
      (V.taken i).map fun c => V.num (.cand (.try i c)) := by unfold View.taken takenBy; split_ifs <;> rfl
  rw [e]
  cases ht : V.taken i with
  | none => exact (plays_pure _).mono (Set.empty_subset _) rfl
  | some c =>
    set p := pre ∩ Tr Z V (noiseT i) ∩ Tr Z V (candT (.try i 0)) ∩ Tr Z V (candT (.try i 1))
    have ha : p ⊆ Aux Z V := fun _ h => hp h.1.1.1
    have hs : ∀ ω ∈ p, Sound (Z.φ V.k ω) (V.num (.cand (.try i c))) := fun ω hω =>
      sound_num (n := .cand (.try i c)) (ha hω) hb hq (by
        fin_cases c; exacts [fun y hy => hω.1.2 y (.inl hy), fun y hy => hω.2 y (.inl hy)])
    clear_value p
    simp only [Option.map_some, Option.elim_some]
    refine Plays.then (a := V.cross i) (plays_pairing _ _ _ (fun ω hω c => ?_) fun ω hω c => ?_) ?_
    · rw [cross_eq (ha hω) hb (by omega), whole_low, whole_low]; rfl
    · rw [cross_eq (ha hω) hb (by omega), whole_high, whole_high]; rfl
    refine Plays.bind' (plays_tied ha (fun _ : Unit => .gate i) (fun _ _ _ => rfl) (fun _ => hb) (fun _ => gateIx)
      (fun _ x => shows_gate hb _ fun _ => by rw [ht]; rfl) fun ω _ _ x => congrArg _ ?_) ?_
      (by simp [kN, mN, coverN, Set.disjoint_range_iff])
    · have m (n : ℕ) : V.masked (.gate i) n = if n < 2816 then _ else if n < 3072 then _ else if n < 3200 then _ else _ := rfl
      rcases x with (x | x) | x | x | x
      · show _ = V.masked _ x.val
        rw [m, if_pos (by omega), whole_low]; rfl
      · show _ = V.masked _ (1280 + x.val)
        rw [m, if_pos (by omega), whole_high]; rfl
      · show _ = V.masked _ (2816 + x.val)
        rw [m, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl
      · show _ = V.masked _ (3072 + x.val)
        rw [m, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl
      · show _ = V.masked _ 3200
        rw [m, if_neg (by omega), if_neg (by omega), if_neg (by omega), ht]; rfl
    refine Plays.then (plays_hot ha hb hs) ?_
    refine Plays.bind' (plays_tied (ι := Fin 120) ha (fun _ : Unit => .cell i) (fun _ _ _ => rfl) (fun _ => hb) (fun _ i => i)
      (fun _ x => shows_mask (r := .cell i) hb nofun fun _ h => ?_) fun ω _ _ x => congrArg _ ?_) ?_
      (by simp [kN, mN, coverN, Set.disjoint_range_iff])
    · rcases h with ⟨h, -⟩ | h <;> cases h; rw [ht]; rfl
    · rw [View.masked, ht]; exact (nth_fin _ x).symm
    refine Plays.bind' (plays_untied (ι := Fin 3) ha (.digit i) (fun _ _ h => (RowId.digit.inj h).2) (fun _ => hb) (fun _ i => i)
      fun _ => injective_id) (.of (app_nil _) (Plays.done (plays_covering ha i hb) ?_)) (by simp [kN, mN, coverN, Set.disjoint_range_iff])
    simp only [liveFrom, rowFrom, rowOf, View.held, reduceCtorEq, if_false]; rfl
end MoulinUnaided.Proof.Names
