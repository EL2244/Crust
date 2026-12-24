import Seed.Witness.MorePlays
import Seed.Witness.Controls
/-! # Uniqueness needs at most f corrupt parties until the coin

If f + 1 parties are corrupted before the dealing, their points give every honest dealer's part of the coin, so the coin
is known before a corrupt dealer commits. That dealer then deals a pad moved by a nonzero e with a mask moved by
-mac(coin) e, whose check value equals that of the pad of a key it holds; that key fits and gives a false point. The claim
Unique counts only sound sessions, which such a run is not; the control counts every session. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness
open Classical Finset Common Setup Uq
variable {U V : Type} {row : U → V} {keyed : V → Prop} {c : Bool}

/-- The coin that the points of the parties 1 to 9 give: the sum over the honest counted dealers 2 to 20 of their parts. -/
def coinOf (g : Zp → Zp → (text row keyed c).Row) : (text row keyed c).Coin :=
  ∑ i ∈ (pts 20).erase 1, (through (pts 9) (fun h => g h i) 0).2
/-- Party 1, corrupt, deals the pad y moved by one on the head, with its mask moved so that the check value stays. -/
def shifted (v : V) (y : (text row keyed c).Pair v) (Δ : (text row keyed c).Coin) : (text row keyed c).Deal :=
  ⟨pts 20, pts 17, {1}, fun _ k => if k = 0 then
    (Function.update 0 v (y + ((1, 0), -((text row keyed c).mac v Δ (1, 0)))), 0) else 0⟩
/-- On the points g of the parties 1 to 9: read the coin, call H(pad; ·) on the key 0 of party 1, deal, and have the
parties 2 to 17 vote. -/
def forgeOn (v : V) (g : Zp → Zp → (text row keyed c).Row) : (text row keyed c).Adversary Key Key Unit :=
  .ask (.hashPad () v 1 0 0) fun y =>
    start () (shifted v y (coinOf g)) files (collect () v 0 ((pts 17).erase 1).toList 0 fun _ => .ret ())
/-- The attack corrupts the parties 1 to 9 before the dealing. -/
def coinAttack (v : V) : (text row keyed c).Adversary Key Key Unit := peek () (pts 9).toList 0 (forgeOn v)

/-- OtherValue with every session counted, sound or not. -/
def OtherValueAny {F S U V P K Y : Type} [Field F] {p : Setup F S U V P} [Fintype S] (σ : p.State K)
    (ω : p.Draws K Y) : Prop := OtherValue { σ with sound := Finset.univ } ω

variable [Fintype U] [Fintype V]
theorem coinAttack_wins (v : V) (real : Bool) :
    play Safe real (coinAttack (row := row) (keyed := keyed) (c := c) v)
      (fun _ ω σ => () ∉ σ.sound ∧ OtherValueAny σ ω) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun ω => ?_).trans share_true
  obtain ⟨g, σ₁, a1, a2, a3, a4, a5, a6, a7, hr₁⟩ := peek_runs_early (α := Unit) (s := ()) (rule := Safe) (real := real)
    (ω := ω) (fun _ _ _ _ e => e) (pts 9).toList 0 ({} : (text row keyed c).State Key) rfl rfl rfl
    fun j hj => (voters (by norm_num) j hj).1
  set y := ω.pad () v 1 0 0 with hy
  set Δ := coinOf g with hΔ
  set σ₂ := move σ₁ (.hashPad () v 1 0 0) with hσ₂
  have hc : corruptIn σ₂ () = pts 9 := Finset.ext fun j => by
    have : j ∈ σ₂.corrupt ↔ j ∈ pts 9 := (a6 j).trans (by simp [text])
    simp only [corruptIn, mem_filter]
    exact ⟨fun h => this.1 h.2, fun h => ⟨pts_mono (by norm_num) h, this.2 h⟩⟩
  set D := shifted v y Δ with hD
  obtain ⟨g', σ, ha, -, hr⟩ := collect_runs (α := Unit) () v 0 Safe real ω (D := D) (X := files)
    ((pts 17).erase 1).toList 0 { started () D files σ₂ with sound := σ₂.sound }
    (started_deal (X := files) σ₂) (started_fix (D := D) σ₂) a4 a5
    fun j hj => voters (n := 17) (by norm_num) j (mem_toList.2 (mem_of_mem_erase (mem_toList.1 hj)))
  have one9 : (1 : Zp) ∈ pts 9 := mem_image.2 ⟨0, by simp, by simp⟩
  have run : Runs (host Safe real ω) (forgeOn v g) σ₁ ((), σ) := by
    refine Runs.ask ?_
    dsimp only [host]
    rw [step_free (x := .hashPad () v 1 0 0) a4 a5]
    refine start_runs_unsound (σ := σ₂) (D := D) (X := files) (congrFun a1 ()) (congrFun a2 ()) a4 a5
      ⟨pts_mono (by norm_num), pts_mono (by norm_num), card_pts (by norm_num), ?_⟩ (files_ok _) ?_ (hr _ _ (Runs.ret ..))
    · rw [hc]; exact singleton_subset_iff.2 one9
    · rw [hc, card_pts (by norm_num)]; exact (by norm_num : ¬ 9 ≤ 8)
  refine ⟨((), σ), hr₁ (forgeOn v) _ run, ?_⟩
  have d2 : ∀ j, j ≠ 1 → ∀ x, dealt ω () D j x = honest ω () j x := fun j hj x =>
    if_neg (show j ∉ D.forged from fun e => hj (mem_singleton.1 e))
  have d0 : dealt ω () D 1 0 = (Function.update (0 : (v : V) → (text row keyed c).Pair v) v
      (y + ((1, 0), -((text row keyed c).mac v Δ (1, 0)))), 0) := by
    rw [dealt, if_pos (show 1 ∈ D.forged from mem_singleton_self _), sum_range_succ']
    simp [hD, shifted]
  have d1 : (dealt ω () D 1 0).1 v = y + ((1, 0), -((text row keyed c).mac v Δ (1, 0))) := by rw [d0]; simp
  have hcoin : coin ω () D 0 = Δ := by
    rw [coin, show D.dealers = pts 20 from rfl, ← add_sum_erase _ _ (pts_mono (by norm_num) one9 : (1 : Zp) ∈ pts 20), d0,
      hΔ, coinOf]
    refine (zero_add _).trans (sum_congr rfl fun i hi => ?_)
    have hi' := mem_erase.1 hi
    rw [through_congr (y' := dealt ω () D i) (fun h hh => by
        rw [a7, if_pos (mem_toList.2 hh), d2 i hi'.1]; exact if_pos (pts_mono (by norm_num) hi'.2)),
      through_poly (J := pts 9) (poly_dealt ω () D i) (card_pts (n := 9) (by norm_num)).ge]
  have d3 : ∀ j, j ≠ 1 → (dealt ω () D j 0).1 v = truePad ω () v j 0 := fun j hj => by rw [d2 j hj, honest_zero]
  have hg : ∀ j, gives ω () D files v j 0 (if j = 1 then 0 else trueKey ω () v j 0) =
      point ω () D v j - if j = 1 then (1, 0) else 0 := fun j => by
    by_cases e : j = 1
    · subst e; simp only [gives, entry, if_true, d1, ← hy, Prod.fst_add]; abel
    · simp only [gives, entry, if_true, if_neg e, d3 j e, truePad]; abel
  refine iff_true_intro ⟨fun hs => ?_, (), mem_univ _, D, (congrFun ha.deal ()).trans (started_deal (X := files) σ₂),
    files, (congrFun ha.fix ()).trans (started_fix (D := D) σ₂), v, pts 17, fun _ => {0},
    fun j _ => if j = 1 then 0 else trueKey ω () v j 0, pts_mono (by norm_num), card_pts (by norm_num),
    fun j hj => ?_, ?_⟩
  · have e : σ.sound = ∅ := ha.sound.trans a3
    exact notMem_empty () (e ▸ hs)
  · have hd : j ∈ D.dealers := pts_mono (by norm_num) hj
    refine ⟨⟨by simp [places, hd], by simp [hd], fun h hh => ?_⟩, fun h hh => ?_⟩ <;> obtain rfl := mem_singleton.1 hh
    · by_cases e : j = 1
      · subst e
        simp only [Fits, entry, if_true, d1, ← hy, check, hcoin, Prod.fst_add, Prod.snd_add, map_add]
        abel
      · simp only [Fits, entry, if_true, if_neg e, d3 j e, truePad]
    · by_cases e : j = 1
      · subst e; exact ha.asked _ (.inl (by simp [started, hσ₂, move]))
      · simp only [if_neg e]; exact ha.asked _ (.inr ⟨j, mem_toList.2 (mem_erase.2 ⟨e, hj⟩), rfl⟩)
  · simp only [opened, Setup.read, through_singleton, hg]
    rw [through_sub, through_poly (J := pts 17) (poly_point ω () D v) le_rfl, Ne, sub_eq_self, through,
      sum_eq_single_of_mem 1 one_mem (fun j _ e => by simp [e]), if_pos rfl, smul_eq_zero, not_or]
    refine ⟨prod_ne_zero_iff.2 fun l hl => ?_, fun e => ?_⟩
    · have hl' : l ≠ 1 ∧ l ∈ pts 17 := by simpa using hl
      exact div_ne_zero (sub_ne_zero.2 fun e => zero_notMem_pts (e ▸ pts_mono (by norm_num) hl'.2))
        (sub_ne_zero.2 hl'.1.symm)
    · exact one_ne_zero (congrFun (congrArg Prod.fst e) (0 : Fin 21))

theorem coinAttack_calls (v : V) : (coinAttack (row := row) (keyed := keyed) (c := c) v).Calls padCall 17 := by
  have hl : ((pts 17).erase 1).toList.length = 16 := by
    rw [length_toList, card_erase_of_mem one_mem, card_pts (by norm_num)]
  have hc := collect_calls (p := text row keyed c) (Y := Key) () v (0 : Key) padCall 1 (fun _ => rfl)
    (fun _ _ => rfl) 0 (fun _ => .ret ()) (fun _ => trivial) ((pts 17).erase 1).toList 0
  rw [hl] at hc
  refine peek_calls _ (fun _ => rfl) (fun _ => rfl) 17 (forgeOn v) (fun g => ?_) _ _
  exact ⟨(by norm_num : 1 ≤ 17), fun _ => start_calls rfl rfl hc⟩

/-- Uniqueness needs the premise sound. With the MAC in place and f + 1 = 9 parties corrupted before the dealing, an
adversary with 17 calls of H(pad; ·) opens another value on every draw, in a session that is not sound. -/
theorem needs_sound (v : V) (real : Bool) : ∃ 𝒜 : (text row keyed).Adversary Key Key Unit,
    𝒜.Calls (· matches .hashPad ..) 17 ∧
      play Safe real 𝒜 (fun _ ω σ => () ∉ σ.sound ∧ OtherValueAny σ ω) = 1 :=
  ⟨coinAttack v, calls_congr (mark := padCall) (fun x => by cases x <;> rfl) (coinAttack_calls v), coinAttack_wins v real⟩
end Seed.Witness
