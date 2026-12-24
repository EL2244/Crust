import Rime.Estimates.Repair.Proof.KeyGeneration.LateCalls
import Rime.Estimates.Repair.Proof.KeyGeneration.LateSeedLate
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G)
theorem nodup_parts' (G : Setting) : (pieceSets G).Nodup := by
  refine List.Pairwise.filterMap _ (fun _ _ r => r) (List.nodup_range.pairwise_of_forall_ne fun a ha b hb e x hx y hy h => e ?_)
  simp only at hx hy
  split_ifs at hx hy
  have k := congrArg Subtype.val ((Option.some.inj hx).trans (h.trans (Option.some.inj hy).symm))
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases c : i < G.n
  · have := congrArg ((⟨i, c⟩ : Party G) ∈ ·) k; simpa using this
  · rw [Nat.testBit_lt_two_pow ((List.mem_range.1 ha).trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow ((List.mem_range.1 hb).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
theorem places_nodup (x : Stem G) : x.places.Nodup := by
  cases x with
  | dealt pid i j => exact ((nodup_parts' G).filter _).filter _
  | piece sid C => exact List.nodup_singleton _
  | key sid a => exact (nodup_parts' G).filter _
theorem card_at (p : PieceSet G) : (Finset.univ.filter (hpos C' · = p)).card = if p ∈ cover C' then G.W.qRun else 0 := by
  rw [show (Finset.univ.filter (hpos C' · = p)) = (Finset.univ : Finset (Fin G.W.qRun)) ×ˢ (Finset.univ.filter fun c : cover C' => c.1 = p) from by
    ext ⟨i, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]; exact Iff.rfl]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  split
  · rename_i h
    rw [show (Finset.univ.filter fun c : cover C' => c.1 = p) = {⟨p, h⟩} from by ext ⟨c, hc⟩; simp [Subtype.ext_iff]]
    simp
  · rename_i h
    rw [Finset.filter_eq_empty_iff.2 fun (c : cover C') _ (e : (c : PieceSet G) = p) => h (e ▸ c.2)]; simp
theorem handles_le (x : Stem G) :
    ((x.places).map fun p => (Finset.univ.filter (hpos C' · = p)).card).sum ≤ #(cover C') * G.W.qRun := by
  simp only [card_at]
  rw [← List.sum_toFinset _ (places_nodup x), Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
theorem calls_any' {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls c p n := by
  have : ∀ (p : Prog Z V α) n m, Law.Calls (fun _ => true) p n → n ≤ m → Law.Calls c p m := fun p => by
    induction p with
    | ret a => intros; trivial
    | draw p k ih => exact fun n m h l b hb => ih b n m (h b hb) l
    | ask z k ih =>
      intro n m h l
      have a : 1 ≤ n := h.1
      have := Bool.toNat_le (c z)
      exact ⟨by omega, fun v => ih v _ _ (h.2 v) (by show n - 1 ≤ _; omega)⟩
  exact this p n n h le_rfl
theorem plain_ask7 (s : Box' T) (z : Ora T) :
    Law.Plain (fun z => decide (M.Side (locSeed (T := T) C') z) || M.isBase Stem.places (hpos C') (locSeed C') z) (ask ld 7 s z) 1 := by
  have b : ∀ z : Ora T, seedy (T := T) (.inl z) = false →
      Law.Plain (fun z => decide (M.Side (locSeed (T := T) C') z) || M.isBase Stem.places (hpos C') (locSeed C') z) (base z) 1 :=
    fun z h => ⟨by simp [side_calm C' h], one_pos, fun _ => trivial⟩
  have c : ∀ x : Cell G, seedy (T := T) (.inr x) = false →
      Law.Plain (fun z => decide (M.Side (locSeed (T := T) C') z) || M.isBase Stem.places (hpos C') (locSeed C') z) (cell (T := T) x) 1 :=
    fun x h => ⟨by simp [side_calm C' h], one_pos, fun _ => trivial⟩
  have p : ∀ (st : Stem G) (ns : List (Key ⊕ Hd C')), ns.all Sum.isLeft = true →
      M.isBase Stem.places (hpos C') (locSeed (T := T) C') = M.isBase Stem.places (hpos C') (locSeed (T := T) C') := fun _ _ _ => rfl
  rcases z with x | _ | _ | _
  · cases x <;> simp only [ask, read, readHid, Stem.plain, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and] <;>
      repeat' first | exact b _ rfl | exact c _ rfl | split
    all_goals refine ⟨?_, one_pos, fun _ => trivial⟩
    all_goals simp only [Bool.or_eq_true, decide_eq_true_eq]; right
    all_goals simp only [M.isBase, locSeed, Bool.not_eq_true', decide_eq_false_iff_not]; exact M.bare_not Stem.places (hpos C') (by simp)
  · simp only [ask, Nat.reduceLeDiff, ↓reduceIte, false_and]; exact b _ rfl
  · exact b _ rfl
  · exact b _ rfl
theorem hop_seed (tl : Tools) (pl : Places) (c : Win) {w : ℕ} (fit : Fit T C' ld w) (B : Keygen.Caller T) (v : Gains) (Ms : ℕ)
    (hv : v.Bounds Op.isOra B) (hB : Sends Op.isOra B Ms) :
    Hop v (calls G w Ms) ((boxed C' ld 7 T c).chance B) ((boxed C' ld 8 T c).chance B) (#(cover C') * G.W.qRun) (#(cover C') * G.W.qRun) 256 := by
  have := fit.count
  have hf := fun (P : Unit × Box' T → Prop) h => tame_mono (tame_first (ok := M.Side (locSeed (T := T) C')) C' ld c) (fun _ h => h) (P' := P) h
  have hl := fun a s => tame_last (ok := M.Side (locSeed (T := T) C')) C' ld s (fun y => side_calm C' rfl) c a
  have a := M.le_early Stem.places (hpos C') (ha := answer C' ld 7) (hm := midSeed C' ld) tl (fair_seed C') Made (hf _ fun _ h => h.2.2.2) hl
    (fun g x s hs => early_seed C' ld g s x hs) B
  have b := M.tabled_le Stem.places (hpos C') (hb := answer C' ld 8) (hm := midSeed C' ld) tl (fair_seed C')
    (fun _ s t s' => s = s' ∧ Listed C' s t) (fun _ => False) (fun _ => False) (fun _ => hf _ fun _ h => ⟨rfl, h.2.2.2, h.1⟩) hl
    (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun g x s t F F' r u _ _ => late_seed C' ld g x r.2 F F' fun y s' t' h => u y s' t' ⟨rfl, h⟩) B
  have k := M.near Stem.places (hpos C') (loc := locSeed C') (ν := laws Ora.law Cell.law) (νY := Stem.law) (hm := midSeed C' ld)
    tl pl Op.isOra (work G w) Ms (calls G w Ms) (#(cover C') * G.W.qRun) le_rfl (fun x => by convert handles_le C' x) (hf _ fun _ _ => trivial) hl
    (fun x s hx => by
      obtain ⟨z, rfl⟩ : ∃ z, x = .pub z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      exact ⟨_, rfl, plain_ask7 C' ld s z⟩)
    (fun x s hx => by
      have e := calls_any' (c := M.isBase Stem.places (hpos C') (locSeed C')) (answer_calls_at fit 8 x s)
      unfold midSeed; rw [if_neg hx]; exact e) B v hv hB
  rw [boxed_on, boxed_on]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.mul_comm G.W.qRun (#(cover C')), Fintype.card_fun,
    show ((256 ^ 32 : ℕ) : ℝ) = 2 ^ 256 by norm_num] at k
  unfold Hop Near at *
  exact (Real.sqrt_le_sqrt a).trans (k.trans (by gcongr))
end Rime.Estimates.Repair.Still.Keygen.Shown
