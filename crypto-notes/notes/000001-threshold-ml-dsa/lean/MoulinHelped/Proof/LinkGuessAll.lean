import MoulinMajority.Proof.LinkGuessBase
import MoulinHelped.Proof.ByteGauss
import MoulinHelped.Proof.LinkPlan
open Common Common.Hop MoulinMajority.Linking.Guess
noncomputable section
namespace MoulinHelped.Linking.Guess
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (s : HiddenStore G)

theorem guess (τ : Bytes) : avg (unif Stream) (fun u => indB (decide (τ = u.read 0 32))) ≤ .ofReal (1 / 2 ^ 256) := by
  let e : Fin 32 → Fin (2 ^ 25) := fun i => ⟨i, i.2.trans (by norm_num)⟩
  have m := Byte.marginal (β := Fin 256) (inst := inferInstanceAs (Fintype Stream)) (inst' := inferInstance) e
    fun a b h => Fin.ext (congrArg Fin.val h :)
  let w : Fin 32 → Fin 256 := fun i => τ.getD i 0
  calc _ ≤ avg (unif Stream) ((fun v => indB (decide (v = w))) ∘ fun u i => u (e i)) := avg_le_avg fun u _ => by
        by_cases h : τ = u.read 0 32
        · have : (fun i => u (e i)) = w := funext fun i => by
            simp [w, h, Stream.read, nth, e, List.getD, i.2.trans (show 32 < 33554432 by norm_num)]
          simp [indB, this, h]
        · simp [indB, h]
    _ = avg (unif (Fin 32 → Fin 256)) fun v => indB (decide (v = w)) := by rw [← avg_map, m]
    _ = unif (Fin 32 → Fin 256) w := by unfold avg; rw [tsum_eq_single w fun v h => by simp [indB, h]]; simp [indB]
    _ = _ := by
      rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        show (2 : ℝ) ^ 256 = ((256 ^ 32 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
def tags : SecretCall G → List (ℕ × Bytes)
  | .tag n y => s.tagged ++ (s.pairs.getD n (.inr [])).getLeft?.toList.map (·, encode y) | _ => s.tagged
def Known (l : List (ℕ × Bytes)) (z : Cell ⊕ Names) : Prop := ∀ c y, z = .inl (.own (1, c, label "echo", y)) → (c, y) ∈ l
variable {l : List (ℕ × Bytes)}
theorem known_pub (f : Fun) : Only (Known l) (pub f) := ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
theorem known_name (x : Names) : Only (Known l) (bytesOf x) := by cases x <;> exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
theorem known_own {x : Place} (h : x.1 ≠ 1 ∨ x.2.2.1 ≠ label "echo") : Only (Known l) (own x) :=
  ⟨fun _ _ e => by (cases e; exact h.elim (fun u => (u rfl).elim) fun u => (u rfl).elim), fun _ => trivial⟩
theorem known_kem (e y) : Only (Known l) (kemAt 5 e y) := by
  cases e
  · exact known_own (.inl (show (0 : Fin 3) ≠ 1 by decide))
  · exact known_pub _
theorem known_pair (e) {w : String} (y) (h : label w ≠ label "echo") : Only (Known l) (pairAt 5 s e w y) := by
  cases e
  · exact known_own (.inr h)
  · exact known_pub _
theorem known_nameOf (c) : Only (Known l) (nameOf 5 s c) := by
  unfold nameOf; cases s.made.find? _
  · exact known_name (.name c)
  · exact (known_pair s _ _ (by decide +kernel)).map _
theorem known_g (e w y) : Only (Known l) (gAt 5 s e w y) := by
  refine Only.bind ?_ fun _ => known_pub _
  cases e
  exacts [known_nameOf s _, trivial]
theorem known_cells {β : Type} {p : Sh β} (h : Only (fun z => Known l (.inl z)) p) : Only (Known l) (cells p) :=
  h.via fun _ a => ⟨a, fun _ => trivial⟩
theorem known_ask (f : Fun) : Only (fun z => Known l (.inl z)) (s.ask f) := by
  have one (f : Fun) : Only (fun z => Known l (.inl z)) (call (Cell.pub f) : Sh _) := ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  rcases f with y | ⟨w, y⟩ | _
  · exact one _
  · simp only [HiddenStore.ask]; split
    · unfold HiddenStore.own; split
      · exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
      · exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
      · exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
    · exact one _
  · exact one _
theorem level_only (x : SecretCall G) : Only (Known (tags s x)) (level k 5 s x) := by
  have p (f : Fun) : Known (tags s x) (.inl (.pub f)) := fun _ _ h => by cases h
  cases x with
  | ask f => exact known_cells ((known_ask s f).map _)
  | hash y => exact ⟨p _, fun _ => trivial⟩
  | hedge | source | seed => trivial
  | nonce => exact fun _ => trivial
  | enc h =>
    rcases h with h | h
    · refine known_cells ?_; simp only [HiddenStore.answer]; split_ifs
      exacts [fun _ => trivial, trivial]
    · exact fun _ => trivial
  | pair h ct n x y =>
    simp only [level]; split
    · exact (known_kem _ _).bind fun _ => (known_kem _ _).bind fun _ => trivial
    · rename_i e; refine known_cells ?_; simp only [HiddenStore.answer, e]; trivial
  | outside h ct y => exact (known_kem _ _).map _
  | run n y =>
    refine known_cells (Only.map _ ?_); split
    exacts [⟨p _, fun _ => trivial⟩, trivial]
  | tag n y =>
    refine Only.map _ ?_
    simp only [tags]; generalize s.pairs.getD n (.inr []) = e; cases e
    · exact ⟨fun c y h => by (cases h; simp), fun _ => trivial⟩
    · exact known_pub _
  | check n y τ =>
    refine known_cells ?_; simp only [HiddenStore.answer]; split_ifs with h
    · trivial
    · refine Only.map _ ?_
      generalize s.pairs.getD n (.inr []) = e at h; cases e
      · exact ⟨fun c y e => by (cases e; simpa [tags] using h), fun _ => trivial⟩
      · exact ⟨p _, fun _ => trivial⟩
  | commitHash n key y => exact (known_g s _ _ _).map _
  | onlinePad n y h => exact (known_pair s _ _ (by decide +kernel)).map _
  | draws n x =>
    simp only [level]; cases x.input
    exacts [trivial, (known_g s _ _ _).map _]
  | dither n y r => exact (Only.each fun _ => known_g s _ _ _).map _
  | wideMask =>
    simp only [level, show 5 < 6 by decide, if_true]
    exact Only.bind (fun _ => trivial) fun key => Only.map _ (Only.each fun j => known_pub (.g (label "draw") (encode [key, text "wide", le 2 j])))
  | disclose n f =>
    refine Only.map _ ?_; cases s.names.getD n (.inr [])
    exacts [known_nameOf s _, trivial]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [level]; cases x.input
      exacts [trivial, (known_g s _ _ _).map _]
    · exact (known_pair s _ _ (by decide +kernel)).map _
theorem leaves_cells {β : Type} {P : β → Prop} {p : Sh β} (h : Leaves P p) : Leaves P (cells p) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask z f ih => exact fun v => ih v (h v)
theorem level_tags (x : SecretCall G) : Leaves (fun r => r.2.tagged = tags s x) (level k 5 s x) := by
  cases x with
  | ask f => exact leaves_cells (leaves_map _ fun _ => rfl)
  | outside | tag | commitHash | onlinePad | dither | disclose => exact leaves_map _ fun _ => rfl
  | hash | nonce => exact fun _ => rfl
  | hedge | source | seed => exact rfl
  | enc h =>
    rcases h with h | h
    · refine leaves_cells ?_; simp only [HiddenStore.answer]; split_ifs
      exacts [fun _ => rfl, rfl]
    · exact fun _ => rfl
  | pair h ct n x y =>
    simp only [level]; split
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
    · rename_i e; refine leaves_cells ?_; simp only [HiddenStore.answer, e]; split_ifs <;> exact rfl
  | run n y =>
    refine leaves_cells ?_; simp only [HiddenStore.answer]; split
    exacts [fun _ => rfl, rfl]
  | check n y τ =>
    refine leaves_cells ?_; simp only [HiddenStore.answer]; split_ifs
    exacts [rfl, leaves_map _ fun _ => rfl]
  | draws n x =>
    simp only [level]; cases x.input
    exacts [rfl, leaves_map _ fun _ => rfl]
  | wideMask => exact fun _ => leaves_map _ fun _ => rfl
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [level]; cases x.input
      exacts [rfl, leaves_map _ fun _ => rfl]
    · exact leaves_map _ fun _ => rfl
def Fresh (x : SecretCall G) : Prop := ∃ n y τ c, x = .check n y τ ∧ s.pairs.getD n (.inr []) = .inl c ∧ (c, encode y) ∉ s.tagged
theorem level_eq {x : SecretCall G} (h : ¬ Fresh s x) : level k 4 s x = level k 5 s x := by
  cases x with
  | check n y τ =>
    have : ¬ ∃ c, s.pairs.getD n (.inr []) = .inl c ∧ (c, encode y) ∉ s.tagged := fun ⟨c, a⟩ => h ⟨n, y, τ, c, rfl, a⟩
    simp only [level, HiddenStore.answer, if_neg this]
    cases s.pairs.getD n (.inr []) <;> rfl
  | refused n x => rcases x with x | ⟨y, h⟩ <;> rfl
  | _ => rfl
def Rel (s : HiddenStore G × Log) (T : Tab (Two Cell.Ans Names.Ans)) (t : HiddenStore G × Log) (T' : Tab (Two Cell.Ans Names.Ans)) : Prop :=
  s = t ∧ T = T' ∧ ∀ z, T z ≠ none → Known s.1.tagged z
theorem priced : Priced (laws Cell.law Names.law) (laws Cell.law Names.law) (noted k (level k 4)) (noted k (level k 5)) Rel
    (!Sec.isOra ·) (.ofReal (1 / 2 ^ 256)) := by
  rintro x s T _ _ W W' d ⟨rfl, rfl, inv⟩ ih
  by_cases h : Fresh s.1 x
  · obtain ⟨n, y, τ, c, rfl, e, f⟩ := h
    have z0 : T (.inl (.own (1, c, label "echo", encode y))) = none := by
      by_contra u; exact f (inv _ u c _ rfl)
    have l4 : noted k (level k 4) (.check n y τ) s >>= W = .ask (.inl (.own (1, c, label "echo", encode y))) fun u =>
        W (decide (τ = u.read 0 32), s) := by simp only [noted, level, e]; rfl
    have l5 : noted k (level k 5) (.check n y τ) s >>= W' = W' (false, s) := by
      have u : ∃ c, s.1.pairs.getD n (.inr []) = .inl c ∧ (c, encode y) ∉ s.1.tagged := ⟨c, e, f⟩
      simp only [noted, level, HiddenStore.answer]; rw [if_neg (by decide), if_pos u]; rfl
    rw [l4, l5, lazy_new _ z0]
    calc _ ≤ avg (unif Stream) fun u => lazy (laws Cell.law Names.law) (W (false, s))
            (put T (.inl (.own (1, c, label "echo", encode y))) u) true + indB (decide (τ = u.read 0 32)) :=
          avg_le_avg fun u _ => by
            by_cases g : τ = u.read 0 32
            · exact le_add_left ((PMF.coe_le_one _ _).trans (by simp [indB, g]))
            · rw [decide_eq_false g]; exact le_self_add
      _ ≤ _ := by
        rw [avg_sum, ← add_assoc]
        refine add_le_add (le_trans (le_of_eq ?_) (ih false s T s T ⟨rfl, rfl, inv⟩)) ((guess τ).trans (le_of_eq ?_))
        · exact fill_true (ν := laws Cell.law Names.law) _ z0
        · simp only [Sec.isOra, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]
  · unfold noted
    rw [level_eq k s.1 h, map_eq_bind, then_assoc, then_assoc, lazy_then, lazy_then, ← avg_plus]
    refine avg_le_avg fun r m => (ih _ _ _ _ _ ⟨rfl, rfl, fun z u => ?_⟩).trans (add_le_add le_rfl le_self_add)
    have t := leaves_of_path (level_tags k s.1 x) r m
    refine ((level_only k s.1 x).table r m z u).elim (fun a c y e => ?_) fun a => t ▸ a
    have := inv z a c y e
    show _ ∈ r.1.2.tagged
    rw [t]; unfold tags; split
    exacts [List.mem_append_left _ this, this]
end MoulinHelped.Linking.Guess
namespace MoulinHelped.Linking
open Shared.Games MoulinHelped.Linking.Guess
theorem guessed : Guessed := fun G k C N c => by
  have := counted_chance (by positivity) (priced k) (l := Log.verdict) (l' := Log.verdict) (fun _ _ _ _ _ r => r.1 ▸ rfl) (unif (Party G → Dig))
    (fun x h => (k.K.gen (x h)).1) (fun x => ({ seeds := x }, {})) (fun x => ({ seeds := x }, {}))
    (fun _ => ⟨rfl, rfl, fun _ u => (u rfl).elim⟩) C N c
  rw [mul_one_div] at this; exact this
end MoulinHelped.Linking
