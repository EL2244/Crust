import Glaze.Game.Proof.RimeKeys.Tools
/-! # Hidden strings: the coin and the opening of each run of `j` -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant.Writing (Anew rare card_seed)
variable {ρ : Row} {Q q R : ℕ} (j : Party ρ)

/-! ## Points with a hidden string -/
abbrev Table (ρ : Row) := Tab (Ora₇.Ans (ρ := ρ))
/-- The points of `j` in the oracles for coins and pads. -/
def own : Ora₇ ρ → Prop | .coin i _ | .pad _ i _ => i = j | _ => False
/-- A value that waits at such a point, short of the string. -/
abbrev Mark (ρ : Row) := Dig ⊕ Trail ρ × Dig × Image
def Mark.at (x : Mark ρ) (c : B32) : Σ z : Ora₇ ρ, z.Ans := match x with | .inl d => ⟨.coin j c, d⟩ | .inr (t, h) => ⟨.pad t j c, h⟩
def str : Ora₇ ρ → B32 | .coin _ c | .pad _ _ c => c | _ => 0
theorem str_at (x : Mark ρ) (c) : str (x.at j c).1 = c := by cases x <;> rfl
theorem own_at (x : Mark ρ) (c) : own j (x.at j c).1 := by cases x <;> rfl
/-- The coin and the opening of a run. -/
structure Key where (run : ℕ) (op : Bool)
abbrev Strings := Key → B32
abbrev Waiting (ρ : Row) := Key → Option (Mark ρ)
def put (T : Table ρ) (x : Mark ρ) (c : B32) : Table ρ := update T (x.at j c).1 (some (x.at j c).2)
/-- The table `T` of level 1 holds the marks at the hidden strings `ω`, and the table `P` of level 2 at the other points of `j`. -/
structure Fit (Q q : ℕ) (W : Waiting ρ) (P : Table ρ) (ω : Strings) (T : Table ρ) : Prop where
  hid : ∀ κ x, W κ = some x → T (x.at j (ω κ)).1 = some (x.at j (ω κ)).2
  pub : ∀ z, own j z → (∀ κ x, W κ = some x → (x.at j (ω κ)).1 ≠ z) → T z = P z
  size : {z | T z ≠ none}.encard + q ≤ Q
/-- The strings that wait are uniform. -/
def Blind (μ : PMF Strings) (W : Waiting ρ) : Prop := ∀ κ, W κ ≠ none → Anew μ (Common.unif B32) κ
variable {j}
section
variable {W : Waiting ρ} {P P' T : Table ρ} {ω : Strings} {μ : PMF Strings} {κ : Key} {x : Mark ρ} {c : B32}
theorem size_update (f : Fit j Q (q + 1) W P ω T) (z a) : {z' | update T z a z' ≠ none}.encard + q ≤ Q := by
  refine le_trans ?_ f.size
  rw [Nat.cast_add_one, add_comm (q : ℕ∞), ← add_assoc]
  gcongr
  refine (Set.encard_le_encard (t := insert z {z | T z ≠ none}) fun x hx => ?_).trans (Set.encard_insert_le ..)
  by_cases e : x = z
  · exact .inl e
  · exact .inr (by simpa [update_of_ne e] using hx)
theorem Fit.mono {q' : ℕ} (f : Fit j Q q W P ω T) (l : q' ≤ q) (e : ∀ z, own j z → P' z = P z) : Fit j Q q' W P' ω T :=
  ⟨f.hid, fun z o a => (f.pub z o a).trans (e z o).symm, le_trans (add_le_add le_rfl (Nat.cast_le.2 l)) f.size⟩
theorem Fit.read (f : Fit j Q (q + 1) W P ω T) {z} (free : ∀ κ x, W κ = some x → (x.at j (ω κ)).1 ≠ z) (a) :
    Fit j Q q W (update P z a) ω (update T z a) := by
  refine ⟨fun κ x w => ?_, fun z' o a => ?_, size_update f ..⟩
  · rw [update_of_ne (free κ x w)]; exact f.hid κ x w
  · by_cases e : z' = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]; exact f.pub z' o a
theorem Fit.make (f : Fit j Q (q + 1) W P ω T) (free : T (x.at j c).1 = none) (new : W κ = none) :
    Fit j Q q (update W κ (some x)) P (update ω κ c) (put j T x c) := by
  have old {κ' x'} (w : W κ' = some x') : κ' ≠ κ := fun e => by rw [e, new] at w; cases w
  refine ⟨fun κ' x' w => ?_, fun z o a => ?_, size_update f ..⟩
  · by_cases e : κ' = κ
    · subst e; rw [update_self] at w; cases w; rw [update_self]; exact update_self ..
    · rw [update_of_ne e] at w
      have := f.hid κ' x' w
      rw [update_of_ne e, put, update_of_ne fun y => by rw [← y, this] at free; cases free]; exact this
  · rw [put, update_of_ne fun y => a κ x (update_self ..) (by rw [update_self, y])]
    exact f.pub z o fun κ' x' w => by simpa only [update_of_ne (old w)] using a κ' x' ((update_of_ne (old w) ..).trans w)
theorem Fit.show (f : Fit j Q q W P ω T) (w : W κ = some x) : Fit j Q q (update W κ none) (put j P x (ω κ)) ω T := by
  have back {κ' x'} (w' : update W κ none κ' = some x') : W κ' = some x' := by
    by_cases e : κ' = κ
    · rw [e, update_self] at w'; cases w'
    · rwa [update_of_ne e] at w'
  refine ⟨fun κ' x' w' => f.hid κ' x' (back w'), fun z o a => ?_, f.size⟩
  by_cases e : z = (x.at j (ω κ)).1
  · subst e; rw [put, update_self]; exact f.hid κ x w
  · rw [put, update_of_ne e]
    refine f.pub z o fun κ' x' w' y => ?_
    by_cases c : κ' = κ
    · subst c; cases w.symm.trans w'; exact e y.symm
    · exact a κ' x' ((update_of_ne c ..).trans w') y
theorem Fit.hit (f : Fit j Q q W P ω T) (pt : B32 → Ora₇ ρ) (e : ∀ c, str (pt c) = c) :
    mean (Common.unif B32) (fun c => ind (T (pt c) ≠ none)) ≤ Q / 2 ^ 256 :=
  rare card_seed (S := {z | T z ≠ none}) (le_self_add.trans f.size) (f := pt) fun a b h => by rw [← e a, h, e b]
theorem Blind.hit (b : Blind μ W) (few : {κ | W κ ≠ none}.encard ≤ R) (z : Ora₇ ρ) :
    mean μ (fun ω => ind (∃ κ x, W κ = some x ∧ (x.at j (ω κ)).1 = z)) ≤ R / 2 ^ 256 := by
  have fin := Set.finite_of_encard_le_coe few
  have card : #fin.toFinset ≤ R := by rw [fin.encard_eq_coe_toFinset_card] at few; exact_mod_cast few
  calc _ ≤ mean μ fun ω => ind (∃ κ ∈ fin.toFinset, ω κ = str z) :=
        mean_ind_mono _ fun ω _ ⟨κ, x, w, e⟩ => ⟨κ, fin.mem_toFinset.2 (by simp [w]), by rw [← e, str_at]⟩
    _ ≤ ∑ κ ∈ fin.toFinset, mean μ fun ω => ind (ω κ = str z) := mean_ind_exists_le ..
    _ ≤ ∑ _κ ∈ fin.toFinset, ((1 : ℕ) / 2 ^ 256 : ℝ≥0∞) := sum_le_sum fun κ hκ => by
        rw [b κ (fin.mem_toFinset.1 hκ)]
        simp only [update_self, mean_const]
        exact rare card_seed (S := {str z}) (by simp) injective_id
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_one, ← mul_div_assoc, mul_one]; gcongr
theorem Blind.fix (b : Blind μ W) (κ c) : Blind (μ.map (update · κ c)) (update W κ none) := fun κ' w => by
  have e : κ' ≠ κ := fun e => w (by rw [e, update_self])
  exact (b κ' (by rwa [update_of_ne e] at w)).map e c
/-- The distribution with a new string at `κ`. -/
def renew (μ : PMF Strings) (κ : Key) : PMF Strings := (Common.unif B32).bind fun c => μ.map (update · κ c)
theorem Blind.renew (b : Blind μ W) (κ x) : Blind (renew μ κ) (update W κ x) := fun κ' w g => by
  by_cases e : κ' = κ
  · simp only [Hiding.renew, mean_bind, mean_map, e, update_idem, mean_const]
  · simp only [Hiding.renew, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext fun c => (b κ' (by rwa [update_of_ne e] at w)).map e c g)
end

/-! ## What the machine notes of `j` -/
@[ext] structure Core (ρ : Row) where
  tosses : ℕ
  sent : ℕ → Option Dig
  owner : Entries ρ → Option ℕ
  made : Entries ρ → Option (Trail ρ × Option (Dig × Image))
  shown : Entries ρ → Prop
  piece : ℕ → Pair
/-- A coin waits until its run opens it, and an opening likewise. `A` gives the matrix of a view. -/
structure Tidy (R : ℕ) (k : Core ρ) (A : Entries ρ → Mat) (W : Waiting ρ) : Prop where
  tosses : k.tosses ≤ R ∧ {run | k.sent run ≠ none}.encard ≤ k.tosses
  owner : ∀ v run, k.owner v = some run → k.sent run ≠ none ∧ ∀ v', k.owner v' = some run → v' = v
  free : ∀ v, k.owner v = none → k.made v = none
  shut : ∀ v, k.made v = none → ¬ k.shown v
  sent : ∀ κ, W κ ≠ none → k.sent κ.run ≠ none
  coin : ∀ run d, k.sent run = some d → (∀ v, k.owner v ≠ some run) → W (Key.mk run false) = some (.inl d)
  pad : ∀ v run t h, k.owner v = some run → k.made v = some (t, some h) → ¬ k.shown v →
    W (Key.mk run true) = some (.inr (t, h.1, h.2 - image (A v) (k.piece run)))
  new : ∀ run, W (Key.mk run true) ≠ none → ∃ v, k.owner v = some run ∧ k.made v ≠ none
/-- The runs that have not hidden a piece. -/
def unmade (k : Core ρ) : Set ℕ := {run | k.sent run ≠ none ∧ ∀ v, k.owner v = some run → k.made v = none}
/-- A bound on the strings that are still to be drawn. -/
def due (R : ℕ) (k : Core ρ) : ℕ∞ := (2 * (R - k.tosses) : ℕ) + (unmade k).encard
variable {k : Core ρ} {A A' : Entries ρ → Mat} {W : Waiting ρ} {run : ℕ} {v : Entries ρ} (g : Tidy R k A W)
include g
theorem Tidy.few : {κ | W κ ≠ none}.encard ≤ (2 * R : ℕ) := by
  have one := g.tosses.2.trans (Nat.cast_le.2 g.tosses.1)
  refine (Set.encard_le_encard (t := (Key.mk · false) '' {run | k.sent run ≠ none} ∪ (Key.mk · true) '' {run | k.sent run ≠ none}) ?_).trans
    ((Set.encard_union_le ..).trans ?_)
  · rintro ⟨run, _ | _⟩ w
    exacts [.inl ⟨run, g.sent _ w, rfl⟩, .inr ⟨run, g.sent _ w, rfl⟩]
  · rw [two_mul, Nat.cast_add]
    exact add_le_add ((Set.encard_image_le ..).trans one) ((Set.encard_image_le ..).trans one)
theorem Tidy.congr (e : ∀ v, k.made v ≠ none → A' v = A v) : Tidy R k A' W :=
  { g with pad := fun v run t h o m s => by rw [e v (by simp [m])]; exact g.pad v run t h o m s }

/-- A run starts. -/
def Core.toss (k : Core ρ) (run : ℕ) (d : Dig) : Core ρ := { k with tosses := k.tosses + 1, sent := update k.sent run (some d) }
theorem Tidy.unsent (free : k.sent run = none) (b) : W (Key.mk run b) = none := by_contra fun w => g.sent _ w free
theorem Tidy.toss (free : k.sent run = none) (lt : k.tosses < R) (d) : Tidy R (k.toss run d) A (update W (Key.mk run false) (some (.inl d))) := by
  have keep {r} (h : k.sent r ≠ none) : update k.sent run (some d) r ≠ none := by rwa [update_of_ne fun e : r = run => h (e ▸ free)]
  refine ⟨⟨lt, (Set.encard_le_encard (t := insert run {r | k.sent r ≠ none}) fun r hr => ?_).trans
    ((Set.encard_insert_le ..).trans ?_)⟩, fun v r o => ⟨keep (g.owner v r o).1, (g.owner v r o).2⟩, g.free, g.shut, fun κ w => ?_,
    fun r d' s o => ?_, fun v r t h o m s => ?_, fun r w => g.new r (by rwa [update_of_ne (by simp)] at w)⟩
  · by_cases e : r = run
    · exact .inl e
    · exact .inr (by simpa [Core.toss, update_of_ne e] using hr)
  · show _ ≤ ((k.tosses + 1 : ℕ) : ℕ∞)
    rw [Nat.cast_succ]; gcongr; exact g.tosses.2
  · by_cases e : κ = (Key.mk run false)
    · subst e; simp [Core.toss]
    · exact keep (g.sent κ (by rwa [update_of_ne e] at w))
  · by_cases e : r = run
    · subst e; cases (update_self ..).symm.trans s; exact update_self ..
    · rw [update_of_ne (by simp [e])]; exact g.coin r d' ((update_of_ne e ..).symm.trans s) o
  · rw [update_of_ne (by simp)]; exact g.pad v r t h o m s
omit g in
theorem toss_due (lt : k.tosses < R) (d) : due R (k.toss run d) + 1 ≤ due R k := by
  have b : (unmade (k.toss run d)).encard ≤ (unmade k).encard + 1 := by
    refine (Set.encard_le_encard (t := insert run (unmade k)) fun p hp => ?_).trans (Set.encard_insert_le ..)
    by_cases e : p = run
    · exact .inl e
    · exact .inr ⟨(update_of_ne e ..).symm.trans_ne hp.1, hp.2⟩
  rw [due, due, show R - k.tosses = R - (k.toss run d).tosses + 1 by simp only [Core.toss]; omega]
  refine (add_le_add (add_le_add le_rfl b) le_rfl).trans (le_of_eq ?_)
  push_cast; ring

/-- A coin opens on a view. -/
def Core.coin (k : Core ρ) (run : ℕ) (v : Entries ρ) : Core ρ := { k with owner := update k.owner v (some run) }
omit g in
theorem coin_back {v' r} (o : (k.coin run v).owner v' = some r) : v' = v ∧ r = run ∨ k.owner v' = some r := by
  by_cases e : v' = v
  · subst e; cases (update_self ..).symm.trans o; exact .inl ⟨rfl, rfl⟩
  · exact .inr ((update_of_ne e ..).symm.trans o)
omit g in
theorem coin_keep (free : k.owner v = none) {v' r} (o : k.owner v' = some r) : (k.coin run v).owner v' = some r :=
  (update_of_ne (fun c => by simp [c, free] at o) ..).trans o
theorem Tidy.coined (free : k.owner v = none) (sent : k.sent run ≠ none) (new : ∀ v', k.owner v' ≠ some run) :
    Tidy R (k.coin run v) A (update W (Key.mk run false) none) := by
  refine ⟨g.tosses, fun v' r o => ?_, fun v' o => g.free v' ?_, g.shut, fun κ w => g.sent κ fun e => w ?_, fun r d s o => ?_,
    fun v' r t h o m s => ?_, fun r w => ?_⟩
  · rcases coin_back o with ⟨rfl, rfl⟩ | o
    · exact ⟨sent, fun w e => (coin_back e).elim (·.1) fun e => (new w e).elim⟩
    · exact ⟨(g.owner v' r o).1, fun w e => (coin_back e).elim (fun ⟨_, b⟩ => (new v' (b ▸ o)).elim) ((g.owner v' r o).2 w)⟩
  · rcases e : k.owner v' with _ | r
    · rfl
    · simp [coin_keep free e] at o
  · rw [update_apply]; split; exacts [rfl, e]
  · rw [update_of_ne fun e => o v (by cases e; exact update_self ..)]
    exact g.coin r d s fun v' e => o v' (coin_keep free e)
  · rw [update_of_ne (by simp)]
    rcases coin_back o with ⟨rfl, rfl⟩ | o
    · exact nomatch (g.free _ free).symm.trans m
    · exact g.pad v' r t h o m s
  · obtain ⟨v', o, m⟩ := g.new r (by rwa [update_of_ne (by simp)] at w)
    exact ⟨v', coin_keep free o, m⟩
omit g in
theorem coin_due (free : k.owner v = none) : due R (k.coin run v) ≤ due R k :=
  add_le_add le_rfl (Set.encard_le_encard fun _ hp => ⟨hp.1, fun v' o => hp.2 v' (coin_keep free o)⟩)

/-- A run ends round 3, with the entry `h` and the piece `p`. -/
def Core.hide (k : Core ρ) (run : ℕ) (v : Entries ρ) (t : Trail ρ) (h : Option (Dig × Image)) (p : Pair) : Core ρ :=
  { k with made := update k.made v (some (t, h)), piece := update k.piece run p }
variable (o : k.owner v = some run) (free : k.made v = none)
include o free
theorem Tidy.unmade : W (Key.mk run true) = none := by_contra fun w => by
  obtain ⟨v', o', m⟩ := g.new run w
  exact m ((g.owner _ _ o).2 v' o' ▸ free)
theorem Tidy.hide (t h p) :
    Tidy R (k.hide run v t h p) A (update W (Key.mk run true) (h.map fun h => .inr (t, h.1, h.2 - image (A v) p))) := by
  have keep {v'} (m : k.made v' ≠ none) : update k.made v (some (t, h)) v' ≠ none := by rwa [update_of_ne fun e : v' = v => m (e ▸ free)]
  refine ⟨g.tosses, g.owner, fun v' e => ?_, fun v' e => g.shut v' (by_contra fun m => keep m e), fun κ w => ?_, fun r d s n => ?_,
    fun v' r t' h' o' m s => ?_, fun r w => ?_⟩
  · exact (update_of_ne (fun c => by simp [Core.hide, c, o] at e) ..).trans (g.free v' e)
  · by_cases e : κ = (Key.mk run true)
    · subst e; exact (g.owner _ _ o).1
    · exact g.sent κ (by rwa [update_of_ne e] at w)
  · rw [update_of_ne (by simp)]; exact g.coin r d s n
  · by_cases e : v' = v
    · subst e; cases o.symm.trans o'; cases (update_self ..).symm.trans m
      simp only [Core.hide, update_self, Option.map_some]
    · have ne : r ≠ run := fun c => e ((g.owner _ _ o).2 v' (c ▸ o'))
      simp only [Core.hide, update_of_ne ne, update_of_ne (show (Key.mk r true) ≠ (Key.mk run true) by simp [ne])]
      exact g.pad v' r t' h' o' ((update_of_ne e ..).symm.trans m) s
  · by_cases e : r = run
    · exact ⟨v, e ▸ o, by simp [Core.hide]⟩
    · obtain ⟨v', o', m⟩ := g.new r (by rwa [update_of_ne (by simp [e])] at w)
      exact ⟨v', o', keep m⟩
theorem Tidy.hide_due (t h p) : due R (k.hide run v t h p) + 1 ≤ due R k := by
  have mem : run ∈ Hiding.unmade k := ⟨(g.owner _ _ o).1, fun v' o' => (g.owner _ _ o).2 v' o' ▸ free⟩
  rw [due, due, add_assoc, ← Set.encard_diff_singleton_add_one mem]
  refine add_le_add le_rfl (add_le_add (Set.encard_le_encard fun p hp => ⟨⟨hp.1, fun v' o' => ?_⟩, fun e => ?_⟩) le_rfl)
  · by_cases c : v' = v
    · rwa [c]
    · exact (update_of_ne c ..).symm.trans (hp.2 v' o')
  · cases e; simpa [Core.hide] using hp.2 _ o

/-- A pad opens. -/
def Core.show (k : Core ρ) (v : Entries ρ) : Core ρ := { k with shown := fun v' => v' = v ∨ k.shown v' }
omit free in
theorem Tidy.show (made : k.made v ≠ none) : Tidy R (k.show v) A (update W (Key.mk run true) none) := by
  refine ⟨g.tosses, g.owner, g.free, fun v' e s => s.elim (fun c => made (c ▸ e)) (g.shut v' e), fun κ w => g.sent κ fun e => w ?_,
    fun r d s n => ?_, fun v' r t h o' m s => ?_, fun r w => g.new r fun e => w ?_⟩
  · rw [update_apply]; split; exacts [rfl, e]
  · rw [update_of_ne (by simp)]; exact g.coin r d s n
  · rw [update_of_ne fun c => s (.inl ((g.owner _ _ o).2 v' (by cases c; exact o')))]
    exact g.pad v' r t h o' m fun c => s (.inr c)
  · rw [update_apply]; split; exacts [rfl, e]

end Glaze.Game.RimeKeys.Plant.Hiding
