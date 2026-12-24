import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Plain
import Graupel.Adaptive.Keygen.Proof.Wire.Guards
/-! # Part (b) on real messages, the points and the commitment of h: an order from its phases -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
open Graupel.Keygen.Links.Counts (step_none step_some)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {k : Wire.Desk Λ} {B : Option (Finset Party)} {i : Party} {a : Order Λ} {n : ℕ} {x : Ground Λ U} {z : Tables Λ U}

theorem ends_idle (c : Core h P e k B n x z) :
    Ends h U P d b o e y S k B i a n ((none, none, k.seats i), k.vault.store, x) ((none, none, k.seats i), k.vault, z) :=
  ends_none (by rw [update_eq_self]; exact c)
/-- A write at a cell of coins keeps the relation. For h the right side writes nothing. -/
theorem Core.write (c : Core h P e k B n x z) {w : Λ.Drawn Λ.Hist} (u) {t' : Notes Λ} {j}
    (q : (∀ v, v ≠ .inr (.inr w) → t' v = z.1 v) ∧ (¬ Apart h k (.inr w) → t' (.inr (.inr w)) = some u)) :
    Core h P e k B n (x.1, x.2.1, @update _ _ j x.2.2.1 (.inr w) (some u), x.2.2.2) (t', z.2) := by
  have off {v : Λ.Paired Λ.Name Λ.Hist} : @update _ _ j x.2.2.1 (.inr w) (some u) (.inl v) = x.2.2.1 (.inl v) := put_ne Sum.inl_ne_inr
  refine ⟨c.below, c.fell, fun v => (q.1 _ Sum.inl_ne_inr).trans (c.hashes v), c.size, c.order, fun n i j u s a a' m => c.tags n i j u s a a' (off ▸ m),
    c.prints, fun v m => ?_, fun j m v a a' => (q.1 _ (by simp)).trans (c.cells.blind j m v a a'),
    fun j m => ⟨(c.cells.deals j m).1, fun v a => off.trans ((c.cells.deals j m).2 v a)⟩,
    fun m j l => (c.cells.given m j l).imp fun _ a => ⟨off.trans a.1, a.2⟩⟩
  by_cases l : v = .inr w
  · subst l; exact (put_self x.2.2.1 ..).trans (q.2 m).symm
  · exact (put_ne (f := x.2.2.1) l).trans ((c.cells.same v m).trans (q.1 _ fun a => l (Sum.inr.inj a)).symm)
variable (h P e y k B i a n) in
/-- The relation after the writes of coins. -/
def Primed (x : Ground Λ U) (z : Tables Λ U) : Prop := Core h P e k B n x z ∧ (i = h →
  (∀ s past names keys, a = .begin s past names keys → (k.seats i).round = 22 → x.2.2.1 (.inr (.masks s h)) = some (y h).2.1) ∧
  ∀ u ω sealed tags, a = .reply (.opened u ω) sealed tags → (k.seats i).round = 23 → x.2.2.1 (.inr (.errors (k.seats i).hist.1 h
    ((k.seats i).hist.1, .inr (.opened u ω) :: (k.seats i).hist.2))) = some (y h).2.2)
/-- The writes of coins before a step. -/
theorem primed_on (c : Core h P e k B n x z) : Exact (fun r r' => Primed h P e y k B i a n r.2 r'.2)
    (lawWith (pieces h U e S) ((primed y k i a : Lower Λ T N F Unit).via down) x) (lawWith (sheets U) (if i ≠ h then primed y k i a else pure ()) z) := by
  have one (w : Λ.Drawn Λ.Hist) (u) (own : Apart h k (.inr w) ↔ i = h) : Exact (fun r r' => Core h P e k B n r.2 r'.2 ∧ r.2.2.2.1 (.inr w) = some u)
      (lawWith (pieces h U e S) ((note (.write (.inr (.inr w)) u) : Lower Λ T N F Unit).via down) x)
      (lawWith (sheets U) (if i ≠ h then note (.write (.inr (.inr w)) u) else pure ()) z) := by
    rw [note, via_call, down, show ∀ c, (Prog.ask c Prog.ret : Pieces Λ T N F _) = call c from fun _ => rfl, lawWith_call, pieces_write]
    split_ifs with l
    · rw [lawWith_call, sheets_write]
      exact .pure ⟨c.write u ⟨fun _ => put_ne, fun _ => put_self z.1 ..⟩, put_self x.2.2.1 ..⟩
    · exact .pure ⟨c.write (t' := z.1) u ⟨fun _ _ => rfl, fun m => (m (own.2 (not_not.1 l))).elim⟩, put_self x.2.2.1 ..⟩
  have none (q : (primed y k i a : Lower Λ T N F Unit) = pure ()) {W : _ → _ → Prop} (w : W ((), x) ((), z)) : Exact W
      (lawWith (pieces h U e S) ((primed y k i a : Lower Λ T N F Unit).via down) x) (lawWith (sheets U) (if i ≠ h then primed y k i a else pure ()) z) := by
    rw [q, ite_self]; exact .pure w
  rcases a with ⟨s, past, names, keys⟩ | ⟨p, sealed, tags⟩
  · by_cases r : (k.seats i).round = 22
    · rw [primed, if_pos r]
      exact (one (.masks s i) _ Iff.rfl).imp fun _ _ _ _ m => ⟨m.1, fun l => ⟨fun _ _ _ _ q _ => by cases q; exact l ▸ m.2, nofun⟩⟩
    · exact none (if_neg r) ⟨c, fun _ => ⟨fun _ _ _ _ _ q => absurd q r, nofun⟩⟩
  cases p
  case opened u ω =>
    by_cases r : (k.seats i).round = 23
    · rw [primed, if_pos r]
      exact (one (.errors _ i _) _ Iff.rfl).imp fun _ _ _ _ m => ⟨m.1, fun l => ⟨nofun, fun _ _ _ _ q _ => by cases q; exact l ▸ m.2⟩⟩
    · exact none (if_neg r) ⟨c, fun _ => ⟨nofun, fun _ _ _ _ _ q => absurd q r⟩⟩
  all_goals exact none rfl ⟨c, fun _ => ⟨nofun, nofun⟩⟩
theorem leaves_ite {Q α : Type} {R : Q → Type} {A : α → Prop} {c : Prop} {_ : Decidable c} {p q : Prog Q R α} (hp : Leaves A p)
    (hq : Leaves A q) : Leaves A (ite c p q) := by split_ifs <;> assumption
theorem on_left {α β : Type} {Rel : α → β → Prop} {I : α → Prop} {p : PMF α} {p' : PMF β} {ε} (c : Coupled Rel 1 ε p p')
    (m : ∀ a ∈ p.support, I a) : Coupled (fun a b => I a ∧ Rel a b) 1 ε p p' := fun φ φ' one le => by
  refine le_trans (mean_mono p fun a ha => ?_) (c (fun a => if I a then φ a else 0) φ' (fun a => ?_) fun a b r => ?_)
  · rw [if_pos (m a ha)]
  · split_ifs; exacts [one a, zero_le_one]
  · split_ifs with q; exacts [le a b ⟨q, r⟩, zero_le]
/-- A party h that waits for its rows keeps waiting. -/
theorem order_waits (r : (k.seats h).round = 21) : Leaves (fun u => (u.2.2.seats h).round = 21)
    (laid (T := T) (N := N) (F := F) h loads P d b o e y (.inl (.order i a)) (B, k)) := by
  rw [laid]
  split_ifs
  swap
  · exact r
  refine Common.Hop.leaves_bind (Common.Hop.leaves_true _) fun _ _ => ?_
  by_cases q : i = h
  · subst q
    rw [Wire.Guard.step_waits r, serve_pure, pure_bind, endL, if_neg fun c => nomatch c.1]
    show (update k.seats i (k.seats i) i).round = 21
    rw [update_self]; exact r
  have keep (s : Seat Λ) : (update k.seats i s h).round = 21 := (congrArg Seat.round (update_of_ne (Ne.symm q) ..)).trans r
  refine Common.Hop.leaves_bind (Common.Hop.leaves_true _) fun ⟨⟨m, p, s⟩, w⟩ _ => ?_
  rw [endL]
  refine leaves_ite (keep _) ?_
  rcases m with _ | m
  · exact keep _
  rcases p with _ | p
  · exact keep _
  exact leaves_ite (keep _) (Common.Hop.leaves_map _ fun _ => keep _)
theorem orders_of (hears : Hears) (gathering : Gathering) (speaks : Speaks fun ι => 23 ≤ ι ∧ ι ≤ 31) : Orders := by
  rintro Λ T N h loads E F U P d b o e y st keep fit zero i a n ⟨⟨B, u⟩, x⟩ ⟨k, z⟩ ⟨eq, c⟩ waits
  dsimp only at eq c waits
  subst eq
  by_cases hi : i ∈ honest N k.fallen
  swap
  · rw [left, right, under, under, laid, middle, if_pos (by exact hi), if_pos hi, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
    exact (Coupled.pure ⟨rfl, ⟨rfl, c.more (Nat.le_add_right ..)⟩, waits⟩).mono (fun _ _ => id) le_rfl zero_le
  have wait : ∀ r ∈ (left h loads U P d b o e y (standing (y h).2 st) (.inl (.order i a)) ((B, bare k), x)).support, k.named = false →
      (r.2.1.2.seats h).round = 21 := fun r m q => by
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact lawWith_leaves (order_waits (k := bare k) (waits q)) _ w hw
  refine Coupled.mono (on_left (order_on (ε := 256 * ((n + 256 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256) (Mid := Primed h P e y k B i a n) hi
    (primed_on c) ?_) wait) (fun r r' m => ⟨m.2.1, m.2.2.1, fun q => ?_⟩) le_rfl (by simp)
  swap
  · have := m.1 (m.2.2.2 ▸ q); rw [m.2.2.1.1] at this; exact this
  clear wait c x z
  rintro x z ⟨c, coins⟩
  have idle := (Coupled.pure ((ends_idle (U := U) (d := d) (b := b) (o := o) (y := y) (S := standing (y h).2 st) (i := i) (a := a) c).more
    (n.le_add_right 256))).mono (fun _ _ => id) le_rfl (zero_le (a := (256 * ((n + 256 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256 : ℝ≥0∞)))
  rcases a with ⟨name, past, names, keys⟩ | ⟨p, sealed, tags⟩
  · by_cases r : (k.seats i).round = 22
    · exact (begins Λ T N h loads E F U P d b o e y st keep fit zero k i B n x z name past names keys (c.midway hi) r
        fun l => (coins l).1 _ _ _ _ rfl r).mono (fun _ _ u => u.more (Nat.le_add_right ..)) le_rfl zero_le
    · rw [Seat.step, if_pos r]; exact idle
  rcases take : (k.seats i).view.take (k.seats i).round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ take]; exact idle
  have r := Keygen.Whole.Order.take_range take
  rw [step_some _ _ take]
  refine (seq_on (hears Λ T N h loads E F U P d b o e y st keep fit zero k B n x z i p tags c hi (by rw [take]; rfl)) ?_).mono
    (fun _ _ => id) le_rfl (Wire.Guard.sum_le n)
  rintro ⟨ok, _, x₁⟩ ⟨_, V, z₁⟩ ⟨rfl, rfl, vault, gains, hashes, -, size, prints, heard⟩
  dsimp only at vault gains hashes size prints heard ⊢
  have c₁ : Midway h P e k B i (Wire.Guard.Tested k i) (n + 128) x₁ V z₁ := ⟨c.fell.trans gains.below.2.2.symm, hi, vault, gains.below.1, hashes, size,
    c.order.gain gains.below.2.1, tags_gain (tags_but c.tags) gains fun _ _ _ _ _ => id, prints, c.cells.gain gains fun _ => tested_free⟩
  have stop {x z} (c : Midway h P e k B i (Wire.Guard.Tested k i) (n + 128) x V z) :
      Ends h U P d b o e y (standing (y h).2 st) k B i (.reply p sealed tags) (n + 256)
        ((none, none, { k.seats i with round := 0 }), k.vault.store, x) ((none, none, { k.seats i with round := 0 }), V, z) :=
    c.store ▸ ends_none ((c.stop r).more (by omega))
  by_cases pass : ok
  swap
  · rw [if_pos pass]; exact (Coupled.pure (stop c₁)).mono (fun _ _ => id) le_rfl zero_le
  rw [if_neg (not_not.2 pass)]
  refine seq_on (Rel := fun r r' => r.1 = r'.1 ∧ r.2.1 = k.vault.store ∧ r'.2.1 = V ∧
    Midway h P e k B i (Wire.Guard.Tested k i) (n + 128) r.2.2 V r'.2.2 ∧ r.2.2.2.1.1 = x₁.2.1.1 ∧ ((k.seats i).round = 23 → r.2.2 = x₁)) ?_ ?_
  · split_ifs with q
    exacts [(gathering Λ T N h loads E F U P d b o e y st keep fit zero k i B _ x₁ V z₁ _ c₁ (heard pass) q).imp
      fun _ _ _ _ m => ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2, fun l => by omega⟩, Coupled.pure ⟨rfl, rfl, rfl, c₁, rfl, fun _ => rfl⟩]
  rintro ⟨g, _, x₂⟩ ⟨_, _, z₂⟩ ⟨rfl, rfl, rfl, c₂, same, early⟩
  dsimp only at c₂ same early ⊢
  rw [← c₂.store]
  refine seq_on (take_on (A := fun _ => False) keep (Back.Gather.take_gentle take) c₂.below) fun _ _ ⟨still, reads⟩ => ?_
  obtain ⟨v, x₃, z₃, rfl, rfl, q⟩ := Still.split still
  have c₃ := c₂.quiet q (fun _ => False.elim) fun _ _ _ _ _ => False.elim
  have takes := Keygen.Whole.Order.takes_of_reads take reads
  dsimp only at takes ⊢
  rw [c₂.store]
  by_cases passes : Seat.Passes T N loads { k.seats i with points := g } v (k.seats i).round
  · refine speaks Λ T N h loads E F U P d b o e y st keep fit zero k i ⟨(Wire.Guard.takes_low takes).1, r.2⟩ B _ x₃ _ z₃ p sealed tags g v c₃
      (by rw [q.left, same]; exact heard pass) takes passes fun l ι => q.gains.keeps ?_
    rw [early ι]
    refine gains.keeps ?_
    have fits := Wire.Guard.fits_of_take (p := p.cut N) (by rw [take]; rfl)
    rw [ι] at fits
    cases p <;> simp only [Part.cut, Wire.Guard.Fits] at fits <;> try omega
    exact (coins l).2 _ _ _ _ rfl ι
  · rw [Keygen.Links.Counts.finish, if_pos passes]
    exact (Coupled.pure (stop c₃)).mono (fun _ _ => id) le_rfl zero_le
end Graupel.Adaptive.Keygen.RoundsBack.Guard
