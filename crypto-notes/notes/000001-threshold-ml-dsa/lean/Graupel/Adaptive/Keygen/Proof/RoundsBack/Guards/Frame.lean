import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Base
/-! # Part (b) on real messages, the points and the commitment of h: an order, cut into its phases -/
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
open Graupel.Keygen.Whole.Order (Takes)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
variable {k k' : Wire.Desk Λ} {B : Option (Finset Party)} {i : Party} {a : Order Λ}

/-! ## The end of an order -/
variable (h P d b o e y) in
/-- The rest of the order over the tables, after the step with the result r and the store V. -/
def endR (k : Wire.Desk Λ) (i : Party) (a : Order Λ) (r : Result Λ) (V : Vault Λ) : Lower Λ T N F (Option Message × Wire.Desk Λ) :=
  if r.1.isSome ∧ ¬ k.Sound N h i a r.2.2 V then pure (none, stopped k i V) else
  match r.1, r.2.1 with
  | some m, some p => if k.handle.isSome then pure (some m, sent k i r.2.2 V) else
      (fun _ => (some m, { sent k i r.2.2 V with handle := p.handle })) <$> do
        let keys ← k.keys N h e (relay T N F P)
        let x ← spread T N (relay T N F P) k (· ≠ h) (shares k i)
        changing d b k i p (fun j => x j + if j ∈ honest N k.fallen then 0 else
          coefficientElement (Keygen.Whole.through T N h (k.seats h).draw.dealt k.vault.given j).1) keys
  | some m, none => let g := exacted T (y i).1 r.2.2 m
      if i ≠ h then pure (some g.2, sent k i g.1 V) else do
      let x ← if (k.seats i).round = 30 then Wire.searched N h r.2.2 else pure k.commits
      if (k.seats i).round = 30 then Wire.opening h r.2.2 ((k.seats i).view.check (k.seats i).held + V.pad)
      pure (some (if r.2.2.round = 23 then { g.2 with padded := g.2.padded + used 23 o } else g.2),
        { sent k i g.1 V with commits := x, dealt := k.dealt || r.2.2.round = 24 })
  | none, _ => pure (none, { k with seats := update k.seats i r.2.2, vault := V })
variable (h U P d b o e y S) in
/-- The rest of the order runs alike in both games and gives tied states. -/
def Ends (k : Wire.Desk Λ) (B : Option (Finset Party)) (i : Party) (a : Order Λ) (n : ℕ) (r : Result Λ × Store Λ × Ground Λ U)
    (r' : Result Λ × Vault Λ × Tables Λ U) : Prop :=
  Exact (fun u u' => u.1.1 = u'.1.1 ∧ Tie h P e n (u.1.2, u.2) (u'.1.2, u'.2) ∧ u'.1.2.named = k.named)
    (lawWith (pieces h U e S) (endL P d b e y B (bare k) i a r.1 r.2.1) r.2.2) (lawWith (sheets U) (endR h P d b o e y k i a r'.1 r'.2.1) r'.2.2)
theorem exacted_keeps (f) (s : Seat Λ) (m) : ∃ g, (exacted T f s m).1 = { s with draw := g } := by
  unfold exacted; split_ifs <;> exact ⟨_, rfl⟩
theorem sent_again (s : Seat Λ) (g) (V : Vault Λ) : ({ sent k i s V with seats := update (sent k i s V).seats i { s with draw := g } } : Wire.Desk Λ) =
    sent k i { s with draw := g } V := by simp only [sent, update_idem]
theorem middle_order (hi : i ∈ honest N k.fallen) : middle h loads P d b o e y S (.inl (.order i a)) k =
    ((if i ≠ h then primed y k i a else pure () : Lower Λ T N F Unit) >>= fun _ =>
      ((k.seats i).step T N loads a).serve (guarded N h (relay T N F P) k.fallen e S) k.vault >>= fun r => endR h P d b o e y k i a r.1 r.2) := by
  rw [middle, if_neg (not_not.2 hi)]
  have rest : ∀ _ : Unit, (k.step T N h loads e (relay T N F P) S i (k.seats i) a >>= fun z => match z.1, z.2.1 with
      | some m, some p => if k.handle.isSome then pure (some m, z.2.2) else do
        let keys ← k.keys N h e (relay T N F P)
        let x ← spread T N (relay T N F P) k (· ≠ h) (shares k i)
        changing d b k i p (fun j => x j + if j ∈ honest N k.fallen then 0 else
          coefficientElement (Keygen.Whole.through T N h (k.seats h).draw.dealt k.vault.given j).1) keys
        pure (some m, { z.2.2 with handle := p.handle })
      | some m, none =>
        let g := exacted T (y i).1 (z.2.2.seats i) m
        let k' : Wire.Desk Λ := { z.2.2 with seats := update z.2.2.seats i g.1 }
        if i ≠ h then pure (some g.2, k') else do
        let x ← if (k.seats i).round = 30 then Wire.searched N h (z.2.2.seats i) else pure k'.commits
        if (k.seats i).round = 30 then Wire.opening h (z.2.2.seats i) ((k.seats i).view.check (k.seats i).held + k'.vault.pad)
        pure (some (if (z.2.2.seats i).round = 23 then { g.2 with padded := g.2.padded + used 23 o } else g.2),
          { k' with commits := x, dealt := k'.dealt || (z.2.2.seats i).round = 24 })
      | none, _ => pure (none, z.2.2) : Lower Λ T N F _) = ((k.seats i).step T N loads a).serve
        (guarded N h (relay T N F P) k.fallen e S) k.vault >>= fun r => endR h P d b o e y k i a r.1 r.2 := fun _ => by
    rw [Wire.Desk.step, bind_map_left]
    refine congrArg _ (funext fun ⟨⟨m, p, s⟩, V⟩ => ?_)
    dsimp only [endR]
    by_cases u : m.isSome ∧ ¬ k.Sound N h i a s V
    · rw [if_pos u, if_pos u]; rfl
    rw [if_neg u, if_neg u]
    rcases m with _ | m
    · rfl
    rcases p with _ | p
    · obtain ⟨g, q⟩ := exacted_keeps (T := T) (y i).1 s m
      simp only [Option.isSome_some, if_true, update_self, q, sent, update_idem]
    · simp only [Option.isSome_some, if_true, sent, _root_.map_bind]
      rfl
  refine Eq.trans (ite_congr rfl (fun _ => congrArg _ (funext rest)) fun _ => rest ()) ?_
  split_ifs <;> rfl
/-- An order, from the writes of coins and the step. -/
theorem order_on {n : ℕ} {ε : ℝ≥0∞} {x : Ground Λ U} {z : Tables Λ U} (hi : i ∈ honest N k.fallen) {Mid : Ground Λ U → Tables Λ U → Prop}
    (first : Exact (fun r r' => Mid r.2 r'.2) (lawWith (pieces h U e S) ((primed y k i a : Lower Λ T N F Unit).via down) x)
      (lawWith (sheets U) (if i ≠ h then primed y k i a else pure ()) z))
    (c : ∀ x z, Mid x z → Coupled (Ends h U P d b o e y S k B i a n) 1 ε
      (lawWith (storeL h U P o e S k.fallen) ((k.seats i).step T N loads a) (k.vault.store, x))
      (lawWith (storeR h U P e S k.fallen) ((k.seats i).step T N loads a) (k.vault, z))) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tie h P e n r.2 r'.2 ∧ r'.2.1.named = k.named) 1 ε
      (left h loads U P d b o e y S (.inl (.order i a)) ((B, bare k), x)) (right h loads U P d b o e y S (.inl (.order i a)) (k, z)) := by
  rw [left, right, under, under, middle_order hi, laid, if_neg (not_not.2 (by exact hi))]
  refine Coupled.map ((seq_on first fun r r' m => ?_).mono (fun _ _ => id) le_rfl (zero_add ε).le)
  intro φ φ' one le
  rw [mean_lawWith_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve]
  exact c _ _ m _ _ (fun _ => mean_le_one _ fun _ => one _) fun u u' v => (v φ φ' one le).trans_eq (by rw [one_mul, add_zero])

/-! ## Parts of the relation under gains -/
section
variable {A X : Secret Λ → Prop} {x x' : Ground Λ U} {z z' : Tables Λ U}
theorem tags_gain (t : TagsBut k X x.2.2.1) (c : Gains P A x x' z z') (s : ∀ n i j u d, A (.inl (n, j, i, .tag u d)) →
    X (.inl (n, j, i, .tag u d))) : TagsBut k X x'.2.2.1 := fun n i j u d v w m => by
  rcases c.cells (.inl ((n, min i j, max i j), j, i, .tag u d)) with ⟨m', -⟩ | ⟨m', -⟩
  exacts [t n i j u d v w (m' ▸ m), .inl (s _ _ _ _ _ m')]
theorem Cells.gain (r : Cells T N h e k x.2.2.1 x.2.2.2 z.1) (c : Gains P A x x' z z') (s : ∀ c, A c → ¬ Apart h k c) :
    Cells T N h e k x'.2.2.1 x'.2.2.2 z'.1 := by
  have off {u} (m : Apart h k u) := c.off fun v => s u v m
  rw [c.used]
  exact ⟨fun u m => c.same (r.same u m), fun j m u v w => (off (u := .inl u) ⟨j, m, v⟩).2.trans (r.blind j m u v w),
    fun j m => ⟨(r.deals j m).1, fun u v => (off (u := .inl u) ⟨j, m, v⟩).1.trans ((r.deals j m).2 u v)⟩,
    fun q j m => (r.given q j m).imp fun _ v => ⟨c.keeps v.1, v.2⟩⟩
end

/-! ## The middle of an order -/
variable (h P e k B i) in
/-- The relation in the middle of an order to party i, where the store is V and the tags at cells of X are not yet placed. -/
structure Midway (X : Secret Λ → Prop) (n : ℕ) (x : Ground Λ U) (V : Vault Λ) (z : Tables Λ U) : Prop where
  fell : k.fallen = U.fallen x.1.2
  mem : i ∈ honest N k.fallen
  vault : V = { k.vault with opened := V.opened }
  below : z.2 = x.1
  hashes : ∀ c, z.1 (.inl c) = x.2.1.1 c
  size : {c | x.2.1.1 c ≠ none}.encard ≤ n
  order : Wire.Guard.Orderly N h k B (fixed P x.1)
  tags : TagsBut k X x.2.2.1
  prints : Prints N h k B x.2.1.1 x.2.1.2
  cells : Cells T N h e k x.2.2.1 x.2.2.2 z.1
section
variable {A X : Secret Λ → Prop} {n : ℕ} {x x' : Ground Λ U} {z z' : Tables Λ U} {V : Vault Λ}
theorem tags_but {t} (c : Tags k t) : TagsBut k X t := fun n i j z d u v m => .inr (c n i j z d u v m)
theorem Core.midway (c : Core h P e k B n x z) (hi : i ∈ honest N k.fallen) : Midway h P e k B i X n x k.vault z :=
  ⟨c.fell, hi, rfl, c.below, c.hashes, c.size, c.order, tags_but c.tags, c.prints, c.cells⟩
theorem Core.more {n' : ℕ} (c : Core h P e k B n x z) (l : n ≤ n') : Core h P e k B n' x z := { c with size := c.size.trans (by exact_mod_cast l) }
theorem Midway.quiet (c : Midway h P e k B i X n x V z) (q : Quiet P A x x' z z') (s : ∀ c, A c → ¬ Apart h k c)
    (t : ∀ n i j u d, A (.inl (n, j, i, .tag u d)) → X (.inl (n, j, i, .tag u d))) : Midway h P e k B i X n x' V z' :=
  ⟨c.fell.trans q.gains.below.2.2.symm, c.mem, c.vault, q.gains.below.1, fun u => (q.right u).trans ((c.hashes u).trans (congrFun q.left u).symm),
    q.left ▸ c.size, c.order.gain q.gains.below.2.1, tags_gain c.tags q.gains t, q.left ▸ q.gains.vowed ▸ c.prints, c.cells.gain q.gains s⟩
theorem Core.quiet (c : Core h P e k B n x z) (q : Quiet P A x x' z z') (s : ∀ c, A c → ¬ Apart h k c)
    (t : ∀ n i j u d, ¬ A (.inl (n, j, i, .tag u d))) : Core h P e k B n x' z' :=
  ⟨q.gains.below.1, c.fell.trans q.gains.below.2.2.symm, fun u => (q.right u).trans ((c.hashes u).trans (congrFun q.left u).symm), q.left ▸ c.size,
    c.order.gain q.gains.below.2.1, fun n i j u d v w m => ((tags_gain (X := fun _ => False) (tags_but c.tags) q.gains t) n i j u d v w m).resolve_left id,
    q.left ▸ q.gains.vowed ▸ c.prints, c.cells.gain q.gains s⟩
theorem Midway.store (c : Midway h P e k B i X n x V z) : V.store = k.vault.store := by rw [c.vault]
end

/-! ## One seat changes -/
theorem turned_apart {s} (t : Turned k k' i s) : Apart h k' = Apart h k := by funext c; unfold Apart; rw [t.fallen]
/-- The cells, if the dealing of h stays. -/
theorem Cells.turned {s t X t'} (r : Cells T N h e k t X t') (u : Turned k k' i s) (dealt : k'.dealt = k.dealt)
    (given : k'.vault.given = k.vault.given) (q : k.dealt → i = h → s.dealt = (k.seats i).dealt) : Cells T N h e k' t X t' := by
  have cell (m : k.dealt) (j) : dealCell T N h k' j = dealCell T N h k j := by
    have : (k'.seats h).dealt = (k.seats h).dealt := by
      by_cases c : h = i
      exacts [u.field (·.dealt) (q m c.symm) h, by rw [u.other c]]
    rw [dealCell, dealCell, u.names_eq, this]
  refine ⟨turned_apart u ▸ r.same, u.fallen ▸ r.blind, fun j m => ?_, fun m j l => ?_⟩
  · obtain ⟨c, c'⟩ := r.deals j (u.fallen ▸ m)
    refine ⟨dealt ▸ c, fun z v => (c' z v).trans ?_⟩
    rw [dealt, dealValue, dealValue, given]
    exact if_congr (and_congr_right fun m => by rw [cell m]) rfl rfl
  · rw [cell (dealt ▸ m), u.out, given]; exact r.given (dealt ▸ m) j l
theorem Midway.stop {n x V z} (c : Midway (U := U) h P e k B i (Wire.Guard.Tested k i) n x V z)
    (r : 22 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 31) : Core h P e (stopped k i V) B n x z := by
  have t := Wire.Guard.turned_stopped (i := i) c.store
  have zero : ((stopped k i V).seats i).round = 0 := by rw [t.self]
  have off {j} (m : ((stopped k i V).seats j).round ≠ 0) : (stopped k i V).seats j = k.seats j := t.other (by rintro rfl; exact m zero)
  have w := c.order; have p := c.prints
  refine ⟨c.below, c.fell, c.hashes, c.size, ⟨w.safe, fun j => (t.field (·.me) rfl j).trans (w.me j), fun j => ?_,
    fun j m => ?_, fun j => t.out ▸ w.out j, fun j ι d v m => ?_, fun j m => ?_, w.dealt, w.base,
    w.within, t.out ▸ w.early, fun m j u => w.idle m j (off (by rw [u]; nofun) ▸ u), t.names_eq ▸ w.pact⟩, fun n i' j z d u v m => ?_,
    ⟨p.apart, ?_, fun m => ?_, fun m => ?_, ?_⟩, c.cells.turned t rfl (by rw [c.vault]; rfl) fun _ _ => rfl⟩
  · by_cases m : ((stopped k i V).seats j).round = 0
    exacts [.inl m, off m ▸ w.range j]
  · have m' := m.1; rw [Upto, off (by omega)] at m; rw [off (by omega)]; exact w.blank j m
  · have u := w.sent j ι d v m
    refine ⟨⟨u.range.1, u.range.2.1, ?_⟩, (t.field (·.hist.1) rfl j).symm ▸ u.name, u.view, u.back,
      (t.field (·.dealt) rfl j).symm ▸ u.dealt, (t.field (·.vows) rfl j).symm ▸ u.vows⟩
    by_cases m : ((stopped k i V).seats j).round = 0
    exacts [.inl m, off m ▸ u.range.2.2]
  · have q := off (j := j) (by omega); rw [q] at m ⊢; exact w.now j m
  · by_cases q : i' = i
    · exact .inr (.inl (q ▸ zero))
    rw [t.other q, t.names_eq]
    refine ((c.tags n i' j z d u v m).resolve_left fun m => q m.1).imp_left fun m => ⟨m.1, ?_⟩
    have := m.2
    cases z <;> simp only [Made, t.field (·.vow) rfl, t.field (·.opening) rfl] <;> exact this
  · rw [t.field (·.hist) rfl, t.field (·.vows) rfl]; exact p.bound
  · have m' := m.1; rw [Upto, off (by omega)] at m; exact p.unvowed m
  · have q := off (j := h) (by omega); rw [q] at m ⊢; rw [show (stopped k i V).vault.pad = k.vault.pad by rw [c.vault]; rfl]; exact p.vowed m
  · rw [t.field (·.opening) rfl, t.field (·.vows) rfl]; exact p.stored

/-! ## The phases -/
variable (h loads U P d b o e y S) in
/-- After the tests on the reply p, with the points g and the new view v, the rest of the step ends alike. The errors of h are written. -/
def Finishes (k : Wire.Desk Λ) (i : Party) : Prop := ∀ B n x V z p sealed tags g v,
  Midway h P e k B i (Wire.Guard.Tested k i) n x V z → Heard N k i (Part.cut N p) V x.2.1.1 →
  Takes (part (fixed P x.1)) (k.seats i).view (k.seats i).round ((Part.cut N p).reply 0 0 0 0 0) v →
  Seat.Passes T N loads { k.seats i with points := g } v (k.seats i).round →
  (i = h → (k.seats i).round = 23 → x.2.2.1 (.inr (.errors (k.seats i).hist.1 h ((k.seats i).hist.1, .inr (p.cut N) :: (k.seats i).hist.2))) =
    some (y h).2.2) →
  Coupled (Ends h U P d b o e y S k B i (.reply p sealed tags) (n + 128)) 1 ((n + 128 : ℕ) / 2 ^ 512)
    (lawWith (storeL h U P o e S k.fallen) (Keygen.Links.Counts.finish T N loads (k.seats i) g (Part.cut N p) sealed v) (k.vault.store, x))
    (lawWith (storeR h U P e S k.fallen) (Keygen.Links.Counts.finish T N loads (k.seats i) g (Part.cut N p) sealed v) (V, z))
/-- The rest of a step from one of the rounds of R. -/
def Speaks (R : ℕ → Prop) : Prop := All fun Λ _ _ h loads _ _ U P d b o e y S => ∀ (k : Wire.Desk Λ) i, R (k.seats i).round →
  Finishes h loads U P d b o e y S k i
/-- The sum of the points is alike in both games, once the echo of round 28 has passed. -/
def Gathering : Prop := All fun Λ T N h _ _ _ U P _ _ o e _ S => ∀ (k : Wire.Desk Λ) i B n x V z p,
  Midway h P e k B i (Wire.Guard.Tested k i) n x V z → Heard N k i p V x.2.1.1 → (k.seats i).round = 28 →
  Exact (fun r r' => r.1 = r'.1 ∧ r.2.1 = k.vault.store ∧ r'.2.1 = V ∧ Midway h P e k B i (Wire.Guard.Tested k i) n r.2.2 V r'.2.2 ∧
      r.2.2.2.1.1 = x.2.1.1)
    (lawWith (storeL h U P o e S k.fallen) ((k.seats i).gather T N) (k.vault.store, x))
    (lawWith (storeR h U P e S k.fallen) ((k.seats i).gather T N) (V, z))
/-- The order to begin. The masks of h are written. -/
def Begins : Prop := All fun Λ T N h loads _ _ U P d b o e y S => ∀ (k : Wire.Desk Λ) i B n x z name past names keys,
  Midway h P e k B i (fun _ => False) n x k.vault z → (k.seats i).round = 22 → (i = h → x.2.2.1 (.inr (.masks name h)) = some (y h).2.1) →
  Exact (Ends h U P d b o e y S k B i (.begin name past names keys) n)
    (lawWith (storeL h U P o e S k.fallen) ((k.seats i).step T N loads (.begin name past names keys)) (k.vault.store, x))
    (lawWith (storeR h U P e S k.fallen) ((k.seats i).step T N loads (.begin name past names keys)) (k.vault, z))
end Graupel.Adaptive.Keygen.RoundsBack.Guard
