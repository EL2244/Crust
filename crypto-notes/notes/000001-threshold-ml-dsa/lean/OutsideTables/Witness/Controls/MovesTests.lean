import OutsideTables.Witness.Controls.MovesCode
import Common.Tools.Mean

/-! # Controls on messages: the three tests

Each claim starts from a state of the game on messages and plays one or two moves under fixed oracles, with one rule dropped and with all rules kept. None is
played from the start of a game. A chance is over the one value of an oracle that the test reads. -/
noncomputable section
namespace OutsideTables.Wire.Controls
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Plus Fp firstRank)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : (z : Table R) → z.Val} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
  {told : p.Place → Word} {W : Desk R} {V : Vault p} {k : Public} {j : p.Holder} {n i : ℕ} {o : Open p}

theorem guess_bits {m : ℕ} {E : (Fin m → ZMod 2) → Prop} (y : Fin m → ZMod 2) (h : ∀ x, E x → x = y) :
    mean (unif (Fin m → ZMod 2)) (fun x => ind (E x)) ≤ (2 ^ m)⁻¹ :=
  (mean_mono _ fun x _ => ind_mono (h x)).trans_eq (by rw [mean_ind_eq, unif_apply]; simp)
theorem on_list {f : Open p → Option (Book p)} {B B' : Book p} (ho : B.lists j n = some o) (h : f o = some B') : B.onList j n f = (True, B') := by
  simp [Book.onList, ho, h]
theorem off_list {f : Open p → Option (Book p)} {B : Book p} (ho : B.lists j n = some o) (h : f o = none) : B.onList j n f = (False, B.close j n) := by
  simp [Book.onList, ho, h]

theorem booked_act (hk : W.book.key = some k) (gate : Prop) (x : Call p) {y : x.Reply × Book p} (h : W.book.act C Cs cap gate k x = pure y) :
    fixed (oracles H g) (booked C Cs cap key gate x (W, V)) = .pure (y.1, { W with book := y.2 }, V) :=
  fixed_booked H g C Cs cap key gate x W V ((step_act C Cs hk ..).trans h)

/-! ## The commitments of a coin -/
/-- The values of `G` that the reply to List is tested on. -/
def opened (g : (z : Table R) → z.Val) (n : Name) (e : Seeds p) : p.Place → Long := fun t => g (.oracle (.commit n (p.keeper (.coin n) t) (e t)))
theorem fixed_seeds (ho : W.book.lists j n = some o) (e : Seeds p) : fixed (oracles H g) (seedsHold W j n e) = .pure (opened g n e = o.list.sealed) := by
  rw [seedsHold, ho, Option.elim_some, fixed_map, fixed_each (a := opened g n e) _ fun _ => rfl, PMF.pure_map]
/-- Control on one move: a signer holds a list and waits for its seeds. With no test of the commitments it takes all told seeds. With the test it closes the list
unless `G` maps each seed to its commitment, and one fresh value of `G` does so with a chance of at most `2^-512`. -/
theorem seeds_test_needed (hk : W.book.key = some k) (ho : W.book.lists j n = some o) (hs : o.seeds = none) (e : Seeds p) :
    fixed (oracles H g) (moveBy (some .seeds) C C' Cs cap key told (.seeds j n e) (W, V)) =
      .pure (True, { W with book := W.book.put j n { o with seeds := some e } }, V) ∧
    (opened g n e ≠ o.list.sealed →
      fixed (oracles H g) (move C C' Cs cap key (.seeds j n e) (W, V)) = .pure (False, { W with book := W.book.close j n }, V)) ∧
    ∀ t, mean (unif Long) (fun y => ind (opened (update g (.oracle (.commit n (p.keeper (.coin n) t) (e t))) y) n e = o.list.sealed)) ≤ (2 ^ 512)⁻¹ := by
  refine ⟨?_, fun ne => ?_, fun t => guess_bits (o.list.sealed t) fun x h => ?_⟩
  · simp only [moveBy, seedsBy, on_some, ne_eq, not_true, if_false, pure_bind]
    exact booked_act hk True (.seeds j n e) (congrArg pure (on_list ho (if_pos ⟨hs, trivial⟩)))
  · simp only [move]
    rw [fixed_bind, fixed_seeds ho, PMF.pure_bind]
    exact booked_act hk _ (.seeds j n e) (congrArg pure (off_list ho (if_neg fun h => ne h.2)))
  · exact (update_self ..).symm.trans (congrFun h t)

/-- The vault as the book sees it on messages, beside a fixed hash. -/
def beside (H : Bytes → Out) (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => pure (H x, V)
  | .inr x, V => if Stays x then Vault.answer key x V else pure (blank x, V)
theorem law_booked (gate : Prop) (x : Call p) : fixed (oracles H g) (booked C Cs cap key gate x (W, V)) =
    (lawWith (beside H key) (Book.step C Cs cap gate x W.book) V).map fun r => (r.1.1, { W with book := r.1.2 }, r.2) := by
  rw [booked, fixed_map]
  congr 1
  generalize Book.step C Cs cap gate x W.book = c
  induction c generalizing V with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b)
  | ask x f ih => cases x with
    | inl x => exact (ih (H x)).trans (PMF.pure_bind (H x, V) fun r => lawWith (beside H key) (f r.1) r.2).symm
    | inr x =>
      refine (fixed_bind _ _ _).trans ?_
      simp only [lawWith, beside]
      split_ifs
      · rw [fixed_sample]; exact congrArg _ (funext fun r => ih r.1)
      · exact congrArg _ (funext fun r => ih r.1)
theorem mem_ite {α : Type} {c : Prop} {d : Decidable c} {x y : Code p α} {z} (h : z ∈ (lawWith (beside H key) (@ite _ c d x y) V).support) :
    z ∈ (lawWith (beside H key) x V).support ∨ z ∈ (lawWith (beside H key) y V).support := by
  by_cases e : c
  exacts [.inl (by rwa [if_pos e] at h), .inr (by rwa [if_neg e] at h)]
/-- What Pick gives on the shift `y`. -/
def pickOn (H : Bytes → Out) (k : Public) (l : Listing p) (i : ℕ) (y : Plus) : Option Pick :=
  let w := (l.at i).commit
  let c (t : Fin 16) := take 48 (H (muOf H k.pk l.msg ++ w1Encode (p.helpers.candidate k.1.2 w y t)))
  (firstRank fun t => sampleInBall (H (c t))).map fun t => ⟨c t, p.helpers.chosen k.1.2 w y t, sampleInBall (H (c t))⟩
theorem law_each {α : Type} {m : ℕ} {f : Fin m → Code p α} {a : Fin m → α} (h : ∀ t, lawWith (beside H key) (f t) V = .pure (a t, V)) :
    lawWith (beside H key) (each m f) V = .pure (a, V) := by
  induction m with
  | zero => rw [each_zero, Subsingleton.elim a Fin.elim0]; rfl
  | succ m ih =>
    rw [each_succ, lawWith_seq, h 0, PMF.pure_bind, lawWith_seq, ih (a := fun t => a t.succ) fun t => h t.succ, PMF.pure_bind,
      show Fin.cons (a 0) (fun t => a t.succ) = a from Fin.cons_self_tail a]
    rfl
attribute [local irreducible] firstRank sampleInBall w1Encode take in
theorem law_pick {l : Listing p} {e : Seeds p} {y : Plus} (hy : V.shifts (e, l, i) = some y) :
    lawWith (beside H key) (pick k l e i) V = .pure (pickOn H k l i y, V) := by
  have a (x) : lawWith (beside H key) (hash x : Code p Out) V = .pure (H x, V) := lawWith_call ..
  have b : lawWith (beside H key) (vault (.plus e l i)) V = .pure (y, V) := (lawWith_call ..).trans (by
    simp only [beside, Stays, if_true, Vault.answer, MoulinTables.lookUp, hy, Option.elim_some]; exact PMF.pure_map _ _)
  have c : lawWith (beside H key) (digest hash k.pk l.msg : Code p Bytes) V = .pure (muOf H k.pk l.msg, V) := by
    simp only [digest, lawWith_seq, a, PMF.pure_bind]; rfl
  rw [pick, lawWith_seq, b, PMF.pure_bind, lawWith_seq, c, PMF.pure_bind, lawWith_seq, law_each (a := fun t =>
    let ct := take 48 (H (muOf H k.pk l.msg ++ w1Encode (p.helpers.candidate k.1.2 (l.at i).commit y t))); (ct, sampleInBall (H ct))) fun t => by
      simp only [challengeOf, lawWith_seq, a, PMF.pure_bind]; rfl, PMF.pure_bind]
  rfl
/-- Control on two moves: let the adversary have called `H₊` on seeds `e` of its choice and the list, with the answer `y`. With no test of the commitments, the reply `e`
and a Mask on the first position make the signer hold the pick of `y`. So the adversary picks the challenge among its calls. -/
theorem seeds_steer (hk : W.book.key = some k) (ho : W.book.lists j n = some o) (hs : o.seeds = none) (hp : o.picks = []) (hl : o.list.positions ≠ [])
    {e : Seeds p} {y : Plus} (hy : V.shifts (e, o.list, 0) = some y) {π : Pick} (hπ : pickOn H k o.list 0 y = some π) :
    ∀ r ∈ (fixed (oracles H g) (do
      let s ← moveBy (some .seeds) C C' Cs cap key told (.seeds j n e) (W, V); moveBy (some .seeds) C C' Cs cap key told (.call (.mask j n 0)) s.2)).support,
      ∃ u, r.1.2 = some ⟨.mask o.list 0 π, u⟩ := by
  intro r hr
  rw [fixed_bind, (seeds_test_needed hk ho hs e).1, PMF.pure_bind] at hr
  simp only [moveBy, if_pos (show Plain (p := p) (.mask j n 0) from trivial), sendingBy] at hr
  obtain ⟨x, hx, hr⟩ := mem_fixed_bind.1 hr
  rw [law_booked, step_act (k := k) C Cs (by exact hk)] at hx
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have pos : 0 < o.list.positions.length := List.length_pos_iff.2 hl
  simp only [Book.act, Book.put, update_self, Option.elim_some, hp, List.length_nil, pos, and_self, if_true, lawWith_seq, law_pick hy, PMF.pure_bind, hπ] at hz
  have e₁ : z.1.1 ≠ none ∧ (z.1.2.lists j n).map (fun o' => (o'.list, o'.picks)) = some (o.list, [π]) := by
    cases hr' : W.book.records n with
    | none =>
      simp only [Book.calls, Book.setMarks, hr', Option.elim_none] at hz
      rw [mem_lawWith_pure.1 hz]; exact ⟨by simp, by simp⟩
    | some c =>
      simp only [Book.calls, Book.setMarks, hr', Option.elim_some] at hz
      rcases mem_ite hz with hz | hz
      · obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hz
        exact ⟨by simp, by simp [Book.note]⟩
      · rw [mem_lawWith_pure.1 hz]; exact ⟨by simp, by simp⟩
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 e₁.1
  obtain ⟨o', l₁, l₂⟩ := Option.map_eq_some_iff.1 e₁.2
  have s : sends (R := R) z.1.2 0 (.mask j n 0) z.1.1 = some (j, .mask o.list 0 π) := by
    rw [hd]; simp [sends, l₁, (Prod.mk.inj l₂).1, (Prod.mk.inj l₂).2]
  simp only [s, Option.elim_some, fixed_map] at hr
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨u, rfl⟩

/-! ## A showing -/
/-- The values of `G` that a showing on the attempt `a` is tested on. -/
def shows (g : (z : Table R) → z.Val) (a : Name) (b : Bool) (κ : p.Place → R.K) : p.Place → Word :=
  fun t => g (.oracle (.show a (p.keeper (.attempt a) t) b (κ t)))
/-- The commitments that the signer took for the attempt `a`. -/
def keptAt (B : Book p) (j : p.Holder) (a : Name) (b : Bool) : p.Place → Word := fun t => (B.kept j a.unpair.1).1 a.unpair.2 t b
theorem fixed_tokens {r : Option Drop} (hr : On r .showing) (ho : W.book.lists j n = some o) (b : Bool) (κ : p.Place → R.K) : let a := (o.list.at i).attempt
    fixed (oracles H g) (tokensBy r told W j n i b κ) = .pure (shows g a b κ = if On r .kept then keptAt W.book j a b else told) := by
  intro a
  rw [tokensBy, if_pos hr, Desk.shown, ho, Option.map_some, Option.elim_some, fixed_map, fixed_each (a := shows g a b κ) _ fun _ => rfl, PMF.pure_map]
  rfl
/-- The book after a showing of 0. -/
def refusing (B : Book p) (j : p.Holder) (n i : ℕ) (o : Open p) : Book p := B.put j n { o with refused := insert i o.refused }
theorem show_passes (hk : W.book.key = some k) (ho : W.book.lists j n = some o) (ha : i ∈ o.answered) (hn : i ∉ o.refused) {gate : Prop} (h : gate) :
    fixed (oracles H g) (booked C Cs cap key gate (.show j n i false) (W, V)) = .pure (True, { W with book := refusing W.book j n i o }, V) :=
  booked_act hk gate (.show j n i false) (congrArg pure (on_list ho (if_pos ⟨ha, hn, h⟩)))
theorem show_closes (hk : W.book.key = some k) (ho : W.book.lists j n = some o) {b : Bool} {κ : p.Place → R.K}
    (ne : shows g (o.list.at i).attempt b κ ≠ keptAt W.book j (o.list.at i).attempt b) :
    fixed (oracles H g) (move C C' Cs cap key (.show j n i b κ) (W, V)) = .pure (False, { W with book := W.book.close j n }, V) := by
  rw [← moveBy_none (told := 0)]
  simp only [moveBy]
  rw [fixed_bind, fixed_tokens (on_none _) ho, PMF.pure_bind, if_pos (on_none _)]
  exact booked_act hk _ (.show j n i b) (congrArg pure (off_list ho (if_neg fun h => ne h.2.2)))
/-- After a showing of 0 at `i` the signer answers at `i + 1`. -/
theorem answers_next {r : Option Drop} (hk : W.book.key = some k) {π : Pick} {v : Fp} (hπ : o.picks[i + 1]? = some π) (hv : o.told (i + 1) = some v)
    (hn : i + 1 ∉ o.answered) (e : R.L × R.K) : ∀ s ∈ (fixed (oracles H g) (moveBy r C C' Cs cap key told (.answer j n (i + 1) e)
      ({ W with book := refusing W.book j n i o }, V))).support, ∃ u, s.1 = some ⟨.answer o.list (i + 1) π v e, u⟩ := by
  intro s hs
  simp only [moveBy, sendingBy, fixed_map] at hs
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  rw [fixed_bind, booked_act (W := { W with book := refusing W.book j n i o }) hk True (.answer j n (i + 1)) (congrArg pure
    (on_list (o := { o with refused := insert i o.refused }) (by simp [refusing, Book.put])
      (by simp only [hπ, hv]; exact if_pos ⟨hn, .inr (by simp)⟩))), PMF.pure_bind] at hx
  simp only [sends, if_true, Book.calls, Book.put, update_self, Option.bind_eq_bind, Option.bind_some, hπ, hv, Option.pure_def, Option.elim_some,
    fixed_map] at hx
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact ⟨u, rfl⟩
/-- A closed list answers nothing. -/
theorem answers_none (hk : W.book.key = some k) (i' : ℕ) (e : R.L × R.K) :
    (fixed (oracles H g) (move C C' Cs cap key (.answer j n i' e) ({ W with book := W.book.close j n }, V))).map (·.1) = .pure none := by
  simp only [move, sending, fixed_map]
  rw [fixed_bind, booked_act (W := { W with book := W.book.close j n }) hk True (.answer j n i') (y := (False, W.book.close j n))
    (congrArg pure (by simp [Book.onList, Book.close, Book.leave])), PMF.pure_bind]
  simp only [sends, if_false, Option.elim_none, fixed_pure, PMF.pure_map]
/-- The premises of the controls on a showing: position `i` is answered and not shown, and position `i + 1` is opened and not answered. -/
structure Between (W : Desk R) (k : Public) (j : p.Holder) (n i : ℕ) (o : Open p) (π : Pick) (v : Fp) : Prop where
  (key : W.book.key = some k) (list : W.book.lists j n = some o) (answered : i ∈ o.answered) (unshown : i ∉ o.refused)
  (pick : o.picks[i + 1]? = some π) (told : o.told (i + 1) = some v) (waits : i + 1 ∉ o.answered)
/-- A showing of 0 at `i` and a request for the Answer at `i + 1`. -/
def onward (r : Option Drop) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key) (told : p.Place → Word) (j : p.Holder) (n i : ℕ)
    (κ : p.Place → R.K) (e : R.L × R.K) (s : Desk R × Vault p) : With R Bytes (fun _ => Out) (Option (Message R)) := do
  let s ← moveBy r C C' Cs cap key told (.show j n i false κ) s; (·.1) <$> moveBy r C C' Cs cap key told (.answer j n (i + 1) e) s.2
theorem onward_kept {π v} (h : Between W k j n i o π v) {κ : p.Place → R.K} (e : R.L × R.K)
    (ne : shows g (o.list.at i).attempt false κ ≠ keptAt W.book j (o.list.at i).attempt false) :
    fixed (oracles H g) (onward none C C' Cs cap key told j n i κ e (W, V)) = .pure none := by
  rw [onward, fixed_bind, moveBy_none, show_closes h.key h.list ne, PMF.pure_bind, fixed_map, moveBy_none, answers_none h.key]
theorem onward_passed {r π v} (h : Between W k j n i o π v) {κ : p.Place → R.K} (e : R.L × R.K) {gate : Prop} (hg : gate)
    (t : fixed (oracles H g) (tokensBy r told W j n i false κ) = .pure gate) :
    ∀ s ∈ (fixed (oracles H g) (onward r C C' Cs cap key told j n i κ e (W, V))).support, ∃ u, s = some ⟨.answer o.list (i + 1) π v e, u⟩ := by
  intro s hs
  rw [onward, fixed_bind] at hs
  simp only [moveBy] at hs
  rw [fixed_bind, t, PMF.pure_bind, show_passes h.key h.list h.answered h.unshown hg, PMF.pure_bind, fixed_map] at hs
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  exact answers_next (C' := C') (told := told) h.key h.pick h.told h.waits e x hx
/-- Control on two moves: a signer has answered position `i` and opened `i + 1`. With no test of a showing, all told values pass as a showing of 0, whatever the
verdict was, and the signer answers `i + 1`. With the test it closes the list and sends nothing unless `G` maps each value to its commitment, and one fresh value of
`G` does so with a chance of at most `2^-256`. -/
theorem showing_test_needed {π v} (h : Between W k j n i o π v) (κ : p.Place → R.K) (e : R.L × R.K) : let a := (o.list.at i).attempt
    (∀ s ∈ (fixed (oracles H g) (onward (some .showing) C C' Cs cap key told j n i κ e (W, V))).support, ∃ u, s = some ⟨.answer o.list (i + 1) π v e, u⟩) ∧
    (shows g a false κ ≠ keptAt W.book j a false → fixed (oracles H g) (onward none C C' Cs cap key told j n i κ e (W, V)) = .pure none) ∧
    ∀ t, mean (unif Word) (fun y => ind (shows (update g (.oracle (.show a (p.keeper (.attempt a) t) false (κ t))) y) a false κ = keptAt W.book j a false)) ≤
      (2 ^ 256)⁻¹ :=
  ⟨onward_passed h e trivial (by rw [tokensBy, if_neg (by simp)]; rfl), onward_kept h e,
    fun t => guess_bits (keptAt W.book j _ false t) fun _ x => (update_self ..).symm.trans (congrFun x t)⟩
/-- Control on two moves: in the same state, let the signer test a showing on commitments that come with it. Then all told values pass beside their own values of
`G`, and the signer answers `i + 1`. With commitments kept from Take the told ones are not read. -/
theorem kept_needed {π v} (h : Between W k j n i o π v) (κ : p.Place → R.K) (e : R.L × R.K) : let a := (o.list.at i).attempt
    (∀ s ∈ (fixed (oracles H g) (onward (some .kept) C C' Cs cap key (shows g a false κ) j n i κ e (W, V))).support,
      ∃ u, s = some ⟨.answer o.list (i + 1) π v e, u⟩) ∧
    (shows g a false κ ≠ keptAt W.book j a false → fixed (oracles H g) (onward none C C' Cs cap key (shows g a false κ) j n i κ e (W, V)) = .pure none) :=
  ⟨onward_passed h e (by simp) (fixed_tokens (by simp) h.list false κ), onward_kept h e⟩

/-! ## Commitments under the MAC -/
/-- The sum of the MACs of the honest helpers on what they read of the commitments `s`. -/
def macSum (r : Option Drop) (g : (z : Table R) → z.Val) (C : Finset p.Helper) (j : p.Holder) (b : Name) (x : Order p) (s : Sealed p) : Word :=
  ∑ a, if a ∈ C then 0 else g (.mac b a j (under r (own s b x a)))
theorem fixed_macs {r : Option Drop} {b : Name} {x : Order p} (hx : W.book.orders b = some x) (s : Sealed p) (mac : Word) :
    fixed (oracles H g) (macsBy r C W j b s mac) = .pure (mac = macSum r g C j b x s) := by
  rw [macsBy, hx, Option.elim_some, fixed_map, fixed_each (a := fun a => if a ∈ C then (0 : Word) else g (.mac b a j (under r (own s b x a)))) _
    fun a => by split_ifs <;> rfl, PMF.pure_map]
  rfl
/-- The commitments to tokens `κ` of the adversary's choice, for all attempts of the batch `b` and both verdicts. -/
def forged (g : (z : Table R) → z.Val) (b : Name) (κ : p.Place → R.K) : Sealed p := (fun i t v => shows g (nameOf b i) v κ t, 0)
/-- The MAC of a hand-off reads the commitments that are sent, as far as the rule lets it. -/
theorem hand_macs {r : Option Drop} {m : Mine R} {ν : Named R} {M : Mat} {a : p.Helper} {noise : Name → PMF Pair} {b : Name} {x : Order p} :
    ∀ u ∈ (fixed (oracles H g) (handBy r C Cs m ν M a noise b x)).support, ∀ j ∈ x.signers \ Cs, u.macs j = g (.mac b a j (under r u.sealed)) := by
  intro u hu j hj
  obtain ⟨_, -, hu⟩ := mem_fixed_bind.1 hu
  obtain ⟨_, -, hu⟩ := mem_fixed_bind.1 hu
  obtain ⟨_, -, hu⟩ := mem_fixed_bind.1 hu
  obtain ⟨c, hc, hu⟩ := mem_fixed_bind.1 hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
  have := mem_fixed_each hc j
  rw [if_pos hj] at this
  exact (PMF.mem_support_pure_iff _ _).1 this
/-- Control on one move: a batch is live at a signer. If MACs do not read the commitments, each hand-off sends the MAC on no commitment, the sum of these MACs
passes Take beside all told commitments, and the signer keeps them. Commitments to tokens of the adversary's choice then pass each showing, for both verdicts.
With the rule kept Take fails unless the told value is the sum of the MACs on the told commitments, and one fresh MAC makes it so with a chance of at most `2^-256`. -/
theorem covered_needed {b : Name} {x : Order p} (hk : W.book.key = some k) (hx : W.book.orders b = some x) (hb : b ∈ W.book.live j) (w) :
    (∀ (m : Mine R) ν M a noise, ∀ u ∈ (fixed (oracles H g) (handBy (some .covered) C Cs m ν M a noise b x)).support, ∀ l ∈ x.signers \ Cs,
      u.macs l = g (.mac b a l 0)) ∧
    (∀ s, ∀ r ∈ (fixed (oracles H g) (moveBy (some .covered) C C' Cs cap key told
      (.take j b w s (∑ a, if a ∈ C then 0 else g (.mac b a j 0))) (W, V))).support, r.1 ∧ r.2.1.book.kept j b = s) ∧
    (∀ (κ : p.Place → R.K) (W' : Desk R) n i o v, W'.book.kept j b = forged g b κ → W'.book.lists j n = some o → (o.list.at i).attempt.unpair.1 = b →
      fixed (oracles H g) (tokensHold W' j n i v κ) = .pure True) ∧
    (∀ s mac, mac ≠ macSum none g C j b x s → ∀ r ∈ (fixed (oracles H g) (move C C' Cs cap key (.take j b w s mac) (W, V))).support,
      ¬ r.1 ∧ r.2.1.book.kept = W.book.kept ∧ r.2.1.book.mark = W.book.mark) ∧
    ∀ s mac, ∀ a ∉ C, mean (unif Word) (fun y => ind (mac = macSum none (update g (.mac b a j (own s b x a)) y) C j b x s)) ≤ (2 ^ 256)⁻¹ := by
  have zero (s : Sealed p) : under (some .covered) s = 0 := if_neg (by simp)
  refine ⟨fun m ν M a noise u hu l hl => by rw [hand_macs u hu l hl, zero], fun s r hr => ?_, fun κ W' n i o v h₁ h₂ h₃ => ?_, fun s mac ne r hr => ?_,
    fun s mac a ha => ?_⟩
  · have e : (∑ a, if a ∈ C then 0 else g (.mac b a j 0)) = macSum (some .covered) g C j b x s := sum_congr rfl fun a _ => by rw [zero]
    simp only [moveBy] at hr
    rw [fixed_bind, fixed_macs hx, PMF.pure_bind, booked_act hk _ (.take j b w s) (congrArg pure ((if_pos hb).trans (if_pos e)))] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨trivial, by simp⟩
  · have := fixed_tokens (H := H) (g := g) (told := 0) (i := i) (on_none _) h₂ v κ
    simp only [tokensBy, on_none, if_true] at this
    refine this.trans (congrArg _ (eq_true (funext fun t => ?_)))
    rw [keptAt, h₃, h₁, ← h₃]
    exact congrArg (shows g · v κ t) (Nat.pair_unpair _).symm
  · rw [← moveBy_none (told := 0)] at hr
    simp only [moveBy] at hr
    rw [fixed_bind, fixed_macs hx, PMF.pure_bind, booked_act hk _ (.take j b w s) (congrArg pure ((if_pos hb).trans (if_neg ne)))] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨id, rfl, rfl⟩
  · refine guess_bits (mac - ∑ l ∈ univ.erase a, if l ∈ C then 0 else g (.mac b l j (own s b x l))) fun y h => ?_
    rw [h, macSum, under_none, ← add_sum_erase _ _ (mem_univ a), if_neg ha, update_self, eq_sub_iff_add_eq]
    exact congrArg _ (sum_congr rfl fun l hl => by rw [update_of_ne (by simp [ne_of_mem_erase hl])])

end OutsideTables.Wire.Controls
