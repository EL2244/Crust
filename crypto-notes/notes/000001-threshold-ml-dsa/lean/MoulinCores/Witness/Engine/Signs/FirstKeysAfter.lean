import MoulinCores.Witness.Engine.Signs.FirstAfter
import MoulinCores.Witness.Engine.Signs.KeysPlan
import MoulinCores.Proof.Engine.KeyedFirst.TablesTerms

/-! # The first kind after the message, on keys

Under fixed functions each move on keys answers as the move on ideal pads does, under tables that hold the values of the keys. -/
noncomputable section
namespace MoulinCores.Run.Signs.FirstKeys
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First Wire.First.Witness Wire.First.Witness.Run Wire.First.Ends Run.First
open Run.First.Keyed (Later padFor handFor title ofKit held handed term_eq products_eq)
open Run.Honest.Late (Five Gives Near refusing)
open Run.First.Honest.Late (booked Checks keeps Lots sendBy fixed_by)
open Frame.Supply (Port Post)
open Wire.Witness.Run (Joint)
open First.Late (Steps onHome result signs_of zero_tags)
namespace Late
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {c : p.Crew} {K : F.Supply ∅ C'} {L : Later K} {B σ α γ : Type}
  {RB : B → Type} {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out} {T : (z : Table F.rings) → z.Val}
  {h : (z : K.Port B) → σ → PMF (z.Ans RB × σ)} {key : Key}

theorem plain_bind (m : Run.First.Keyed.Code B RB L α) (k : α → Run.First.Keyed.Code B RB L γ) : plain L H T (m >>= k) = plain L H T m >>= fun a => plain L H T (k a) := by
  simp only [plain, First.plain, via_bind]
theorem plain_map (m : Run.First.Keyed.Code B RB L α) (k : α → γ) : plain L H T (k <$> m) = k <$> plain L H T m := by simp only [plain, First.plain, via_map]
theorem plain_pure (a : α) : plain L H T (pure a : Run.First.Keyed.Code B RB L α) = pure a := rfl
theorem plain_look (z) : plain L H T (look z : Run.First.Keyed.Code B RB L _) = pure (T z) := rfl
theorem plain_under (k z) : plain L H T (Run.First.Keyed.under L k z : Run.First.Keyed.Code B RB L _) = pure (L.pad k z) := rfl
theorem plain_each {n : ℕ} {f : Fin n → Run.First.Keyed.Code B RB L α} {v : Fin n → α} (e : ∀ i, plain L H T (f i) = pure (v i)) : plain L H T (each n f) = pure v := by
  rw [← each_pure, plain, First.plain, via_each, via_each]; exact congrArg _ (funext e)
theorem law_fixed {Z : Type} {Y : Z → Type} (k : (z : Z) → Run.First.Keyed.Code B RB L (Y z)) (G : (z : Z) → Y z) (e : ∀ z, plain L H T (k z) = pure (G z))
    (m : Prog Z Y α) (f : σ) : lawWith h (plain L H T (m.via k)) f = (fixed G m).map (·, f) := by
  induction m with
  | ret a => exact (PMF.pure_map (·, f) a).symm
  | draw l m ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z m ih =>
    have : plain L H T ((Prog.ask z m).via k) = plain L H T (k z) >>= fun r => plain L H T ((m r).via k) := plain_bind ..
    rw [this, e]; exact ih _

variable (panel c L T) in
/-- The tables of the game on ideal pads, for the layer keys `k`, the own keys `o`, the digests `dg` and the pieces `v` under the hidden seed. -/
def tables (k : Sym2 p.Party → L.Key) (o : p.Party → L.Key) (dg : ℕ → F.Dg) (v : F.Pool) : (z : Table F.rings) → z.Val
  | .hash z => T (.hash z)
  | .pads l => fun a => padFor (m := Id) (L.pad (k a)) a c (L.digest (title (fun n => some (dg n)) l)) l
  | .hands y => fun i j => handFor (m := Id) (L.pad (k s(i, j))) i j c (fun n => some (dg n)) 0 y
  | .tagKeys => T .tagKeys
  | .blinds _ => v.1
  | .screens κ => (ofKit v κ.2).2
  | .keys a w e => fun j => L.pad (o j) (.own j (L.digest (title (fun n => some (dg n)) (.answer a w e))))
variable (panel c) in
/-- The keys, the digests and the pieces that the parties hold. -/
structure Stores (k : Sym2 p.Party → L.Key) (o : p.Party → L.Key) (dg : ℕ → F.Dg) (v : F.Pool) (s₀ : Home F ∅ C') (u : Run.First.Keyed.Home L) : Prop where
  keys : ∀ j, ∃ κ, u.keys j = some (κ, o j) ∧ ∀ i, i ≠ j → κ i = k s(j, i)
  signers : ∀ j ∈ p.signers c, ∀ n < 3, (s₀.base.results j n).map (·.digest) = some (dg n)
  helpers : ∀ j ∈ panel c \ p.signers c, ∀ n < 2, (s₀.helped j n).map (·.digest) = some (dg n)
  pool : ∀ j ∈ panel c, u.pool j 0 = fun U => if j ∈ U.1 then none else some (if U = C' then v else 0)
variable {k : Sym2 p.Party → L.Key} {o : p.Party → L.Key} {dg : ℕ → F.Dg} {v : F.Pool} {s₀ : Home F ∅ C'} {u : Run.First.Keyed.Home L} {χ : F.Weights}
  {hd : F.rings.Holds} {V : Vault p} {lead : High} {t : State F.rings} {f : σ}

theorem twin_one {R : Wire.Rings p} (slots : ∀ t s, (R.pts t).Slot (R.slot t s)) {P : Sets p.Party p.f → Wire.First.Twin R} {x : Wire.First.Twin R} {j : p.Party}
    (e : ∀ U, j ∉ U.1 → P U = if U = C' then x else 0) (a : R.Slot) : (((R.pts .mask).point (R.slot .mask a) (fun U => (P U).1) j,
      (R.pts .pass).point (R.slot .pass a) (fun U => (P U).2) j) : Wire.First.Twin R) = twinPoint C'.1 j a 0 x := by
  rw [Run.First.Keyed.twin_hidden slots (P₀ := 0) rfl e a]
  simp only [Points.point, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, zero_mul, sum_const_zero, add_zero]
  rfl
theorem Stores.fits (kp : Stores panel c k o dg v s₀ u) {ε : ℝ} (hR : Ok F.rings panel ε) {j} (hj : j ∈ panel c) :
    Run.First.Keyed.Fits C' (u.points j (0, 0)) (First.Late.points χ (Run.Honest.places F)) (Wire.First.Witness.drawn (tables c L T k o dg v) (0, 0)) j := by
  have e (U : Sets p.Party p.f) (hU : j ∉ U.1) : (u.pool j 0 U).elim 0 (ofKit · 0) = if U = C' then ofKit v 0 else 0 := by
    rw [kp.pool j hj]
    simp only [if_neg hU, Option.elim]
    split_ifs
    exacts [rfl, by simp only [ofKit]; split_ifs <;> rfl]
  refine ⟨fun a => twin_one hR.slots (fun U hU => ?_) a, twin_one hR.slots (fun U hU => ?_) default, fun i => twin_one hR.slots (fun U hU => ?_) default⟩ <;>
    dsimp only <;> rw [e U hU] <;> split_ifs <;> rfl

/-- The message on keys is the message on ideal pads. -/
theorem send_eq (tw : First.Late.Twin panel c key χ hd s₀ V lead u.toHome t) (kp : Stores panel c k o dg v s₀ u) {ε : ℝ} (hR : Ok F.rings panel ε) {j}
    (hj : j ∈ p.signers c) {l : Label F.rings} (ha : l.attempt = (2, 0)) (hk : l.kit = (0, 0)) {q} (e : u.base.desk.book.requests[2]? = some q) :
    lawWith h (plain L H T (u.send panel key q j l)) f =
      (lawWith h (First.plain H (tables c L T k o dg v) (u.toHome.send panel key q j l)) f).map fun r =>
        ((r.1, { u with log := title (fun n => some (dg n)) l :: u.log }), r.2) := by
  obtain ⟨⟨r, r₁, r₂, r₃, r₄⟩, -⟩ := tw.near.shaped.1
  obtain ⟨⟨r', -, r₂', -⟩, -⟩ := tw.near.shaped.2
  obtain rfl : r = q := Option.some.inj (r₁.symm.trans e)
  obtain ⟨κ, hκ, kk⟩ := kp.keys j
  have dig (n) (hn : n < 3) : (u.base.results j n).map (·.digest) = some (dg n) := by rw [tw.same.1]; exact kp.signers j hj n hn
  have tt : title (fun n => (u.base.results j n).map (·.digest)) l = title (fun n => some (dg n)) l := by
    cases l <;> simp only [Label.attempt, Label.kit] at ha hk <;> subst ha <;> simp only [title, hk, dig 2 (by omega), dig 0 (by omega)]
  have nm := tw.named (r := r) (a := (2, 0)) (by omega) (fun b => by simp [Request.blockAt, r₄]) (n := 1) (by omega)
  have sl : u.base.slots r (2, 0) (0, 0) = (First.Late.points χ (Run.Honest.places F)).holds := congrArg Named.holds nm
  set T' := tables c L T k o dg v with hT'
  have cov (ξ m) (φ : l.Msg → l.Msg × Run.First.Keyed.Home L) : lawWith h (plain L H T (cover c ξ j l m) >>= fun a => pure (φ a)) f =
      (fixed (oracles H T') (cover c ξ j l m)).map fun a => (φ a, f) := by
    cases l <;> exact (PMF.pure_map (fun a => (φ a, f)) _).symm
  have from' (y : Lot) (hy : Lots y) : plain L H T ((fun h => ∑ i, h i) <$> each p.N fun i => if i ∈ panel c \ p.signers c then
      handFor (m := Run.First.Keyed.Code B RB L) (Run.First.Keyed.under L (κ i)) i j c (fun n => (u.base.results j n).map (·.digest)) 0 y else pure 0) =
      pure (∑ i ∈ (panel c \ p.signers c) \ ∅, T' (.hands y) i j) := by
    rw [plain_map, plain_each (v := fun i => if i ∈ panel c \ p.signers c then T' (.hands y) i j else 0) fun i => ?_, map_pure, sum_ite_mem, univ_inter, sdiff_empty]
    split_ifs with hi
    · have ne : i ≠ j := fun z => (mem_sdiff.1 hi).2 (z ▸ hj)
      rcases hy with rfl | rfl | rfl <;> simp only [handFor, kk i ne, hT', tables, Sym2.eq_swap (a := j)]
      · erw [dig 0 (by omega)]; rfl
      · erw [dig 0 (by omega)]; rfl
      · erw [dig 0 (by omega), dig 1 (by omega)]; rfl
    · rfl
  have pads : plain L H T (each p.N fun i => if i = j then pure 0 else
      padFor (m := Run.First.Keyed.Code B RB L) (Run.First.Keyed.under L (κ i)) s(j, i) c (L.digest (title (fun n => some (dg n)) l)) l) =
      pure fun i => if i = j then 0 else T' (.pads l) s(j, i) := plain_each fun i => by
    split_ifs with hi
    · rfl
    · cases l <;> simp only [padFor, kk i hi] <;> rfl
  have msg (ξ hand) : (l.gather c j fun O => Run.First.Keyed.term panel c (First.Late.points χ (Run.Honest.places F)).holds (u.points j (0, 0))
      (fun O i n => F.F.pts.weight (F.F.slot (u.more.key.sigma i n).1) O j * F.rings.pointOf C'.1 j .low (u.more.key.sigma i n)
        (-16 * (tagOf (tagKey C'.1 u.more.key.tagKey (T .tagKeys) i) 0 (scale (n := 6) (Pi.single n 1) fun x => F.embQ (key.2.2 x))).1))
      (u.base.points key j (2, 0) (1, 0) (0, 0)) (u.masks j (2, 0)) (u.base.noise (2, 0) j) ξ j l O + handed hand l +
        ∑ i ∈ O.erase j, signed j i (if i = j then 0 else T' (.pads l) s(j, i))) =
      l.gather c j fun O => Run.First.ownTerm panel C'.1 c (First.Late.points χ (Run.Honest.places F)) (Wire.First.Witness.drawn T' (0, 0)) (fun x => F.embQ (key.2.2 x))
        (u.base.points key j (2, 0) (1, 0) (0, 0)) (u.masks j (2, 0)) (u.base.noise (2, 0) j) hand ξ j l O +
        ∑ i ∈ (O \ ∅).erase j, signed j i (T' (.pads l) s(j, i)) := by
    refine congrArg _ (funext fun O => congrArg₂ (· + ·) ?_ ?_)
    · rw [← term_eq panel c _ _ _ _ hand ξ l (fun _ => kp.fits hR ((hR.panels c).1 hj)) O, tw.own.2.1]; rfl
    · rw [sdiff_empty]; exact sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
  have e₁ (m s₂ x ζ y n) : Run.First.ownSend panel ∅ C'.1 c m s₂ x ζ y n j l = sendBy panel c n j l fun s hand ξ => Run.First.ownTerm panel C'.1 c m s s₂ x ζ y hand ξ j l := by
    cases l <;> rfl
  rw [Home.send, First.Late.law_after, PMF.map_comp, Run.First.Keyed.Home.send]
  dsimp only
  rw [tt]
  simp only [ha, hk, r₃, (tw.crews r₂ r₂' hk).1, nm, sl, hκ, Option.getD_some, plain_bind, plain_pure]
  rw [e₁, fixed_by]
  dsimp only
  rw [hk, ← msg]
  erw [plain_look, pure_bind]
  rcases l with _ | _ | ⟨_, w⟩ | ⟨_, w, _⟩
  iterate 2 simp only [Run.First.Keyed.send, plain_bind, pads, pure_bind, if_true]; exact cov _ _ _
  all_goals
    cases w
    cases hk
    simp only [Run.First.Keyed.send, plain_bind, Label.kit, pads, from' _ (.inl rfl), from' _ (.inr (.inl rfl)), from' _ (.inr (.inr rfl)), pure_bind,
      Bool.false_eq_true, if_false, LawfulMonad.bind_assoc]
    try erw [plain_under, pure_bind]
    exact cov _ _ _

variable (panel L ν N H T h key) in
/-- A move after the message, on keys. -/
def onKeys (x : Bytes ⊕ Wire.First.Move F.rings) (s : Run.First.Keyed.Home L × σ) :
    PMF (Two (fun _ => Out) Wire.First.Move.Reply x × Run.First.Keyed.Home L × σ) :=
  lawWith (step panel L ν N H T h key) ((First.late _ _ x).via (lift K)) s
theorem onKeys_eq (x : Turn F (K.Post B)) : lawWith (step panel L ν N H T h key) ((First.ask _ _ (.inr x)).via (lift K)) (u, f) =
    (lawWith h (plain L H T (Run.First.Keyed.turn panel L ν N key (.inl x) u)) f).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [First.ask, via_call, lift, ask, lawWith_call]; rfl
theorem onKeys_hash (z s) : onKeys panel L ν N H T h key (.inl z) s = .pure (H z, s) := by
  rw [onKeys, First.late, First.ask, via_call, lift, ask, lawWith_call]; exact PMF.pure_map ..
theorem onKeys_look (z s) : onKeys panel L ν N H T h key (.inr (.hash z)) s = .pure (T (.hash z), s) := by
  rw [onKeys, First.late, onKeys_eq]; exact PMF.pure_map ..
theorem map_eq {α β γ δ : Type} {a : α → δ} {b : β → γ} {d : γ → δ} {x y} (e : a x = d (b y)) : (PMF.pure x).map a = ((PMF.pure y).map b).map d := by
  rw [PMF.pure_map, PMF.pure_map, PMF.pure_map, e]
variable (u) in
/-- An answer of the plain game, with the keys of the memory `u` and the titles `lg`. -/
def raised {δ : Type} (lg : List (Run.First.Keyed.Title F.rings F.Dg)) (r : δ × Home F ∅ C' × σ) : δ × Run.First.Keyed.Home L × σ :=
  (r.1, { u with toHome := r.2.1, log := lg }, r.2.2)
variable (tw : First.Late.Twin panel c key χ hd s₀ V lead u.toHome t) (kp : Stores panel c k o dg v s₀ u) {ε : ℝ} (hR : Ok F.rings panel ε)
include tw kp hR
theorem answer_eq {j} (hj : j ∈ p.signers c) (e) : ∃ lg, onKeys panel L ν N H T h key (.inr (.answer (2, 0) j e)) (u, f) =
    (onHome panel ν N H (tables c L T k o dg v) (Supplied.ports K B RB) h key (.inr (.answer (2, 0) j e)) (u.toHome, f)).map (raised u lg) := by
  obtain ⟨⟨q, a₁, -⟩, -⟩ := tw.near.shaped.1
  rw [onKeys, First.late, onKeys_eq, onHome, First.late, First.Late.onHome_eq]
  rcases e₁ : u.base.desk.book.releases (2, 0) j with _ | w
  · simp only [Run.First.Keyed.turn, turn, e₁]
    exact ⟨u.log, map_eq (by rfl)⟩
  simp only [Run.First.Keyed.turn, turn, e₁, a₁]
  split_ifs
  · exact ⟨u.log, map_eq (by rfl)⟩
  refine ⟨title (fun n => some (dg n)) (.answer (2, 0) w e) :: u.log, ?_⟩
  rw [plain_map, lawWith_map, send_eq tw kp hR hj (l := .answer (2, 0) w e) rfl (tw.near.releases.2 j w e₁) a₁, First.Late.plain_map, lawWith_map]
  simp only [PMF.map_comp]
  rfl
theorem deposit_eq {j} (hj : j ∈ panel c \ p.signers c) {y} (hy : Lots y) (named) : ∃ lg, onKeys panel L ν N H T h key (.inr (.deposit j y named)) (u, f) =
    (onHome panel ν N H (tables c L T k o dg v) (Supplied.ports K B RB) h key (.inr (.deposit j y named)) (u.toHome, f)).map (raised u lg) := by
  obtain ⟨κ, hκ, kk⟩ := kp.keys j
  refine ⟨u.log, ?_⟩
  rw [onKeys, First.late, onKeys_eq, onHome, First.late, First.Late.onHome_eq]
  by_cases ex : ∃ c, Deposits panel ∅ u.base.toFront u.more j y c
  swap
  · simp only [Run.First.Keyed.turn, turn, dif_neg ex, dif_neg (show ¬ (u.keys j ≠ none ∧ _) from fun z => ex z.2)]
    exact map_eq (by rfl)
  obtain ⟨⟨r₀, a₁, -, a₃, -⟩, r₁, b₁, -, b₃, -⟩ := tw.requests
  have ec : ex.choose = c := by
    obtain ⟨-, -, -, q, z, z', -⟩ := ex.choose_spec
    rw [← z']
    rcases hy with rfl | rfl | rfl
    exacts [Option.some.inj (z.symm.trans a₁) ▸ a₃, Option.some.inj (z.symm.trans a₁) ▸ a₃, Option.some.inj (z.symm.trans b₁) ▸ b₃]
  have nm : u.more.name y.batch named = u.more := by
    have : y.batch < 3 := by rcases hy with rfl | rfl | rfl <;> decide
    simp only [More.name, tw.own.2.2 _ this, Option.getD_some]; rw [← tw.own.2.2 _ this, update_eq_self]
  have tw' : First.Late.Twin panel c key χ hd s₀ V lead { u.toHome with more := { u.more with deposited := insert (j, y) u.more.deposited } }
      { t with desk := { t.desk with deposited := insert (j, y) t.desk.deposited } } :=
    { tw with records := ⟨tw.records.1, tw.records.2.1, tw.records.2.2.1, by rw [tw.records.2.2.2.1], tw.records.2.2.2.2⟩ }
  have na (n) (hn : n < 3) := tw'.named (r := ⟨.kits, c, 0, 0, fun _ _ => none⟩) (a := 0) (by decide) (fun _ => rfl) hn
  have sl : u.base.slots ⟨.kits, c, 0, 0, fun _ _ => none⟩ 0 (0, 0) = (First.Late.points χ (Run.Honest.places F)).holds := congrArg Named.holds (na 0 (by decide))
  have dig (n) (hn : n < 2) : (u.helped j n).map (·.digest) = some (dg n) := by rw [tw.same.2]; exact kp.helpers j hj n hn
  have pads : plain L H T (each p.N fun l => if l ∈ p.signers c then handFor (m := Run.First.Keyed.Code B RB L) (Run.First.Keyed.under L (κ l)) j l c
      (fun n => (u.helped j n).map (·.digest)) 0 y else pure 0) = pure fun l => if l ∈ p.signers c then tables c L T k o dg v (.hands y) j l else 0 :=
    plain_each fun l => by
      split_ifs with hl
      · have ne : l ≠ j := fun z => (mem_sdiff.1 hj).2 (z ▸ hl)
        rcases hy with rfl | rfl | rfl <;> simp only [handFor, kk l ne, tables]
        · erw [dig 0 (by omega)]; rfl
        · erw [dig 0 (by omega)]; rfl
        · erw [dig 0 (by omega), dig 1 (by omega)]; rfl
      · rfl
  have ex' : u.keys j ≠ none ∧ ∃ c, Deposits panel ∅ u.base.toFront u.more j y c := ⟨by simp [hκ], ex⟩
  simp only [Run.First.Keyed.turn, turn, dif_pos ex, dif_pos ex', ec, nm]
  simp only [hκ, Option.getD_some]
  rcases hy with rfl | rfl | rfl
  all_goals
    simp only [lot, tw.pool, tw'.pool, plain_bind, pads, pure_bind, sl, products_eq (kp.fits (T := T) hR (mem_sdiff.1 hj).1), sum_ite_mem, univ_inter]
    rw [First.Late.plain_map, lawWith_map, First.Late.law_after]
    erw [na _ (by decide)]
    refine (PMF.pure_map ..).trans (Eq.symm ?_)
    rw [show fixed (oracles H (tables c L T k o dg v)) (ownGive panel ∅ C'.1 c _ _ (0, 0) j _) = .pure _ from rfl]
    simp only [PMF.pure_map, sdiff_empty]
    rfl
theorem call_eq {j} (hj : j ∈ p.signers c) (x : Five p) (named reply) : ∃ lg, onKeys panel L ν N H T h key (.inr (.call (.act 2 (x.act j)) named 0 reply)) (u, f) =
    (onHome panel ν N H (tables c L T k o dg v) (Supplied.ports K B RB) h key (.inr (.call (.act 2 (x.act j)) named 0 reply)) (u.toHome, f)).map (raised u lg) := by
  have ks (i) : u.keys i ≠ none := by obtain ⟨κ, e, -⟩ := kp.keys i; simp [e]
  have late : Frame.Late (.act 2 (x.act j)) := by cases x <;> trivial
  by_cases a : (desk u.base.toFront u.more).Admits N (.act 2 (x.act j))
  swap
  · rw [onKeys, First.late, onKeys_eq, onHome, First.late, First.Late.onHome_eq]
    simp only [Run.First.Keyed.turn, turn, if_neg (show ¬ (_ ∧ _) from fun z => a z.2), if_neg (show ¬ (_ ∧ _ ∧ _) from fun z => a z.2.1)]
    exact ⟨u.log, map_eq (by rfl)⟩
  obtain ⟨r, Bk, B', g, g', near⟩ := tw.near.step (H := H) (N := N) hj x
  obtain ⟨⟨q, a₁, -⟩, -⟩ := tw.near.shaped.1
  rw [First.Late.onHome_call named 0 reply ⟨late, a⟩ g.fixed, onKeys, First.late, onKeys_eq]
  simp only [Run.First.Keyed.turn, if_pos (show _ ∧ _ ∧ _ from ⟨late, a, fun i _ => ks i⟩)]
  rw [plain_bind, lawWith_seq, law_fixed _ (refusing H) (fun z => by cases z <;> rfl)]
  erw [g.fixed]
  rw [PMF.pure_map, PMF.pure_bind]
  have lab : ∀ i l, ((desk u.base.toFront u.more).note (fun _ => {}) 0 Bk (.act 2 (x.act j)) r).2 = some (i, l) → i = j ∧ l.attempt = (2, 0) ∧ l.kit = (0, 0) := by
    cases x <;> rcases r with _ | r <;> simp only [Five.act, Desk.note]
    case top.some => rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩
    case opens.some =>
      intro i l e
      split at e
      · next n v ph => cases e; exact ⟨rfl, rfl, (near.phase j hj).2 _ _ ph⟩
      · cases e
    case release.some =>
      intro i l e
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 e
      cases e; exact ⟨rfl, rfl, near.releases.2 j v hv⟩
    all_goals nofun
  have tw' := tw.book near (keeps g).1 (keeps g')
  have r₁ := (congrArg (·[2]?) (keeps g).1).trans a₁
  simp only [toSend]
  generalize (desk u.base.toFront u.more).note (fun _ => {}) 0 Bk (.act 2 (x.act j)) r = W' at lab ⊢
  generalize testing Bk (.act 2 (x.act j)) r = ts
  rcases e : W'.2 with _ | ⟨i, l⟩
  · refine ⟨u.log, ?_⟩
    rcases ts with _ | ⟨a, j, v'⟩
    · simp only [Option.bind_none, result, PMF.pure_map]
      exact PMF.pure_map ..
    · simp only [Option.bind_none, result, PMF.pure_map]
      exact (PMF.pure_map ..).trans (congrArg (fun A => PMF.pure ((r, none, Checks (tables c L T k o dg v) (booked u.toHome Bk W'.1.tested) reply a j v'),
        ({ u with toHome := { booked u.toHome Bk W'.1.tested with more := { u.more with checked := A } } } : Run.First.Keyed.Home L), f)) (if_congr Iff.rfl rfl rfl))
  · obtain ⟨rfl, at', kt⟩ := lab i l e
    refine ⟨title (fun n => some (dg n)) l :: u.log, ?_⟩
    simp only [Option.bind_some, at', r₁, Option.map_some, result]
    rw [plain_bind, lawWith_seq]
    erw [send_eq (u := { u with toHome := booked u.toHome Bk W'.1.tested }) (tw' _) { kp with } hR hj at' kt r₁]
    rw [PMF.bind_map, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun m => ?_)
    cases l <;> exact PMF.pure_map ..
omit tw kp hR

theorem raise_left {δ τ : Type} {a : PMF (δ × Home F ∅ C' × σ)} {b : PMF τ} {Φ : δ × Run.First.Keyed.Home L × σ → τ → Prop} {lg}
    (e : Joint (fun r r' => Φ (raised u lg r) r') a b) : Joint Φ (a.map (raised u lg)) b := by
  simpa only [PMF.map_id] using Joint.map (raised u lg) id e
theorem steps_keys {ε : ℝ} (hR : Ok F.rings panel ε) (zero : ∀ W ψ, tagOf (R := F.rings) χ W ψ = 0) (hT : T .tagKeys = fun _ => χ) :
    Steps (C' := C') panel c N H (tables c L T k o dg v) key (onKeys panel L ν N H T h key) fun u t =>
      First.Late.Twin panel c key χ hd s₀ V lead u.1.toHome t ∧ Stores panel c k o dg v s₀ u.1 := by
  refine ⟨onKeys_hash, onKeys_look, fun ⟨u, f⟩ t ⟨tw, kp⟩ j hj x named reply => ?_, fun ⟨u, f⟩ t ⟨tw, kp⟩ j hj y hy named => ?_,
    fun ⟨u, f⟩ t ⟨tw, kp⟩ j hj e => ?_⟩
  · obtain ⟨lg, e⟩ := call_eq (ν := ν) (N := N) (H := H) (T := T) (h := h) (f := f) tw kp hR hj x named reply
    rw [e]
    exact raise_left ((tw.call (T := tables c L T k o dg v) zero hT hj x named reply).mono fun _ _ z => ⟨z.1, ⟨z.2.1, { kp with }⟩, z.2.2⟩)
  · obtain ⟨lg, e⟩ := deposit_eq (ν := ν) (N := N) (H := H) (T := T) (h := h) (f := f) tw kp hR hj hy named
    rw [e]
    exact raise_left ((tw.deposit hj hy named).mono fun _ _ z => ⟨z.1, z.2, { kp with }⟩)
  · obtain ⟨lg, e'⟩ := answer_eq (ν := ν) (N := N) (H := H) (T := T) (h := h) (f := f) tw kp hR hj e
    rw [e']
    exact raise_left ((tw.answer (T := tables c L T k o dg v) zero hT hj e).mono fun _ _ z => ⟨z.1, z.2, { kp with }⟩)
end Late
open FirstKeys.Late

theorem signsAt : SignsAt := by
  intro p F panel C' c K L B RB ν N H T σ h key χ msg ε hd s u V lead ok fr tg hR hz hT t t' _ _ ht rd ⟨⟨k, hk⟩, ⟨dg, d₁, d₂⟩, v, hv⟩ r hr
  choose κ e₁ e₂ using hk
  rw [via_via, lawWith_via] at hr
  exact signs_of (I := onKeys panel L ν N H T h key) ok hR t t' ht rd (·.1.toHome) (fun x => Stores panel c k (fun j => (κ j).2) dg v s.toHome x.1) (u := (s, u)) rfl
    ⟨fun j => ⟨(κ j).1, e₁ j, e₂ j⟩, d₁, d₂, hv⟩ (fun _ _ => steps_keys hR (zero_tags fr tg hz) hT) r hr

end MoulinCores.Run.Signs.FirstKeys
