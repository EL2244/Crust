import Graupel.Moves.Witness.Tour
/-! # The claims on moves in a row: the key moves, the forger wins, the count decides, and the thief needs t falls -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_all forged forged_accepted)
open Graupel.Adaptive.After.Control (passes Keyed read_short)
open Graupel.Luck.Tie (Only)
open Graupel.Reshare.Control (Rings Matched stepAt prepareAt requestedAt requestAt seatsOf mem_seatsOf sure_rings)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α : Type} {g : (z : Query kem.CT) → z.Ans}
  {y : Given L kem} {C D A : Finset (Seat L)} {n : ℕ} {cmd : Orders L kem} {w : Conf F} {z : Taken E L kem} {V : L.Place → Prop} {msg : Bytes}
attribute [local irreducible] rings Tamper.Short Verdict chance varied ends passes

/-! ## The counts -/
/-- The message is new at each count that asks for an opening. -/
def Fresh (w : Log (scheme F)) (msg : Bytes) : Prop := ∀ did, (∀ c q, did c q → ∃ y, w.Released y c q) → New w did msg
theorem fresh_of {w : Log (scheme F)} (fit : Fit w) (left : ∀ r, Covered w r → ∀ i run q, i.1 = r → w.Started i run (.sign q) →
    ∃ c ∈ q.signers, ¬ w.Corrupt c ∧ ∀ y, ¬ w.Released y c q) : Fresh w msg := fun did le r covered ⟨q, _, enough, all, _⟩ => by
  obtain ⟨c, e, v, -⟩ := one_of (fit r covered) enough
  obtain ⟨_, _, rfl, run, s, -⟩ := le c q v
  obtain ⟨c', m, good, no⟩ := left r covered _ run q e s
  exact (le c' q (all c' m (honest_iff.2 good)).1).elim no
section
variable {c : S.Choice} {d : Change} {p : Given L kem → Player F (Bytes × Sig)} {M : Rings L kem → Prop}
  (rings' : ∀ g : (z : Oracles) → z.Ans, Sure g (closed (rings L kem)) M) (miss : Misses F d)
include rings' miss
theorem always_won (h : ∀ g k κ a w, M k → Keyed κ → Short (d.moved κ) → Changed C d k κ a w → Plays g (p ((d.moved κ).table, k.1)) w
    fun u => Fit u.2.log ∧ Fresh u.2.log u.1.1 ∧ Verdict g κ.table.pk u.1 id) : Always F S (around F S C c d p) (passes S c d) := by
  have one (test new) (le : ∀ l w m, Fresh w m → new l w m) : chance F S test new (around F S C c d p) = passes S c d :=
    (chance_sure test C c d rings' p miss True new fun g k κ a w m key ok at' => (h g k κ a w m key ok at').mono fun _ u l =>
      u.2.2.mono fun _ v => iff_true_intro ⟨u.1, v, le l _ _ u.2.1⟩).trans (if_pos trivial)
  have late {w : Log (scheme F)} {y c q} (h : Finished w y c q) : ∃ y, w.Released y c q :=
    let ⟨_, run, _, _, a, b, _⟩ := h; ⟨_, c, rfl, run, a, b⟩
  refine ⟨fun moment => ?_, fun test => one _ _ fun _ _ _ u _ _ => u _ fun _ _ v => late v.1⟩
  cases moment
  exacts [one _ _ fun _ _ _ u y => u _ fun _ _ v => ⟨y, v⟩, one _ _ fun _ _ _ u _ => u _ fun _ _ => late]
theorem always_lost (h : ∀ g k κ a w, M k → Keyed κ → Short (d.moved κ) → Changed C d k κ a w → Plays g (p ((d.moved κ).table, k.1)) w
    fun u => ¬ Fit u.2.log) : Always F S (around F S C c d p) 0 := by
  have one (test new) : chance F S test new (around F S C c d p) = 0 :=
    (chance_sure test C c d rings' p miss False new fun g k κ a w m key ok at' => (h g k κ a w m key ok at').mono fun _ u _ =>
      verdict_all fun _ => iff_false_intro fun v => u v.1).trans (if_neg id)
  exact ⟨fun moment => by cases moment <;> exact one .., fun _ => one ..⟩
end
theorem fit_of {w : Log (scheme F)} (corrupt : ∀ i, w.Corrupt i ↔ i ∈ D) (covered : ∀ r, Covered w r → V r)
    (few : ∀ r, V r → #{j | (r, j) ∈ D} < L.t r) : Fit w := fun r c => by simpa only [corrupt] using few r (covered r c)
theorem visited {w : Log (scheme F)} (zero : V 0) {c} (told : ∀ i run h new aux, w.Started i run (.reshare h new aux) →
    ∃ i run, Told y V c i run (.reshare h new aux)) {r} (h : Covered w r) : V r := by
  rcases h with rfl | ⟨j, aux, -, -, -, run, -, -, -, s, -⟩
  · exact zero
  obtain ⟨_, _, q, e, -, -, v⟩ := told _ _ _ _ _ s
  exact committee_inj (Command.reshare.inj e).2.1 ▸ v
theorem told_late {c i n x} (h : Told y V c i n x) : 3 ≤ n ∧ ∀ q, x ≠ .sign q :=
  let ⟨_, a, b, _⟩ := h; ⟨b ▸ Nat.le_add_left .., a ▸ nofun⟩
theorem plays_forger {pk} (e : y.1.pk = pk) (key : ∃ s, Graupel.Control.Opens pk s) :
    Plays g (forger F y msg) w fun u => u.1.1 = msg ∧ u.2 = w ∧ Verdict g pk u.1 id := by
  subst e
  have valid := forged_accepted (T := 0) (N := 0) (g := fun z => g (.inl (.inl z))) (msg := msg) key
  unfold Verdict
  exact ⟨rfl, rfl, valid⟩
theorem visits_stop (l : List (Leg L)) : Visits l (stop l) := by
  unfold stop
  cases e : l.getLast? with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x, List.mem_of_getLast? e, rfl⟩

/-! ## After the moves -/
theorem moved : Moved := fun _ _ _ _ _ C c d _ l sized opened aligned path len few =>
  ends_sure C c d _ (fun _ => sure_rings opened) _ fun _ _ _ _ _ m _ short at' =>
    Sure.mono (plays_toured at' sized m aligned short path len few) fun _ ⟨name, u⟩ _ _ =>
      have covered {r} := visited (r := r) (.inl rfl) fun i run _ _ _ s => ⟨i, run, u.stand.started _ _ _ s⟩
      ⟨u.stand.corrupt, fun r => ⟨covered, u.covered r⟩, fit_of u.stand.corrupt (fun _ => covered) few, u.holds,
        ⟨name, fun i v o => let ⟨_, _, _, held⟩ := u.holder.shares; congrArg _ (held i v o)⟩, fun _ => u.holder.opens⟩
theorem won : Won := fun _ _ _ _ _ _ _ _ _ _ sized opened aligned path len few miss _ =>
  always_won (fun _ => sure_rings opened) miss fun _ _ _ _ _ m key short at' =>
    (plays_toured at' sized m aligned short path len few).bind fun _ ⟨_, u⟩ => Sure.mono (plays_forger rfl ⟨_, key.opens⟩) fun _ ⟨_, e, v⟩ =>
      have fit := fit_of u.stand.corrupt (fun _ => visited (.inl rfl) fun i run _ _ _ s => ⟨i, run, u.stand.started _ _ _ s⟩) few
      ⟨e ▸ fit, e ▸ fresh_of fit fun _ _ _ _ _ _ s => ((told_late (u.stand.started _ _ _ s)).2 _ rfl).elim, v⟩
/-- The machines P of committee r fall, and their shares give the signing key. -/
theorem plays_joins {d : Change} {k : Rings L kem} {κ r P} (st : Stand ((d.moved κ).table, k.1) C D n cmd w z) (out : ∀ i ∈ P, (r, i) ∉ C)
    (sum : ∑ i ∈ P, lagrange P i • shareOf (now z w (r, i)).1 = ringElement κ.ok) (key : Keyed κ) (short : Short (d.moved κ)) : Plays g (do
      let z ← takes F (P.toList.map (r, ·)) z
      signWith F ((d.moved κ).table, k.1) msg (∑ i ∈ P, lagrange P i • (z (r, i)).elim 0 (shareOf ·.1))) w fun u =>
      u.1.1 = msg ∧ Verdict g κ.table.pk u.1 id ∧ Grows w u.2 ∧ ∃ z, Stand ((d.moved κ).table, k.1) C (D ∪ P.image (r, ·)) n cmd u.2 z := by
  refine (plays_takes _ st).bind ?_
  rintro ⟨z', w'⟩ ⟨st, same, grow⟩
  rw [show (P.toList.map (r, ·)).toFinset = P.image (r, ·) by ext; simp] at st
  rw [sum_congr rfl (g := fun i => lagrange P i • shareOf (now z w (r, i)).1) fun i v => ?_, sum, signWith,
    show Adaptive.Control.readKey ((d.moved κ).table, k.1).1 (ringElement κ.ok) = modq κ.s.1 from read_short (κ := d.moved κ) key.1 short]
  · refine Plays.map (Sure.mono (plays_asks (Sure.via (g := fun z => g (.inl (.inl z))) (fun _ => rfl) (Reuse.sure_signZero _))) ?_)
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    have valid := Reuse.signedZero_accepted (g := fun z => g (.inl (.inl z))) (msg := msg) key.opens
    exact ⟨rfl, by unfold Verdict; exact valid, grow, _, st⟩
  · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((st.side _ (out i v)).2 (mem_union_right _ (mem_image_of_mem _ v)))
    rw [← same, now]
    dsimp only at e ⊢
    rw [e]; rfl
theorem plays_thief {d : Change} {b k κ a l P} (sized : Sized L) (aligned : d.shares = AfterKeygen.Control.offsets L b) (path : Path C 0 l)
    (len : l.length ≤ 512) (few : ∀ r, Visits l r → #{j | (r, j) ∈ fallen C l} < L.t r) (many : L.t (stop l) ≤ #P)
    (inside : ∀ i ∈ P, i.val < L.n (stop l) ∧ (stop l, i) ∉ C) (m : Matched k) (key : Keyed κ) (short : Short (d.moved κ))
    (at' : Changed C d k κ a w) : Plays g (do
      let z ← toured F d l ((d.moved κ).table, k.1) >>= takes F (P.toList.map (stop l, ·))
      signWith F ((d.moved κ).table, k.1) msg (∑ i ∈ P, lagrange P i • (z (stop l, i)).elim 0 (shareOf ·.1))) w fun u =>
      ¬ Fit u.2.log ∧ Unasked u.2.log u.1.1 ∧ Verdict g κ.table.pk u.1 id := by
  rw [LawfulMonad.bind_assoc]
  exact (plays_toured at' sized m aligned short path len few).bind fun r ⟨name, u⟩ => Sure.mono (plays_joins u.stand (fun i v => (inside i v).2)
    (u.holder.opens many inside) key short) fun _ ⟨_, valid, grow, _, st⟩ => ⟨fun fit => (fit _ (covered_mono (st.pub.trans u.stand.pub.symm)
      grow.1 (u.covered _ (visits_stop l)))).not_ge (many.trans (card_le_card fun i v => mem_filter.2 ⟨mem_univ _, (st.corrupt _).2
        (mem_union_right _ (mem_image_of_mem _ v))⟩)), fun _ _ _ s => ((told_late (st.started _ _ _ s)).2 _ rfl).elim, valid⟩
theorem steals : Steals := fun _ _ _ F _ C c d _ _ sized opened aligned path len few miss _ msg many inside => by
  have run {g k κ a w} := plays_thief (F := F) (g := g) (k := k) (κ := κ) (a := a) (w := w) (msg := msg) sized aligned path len few many inside
  refine ⟨Eq.trans (varied_sure C c d (fun _ => sure_rings opened) _ miss True _ _ fun _ _ _ _ _ m key short at' => ?_) (if_pos trivial),
    Eq.trans (varied_sure C c d (fun _ => sure_rings opened) _ miss False _ _ fun _ _ _ _ _ m key short at' => ?_) (if_neg id),
    always_lost (fun _ => sure_rings opened) miss fun _ _ _ _ _ m key short at' => ?_⟩
  · exact Sure.mono (run m key short at') fun _ u => u.2.2.mono fun _ v => iff_true_intro ⟨trivial, v, u.2.1⟩
  · exact Sure.mono (run m key short at') fun _ u => verdict_all fun _ => iff_false_intro fun v => u.1 v.1
  · exact Sure.mono (run m key short at') fun _ u => u.1
theorem members {w : Log (scheme F)} {r P} {B : Finset Party} (e : (model F).Enough w (holding w r) P) (h : ∀ c, P c ∨ w.Corrupt c → c.2 ∈ B) :
    L.t r ≤ #{i ∈ B | i.val < L.n r} := by
  refine le_trans e (card_le_card_of_injOn Prod.snd (fun s m => ?_) fun s m s' m' e => ?_)
  · obtain ⟨m, u⟩ := mem_filter.1 (mem_coe.1 m)
    exact mem_coe.2 (mem_filter.2 ⟨h s (u.imp_right fun u => not_not.1 (honest_iff.not.1 u)), (mem_filter.1 m).2.2⟩)
  · exact Prod.ext ((mem_filter.1 (mem_filter.1 (mem_coe.1 m)).1).2.1.trans (mem_filter.1 (mem_filter.1 (mem_coe.1 m')).1).2.1.symm) e
theorem places : Places := fun _ L _ F _ c d b P msg sized aligned miss many few => by
  have sum {k κ a w} (at' : Changed (F := F) ∅ d k κ a w) : ∑ i ∈ P, lagrange P i • shareOf (now (fun _ => none) w (0, i)).1 = ringElement κ.ok := by
    have one (i) : shareOf (now (fun _ => none) w (0, i)).1 = (Reshare.Control.shares κ a + d.shares) i := by
      show shareOf (w.state (0, i)).1.1 = _
      rw [at'.state]; rfl
    simp only [one, dealt_share aligned]
    exact (low_dealt (sized 0).1 _ (a + b) P many 0).trans
      (add_eq_left.2 (sum_eq_zero fun _ _ => by rw [zero_pow (Nat.succ_ne_zero _)]; exact zero_smul ZQ ((a + b) _)))
  have run {g k κ a w} (key : Keyed κ) (short : Short (d.moved κ)) (at' : Changed (F := F) ∅ d k κ a w) :=
    plays_joins (g := g) (msg := msg) at'.stand (fun _ _ => notMem_empty _) (sum at') key short
  refine ⟨Eq.trans (varied_sure ∅ c d (M := fun _ => True) (fun _ => sure_all _ fun _ => trivial) _ miss True _ _ fun _ _ _ _ _ _ key short at' => ?_)
    (if_pos trivial), always_lost (M := fun _ => True) (fun _ => sure_all _ fun _ => trivial) miss fun _ _ _ _ _ _ key short at' => ?_⟩ <;>
    refine Sure.mono (run key short at') fun u ⟨_, valid, _, _, st⟩ => ?_
  · refine valid.mono fun _ v => iff_true_intro ⟨trivial, v, fun y r covered ⟨q, _, enough, _⟩ => ?_⟩
    obtain rfl : r = 0 := covered.resolve_right fun ⟨_, _, _, _, _, _, _, _, _, s, _⟩ => st.started _ _ _ s
    refine few.not_ge (members enough fun s u => u.elim (fun ⟨⟨_, _, _, s, _⟩, _⟩ => (st.started _ _ _ s).elim) fun u => ?_)
    obtain ⟨j, v, rfl⟩ := mem_image.1 ((mem_union.1 ((st.corrupt _).1 u)).resolve_left (notMem_empty _))
    exact v
  · exact fun fit => (fit 0 (.inl rfl)).not_ge (many.trans (card_le_card fun i v => mem_filter.2 ⟨mem_univ _, (st.corrupt _).2
      (mem_union_right _ (mem_image_of_mem _ v))⟩))

/-! ## The inputs in the log -/
/-- The input of a step meets c. -/
def Fed (c : Input' L kem → Prop) : Move (scheme F) → Prop | .step _ _ x => c x | _ => True
def Inputs (c : Input' L kem → Prop) (w : Conf F) : Prop := ∀ i run x o n, .step i run x o n ∈ w.log.events → c x
section
variable {c : Input' L kem → Prop}
theorem plays_fed {p : Player F α} (only : Only (Fed c) p) (h : Inputs c w) : Plays g p w fun r => Inputs c r.2 := by
  induction p generalizing w with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (only b) h
  | ask x k ih =>
    refine sure_bind.2 (Sure.mono (P := fun r => Inputs c r.2) (sure_of_leaves ?_) fun r => ih _ (only.2 _))
    rcases x with z | _ | _ | _
    · exact fun _ => h
    all_goals rw [Model.answer]; split_ifs
    any_goals exact h
    · exact skip fun _ => skip fun _ _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; exact only.1) (h _ _ _ _ _)
    · exact fun _ _ _ _ _ m => h _ _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun)
theorem Changed.inputs {d k κ a} (h : Changed C d k κ a w) : Inputs c w := fun _ _ _ _ _ m =>
  absurd rfl (List.countP_eq_zero.1 (Nat.le_zero.1 h.stand.short) _ m)
theorem fed_takes (B z) : Only (Fed c) (takes F B z) := by
  induction B generalizing z with
  | nil => trivial
  | cons s l ih => exact ⟨trivial, fun _ => ih _⟩
theorem fed_go {n q B l} {x : Number → Input' L kem} (h : ∀ k, c (x k)) : Only (Fed c) (takes F B z >>= round F y.2 q n x l) := by
  have ask {β : Type} (p : Prog (Query kem.CT) Query.Ans β) : Only (Fed c) (asks F p) := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ⟨trivial, ih⟩
  refine (fed_takes ..).bind fun z => ?_
  induction l generalizing z with
  | nil => trivial
  | cons k l ih =>
    refine Only.bind ?_ fun _ => (ih _).bind fun _ => trivial
    cases z (q.seat k)
    exacts [⟨h k, fun _ => trivial⟩, (ask _).bind fun _ => trivial]
end

/-! ## A request to sign -/
theorem lifted_request (F' : Prims E L kem.CT) (pk c t I l) :
    lifted F (requestedAt (F := F) pk c t I msg l) = lifted F (requestedAt (F := F') pk c t I msg l) := by
  have step (run x l) : lifted F (stepAt (F := F) run x l) = lifted F (stepAt (F := F') run x l) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [lifted] at ih; simp only [stepAt, lifted, via_bind, via_pure, ih]; rfl
  simp only [lifted] at step
  simp only [requestedAt, prepareAt, lifted, via_bind, via_map, via_pure, step]
theorem plays_sound {p : Player F α} (h : Sound w.log (coresOf w)) : Plays g p w fun r => Sound r.2.log (coresOf r.2) :=
  sure_of_leaves (Leaves.serve (B := fun w : Conf F => Sound w.log (coresOf w)) _ (fun x _ u => Sound.answer u x) p _ h)
theorem Changed.sound {d k κ a} (h : Changed C d k κ a w) : Sound w.log (coresOf w) := by
  refine (congrArg (Sound w.log) (funext fun s => congrArg (·.1.1) (congrFun h.state s))).mpr (sound_first (congrArg (·.1) h.stand.pub) fun e m => ?_)
  cases e with
  | corrupt i => exact ⟨i, rfl⟩
  | step => exact absurd rfl (List.countP_eq_zero.1 (Nat.le_zero.1 h.stand.short) _ m)
/-- The log after a request q to the signers P of committee c. -/
structure Requested (y : Given L kem) (D : Finset (Seat L)) (cmd : Orders L kem) (c : L.Place) (P : Finset Party)
    (q : Threshold.Request (types L kem.EK)) (w w' : Log (scheme F)) : Prop where
  (pub : w'.pub = y) (corrupt : ∀ i, w'.Corrupt i ↔ i ∈ D) (grows : w.events ⊆ w'.events)
  moves : ∀ i run h new aux, w'.Started i run (.reshare h new aux) → ∃ i run, cmd i run (.reshare h new aux)
  signs : ∀ i run q', w'.Started i run (.sign q') → q' = q ∧ i.1 = c ∧ i.2 ∈ P
  opened : ∃ view, ∀ j ∈ P, w'.Released view (c, j) q
theorem plays_request {C' key c name} {t : Task} {I P} (st : Stand y C D n cmd w z) (sound : Sound w.log (coresOf w)) (small : n ≤ 2 ^ 20)
    (late : ∀ i n x, cmd i n x → 3 ≤ n ∧ ∀ q, x ≠ .sign q) (h : Holder y C' key c name (now z w)) (pos : 0 < L.t c) (many : L.t c ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < L.n c ∧ (c, j) ∉ C ∧ (c, j) ∉ C' ∧ (c, j) ∉ D) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
    (pass : ∀ table streams, E.passes (E.eval table streams)) (sub : P ⊆ t.signers) :
    Plays g (lifted F (requestedAt (F := F) y.1.pk c t I msg P.toList)) w fun r =>
      Requested y D cmd c P (requestAt y.1.pk c t r.1.1.1 I msg) w.log r.2.log := by
  obtain ⟨f, -, -, held⟩ := h.shares
  have free (j n) (lt : n < 3) : Reshare.Control.Free (downLog (under F g) w.log) j n := fun x s =>
    (late _ _ _ (st.started _ _ _ (started_down.1 s))).1.not_gt lt
  have fr : Reshare.Control.Fresh (C := D) (down (under F g) w) c t (fun j => ⟨j, L.t c, L.n c, y.1, name, f (point j), 0⟩) name y.1 :=
    ⟨fun j m => Reshare.Control.holding_self (st.now (good j m).2.1 (good j m).2.2.2 ▸ held j (good j m).1 (good j m).2.2.1 :),
      fun _ _ => ⟨rfl, many, fun j m => (good j m).1⟩, fun _ _ => rfl, fun _ _ => rfl, fun j m => (good j m).2.2.2,
      fun _ _ => ⟨free _ 1 (by omega), free _ 2 (by omega)⟩, card_pos.1 (pos.trans_le many), fun _ _ => sound.seat _,
      fun _ _ => (sound.table _).trans (congrArg (·.1) st.pub)⟩
  have sh : Reshare.Control.Shape y D n (fun x => ∃ i r, cmd i r x) (down (under F g) w).log :=
    ⟨st.pub, (count_down ..).trans_le st.short, fun i => corrupt_down.trans (st.corrupt i), fun i r x s => ⟨i, r, st.started _ _ _ (started_down.1 s)⟩⟩
  rw [lifted_request (under F g)]
  refine Sure.mono (plays_lifted sound.seat (Sure.and (Sure.and (Reshare.Control.plays_requestedAt fr sh small (fun _ => pass ..) any has sub)
    Reshare.Control.requested_events) Reshare.Control.requested_grow)) fun r ⟨⟨⟨sh, _, view, v⟩, ev⟩, grow⟩ =>
      ⟨sh.pub, fun i => corrupt_down.symm.trans (sh.corrupt i), fun e m => mem_down.1 (grow (mem_down.2 m)), fun i run _ _ _ s => ?_,
        fun i run q ⟨_, _, s⟩ => ?_, view, fun j m => ?_⟩
  · rcases sh.started _ _ _ (started_down.2 s) with (u | u) | u
    · exact u
    all_goals cases u
  · rcases ev _ (step_down.2 s) with s | ⟨_, _, _, _, e, no⟩ | ⟨_, m, _, _, e⟩
    · exact ((late _ _ _ (st.started _ _ _ ⟨_, _, step_down.1 s⟩)).2 _ rfl).elim
    · cases e; exact (no _ rfl).elim
    · cases e; exact ⟨rfl, (mem_seatsOf.1 m).imp_right mem_toList.1⟩
  · obtain ⟨_, _, -, o⟩ := v j m
    obtain ⟨i, e, run, a, b⟩ := o.released
    exact ⟨i, e, run, started_down.1 a, noted_down.1 b⟩
/-- If all signers take part, the message counts as signed in their committee. -/
theorem Requested.trivial {w w' : Log (scheme F)} {c t rid I did} (h : Requested y D cmd c t.signers (requestAt y.1.pk c t rid I msg) w w')
    (many : L.t c ≤ #t.signers) (inside : ∀ j ∈ t.signers, j.val < L.n c) (all : ∀ j ∈ t.signers, did (c, j) (requestAt y.1.pk c t rid I msg)) :
    (model F).Trivial w' did true (holding w' c) msg 4 := by
  refine ⟨_, ⟨by rw [holding, h.pub]; rfl, rfl⟩, many.trans (card_le_card_of_injOn (Prod.mk c)
    (fun j m => mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, inside j m⟩, .inl (all j m)⟩)) fun _ _ _ _ e => congrArg Prod.snd e),
    fun i m _ => ?_, ?_⟩
  · obtain ⟨j, v, rfl⟩ := mem_image.1 m
    exact all j v
  · rintro - i - ⟨_, _, rfl, run, s, -⟩
    obtain ⟨-, a, b⟩ := h.signs _ _ _ s
    exact ⟨mem_image.2 ⟨_, b, Prod.ext a.symm rfl⟩, nofun⟩
/-- The input is no message of step W2. -/
def Unopened (x : Input' L kem) : Prop := ∀ o, x ≠ .inr (.inl (.openers o))
theorem unopened_tour (c name l z) : Only (Fed Unopened) (tour F y c name l z) := by
  induction l generalizing c name z with
  | nil => trivial
  | cons x l ih =>
    refine Only.bind ?_ fun _ => ih ..
    unfold moving
    iterate 7 refine Only.bind (fed_go fun _ => nofun) fun _ => ?_
    trivial
theorem unopened_request {pk c t I l} : Only (Fed Unopened) (lifted F (requestedAt (F := F) pk c t I msg l)) := by
  have step {n} {x : Seat L → Input' L kem} (l) (h : ∀ s, Unopened (x s)) : Only (Fed Unopened) (lifted F (stepAt (F := F) n x l)) := by
    induction l with
    | nil => trivial
    | cons s l ih =>
      simp only [lifted] at ih; simp only [stepAt, lifted, via_bind, via_pure]
      exact ⟨h s, fun _ => ih.bind fun _ => trivial⟩
  simp only [lifted] at step
  simp only [requestedAt, prepareAt, lifted, via_bind, via_map, via_pure]
  refine Only.bind ?_ fun _ => Only.bind (step _ fun _ => nofun) fun _ => trivial
  iterate 4 refine Only.bind (step _ fun _ => nofun) fun _ => ?_
  trivial
theorem counts : Counts := fun _ L _ F _ C c d _ l sized opened aligned path len few miss pass t I msg many good any has => by
  have run {g k κ a w P} (m : Matched k) (key : Keyed κ) (short : Short (d.moved κ)) (at' : Changed C d k κ a w) (sub : P ⊆ t.signers) :
      let y := ((d.moved κ).table, k.1)
      Plays g (do let _ ← toured F d l y; let _ ← lifted F (requestedAt (F := F) y.1.pk (stop l) t I msg P.toList); forger F y msg) w fun u =>
        u.1.1 = msg ∧ Verdict g κ.table.pk u.1 id ∧ Fit u.2.log ∧ Covered u.2.log (stop l) ∧ (∀ j ∈ t.signers, Holds u.2.log (stop l, j)) ∧
        ∃ w rid, Requested y (fallen C l) (Told y (Visits l) (stop l)) (stop l) P (requestAt y.1.pk (stop l) t rid I msg) w u.2.log :=
    Plays.bind (Sure.and (plays_toured at' sized m aligned short path len few) (plays_sound at'.sound)) fun _ ⟨⟨_, u⟩, sound⟩ =>
      (plays_request u.stand sound (by omega) (fun _ _ _ => told_late) u.holder (sized _).1 many (fun j v => have o := (good j v).2
        ⟨(good j v).1, fun x => o (mem_union_left _ x), fun x => o (mem_union_left _ x), o⟩) any has pass sub).bind fun _ q =>
        Sure.mono (plays_forger rfl ⟨_, key.opens⟩) fun _ ⟨a, e, v⟩ => ⟨a, v, e ▸ ⟨fit_of q.corrupt (fun _ => visited (.inl rfl) q.moves) few,
          covered_mono (q.pub.trans u.stand.pub.symm) q.grows (u.covered _ (visits_stop l)),
          fun j x => holds_mono q.grows (u.holds j (good j x).1 (good j x).2), _, _, q⟩⟩
  have late (test new) (le : ∀ l w m, (∀ {y} did, (∀ c q, did c q → Finished w y c q) → New w did m) → new l w m) : chance F _ test new (around F _ C c d
      fun y => do let _ ← toured F d l y; let _ ← lifted F (requestedAt (F := F) y.1.pk (stop l) t I msg t.signers.toList); forger F y msg) = passes _ c d := by
    refine Eq.trans (chance_sure _ C c d (fun _ => sure_rings opened) _ miss True _ fun _ _ _ _ _ m key short at' => Sure.mono (Sure.and
      (run m key short at' Subset.rfl) (plays_fed (c := Unopened) ((unopened_tour ..).bind fun _ => unopened_request.bind fun _ =>
        ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩) at'.inputs)) fun u ⟨⟨_, valid, fit, _⟩, fed⟩ _ =>
      valid.mono fun _ v => iff_true_intro ⟨fit, v, le _ _ _ fun did le r covered ⟨_, _, enough, _⟩ => ?_⟩) (if_pos trivial)
    obtain ⟨_, -, did, -⟩ := one_of (fit r covered) enough
    obtain ⟨-, _, _, _, -, -, e, -⟩ := le _ _ did
    exact fed _ _ _ _ _ e _ rfl
  refine ⟨Eq.trans (chance_sure _ C c d (fun _ => sure_rings opened) _ miss False _ fun _ _ _ _ _ m key short at' => ?_) (if_neg id),
    fun j v => And.left (always_won (fun _ => sure_rings opened) miss fun _ _ _ _ _ m key short at' => ?_) .opened,
    late _ _ fun _ _ _ u _ => u _ fun _ _ => id, fun _ => late _ _ fun _ _ _ u _ _ => u _ fun _ _ v => v.1⟩
  · refine Sure.mono (run m key short at' Subset.rfl) ?_
    rintro ⟨⟨_, _⟩, _⟩ ⟨rfl, -, -, covered, held, _, _, q⟩ _
    obtain ⟨view, all⟩ := q.opened
    exact verdict_all fun _ => iff_false_intro fun u => u.2.2 view _ covered
      (q.trivial many (fun j x => (good j x).1) fun j x => ⟨all j x, held j x⟩)
  · refine Sure.mono (run m key short at' (erase_subset j _)) ?_
    rintro _ ⟨-, valid, fit, -, -, _, _, q⟩
    refine ⟨fit, fresh_of fit fun _ _ _ _ _ _ s => ?_, valid⟩
    obtain ⟨rfl, -⟩ := q.signs _ _ _ s
    refine ⟨(stop l, j), mem_image.2 ⟨j, v, rfl⟩, (q.corrupt _).not.2 (good j v).2, fun _ ⟨_, e, _, s, _⟩ => ?_⟩
    cases e
    exact notMem_erase j _ (q.signs _ _ _ s).2.2
end Graupel.Reshare.Moves.Control
