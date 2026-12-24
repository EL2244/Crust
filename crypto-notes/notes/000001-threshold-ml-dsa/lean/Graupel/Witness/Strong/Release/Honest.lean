import Graupel.Witness.Strong.Release.Each
/-! # Graupel: a lucky honest run ends with a valid signature that is excused -/
noncomputable section
namespace Graupel.Control.Trace
open Classical Finset Function Common Common.Threshold Graupel.Live
open Graupel.Mirror (openVal)
open Graupel.Release (Released)
open Graupel.Release.Marks (Mark Excused ReleasedOn)
open Graupel.Release.Marks.Up (pointVal spot mem_points)
open Graupel.OneMore.Up (Fine)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {t : Task} {I : Finset Attempt} {msg : Bytes}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

/-! ## The first rounds -/
theorem point_eq {A μ S rid} {x : Bodies} {o : Attempt → ByParty Opener} {a y}
    (fit : ∀ j ∈ S, (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1) {w}
    (e : w = (x a).1 - ∑ j ∈ S, (streamsOf S (fun j o => g (.wCommit rid a j o)) (o a) j).getD 0)
    (u : offsetOf g A μ w = some y) : pointVal g A μ S rid x o a = some (μ ++ w1Encode (highPart A w y.1)) := by
  have opened : openVal S (fun j o => g (.wCommit rid a j o)) (x a).2 (o a) =
      some (streamsOf S (fun j o => g (.wCommit rid a j o)) (o a)) := by
    unfold openVal
    rw [if_pos fun j m => by simp [m, fit j m]]
    exact congrArg some (funext fun j => by by_cases m : j ∈ S <;> simp [streamsOf, m])
  obtain ⟨j, first, rfl⟩ := Option.map_eq_some_iff.1 u
  rw [pointVal, opened, Option.bind_some, ← e]
  exact congrArg (Option.map _) first
variable (F T N C g t I msg) in
/-- The log shows steps W1 and W2 of all signers, on the bodies x and the openers o, and these give the coordinator's picks. -/
def Shows (D : Dealt) (r : Record) (w : Conf F T N) : Prop := Filed w ∧ ∃ view x o,
  Shape D.table C 896 (Asked T N D.table.pk t r.rid I msg t.signers) w.log ∧
  (∀ a, ∀ y ∈ r.picks a, pointVal g D.table.A (digestOf g D.table.pk msg) t.signers r.rid x o a =
    some (digestOf g D.table.pk msg ++ w1Encode (highPart D.table.A y.1 y.2.1))) ∧
  ∀ j ∈ t.signers, bodiesOf F T N w.log j r.rid = some x ∧ w.log.Started j 1 (.sign (request T N D.table.pk t r.rid I msg)) ∧
    w.log.Noted j 1 (.release view) ∧
    ∃ z, Event.step (S := scheme F T N) j 1 (.inr (Input.openers o)) (Output.valueShares z) [] ∈ w.log.events
variable (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include few many good any has in
theorem plays_shows (D : Dealt) : Plays g (firstRounds F T N D.table.pk t I msg) (D.start F C) fun r =>
    (∃ view kept, Told F T N g (C := C) D t I msg r.1 r.2 view kept) → Shows F T N C g t I msg D r.1 r.2 := by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have r {run x} (h : ∀ j o n, Placed (F := F) (T := T) (N := N) t.signers (.step j run x o n) := by exact fun _ _ _ => trivial) :
      Causing (Placed t.signers) (round F T N run x t.signers.toList) := within_round _ fun j _ => h j
  have placed : Causing (Placed t.signers) (requested F T N D.table.pk t I msg t.signers.toList) := by
    unfold requested prepare
    refine LastMessage.Does.then ?_ fun _ => LastMessage.Does.over (within_round _ fun _ _ _ _ => rfl) fun _ => trivial
    refine .then ?_ fun _ => .then ?_ fun _ => .then ?_ fun _ => .then ?_ fun _ => trivial <;> exact r
  unfold firstRounds
  refine Plays.bind (((plays_request D few many good any has).and (plays_filed _ _ (filed_start D))).and
    (plays_within placed _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)) ?_
  rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨⟨failed | ⟨sh, no, view, blocks, u, -, h⟩, filed, -⟩, placed⟩
  · refine (plays_asks (sure_all (P := fun _ => True) _ fun _ => trivial) _).bind ?_
    rintro ⟨o, _⟩ ⟨-, rfl⟩
    refine (plays_asks (sure_all (P := fun _ => True) _ fun _ => trivial) _).bind ?_
    rintro ⟨μ, _⟩ ⟨-, rfl⟩
    refine (plays_asks (sure_all (P := fun _ => True) _ fun _ => trivial) _).bind ?_
    rintro ⟨c, _⟩ ⟨-, rfl⟩
    exact Plays.bind (round_stuck (.inr rfl) (fun _ _ e => by cases Option.some.inj e) _ _) fun v stuck ⟨_, _, told⟩ =>
      nomatch (told.run j₀ m₀).symm.trans (stuck j₀ (failed.2 j₀ m₀)).2.1
  dsimp only at sh no h filed placed ⊢
  obtain ⟨k, ek⟩ : ∃ k : Party → ByAttempt (Kept E),
    k = fun j a => if a ∈ I then (made F T N g D t rid blocks u j a).map (·.1) else none := ⟨_, rfl⟩
  have h j (m : j ∈ t.signers) : Opened F T N g D t I msg rid view x j (k j) (r j) w := by rw [ek]; exact h j m
  refine (plays_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmask D no h j a)) w).bind ?_
  rintro ⟨o, _⟩ ⟨eo, rfl⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o a j = none := (congrFun₂ eo a j).trans (if_neg m)
  have fit a (u : a ∈ I) j (m : j ∈ t.signers) : (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (((h j m).has a).2 u)
    rw [ho a j m, e]; exact (h j m).fit a v e
  clear eo
  refine (plays_asks (sure_code (sure_digest ..)) _).bind ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y : Attempt → Rounded, y = fun a =>
    (x a).1 - ∑ j ∈ t.signers, (streamsOf t.signers (fun j o => g (.wCommit rid a j o)) (o a) j).getD 0 := ⟨_, rfl⟩
  refine (plays_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
    (offsetOf g D.table.A (digestOf g D.table.pk msg) (y a)).map (y a, ·) else none) fun a => ?_)) _).bind ?_
  · split_ifs with u
    · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a u)) ?_
      rw [ey]
      dsimp only
      rw [show D.table.pk.A = D.table.A from rfl]
      with_reducible exact Sure.image (sure_offset ..)
    · rfl
  rintro ⟨c, w⟩ ⟨ec, rfl⟩
  dsimp only at ec ⊢
  refine Plays.bind ((round_message (y := .openers o) sh (by omega) (fun j m => (good j m).2) fun j m => ⟨_, rfl, step_values (h j m).run (h j m).alive
    (fun a => ⟨fun i => ?_, fun v e => ?_⟩) fun a u => fit a (((h j m).has a).1 u)⟩).and (plays_filed _ _ filed)) ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, (h i n).has, (h j m).has, n]
    · simp [ho' a i n, n]
  · rw [(h j m).secrets]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r', w'⟩ ⟨⟨sh', yes, -, grows⟩, filed', keep⟩ -
  refine ⟨filed', view, x, o, sh', fun a p e => ?_, fun j m => ?_⟩
  · rw [ec] at e
    dsimp only at e
    split_ifs at e with n
    swap; · cases e
    obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.1 e
    exact point_eq (fit a n) (congrFun ey a) found
  · obtain ⟨_, rfl, run, ⟨_, _, s⟩, _, _, _, n, n'⟩ := (h j m).released
    obtain rfl : run = 1 := placed _ s
    obtain ⟨_, -, e, ev⟩ := yes _ m
    obtain rfl := (Prod.mk.inj e).1
    exact ⟨keep _ _ _ (filed.opened _ _ _ _ _ _ _ _ (h _ m).run), ⟨_, _, grows s⟩, ⟨_, _, _, grows n, n'⟩, _, ev⟩

/-! ## The last round -/
/-- The point of the signature that honest shares give is that of the pick. -/
theorem scene_high {s : Scene E} {ct shares} (h : s.Formed F T N) (k : s.Sound T N C)
    (key : s.κ.table.t = _root_.Common.image s.κ.table.A s.κ.s) (right : s.v' = s.value) (acc : s.Accepted) (quiet : s.Quiet F)
    (fits : s.Fits F) (pick : offsetOf g s.κ.table.A (digestOf g s.κ.table.pk msg) s.w = some (s.k, ct, s.c))
    (sent : ∀ j ∈ s.S, (shares j).1 = s.lockShare F j ∧ (shares j).2 = s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j))) :
    spot g s.κ.table.pk msg (combined g s.κ.table.pk s.S s.rid s.a (s.w, s.k, ct, s.c) shares) =
      digestOf g s.κ.table.pk msg ++ w1Encode (highPart s.κ.table.A s.w s.k) := by
  obtain ⟨-, -, ball⟩ := offsetOf_spec pick
  have lock : ∑ i ∈ s.S, (shares i).1 = ∑ i ∈ s.S, s.lockShare F i := sum_congr rfl fun j m => (sent j m).1
  have sum : ∑ j ∈ s.S, ((shares j).2 - if j ∈ s.S then
      g (.zMask s.rid s.a j (Live.decodeString s.S j (∑ i ∈ s.S, (shares i).1))) else 0) = ∑ j ∈ s.S, s.responseShare F j :=
    sum_congr rfl fun j m => by rw [if_pos m, lock, lock_decodes h k quiet right acc j m, (sent j m).2, add_sub_cancel_right]
  refine congrArg (fun v => digestOf g s.κ.table.pk msg ++ w1Encode v) ?_
  delta combined Proof.Hops.Core.highOf
  dsimp only
  rw [sum, response_decodes h k quiet, ← ball]
  exact hint_recovers h key (pads_cancel h ..) fits
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {r : Record} {w : Conf F T N} {view kept}
include few many good in
theorem plays_signed (h : Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (most : N ≤ 128)
    (exact : Proof.Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : E.Alike)
    (key : κ.table.t = _root_.Common.image κ.table.A κ.s) {a} (luck : Lucky F g κ t r w a) {cmd}
    (sh : Shape κ.table C 896 cmd w.log) : Plays g (lastRound F T N κ.table.pk t r) w fun z => Shape κ.table C 1024 cmd z.2.log ∧
      w.log.events ⊆ z.2.log.events ∧ (∀ j ∈ t.signers, ∃ y, Event.step (S := scheme F T N) j 1 (.inr (Input.values r.values))
        (Output.responseShares y) [] ∈ z.2.log.events) ∧ (r.values a).isSome ∧ ∃ y ∈ r.picks a, ∃ s ∈ z.1 a,
      Fine (fun y => g (.H y)) κ.table.pk msg s ∧
        spot g κ.table.pk msg s = digestOf g κ.table.pk msg ++ w1Encode (highPart κ.table.A y.1 y.2.1) := by
  obtain ⟨y, pick, v', value, k, α, view', live, acc, quiet, fits⟩ := luck
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have told j (m : j ∈ t.signers) : view' = view ∧ kept j a = some (k j) := by
    obtain ⟨l, run, e⟩ := (live j m).2
    obtain ⟨-, -, ev, el⟩ := Run.told.inj (run.symm.trans (h.run j m))
    rw [el] at e
    dsimp only at e
    rw [show r.picks a = some y from pick] at e
    refine ⟨ev, ?_⟩
    cases u : kept j a with
    | none => rw [u] at e; cases e
    | some v => rw [u] at e; exact congrArg some (congrArg Prod.fst (Option.some.inj e))
  obtain rfl := (told j₀ m₀).1
  obtain ⟨formed, p, found, values⟩ := h.scene (v' := v') (α := α) many good pick fun j m => ⟨(told j m).2, (live j m).1⟩
  have passes : E.passes (E.eval κ.table α) := by
    obtain ⟨b, u, ok, -, made, -⟩ := h.made a (by_contra fun n => by rw [h.out a n] at pick; cases pick)
    have : b = E.eval κ.table α := (congrArg Kept.block (Option.some.inj ((made j₀ m₀).symm.trans (told j₀ m₀).2))).trans (live j₀ m₀).1
    exact this ▸ ok
  have sound : (sceneOf F g κ t r w a y v' k α view').Sound T N C := ⟨few, most, exact, passes, (offsetOf_spec found).1, alike⟩
  have right : v' = (sceneOf F g κ t r w a y v' k α view').value :=
    (Option.some.inj (value.symm.trans (values alike.value))).trans (value_decodes formed sound quiet)
  unfold lastRound
  refine (round_message sh (by omega) (fun j m => (good j m).2) fun j m => ⟨_, rfl, step_responses (h.run j m) (h.alive j m)
    fun b => ?_⟩).bind ?_
  · rw [h.values b]
    by_cases n : b ∈ I
    · obtain ⟨_, _, -, -, made, -⟩ := h.made b n
      dsimp only
      rw [made j m]; cases r.picks b <;> simp
    · simp [h.out b n]
  rintro ⟨z, w'⟩ ⟨sh', yes, -, grows⟩
  refine Sure.mono (plays_asks (sure_each_eq (v := fun b => (r.picks b).map fun c =>
    combined g κ.table.pk t.signers r.rid b c fun j => (responsesIn (z j) b).getD 0) fun b => ?_) w') ?_
  · cases r.picks b
    exacts [rfl, Sure.image (sure_combine ..)]
  rintro ⟨σ, _⟩ ⟨rfl, rfl⟩
  dsimp only at sh' yes grows ⊢
  have sent j (m : j ∈ t.signers) : let s := sceneOf F g κ t r w a y v' k α view'; let x := (responsesIn (z j) a).getD 0
      x.1 = s.lockShare F j ∧ x.2 = s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j)) := by
    obtain ⟨_, e', e, -⟩ := yes j m
    have table : ((sceneOf F g κ t r w a y v' k α view').p j).table = κ.table := by rw [p j m]; rfl
    have id : ((sceneOf F g κ t r w a y v' k α view').p j).id = j := by rw [p j m]; rfl
    have := responseOf_eq (F := F) (g := g) (ct := y.2.2.1) table id (live j m).1 alike rfl
    rw [show z j = _ from e', show _ = _ from e]
    dsimp only [responsesIn]
    rw [(told j m).2, show r.picks a = some y from pick, show r.values a = some v' from value]
    exact this
  have ok := fine_of w (scene_accepted (shares := fun j => (responsesIn (z j) a).getD 0) formed sound key right acc quiet fits found sent)
  have same := scene_high (shares := fun j => (responsesIn (z j) a).getD 0) formed sound key right acc quiet fits found sent
  refine ⟨sh', grows, fun j m => ?_, Option.isSome_of_mem value, y, pick, _, ?_, ok, same⟩
  · obtain ⟨o, -, e, ev⟩ := yes j m
    rw [show o = _ from e] at ev
    exact ⟨_, ev⟩
  · rw [show r.picks a = some y from pick, Option.map_some]
    exact Option.mem_some_self _
variable (F T N C t I msg) in
/-- The dealer and the first rounds, with the record. -/
def openingMarked : Prog Oracle Oracle.Ans (Keys × Record × Conf F T N × List Mark) := do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  (κ, ·) <$> (firstRounds F T N κ.table.pk t I msg).serve host ((dealtBy F T N κ a K).start F C, [])
include few many good any has in
/-- After a lucky attempt, the attempt is released, and the candidate lies at the least signer's pick. -/
theorem sure_excused (most : N ≤ 128) (alike : E.Alike) : Sure g (openingMarked F T N C t I msg) fun y =>
    (∃ a, Lucky F g y.1 t y.2.1 y.2.2.1 a) → Proof.Two.Up.Setup.Exact (setup E T N C) y.1.below →
      Sure g ((lastRound F T N y.1.table.pk t y.2.1).serve host y.2.2 >>= fun z => validExcused F T N msg z.2.2 z.1 z.2.1) id := by
  obtain ⟨j₀, m₀, least⟩ := exists_min_image t.signers id (card_pos.1 (by omega))
  refine sure_key.bind fun κ key a₀ _ K _ => sure_map.2 ?_
  let D := dealtBy F T N κ a₀ K
  refine Sure.mono ((noted_up (l := []) (Plays.lift ((plays_first (msg := msg) D few many good any has).and
    (plays_shows few many good any has D)) .start)).and (Whole.serve _ _ (.start D))) ?_
  rintro ⟨r, w, l⟩ ⟨⟨⟨h, shows⟩, held, -⟩, whole⟩ ⟨a, luck⟩ exact
  dsimp only at h shows held whole luck exact ⊢
  rcases h with failed | ⟨view', kept, told⟩
  · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
    obtain ⟨_, run, -⟩ := (live j₀ m₀).2
    cases run.symm.trans (failed.2 j₀ m₀).2.1
  obtain ⟨filed, view, x, o, sh, at', first⟩ := shows ⟨_, _, told⟩
  have marks : Noted g (lastRound F T N κ.table.pk t r) w (l.map (·.1)) fun r =>
      ∃ z : Context × Context, z.1.attempt = a ∧ ∀ j ∈ t.signers, (j, 1, z) ∈ r.2.2 :=
    Noted.bind ((noted_at told held few most many good exact alike luck).and
      (Plays.lift (P := fun _ => True) (sure_all _ fun _ => trivial) held)) fun _ ⟨got, _, kept, _⟩ =>
      Sure.mono (Plays.lift (P := fun _ => True) (sure_all _ fun _ => trivial) kept) fun _ u =>
        got.imp fun _ v => ⟨v.1, fun j m => u.2.2 (v.2 j m)⟩
  refine Sure.bind (((lift ((plays_signed few many good told most exact alike key luck sh).and (plays_filed _ w filed)) l).and
    (noted_up marks)).and (Whole.serve _ _ whole)) ?_
  rintro ⟨σ, w', l'⟩ ⟨⟨⟨⟨sh', grows, third, live, y, pick, s, hs, fine, same⟩, -, keep⟩, z, att, got⟩, whole⟩
  have did j (m : j ∈ t.signers) : Released F T N (l'.map (·.1)) w'.log (view, o, r.values) z j
      (request T N κ.table.pk t r.rid I msg) := by
    obtain ⟨-, ⟨_, _, s⟩, ⟨_, _, _, n, n'⟩, _, second⟩ := first j m
    obtain ⟨_, last⟩ := third j m
    exact ⟨⟨⟨a, live⟩, 1, _, _, ⟨_, _, grows s⟩, ⟨_, _, _, grows n, n'⟩, grows second, last⟩, 1, ⟨_, _, grows s⟩, got j m⟩
  have free : ReleasedOn F T N l' w'.log (request T N κ.table.pk t r.rid I msg) o a := ⟨view, r.values, z, att,
    many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩), fun i n _ => did i n⟩
  have inside : spot g κ.table.pk msg s ∈ Release.Marks.Up.pickedVal F T N g w'.log msg l' ⟨κ.table.pk, committee T N⟩ := by
    obtain ⟨bodies, ⟨_, _, began⟩, -, _, second⟩ := first j₀ m₀
    obtain ⟨⟨_, -, -, named⟩, -⟩ := whole
    refine mem_points named.once ⟨_, _, grows began⟩ rfl (grows second) (keep _ _ _ bodies)
      ⟨rfl, rfl, free, ⟨m₀, (honest_iff sh' ..).2 (good j₀ m₀).2⟩, fun j u => least j u.1⟩ ?_
    rw [sh'.pub, same]
    exact at' a y pick
  have excused : Excused F T N l' w'.log ⟨κ.table.pk, committee T N⟩ msg s.ct := fine.1.2.symm ▸ excused_of whole inside
  have safe := protects sh' few (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u)
  refine sure_map.2 ((sure_each (P := fun b (ok : Prop) => b = a → ok) fun b => ?_).mono fun ok u => ⟨a, u a rfl⟩)
  by_cases e : b = a
  swap; · exact sure_all _ fun _ u => (e u).elim
  subst e
  dsimp only at hs ⊢
  rw [show σ b = some s from hs, Option.elim_some, sh'.pub]
  refine (sure_valid ..).next ((sure_point _).next ((sure_list _).next (Sure.bind (P := Not) (sure_bind.2 ((sure_valid ..).next
    (sure_bind.2 (sure_skip fun _ => sure_skip fun _ u => u.elim (·.2 excused) (·.2.2.2 rfl))))) fun _ no _ =>
      ⟨⟨fine, safe⟩, ?_, ?_, no⟩)))
  · rintro ⟨-, ⟨_, m, -, off⟩ | ⟨_, a, _, b, -, -, ne, -⟩⟩
    · cases List.mem_singleton.1 m; exact off inside
    · exact ne ((List.mem_singleton.1 a).trans (List.mem_singleton.1 b).symm)
  · rintro ⟨-, -, -, ⟨_, m, off⟩ | none | two⟩
    exacts [off (List.mem_singleton.1 m ▸ excused), let ⟨x, m, _⟩ := excused; Set.notMem_empty x (released_none.1 none ▸ m),
      two (List.nodup_singleton _)]

/-! ## The claims -/
theorem honestLoses : HonestLoses := fun E F T N C t I msg few many good any has ε most pos right alike => by
  have room : T ≤ N := many.trans ((card_le_card_of_injOn (t := range N) (·.val) (fun j m => mem_coe.2 (mem_range.2 (good j m).1))
    fun _ _ _ _ e => Fin.ext e).trans_eq (card_range N))
  let bad (κ : Keys) : Prop := ¬ Proof.Two.Up.Setup.Exact (setup E T N C) κ.below
  have drop (p : Player F T N Record) (w) : p.serve (model F T N).answer w = (fun r => (r.1, r.2.1)) <$> p.serve host (w, []) :=
    (onto (H := (model F T N).answer) Prod.fst (fun _ _ => (Proof.Text.map_twice ..).trans (id_map _)) p (w, [])).symm
  have a : luck F T N C t I msg = (Env.random Oracle.dist).Pr (openingMarked F T N C t I msg >>= fun y =>
      (fun ok => ∃ a, ok a) <$> each 56 (lucky F T N y.1 t y.2.1 y.2.2.1)) := by
    rw [luck_eq]
    simp only [Live.opening, openingMarked, drop, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  have b : honestExcused F T N C t I msg = (Env.random Oracle.dist).Pr (openingMarked F T N C t I msg >>= fun y =>
      (lastRound F T N y.1.table.pk t y.2.1).serve host y.2.2 >>= fun z => validExcused F T N msg z.2.2 z.1 z.2.1) := by
    simp only [honestExcused, Release.Marks.success, Release.Marks.play,
      show (scheme F T N).setup = (fun d => (d.1, d.2, ())) <$> deal F T N from rfl,
      deal, openingMarked, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
    exact congrArg _ ((LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ =>
      (LawfulMonad.bind_assoc ..).trans (bind_congr fun a => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => (pure_bind ..).trans
        ((congrArg (· >>= _) (Law.serve_bind ..)).trans (LawfulMonad.bind_assoc ..)))))))
  have one : luck F T N C t I msg ≤ honestExcused F T N C t I msg +
      (Env.random Oracle.dist).Pr (openingMarked F T N C t I msg >>= fun y => pure (bad y.1)) := by
    rw [a, b]
    refine random_le _ fun g => fixed_le ((sure_excused few many good any has most alike).mono fun ⟨κ, r, w, l⟩ h => ?_)
    by_cases luck : ∃ a, Lucky F g κ t r w a
    swap
    · rw [fixed_zero ((sure_some κ r w).mono fun _ u v => luck (u.1 v))]; exact zero_le
    refine (PMF.coe_le_one ..).trans ?_
    by_cases exact : bad κ
    · rw [fixed_one (p := pure (bad κ)) exact]; exact le_add_self
    · rw [fixed_one (h luck (not_not.1 exact))]; exact le_self_add
  have two : (Env.random Oracle.dist).Pr (openingMarked F T N C t I msg >>= fun y => pure (bad y.1)) ≤
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) := by
    rw [openingMarked, LawfulMonad.bind_assoc]
    exact goal_le fun g => sure_all _ fun κ => (Classical.em (bad κ)).symm.imp
      (fun e => sure_bind.2 fun _ _ _ _ => sure_map.2 (sure_all _ fun _ => e)) id
  have three : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) ≤ ε + 2 ^ (-193 : ℝ) := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _)) (inexact_le room most few pos right)
  linarith
set_option exponentiation.threshold 1000 in
theorem honestLosesOften : HonestLosesOften := by
  obtain ⟨E, all, right, alike⟩ := Luck.Every.everyBlock
  refine ⟨E, right, alike, fun hash T N C t I msg few many most good any has =>
    (Luck.some_luck all right hash T N C t I msg few many most good any has).imp fun prf h => ?_⟩
  have := honestLoses E ⟨hash, prf⟩ T N C t I msg few many good any has _ most (by positivity) right alike
  have small {e : ℝ} (h : e ≤ -40) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 40 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have a := small (e := -990) (by norm_num); have b := small (e := -193) (by norm_num)
  norm_num at a b h this ⊢
  linarith
end Graupel.Control.Trace
namespace Graupel.Control
theorem honestLoses : HonestLoses := Trace.honestLoses
theorem honestLosesOften : HonestLosesOften := Trace.honestLosesOften
end Graupel.Control
