import Graupel.Witness.Reuse.Count
import Graupel.Witness.Reuse.Twin
open Graupel.Control Graupel.Reuse
/-! # Graupel: without the test on the signer set, an honest run gives a forgery -/
noncomputable section
namespace Graupel.Misname
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Reuse
variable {E : Evaluator} {F : Primitives E} {T N n ρ : ℕ} {st : State E → ℕ → Input → Code E (Output × State E)}
  {C named : Finset Party} {g : (z : Oracle) → z.Ans} {pk : PK} {t : Task} {rid : Digest} {x : Bodies} {I : Finset Attempt}
  {msg : Bytes} {s : State E} {pub : Table} {cmd : Party → ℕ → Command types → Prop}

/-! ## The two steps -/
theorem agrees_lax : Reuse.Agrees (E := E) stepLax := fun _ _ y h => by
  cases y with
  | sign => exact (h _ _ _ _ rfl).elim
  | _ => rfl
variable (t rid) in
/-- The party holds no batch rid, or the batch of the task t. -/
def Only (s : State E) : Prop := s.batch rid = none ∨ ∃ view x kept, s.batch rid = some (.ready t view x kept)
theorem lax_sign (h : Only t rid s) : stepLax s ρ (.sign named rid I msg) = step s ρ (.sign t.signers rid I msg) := by
  rcases h with e | ⟨_, _, _, e⟩
  · unfold stepLax step
    cases s.run ρ <;> simp only [e]
  · simp only [stepLax, e]
theorem step_misnamed {keys} (h : Only t rid s) (ne : named ≠ t.signers) :
    Sure (Control.answers F g keys) (step s ρ (.sign named rid I msg)) (· = (.refused, s)) := by
  unfold step
  cases s.run ρ with
  | idle =>
    rcases h with e | ⟨_, _, _, e⟩ <;> simp only [e]
    · rfl
    · rw [if_neg fun u => ne u.1]; rfl
  | _ => rfl
theorem only_after (D : Dealt) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (ag : Reuse.Agrees st) :
    PlaysOf g (prepareOf F T N st t) (startOf F st C D) fun r => ∀ j ∈ t.signers, Only t r.1.1 (r.2.state j) :=
  Sure.mono (plays_batchOf D few many good ag) fun _ h j m =>
    h.elim (fun u => .inl ((u.1.2 j m).2.2 _)) fun ⟨_, _, _, _, _, u⟩ => .inr ⟨_, _, _, (u j m).1.batch⟩

/-! ## The honest coordinator -/
variable (F T N st) in
/-- A batch and one signing run. The result holds the replies to step W1 and the candidates. -/
def steps (pk : PK) (t : Task) (named : Finset Party) (I : Finset Attempt) (msg : Bytes) : PlayerOf F T N st (ByParty Output × ByAttempt Sig) := do
  let b ← prepareOf F T N st t
  let r ← openRun F T N st 1 pk t named b.1 b.2 I msg
  let σ ← closeRun F T N st 1 pk t r.2
  pure (r.1, σ)
theorem round_eq (run y l) : roundOf F T N step run y l = Control.round F T N run y l := by
  induction l with
  | nil => rfl
  | cons j l ih => unfold roundOf Control.round; rw [ih]; rfl
theorem prepare_eq : prepareOf F T N step t = prepare F T N t := by
  unfold prepareOf prepare; simp only [round_eq]; rfl
theorem close_eq (r) : closeRun F T N step 1 pk t r = lastRound F T N pk t r := by
  unfold closeRun lastRound; simp only [round_eq]; rfl
theorem first_eq : (prepareOf F T N step t >>= fun b => openRun F T N step 1 pk t t.signers b.1 b.2 I msg >>= fun r => pure r.2) =
    firstRounds F T N pk t I msg := by
  conv_lhs => simp only [openRun, LawfulMonad.bind_assoc, pure_bind]
  conv_rhs => simp only [firstRounds, requested, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  simp only [round_eq, prepare_eq, map_eq_pure_bind]
  rfl
theorem honest_eq : (steps F T N step pk t t.signers I msg >>= fun r => pure r.2) =
    (firstRounds F T N pk t I msg >>= lastRound F T N pk t : Player F T N _) := by
  refine Eq.trans ?_ (congrArg₂ (fun (p : PlayerOf F T N step Record) k => p >>= k) first_eq (funext close_eq))
  simp only [steps, LawfulMonad.bind_assoc, pure_bind, bind_pure]
/-- With no commitment of a signer in the bodies, no attempt is live. -/
theorem open_none {w j₀} (m₀ : j₀ ∈ t.signers) (h : ∀ a, (x a).2 j₀ = none) :
    PlaysOf g (openRun F T N st ρ pk t named rid x I msg) w fun r => ∀ a, r.1.2.picks a = none := by
  have any {α : Type} (p : PlayerOf F T N st α) w : PlaysOf g p w fun _ => True := sure_all _ fun _ => trivial
  unfold openRun
  refine (any ..).bind fun _ _ => (any ..).bind fun o _ => (any ..).bind fun _ _ => (playsOf_asks (sure_code (sure_each
    (P := fun _ y => y = none) fun a => ?_)) _).bind fun _ u => (any ..).bind fun _ _ => u.1
  split_ifs
  · refine Sure.next (v := none) (sure_map.2 ((sure_each (P := fun j y => j ∈ t.signers → y.isSome) fun j => ?_).mono
      fun y u => if_neg fun all => ?_)) rfl
    · split_ifs with m
      exacts [sure_map.2 (sure_all _ fun _ _ => rfl), fun u => (m u).elim]
    · have := congrArg Option.isSome (all j₀ m₀)
      rw [h, Option.isSome_map, u j₀ m₀] at this
      cases this
  · rfl
theorem close_none {w r} (h : ∀ a, r.picks a = none) : PlaysOf g (closeRun F T N st ρ pk t r) w fun z => ∀ a, z.1 a = none := by
  unfold closeRun
  refine PlaysOf.bind (P := fun _ => True) (sure_all _ fun _ => trivial) fun _ _ =>
    Sure.mono (playsOf_asks (sure_each (P := fun _ y => y = none) fun a => ?_) _) fun _ u => u.1
  rw [h]; rfl
variable (D : Dealt) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
include few many good
/-- In an honest run each signer answers, or no attempt is live. -/
theorem answered_or (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) : PlaysOf g (steps F T N step D.table.pk t t.signers I msg)
    (startOf F step C D) fun r => Answered t.signers r.1.1 ∨ ∀ a, r.1.2 a = none := by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  refine (plays_batchOf D few many good agrees_step).bind ?_
  rintro ⟨⟨rid, x⟩, w⟩ (⟨-, empty⟩ | ⟨sh, view, blocks, u, -, h⟩)
  · exact (open_none m₀ fun a => empty a j₀).bind fun _ u => (close_none u).bind fun _ v => .inr v
  refine (plays_open (Inv := fun _ => True) (P := Answered t.signers) (Sure.mono (round_allOf (cmd' := fun _ _ _ => True) sh
    (by omega) (fun j m => (good j m).2) (fun _ _ _ u => by cases u.1) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    fun j m => ⟨.sign t.signers rid I msg, by rw [(h j m).1.secrets]; exact if_pos rfl, step_sign (h j m).1.idle (h j m).1.batch
      ⟨any, fun b u => ((h j m).1.has b).2 (has b u)⟩ rfl rfl⟩) fun r v => ⟨trivial, fun j m => ?_⟩)
    fun _ _ _ => sure_all _ fun _ => trivial).bind fun _ u =>
    PlaysOf.bind (P := fun _ => True) (sure_all _ fun _ => trivial) fun _ _ => .inl u.2
  obtain ⟨_, e, q, -⟩ := v.2.1 j m
  exact ⟨_, _, _, e.trans (congrArg (some ·.1) q)⟩
omit few many good D in
/-- The commands of the adversary: the batch, and the request to the signers of the batch alone. -/
def Given (T N : ℕ) (named : Finset Party) (pk : PK) (t : Task) (I : Finset Attempt) (msg : Bytes) (i : Party) (r : ℕ) (c : Command types) : Prop :=
  Began t i r c ∨ i ∈ t.signers ∧ ∃ rid, c = .sign ⟨⟨pk, committee T N⟩, named, msg, .inr (rid, I)⟩
/-- The run in the variant is that of the honest coordinator in the real game. -/
theorem alike_steps : Reuse.Alike g (steps F T N step D.table.pk t t.signers I msg) (steps F T N stepLax D.table.pk t named I msg)
    (startOf F step C D) (startOf F stepLax C D) fun _ =>
      Level D.table C 1024 (Given T N t.signers D.table.pk t I msg) (Given T N named D.table.pk t I msg) := by
  have bad j m := (good j m).2
  refine Reuse.Alike.bind (L := fun b w w' => Level D.table C 640 (Began t) (Began t) w w' ∧ ∀ j ∈ t.signers, Only t b.1 (w.state j))
    (((alike_prepare agrees_step agrees_lax ⟨shape_startOf D, shape_startOf D, fun _ => rfl⟩ bad).sure
      (only_after D few many good agrees_step) (sure_all (P := fun _ => True) _ fun _ => trivial)).mono
      fun _ _ e => ⟨e.1.1, e.1.2, e.2.1⟩) fun b w w' h => Reuse.Alike.bind (L := fun _ => Level D.table C 896
      (Given T N t.signers D.table.pk t I msg) (Given T N named D.table.pk t I msg)) ?_ fun _ _ _ h => Reuse.Alike.bind
      ((alike_message agrees_step agrees_lax h (by omega) bad).bind fun _ _ _ h => alike_asks _ h) fun _ _ _ h => alike_pure h
  unfold openRun
  refine (alike_round (cmd₂ := Given T N t.signers D.table.pk t I msg) (cmd₂' := Given T N named D.table.pk t I msg) h.1 (by omega)
    bad (fun _ _ _ u => by cases u.1) (fun _ _ _ u => by cases u.1) (fun _ _ _ => .inl) (fun _ _ _ => .inl)
    (fun _ m _ e => .inr ⟨m, _, (Sum.inl.inj e).symm⟩) (fun _ m _ e => .inr ⟨m, _, (Sum.inl.inj e).symm⟩) fun j m => ?_).bind
    fun _ _ _ h => (alike_asks _ h).bind fun _ _ _ h => (alike_asks _ h).bind fun _ _ _ h => (alike_asks _ h).bind fun _ _ _ h =>
      (alike_message agrees_step agrees_lax h (by omega) bad).bind fun _ _ _ h => alike_pure h
  simp only [acts, input]
  split_ifs
  · exact congrArg (fun p => _ <$> Prog.via _ p) (lax_sign (h.2 j m))
  · rfl
omit few many good

/-! ## The claims -/
variable (g pk msg) in
def Valid (σ : Sig) : Prop := Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg σ) id
theorem sure_checks (σ : ByAttempt Sig) : Sure g (each 56 fun a => (σ a).elim (pure False)
    (accepts (fun x => call (Oracle.H x)) 55 pk msg)) fun ok => ∀ a, ok a ↔ ∃ s ∈ σ a, Valid g pk msg s :=
  sure_each (P := fun a (ok : Prop) => ok ↔ ∃ s ∈ σ a, Valid g pk msg s) fun a => by
    cases σ a with
    | none => exact ⟨False.elim, fun ⟨_, m, _⟩ => nomatch m⟩
    | some s => exact ⟨fun u => ⟨s, rfl, u⟩, fun ⟨_, m, u⟩ => by cases m; exact u⟩
theorem sure_first {σ : ByAttempt Sig} (h : ∃ a, ∃ s ∈ σ a, Valid g pk msg s) : Sure g (firstValid pk msg σ) (Valid g pk msg) := by
  refine sure_map.2 ((sure_checks σ).mono fun ok u => ?_)
  obtain ⟨a, v⟩ := h
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, List.mem_finRange a, decide_eq_true ((u a).2 v)⟩ :
    ((List.finRange 56).find? fun a => decide (ok a)).isSome)
  obtain ⟨s, m, v⟩ := (u b).1 (by simpa using List.find?_some e)
  rw [e, Option.bind_some, Option.mem_def.1 m]
  exact v
/-- A valid signature counts as a forgery if each request names an honest party that got no request. -/
theorem sure_wins_left {w : ConfOf F T N st} {σ : Sig} {j} (h : ShapeOf pub C n cmd w.log) (few : #C < T)
    (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux)) (honest : j ∉ C) (left : ∀ i run r, cmd i run (.sign r) → j ∈ r.signers ∧ i ≠ j)
    (ok : Valid g pub.pk msg σ) : Sure g ((modelOf F T N st).unreleased 4 ⟨⟨pub.pk, committee T N⟩, msg, σ⟩ w) id := by
  refine sure_map.2 (sure_map.2 (Sure.mono ok fun _ v => ⟨⟨v, .inl (h.pub ▸ rfl), fun k l => ?_⟩, fun y k l => ?_⟩))
  · rw [reach_eqOf h few no l]
    exact (card_le_card fun c m => not_not.1 ((honest_iffOf h ..).not.1 (mem_filter.1 m).2)).trans_lt few
  · rw [line_eqOf h no l]
    rintro ⟨r, -, enough, all, -⟩
    by_cases some : ∃ i run, cmd i run (.sign r)
    · obtain ⟨i, run, s⟩ := some
      obtain ⟨_, rfl, run, s, -⟩ := all j (left i run r s).1 ((honest_iffOf h ..).2 honest)
      exact (left _ run r (h.started _ _ _ s)).2 rfl
    · refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
      rcases (mem_filter.1 m).2 with ⟨i, -, run, s, -⟩ | bad
      exacts [(some ⟨i, run, h.started _ _ _ s⟩).elim, not_not.1 ((honest_iffOf h ..).not.1 bad)]
theorem misname_eq (j) : misname F T N st pk t j I msg = steps F T N st pk t (insert j t.signers) I msg >>= fun r =>
    (⟨⟨pk, committee T N⟩, msg, ·⟩) <$> asksOf F T N st (if Answered t.signers r.1 then firstValid pk msg r.2 else pure void) := by
  simp only [misname, steps, LawfulMonad.bind_assoc, pure_bind]
theorem forges : Forges := fun E F T N C t I msg few many good any has j out honest => by
  have real : delivery F T N C t I msg = (Env.random Oracle.dist).Pr (dealer F T N step C >>= fun d =>
      (steps F T N step d.1.table.pk t t.signers I msg >>= fun r => pure r.2).serve (modelOf F T N step).answer d.2 >>= fun z =>
        delivered F T N msg z.1 z.2) := by
    refine Eq.trans ?_ (congrArg _ (game_eq (st := step) (delivered F T N msg)
      fun pub => steps F T N step pub.pk t t.signers I msg >>= fun r => pure r.2))
    simp only [honest_eq, modelOf_step]
    rfl
  rw [real, forgeOf, Model.adv, game_eq _ fun pub => misname F T N stepLax pub.pk t j I msg]
  refine random_mono fun g => ?_
  refine (show Twin g (dealer F T N step C) (dealer F T N stepLax C) fun d d' => ∃ κ a K,
      d = (κ, startOf F step C (dealtBy F T N κ a K)) ∧ d' = (κ, startOf F stepLax C (dealtBy F T N κ a K)) from
    (twin_self _).bind fun κ _ e => e ▸ (twin_self _).bind fun a _ e => e ▸ (twin_self _).bind fun K _ e => e ▸
      twin_pure ⟨κ, a, K, rfl, rfl⟩) _ _ ?_
  rintro _ _ ⟨κ, a, K, rfl, rfl⟩
  dsimp only
  rw [misname_eq, serve_bindOf, serve_bindOf, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine ((alike_steps (named := insert j t.signers) (dealtBy F T N κ a K) few many good).sure
    (answered_or (dealtBy F T N κ a K) few many good any has) (sure_all (P := fun _ => True) _ fun _ => trivial)) _ _ ?_
  rintro ⟨⟨y, σ⟩, w⟩ ⟨_, w'⟩ ⟨⟨rfl, sh, sh', -⟩, answered, -⟩
  by_cases valid : ∃ a, ∃ s ∈ σ a, Valid g κ.table.pk msg s
  swap
  · refine (fixed_zero ?_).trans_le zero_le
    show Sure g (delivered F T N msg σ w) Not
    unfold delivered
    rw [show w.log.pub = κ.table from sh.pub]
    exact sure_map.2 ((sure_checks σ).mono fun _ u ⟨a, v⟩ => valid ⟨a, (u a).1 v⟩)
  have all : Answered t.signers y := answered.resolve_right fun none => by
    obtain ⟨a, _, m, -⟩ := valid
    cases (none a).symm.trans m
  refine (PMF.coe_le_one ..).trans_eq (fixed_one (sure_bind.2 (PlaysOf.map ?_))).symm
  dsimp only
  rw [if_pos all]
  refine Sure.mono (playsOf_asks (sure_first valid) w') ?_
  rintro ⟨_, _⟩ ⟨ok, rfl⟩
  refine sure_wins_left (j := j) sh' few ?_ honest ?_ ok
  · rintro _ _ _ _ _ (⟨-, e⟩ | ⟨-, _, e⟩) <;> cases e
  · rintro _ _ _ (⟨-, e⟩ | ⟨m, _, e⟩) <;> cases e
    exact ⟨mem_insert_self .., fun e => out (e ▸ m)⟩
theorem refused : Refused := fun E F T N C t I msg few many good _ _ j out moment => forge_void fun g D _ => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  refine (only_after D few many good agrees_step).bind fun b only => (plays_open (Inv := fun _ => True)
    (P := fun y => y j₀ = none ∨ y j₀ = some .refused) (Sure.mono (round_keepsOf (Inv := fun _ s => Only t b.1.1 s)
      (Out := fun _ o => o = none ∨ o = some .refused) _ _ (fun _ s y c e => ?_) (fun _ => .inl rfl) fun _ => .inr rfl)
      fun _ k => ⟨trivial, k.2 j₀ (mem_toList.2 m₀) (only j₀ m₀)⟩) fun _ _ _ => sure_all _ fun _ => trivial).bind fun r u =>
    PlaysOf.bind (P := fun _ => True) (sure_all _ fun _ => trivial) fun z _ => PlaysOf.map ?_
  · simp only [input] at e
    split_ifs at e
    cases e
    exact (step_misnamed c fun e => out (e ▸ mem_insert_self ..)).mono fun _ v => v ▸ ⟨c, .inr rfl⟩
  · rw [if_neg fun all => by obtain ⟨_, _, _, e⟩ := all j₀ m₀; rcases u.2 with n | n <;> cases n.symm.trans e]
    exact Sure.mono (playsOf_asks (p := pure void) (P := (· = void)) rfl z.2) fun _ e => e.1
theorem claims : Claims := ⟨forges, refused, short⟩
end Graupel.Misname
