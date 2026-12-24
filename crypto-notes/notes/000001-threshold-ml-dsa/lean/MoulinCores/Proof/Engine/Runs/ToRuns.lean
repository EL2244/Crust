import SeedEngine.Proof.Game.MendFew
import MoulinCores.Proof.Engine.Runs.Ports
import MoulinCores.Proof.Engine.Runs.Entries
import Common.Tools.StatDistBind

/-! # From messages to the functionality -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog

namespace Swap
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
  {ν : Vec 5 Short → PMF Pair} {Y : Type} {μ : PMF (Key × Y)}
variable (F C C') in
/-- The two sides of the functionality, with no entry handed in. -/
def barePorts : Ports F C C' (F.setting C C').Both (Both.Ans _) (F.setting C C').Adv (F.Dg × ℕ) (Adv.Ans _) :=
  { F.runPorts C C' with pass z := call (R := Both.Ans _) (Sum.inr z) }

theorem serve_acts {α : Type} (key : Key) (x : (F.setting C C').Acts α) (h : F.Home C C') :
    (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z))).serve
      (hosting ν N (barePorts F C C') key) h = (·, h) <$> port (acts x) := by
  rw [port, acts, via_via]
  exact serve_quiet (fun z s => by rw [serve_call]; rfl) x h

theorem serve_acts' {α σ : Type} (key : Key) (x : (F.setting C C').Acts (α × σ)) (h : F.Home C C') :
    (fun r => ((r.1, h), r.2)) <$> port (acts x) = (fun r => ((r.1.1, r.2), r.1.2)) <$>
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z))).serve
        (hosting ν N (barePorts F C C') key) h := by rw [serve_acts, Functor.map_map]

theorem mail_bridge : Bridge (Enters.bare X.profile X.matching) (F.mailPorts C C') (barePorts F C C')
    fun j x y s => (fun o => ((y.1, o.1), o.2)) <$> acts (simulator X.profile X.matching (.started j y.2 x y.1) s) where
  store _ _ _ _ := serve_call ..
  draw _ _ := serve_call ..
  result _ _ _ := serve_call ..
  start j x w s := (serve_call ..).trans <| by
    simp only [Enters.bare, front]
    refine congrArg _ (funext fun a => ?_)
    obtain _ | ⟨rid, n⟩ := a
    · rfl
    · simp only [Option.elim, Functor.map_map]

/-- The game below the simulator is the game on the functionality. -/
theorem play_bare (P : Y → F.MailPlayer C C' (Bytes × Sig)) : Prod.fst <$> (playOn ν N μ (F.mailPorts C C') P).serve (Enters.bare X.profile X.matching)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩ =
      playOn ν N μ (barePorts F C C') fun w => through X (P w) := by
  refine play_serve N _ ?_ P
  have W := mail_bridge X
  have mail (key : Key) (z : F.Mail C C') (h s) : (hosting ν N (F.mailPorts C C') key (.inr (.engine z)) h).serve
      (lift (lift (Enters.bare X.profile X.matching))) s = (fun r => ((r.1, h), r.2)) <$> port (Enters.bare X.profile X.matching z.call s) := by
    show Prog.serve _ (_ <$> _) _ = _
    rw [serve_map, serve_port]
    exact congrArg _ (congrArg _ (serve_call ..))
  rintro key (z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z) h s
  · simp only [hosting, serve_map, serve_hashed, serve_call, Functor.map_map]
  · exact (turn_hash N (E := F.mailPorts C C') (E' := barePorts F C C') key h s z).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_key N W key h s a b).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_draw N W key h s j).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · refine (turn_start N W key h s ν j x).trans ?_
    simp only [serve_seq, serve_call, map_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨_ | ⟨rid, n⟩, h'⟩ := r
    · rfl
    · simp only [Option.elim, serve_map, serve_acts, port_map, Functor.map_map]
  · exact (turn_collect N W key h s j n).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · rfl
  · exact (turn_late N (E := F.mailPorts C C') (E' := barePorts F C C') key h s x m).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · rw [mail]
    cases z with
    | hash z => rfl
    | fix | join | reply | verdict => exact serve_acts' N key _ h

/-- Each entry is handed in at its call. -/
theorem play_passing (P : Y → F.RunPlayer C C' (Bytes × Sig)) :
    (playOn ν N μ (barePorts F C C') P).via (Enters.passing fun _ => ()) = playOn ν N μ (F.runPorts C C') P := by
  have W : Bridge (fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') (fun _ => ()) c) (barePorts F C C') (F.runPorts C C')
      fun _ _ y s => pure (y, s) :=
    ⟨fun _ _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call .., fun j x w s => (serve_call ..).trans <| by
      refine congrArg _ (funext fun a => ?_); cases a <;> rfl⟩
  have := play_serve N (ν := ν) (μ := μ) (b := fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') (fun _ => ()) c) (E := barePorts F C C')
    (E' := F.runPorts C C') () (t := fun c s => (·, s) <$> call c) ?_ P
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  intro key c h s
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  · simp only [hosting, serve_map, serve_hashed, Functor.map_map]
  · exact turn_hash N (E := barePorts F C C') (E' := F.runPorts C C') key h s z
  · exact turn_key N W key h s a b
  · exact turn_draw N W key h s j
  · refine (turn_start N W key h s ν j x).trans ((congrArg _ (funext fun r => ?_)).trans (bind_pure_comp ..))
    obtain ⟨_ | y, h'⟩ := r <;> rfl
  · exact turn_collect N W key h s j n
  · rfl
  · exact turn_late N (E := barePorts F C C') (E' := F.runPorts C C') key h s x m
  · cases z <;> rfl

theorem ideal_eq (P : Y → F.MailPlayer C C' (Bytes × Sig)) : (ideal X.profile X.matching).Pr (playOn ν N μ (F.mailPorts C C') P) =
    (func X.profile X.matching).Pr (playOn ν N μ (F.runPorts C C') fun w => through X (P w)) := by
  haveI : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (_ → Unit))
  rw [Env.Pr, Env.Pr, Enters.ideal_law _ _ (fun _ => ()), play_bare, ← play_passing, Enters.passing_law]
theorem pr_same {Q : Type} {A : Q → Type} (E : Env Q A) {x y : Prog Q A Prop} (e : x.Same y) : E.Pr x = E.Pr y := by
  simp only [Env.Pr, Env.law, e _ E.answer]

/-! ## The calls of the engine -/
section Counts
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} {o : Q → Bool}
theorem calls_aside {Y α : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {x : Prog (Q ⊕ Y) (Two A U) α} {n}
    (h : x.Calls (Sum.elim o fun _ => false) n) : (aside ν x).Calls o n := by
  refine Calls.map ((Calls.serve (k := 1) ?_ h _).mono (by omega))
  rintro (z | z) T
  · simpa [keeps] using (Calls.call z).map
  · simp only [keeps]; split
    · trivial
    · exact (Calls.sample _ _).map
theorem calls_forM {ι : Type} {g : ι → Prog Q A Unit} {k} (h : ∀ i, (g i).Calls o k) (l : List ι) : (l.forM g).Calls o (l.length * k) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact Calls.bind_le (h i) (fun _ => ih) (by rw [List.length_cons]; ring_nf; rfl)
/-- The mark, on the calls of code. -/
abbrev inCode (o : Q → Bool) : (Q ⊕ Bytes) ⊕ Wire.Table F.rings → Bool := Sum.elim (Sum.elim o fun _ => false) fun _ => false
theorem calls_port {α : Type} {x : Prog Q A α} {n} (h : x.Calls o n) : (port (F := F) x).Calls (inCode o) n := by
  simpa [port] using Calls.via (k := 1) (o' := inCode (F := F) o) (fun z => by simpa using Calls.call (o := inCode (F := F) o) (.inl (.inl z))) h
theorem calls_none {Y α : Type} {U : Y → Type} {g : (y : Y) → F.Code Q A (U y)} (h : ∀ y, (g y).Calls (inCode o) 0) (x : Prog Y U α) (n) :
    (x.via g).Calls (inCode o) n :=
  (Calls.via (k := 0) (o := fun _ => false) (m := 0) (by simpa using h) (Calls.none x 0)).mono (Nat.zero_le _)

theorem calls_hosting (E : Ports F C C' Q A Z β B) {c : Bytes ⊕ F.Turn Z → Bool} (store : ∀ i v y, (E.store i v y).Calls o 0)
    (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x w, (E.start j x w).Calls o (c (.inr (.start j x))).toNat) (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    (key : Key) : ∀ x s, (hosting ν N E key x s).Calls (inCode o) (1 * (c x).toNat) := by
  have hashed' (z n) : (hashed (F := F) (A := A) z).Calls (inCode o) n := Calls.call_zero rfl n
  rintro (z | z | ⟨a, b⟩ | j | ⟨j, o | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z) s <;> simp only [hosting, turnWith, turn, one_mul]
  · exact (hashed' ..).map
  · exact Calls.ite (Calls.call_zero rfl _).map trivial
  · generalize Finset.toList _ = l
    exact Calls.ite trivial (Calls.ite (Calls.bind_le (b := 0) (calls_forM (k := 0) (fun i => calls_port (store ..)) l)
      (fun _ => Calls.pure _ 0) (by simp)) trivial)
  · exact Calls.ite trivial (calls_port (draw j)).map
  · refine Calls.ite ?_ (calls_port (start ..)).map
    split
    · trivial
    · exact Calls.sample_bind fun y => Calls.bind_le (b := 0) (calls_port (start ..)) (fun a => by split <;> trivial) le_rfl
  · exact (calls_port (start ..)).map
  · split
    · exact Calls.ite (Calls.bind_le (a := 0) (b := 0) (calls_port (result ..)) (fun a => by split <;> trivial) (Nat.zero_le _)) trivial
    · trivial
  · trivial
  · refine Calls.ite (Calls.bind_le (a := 0) (b := 0) (calls_none (by rintro (z | z); exacts [hashed' .., trivial]) _ 0) (fun r => ?_) (Nat.zero_le _)) trivial
    split
    · exact Calls.bind_le (a := 0) (b := 0) (calls_none (by rintro (z | z); exacts [hashed' .., Calls.call_zero rfl 0]) _ 0) (fun _ => trivial) le_rfl
    · trivial
  · exact (calls_port (pass z)).map
theorem calls_play (E : Ports F C C' Q A Z β B) {c : Bytes ⊕ F.Turn Z → Bool} (store : ∀ i v y, (E.store i v y).Calls o 0)
    (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x w, (E.start j x w).Calls o (c (.inr (.start j x))).toNat) (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    {P : Y → F.Player Z β B (Bytes × Sig)} {n} (h : ∀ w, (P w).Calls c n) : (playOn ν N μ E P).Calls o n :=
  calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.bind_le (a := 1 * n) (b := 0)
    (Calls.serve (calls_hosting N E store result draw start pass _) (h _) _)
    (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) (by omega)))
end Counts

/-! ## The names that parties take -/
section Names
variable {Q Q' α γ δ σ : Type} {R : Q → Type} {R' : Q' → Type} {m : ℕ}
/-- A host that names only what its caller names keeps the count. -/
theorem few_serve {g : (c : Q) → R c → Option δ} {f : (c : Q') → R' c → Option δ} {h : (c : Q) → σ → Prog Q' R' (R c × σ)}
    (hh : ∀ c s S (k : R c × σ → Prog Q' R' γ), (∀ r, Few f m (k r) (S ∪ (g c r.1).toFinset)) → Few f m (h c s >>= k) S)
    {k : α × σ → Prog Q' R' γ} (hk : ∀ a S, #S ≤ m → Few f m (k a) S) {P : Prog Q R α} {S} (hP : Few g m P S) (s : σ) :
    Few f m (P.serve h s >>= k) S := by
  induction P generalizing S s with
  | ret a => exact hk _ _ hP
  | draw l K ih => exact fun b => ih b (hP b) s
  | ask c K ih =>
    show Few f m (((h c s).bind fun r => (K r.1).serve h r.2).bind k) S
    rw [Prog.bind_assoc]
    exact hh c s S _ fun r => ih r.1 (hP r.1) r.2
theorem few_less {f : (c : Q) → R c → Option δ} {x : Prog Q R α} {S T : Finset δ} (h : Few f m x (S ∪ T)) : Few f m x S :=
  h.mono subset_union_left le_rfl
/-- The names on the first of two families of calls. -/
def onLeft {U : Q' → Type} (f : (c : Q) → R c → Option δ) : (c : Q ⊕ Q') → Two R U c → Option δ | .inl c, r => f c r | .inr _, _ => none
theorem few_aside {U : Q' → Type} (ν : (y : Q') → PMF (U y)) {f : (c : Q) → R c → Option δ} {x : Prog (Q ⊕ Q') (Two R U) α} {S}
    (h : Few (onLeft f) m x S) : Few f m (aside ν x) S := by
  rw [aside, map_eq_pure_bind]
  refine few_serve ?_ (fun _ _ e => e) h _
  rintro (z | z) T S k hk
  · exact fun r => hk (r, T)
  · simp only [keeps]; split
    · exact (hk _).mono subset_union_left le_rfl
    · exact fun v => (hk _).mono subset_union_left le_rfl
end Names
theorem few_play {P : Y → F.MailPlayer C C' (Bytes × Sig)} {b} (hb : ∀ w, Names (P w) b) :
    Few Call.taken b (playOn ν N μ (F.mailPorts C C') P) ∅ := by
  let o : (F.setting C C').Call → Bool := fun | .start .. => true | _ => false
  let f := onLeft (U := Table.Val (R := F.rings)) (onLeft (U := fun _ : Bytes => Out) (Call.taken (G := F.setting C C')))
  have ho (c r) (h : (f c r).isSome) : inCode o c := by
    rcases c with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _ <;> first | rfl | cases h
  refine few_aside _ (few_aside _ fun kw => few_serve (fun c s S k hk => ?_) (fun r S e => Few.bind ho
    (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) fun _ => e) (hb _) _)
  let st : Bytes ⊕ F.Turn (F.Mail C C') → Bool := fun | .inr (.start ..) => true | _ => false
  have quiet (h : st c = false) := Few.bind ho
    ((calls_hosting N (ν := ν) (F.mailPorts C C') (o := o) (c := st) (fun _ _ _ => Calls.call_zero rfl _)
      (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_one _)
      (by rintro (_ | _ | _ | _ | _) <;> exact Calls.call_zero rfl _) kw.1 c s).mono (by rw [h]; rfl)) fun r => few_less (hk r)
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, x | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  case inr.start.inl =>
    simp only [hosting, turnWith]
    split_ifs
    · split
      · exact few_less (hk _)
      · exact fun y a => by cases a <;> exact hk _
    · exact fun a => by cases a <;> exact hk _
  case inr.start.inr => exact fun a => by cases a <;> exact hk _
  all_goals exact quiet rfl

theorem counts {P : Y → F.MailPlayer C C' (Bytes × Sig)} {h h' h'' m b} (hP : ∀ w, MailCalls (P w) h h' h'' m) (hb : ∀ w, Names (P w) b) :
    (⟨h'', m, m, m, b⟩ : Setting.Counts).Bound (playOn ν N μ (F.mailPorts C C') P) := by
  refine ⟨calls_play N _ ?_ ?_ ?_ ?_ ?_ fun w => (hP w).2.2.1, calls_play N _ ?_ ?_ ?_ ?_ ?_ fun w => (hP w).2.2.2,
    calls_play N _ ?_ ?_ ?_ ?_ ?_ fun w => (hP w).2.2.2, calls_play N _ ?_ ?_ ?_ ?_ ?_ fun w => (hP w).2.2.2,
    few_play N hb⟩
  all_goals first
    | exact fun _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
    | exact fun _ _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
    | (rintro (_ | _ | _ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)

/-- The step, for each sampler and each value that is shown first. -/
theorem toRuns_on (good : ProgramsGood) (engine : SeedEngine.Realizes) {P : Y → F.MailPlayer C C' (Bytes × Sig)} {k h h' h'' m b} (J : Joined X k)
    (hP : ∀ w, MailCalls (P w) h h' h'' m) (hb : ∀ w, Names (P w) b) : (real X.profile).Pr (playOn ν N μ (F.mailPorts C C') P) ≤
      (func X.profile X.matching).Pr (playOn ν N μ (F.runPorts C C') fun w => through X (P w)) + bound X.profile ⟨h'', m, m, m, b⟩ k 1 := by
  have e := engine _ J.setting X.profile X.matching (good p F C C' X J.profile J.frame J.rules J.setting.within).1 k 1 J.fields.1
    (fun c _ => J.fields.2 c) (.inl rfl) Prop _ _ (counts (ν := ν) (μ := μ) N hP hb)
  rw [← ideal_eq, Env.Pr, Env.Pr, ← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e
/-- The step, with a count `b` of its own for names. -/
theorem toRuns_starts (good : ProgramsGood) (engine : SeedEngine.Realizes) {P : F.MailPlayer C C' (Bytes × Sig)} {k h h' h'' m b} (J : Joined X k)
    (hP : MailCalls P h h' h'' m) (hb : Names P b) :
    onMessages N X P ≤ onRuns N X (through X P) + bound X.profile ⟨h'', m, m, m, b⟩ k 1 := by
  rw [onMessages, onRuns, pr_same _ (play_same N P), pr_same _ (play_same N _)]
  exact toRuns_on N X good engine J (fun _ => hP) fun _ => hb
end Swap

theorem toRuns (good : ProgramsGood) (engine : SeedEngine.Realizes) : ToRuns := fun _ _ _ _ X N _ _ _ _ _ _ _ J hP hb =>
  Swap.toRuns_starts N X good engine J hP hb

end MoulinCores.Run
