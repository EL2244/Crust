import MoulinCores.Proof.Engine.First.RunsPorts

/-! # First kind: from messages to the functionality -/
noncomputable section
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First Common.Prog
open Run.Swap (lift serve_quiet calls_aside calls_forM few_serve few_less onLeft few_aside)

namespace Swap
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
  (ν : Vec 5 Short → PMF Pair) {Y : Type} {show' : Vec 5 ℤ → PMF Y}
variable (F C C') in
/-- The two sides of the functionality, with no entry handed in. -/
def barePorts : Ports F C C' (F.setting C C').Both (Both.Ans _) (F.setting C C').Adv (F.Dg × ℕ) (Adv.Ans _) :=
  { runPorts F C C' with pass z := call (R := Both.Ans _) (Sum.inr z) }

theorem serve_acts {α : Type} (key : Key) (x : (F.setting C C').Acts α) (h : Home F C C') :
    (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z))).serve
      (hosting panel N ν (barePorts F C C') key) h = (·, h) <$> port (acts x) := by
  rw [port, acts, via_via]
  exact serve_quiet (fun z s => by rw [serve_call]; rfl) x h
theorem serve_acts' {α σ : Type} (key : Key) (x : (F.setting C C').Acts (α × σ)) (h : Home F C C') :
    (fun r => ((r.1, h), r.2)) <$> port (acts x) = (fun r => ((r.1.1, r.2), r.1.2)) <$>
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z))).serve
        (hosting panel N ν (barePorts F C C') key) h := by rw [serve_acts, Functor.map_map]

theorem mail_bridge : Bridge' (Enters.bare X.profile X.matching) (mailPorts F C C') (barePorts F C C')
    fun j x y s => (fun o => ((y.1, o.1), o.2)) <$> acts (simulator X.profile X.matching (.started j y.2 x y.1) s) where
  store := (Run.Swap.mail_bridge X).store
  draw := (Run.Swap.mail_bridge X).draw
  result := (Run.Swap.mail_bridge X).result
  start := (Run.Swap.mail_bridge X).start
  low _ _ _ _ := serve_call ..
  high _ _ _ _ := serve_call ..

/-- The game below the simulator is the game on the functionality. -/
theorem play_bare (P : Y → MailPlayer F C C' (Bytes × Sig)) : Prod.fst <$> (play panel N ν (mailPorts F C C') show' P).serve (Enters.bare X.profile X.matching)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩ =
      play panel N ν (barePorts F C C') show' fun w => through X (P w) := by
  refine play_serve panel N ν _ ?_ P
  have W := mail_bridge X
  have mail (key : Key) (z : Mail F C C') (h s) : (hosting panel N ν (mailPorts F C C') key (.inr (.engine z)) h).serve
      (lift (lift (Enters.bare X.profile X.matching))) s = (fun r => ((r.1, h), r.2)) <$> port (Enters.bare X.profile X.matching z.call s) := by
    show Prog.serve _ (_ <$> port (call z.call)) _ = _
    rw [serve_map, serve_port]
    exact congrArg _ (congrArg _ (serve_call ..))
  rintro key (z | z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z) h s
  · simp only [hosting, serve_map, serve_call, Functor.map_map]
    erw [serve_hashed]
    rw [Functor.map_map]
  · exact (turn_hash panel N ν (E := mailPorts F C C') (E' := barePorts F C C') key h s z).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_key panel N ν W key h s d).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_draw panel N ν W key h s j).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · refine (turn_start panel N ν W key h s j x).trans ?_
    simp only [serve_seq, serve_call, map_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨_ | ⟨rid, n⟩, h'⟩ := r
    · rfl
    · simp only [Option.elim, serve_map, serve_acts, port_map, Functor.map_map]
  · exact (turn_collect panel N ν W key h s j n m).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · rfl
  · exact (turn_late panel N ν (E := mailPorts F C C') (E' := barePorts F C C') key h s x m).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_deposit panel N ν (E := mailPorts F C C') (E' := barePorts F C C') key h s j y m).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_answer panel N ν (E := mailPorts F C C') (E' := barePorts F C C') key h s a j e).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl)
  · rw [mail]
    rcases z with (z | _ | _ | _ | _) | _
    · rfl
    all_goals exact serve_acts' panel N ν key _ h

/-- Each entry is handed in at its call. -/
theorem play_passing (P : Y → RunPlayer F C C' (Bytes × Sig)) :
    (play panel N ν (barePorts F C C') show' P).via (Enters.passing fun _ => ()) = play panel N ν (runPorts F C C') show' P := by
  have W : Bridge' (fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') (fun _ => ()) c) (barePorts F C C') (runPorts F C C')
      fun _ _ y s => pure (y, s) :=
    ⟨⟨fun _ _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call .., fun j x w s => (serve_call ..).trans <| by
      refine congrArg _ (funext fun a => ?_); cases a <;> rfl⟩, fun _ _ _ _ => serve_call .., fun _ _ _ _ => serve_call ..⟩
  have := play_serve panel N ν (show' := show') (b := fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') (fun _ => ()) c)
    (E := barePorts F C C') (E' := runPorts F C C') () (t := fun c s => (·, s) <$> call c) ?_ P
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  intro key c h s
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with z | z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z
  · simp only [hosting, serve_map, Functor.map_map]
    erw [serve_hashed]
    rw [Functor.map_map]
  · exact turn_hash panel N ν (E := barePorts F C C') (E' := runPorts F C C') key h s z
  · exact turn_key panel N ν W key h s d
  · exact turn_draw panel N ν W key h s j
  · refine (turn_start panel N ν W key h s j x).trans ((congrArg _ (funext fun r => ?_)).trans (bind_pure_comp ..))
    obtain ⟨_ | y, h'⟩ := r <;> rfl
  · exact turn_collect panel N ν W key h s j n m
  · rfl
  · exact turn_late panel N ν (E := barePorts F C C') (E' := runPorts F C C') key h s x m
  · exact turn_deposit panel N ν (E := barePorts F C C') (E' := runPorts F C C') key h s j y m
  · exact turn_answer panel N ν (E := barePorts F C C') (E' := runPorts F C C') key h s a j e
  · cases z <;> rfl

theorem ideal_eq (P : Y → MailPlayer F C C' (Bytes × Sig)) : (ideal X.profile X.matching).Pr (play panel N ν (mailPorts F C C') show' P) =
    (func X.profile X.matching).Pr (play panel N ν (runPorts F C C') show' fun w => through X (P w)) := by
  haveI : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (_ → Unit))
  rw [Env.Pr, Env.Pr, Enters.ideal_law _ _ (fun _ => ()), play_bare, ← play_passing, Enters.passing_law]

/-! ## The calls of the engine -/
section Counts
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} {o : Q → Bool}
/-- The mark, on the calls of code. -/
abbrev inCode (o : Q → Bool) : (Q ⊕ Bytes) ⊕ Wire.First.Table F.rings → Bool := Sum.elim (Sum.elim o fun _ => false) fun _ => false
theorem calls_conv {α : Type} {x : F.Code Q A α} {n} (h : x.Calls (Run.Swap.inCode o) n) : (conv x).Calls (inCode o) n := by
  refine (Calls.via (k := 1) ?_ h).mono (by omega)
  rintro (z | z)
  · simpa [outer] using Calls.call (o := inCode (F := F) o) (.inl z)
  · exact Calls.sample _ _
theorem calls_port {α : Type} {x : Prog Q A α} {n} (h : x.Calls o n) : (port (F := F) x).Calls (inCode o) n :=
  conv_port (F := F) x ▸ calls_conv (Run.Swap.calls_port h)
theorem calls_none {Y α : Type} {U : Y → Type} {g : (y : Y) → Code F Q A (U y)} (h : ∀ y, (g y).Calls (inCode o) 0) (x : Prog Y U α) (n) :
    (x.via g).Calls (inCode o) n :=
  (Calls.via (k := 0) (o := fun _ => false) (m := 0) (by simpa using h) (Calls.none x 0)).mono (Nat.zero_le _)
theorem calls_after {α : Type} (x : Wire.First.Code F.rings α) (n) : (after x : Code F Q A α).Calls (inCode o) n :=
  calls_none (by rintro (z | z) <;> exact Calls.call_zero rfl 0) x n

theorem calls_hosting (E : Ports F C C' Q A Z β B) {c : Bytes ⊕ Turn F Z → Bool} (store : ∀ i v y, (E.store i v y).Calls o 0)
    (low : ∀ i v y, (E.low i v y).Calls o 0) (high : ∀ i v y, (E.high i v y).Calls o 0)
    (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x w, (E.start j x w).Calls o (c (.inr (.start j x))).toNat) (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    (key : Key) : ∀ x s, (hosting panel N ν E key x s).Calls (inCode o) (1 * (c x).toNat) := by
  let c' : Bytes ⊕ F.Turn Z → Bool := fun
    | .inr (.draw j) => c (.inr (.draw j)) | .inr (.start j x) => c (.inr (.start j x)) | .inr (.engine z) => c (.inr (.engine z)) | _ => false
  have com (x s) : (common N ν E key x s).Calls (inCode o) (c' (.inr x)).toNat :=
    (calls_conv ((Run.Swap.calls_hosting N (ν := ν) E.toPorts (c := c') store result draw start pass key (.inr x) s.base).mono (by omega))).map
  rintro (z | z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z) s <;> simp only [hosting, turn, one_mul]
  · exact (Calls.call_zero rfl _).map
  · exact (Calls.call_zero rfl _).map
  · generalize (univ : Finset (F.Las .low)).toList = l
    generalize (univ : Finset (F.Las .high)).toList = l'
    refine Calls.ite trivial (Calls.bind_le (a := 0) (b := 0) (Calls.call_zero rfl _) (fun K => ?_) (Nat.zero_le _))
    refine Calls.bind_le (a := 0) (b := 0) (com ..) (fun r => Calls.ite ?_ trivial) le_rfl
    exact Calls.bind_le (b := 0) (calls_forM (k := 0) (fun i => calls_port (low ..)) l) (fun _ =>
      Calls.bind_le (b := 0) (calls_forM (k := 0) (fun i => calls_port (high ..)) l') (fun _ => Calls.pure _ 0) (by simp)) (by simp)
  · exact com (.draw j) s
  · exact Calls.ite (com (.start j x) s).map trivial
  · split
    · exact Calls.bind_le (a := 0) (b := 0) (calls_port (result ..)) (fun a => by split <;> trivial) (Nat.zero_le _)
    · exact ((com (.collect j n) s).mono (Nat.zero_le _)).map
  · exact (com (.fail j n) s).mono (Nat.zero_le _)
  · refine Calls.ite (Calls.bind_le (a := 0) (b := 0) (calls_none (by rintro (z | z); exacts [Calls.call_zero rfl 0, trivial]) _ 0) (fun r => ?_)
      (Nat.zero_le _)) trivial
    split
    · exact Calls.bind_le (a := 0) (b := 0) (calls_after ..) (fun _ => trivial) le_rfl
    · exact Calls.bind_le (a := 0) (b := 0) (Calls.call_zero rfl 0) (fun _ => trivial) le_rfl
    · trivial
  · split
    · exact (calls_after ..).map
    · trivial
  · split
    · exact Calls.ite trivial (calls_after ..).map
    · trivial
  · exact com (.engine z) s
theorem calls_play (E : Ports F C C' Q A Z β B) {c : Bytes ⊕ Turn F Z → Bool} (store : ∀ i v y, (E.store i v y).Calls o 0)
    (low : ∀ i v y, (E.low i v y).Calls o 0) (high : ∀ i v y, (E.high i v y).Calls o 0)
    (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x w, (E.start j x w).Calls o (c (.inr (.start j x))).toNat) (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    {P : Y → Player F Z β B (Bytes × Sig)} {n} (h : ∀ w, (P w).Calls c n) : (play panel N ν E show' P).Calls o n := by
  rw [play_eq]
  exact calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.bind_le (a := 1 * n) (b := 0)
    (Calls.serve (calls_hosting panel N ν E store low high result draw start pass _) (h _) _)
    (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) (by omega)))
end Counts

theorem few_play {P : Y → MailPlayer F C C' (Bytes × Sig)} {b} (hb : ∀ w, Names (P w) b) :
    Few Call.taken b (play panel N ν (mailPorts F C C') show' P) ∅ := by
  let o : (F.setting C C').Call → Bool := fun | .start .. => true | _ => false
  let f := onLeft (U := Table.Val (R := F.rings)) (onLeft (U := fun _ : Bytes => Out) (Call.taken (G := F.setting C C')))
  have ho (c r) (h : (f c r).isSome) : inCode o c := by
    rcases c with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _ <;> first | rfl | cases h
  rw [play_eq]
  refine few_aside _ (few_aside _ fun key w => few_serve (fun c s S k hk => ?_) (fun r S e => Few.bind ho
    (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) fun _ => e) (hb _) _)
  let st : Bytes ⊕ Turn F (Mail F C C') → Bool := fun | .inr (.start ..) => true | _ => false
  have quiet (h : st c = false) := Few.bind ho
    ((calls_hosting panel N ν (mailPorts F C C') (o := o) (c := st) (fun _ _ _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_zero rfl _)
      (fun _ _ _ => Calls.call_zero rfl _) (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_one _)
      (by rintro ((_ | _ | _ | _ | _) | _) <;> exact Calls.call_zero rfl _) key c s).mono (by rw [h]; rfl)) fun r => few_less (hk r)
  rcases c with z | z | d | j | ⟨j, x | x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z
  case inr.start.inl =>
    simp only [hosting, turn, common, Frame.turnWith]
    split_ifs
    · split
      · exact few_less (hk _)
      · exact fun y a => by cases a <;> exact hk _
    · exact fun a => by cases a <;> exact hk _
    · exact few_less (hk _)
  case inr.start.inr =>
    show Few f b (ite _ _ _ >>= k) S
    rw [if_pos nofun]
    exact fun a => by cases a <;> exact hk _
  all_goals exact quiet rfl

theorem counts {P : Y → MailPlayer F C C' (Bytes × Sig)} {h h' h'' m b} (hP : ∀ w, MailCalls (P w) h h' h'' m) (hb : ∀ w, Names (P w) b) :
    (⟨h'', m, m, m, b⟩ : Setting.Counts).Bound (play panel N ν (mailPorts F C C') show' P) := by
  refine ⟨calls_play panel N ν _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun w => (hP w).2.2.1, calls_play panel N ν _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun w => (hP w).2.2.2,
    calls_play panel N ν _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun w => (hP w).2.2.2, calls_play panel N ν _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun w => (hP w).2.2.2,
    few_play panel N ν hb⟩
  all_goals first
    | exact fun _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
    | exact fun _ _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
    | (rintro ((_ | _ | _ | _ | _) | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)
end Swap

theorem toRuns (good : ProgramsGood) (engine : SeedEngine.Realizes) : ToRuns := fun p F panel C C' X N ν _ show' P k _ _ _ _ _ T hP => by
  have J := T.1
  have e := engine _ J.setting X.profile X.matching (good p F C C' X J.profile J.frame J.rules J.setting.within).1 k 1 J.fields.1
    (fun c _ => J.fields.2 c) (.inl rfl) Prop _ _ (Swap.counts panel N ν (show' := show') (fun w => (hP w).1) fun w => (hP w).2)
  rw [onMessages, onRuns, ← Swap.ideal_eq, Env.Pr, Env.Pr, ← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e

end MoulinCores.Run.First
