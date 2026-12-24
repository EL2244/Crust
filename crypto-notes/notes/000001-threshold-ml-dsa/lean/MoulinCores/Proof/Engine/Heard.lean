import MoulinCores.Statement.Engine.Heard
import MoulinCores.Proof.Engine.Chains
import MoulinCores.Proof.Engine.Deployed
import MoulinCores.Proof.Engine.First.OverRuns

/-! # The joined bound with questions on the end of each run -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog Swap
open scoped ENNReal
namespace Heard
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
  {ν : Vec 5 Short → PMF Pair} {Y α : Type} {μ : PMF (Key × Y)}

section Ports
variable {Q Q' Z Z' β β' σ : Type} {A : Q → Type} {A' : Q' → Type} {B : Z → Type} {B' : Z' → Type}
/-- The host of the game. -/
def hears (ν : Vec 5 Short → PMF Pair) (E : Ports F C C' Q A Z β B) (key : Key) : (c : (Bytes ⊕ F.Turn Z) ⊕ p.Party × ℕ) → F.Home C C' →
    F.Code Q A (Two (Two (fun _ => Out) (Turn.Reply β B)) (fun _ => Prop) c × F.Home C C')
  | .inl c, s => hosting ν N E key c s
  | .inr y, s => (fun o => (o ≠ none, s)) <$> port (E.result y.1 y.2)
def plays (ν : Vec 5 Short → PMF Pair) (μ : PMF (Key × Y)) (E : Ports F C C' Q A Z β B) (P : Y → F.Hearer Z β B (Bytes × Sig)) : Prog Q A Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let kw ← sample μ
    let r ← (P kw.2).serve (hears N ν E kw.1) {}
    pure ((← accepts hashed 55 kw.1.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed)
variable {E : Ports F C C' Q A Z β B} {E' : Ports F C C' Q' A' Z' β' B'} {b : (c : Q) → σ → Prog Q' A' (A c × σ)}
theorem heard_same (P : Opened → F.Hearer Z β B (Bytes × Sig)) :
    (playHeard ν N E P).Same (plays N ν ((ideal Stock.key).bind fun key => (opened key.2.1).map (key, ·)) E P) := by
  refine same_aside _ (same_aside _ fun σ g s => ?_)
  simp only [lawWith_sample_seq, PMF.bind_map, PMF.bind_bind, comp_def]
  congr! 7
  funext x s; rcases x with (z | x) | y <;> rfl
theorem serve_deaf (key : Key) (x : F.Player Z β B α) (h) : (deaf x).serve (hears N ν E key) h = x.serve (hosting ν N E key) h := by
  rw [deaf, serve_via]; congr 1; funext c s; exact serve_call ..
theorem plays_serve (s : σ) {t : (c : (Bytes ⊕ F.Turn Z) ⊕ p.Party × ℕ) → σ →
      F.Hearer Z' β' B' (Two (Two (fun _ => Out) (Turn.Reply β B)) (fun _ => Prop) c × σ)}
    (e : ∀ key c h s, (hears N ν E key c h).serve (lift (lift b)) s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (t c s).serve (hears N ν E' key) h)
    (P : Y → F.Hearer Z β B (Bytes × Sig)) :
    Prod.fst <$> (plays N ν μ E P).serve b s = plays N ν μ E' fun w => Prod.fst <$> (P w).serve t s := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  rw [plays, plays, aside_serve, aside_serve, out, out]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, Swap.swap (e _), serve_map, serve_pure, map_pure]
  rfl
theorem ask_serve {after} (W : Bridge b E E' after) (key : Key) (y h) (s : σ) : (hears N ν E key (.inr y) h).serve (lift (lift b)) s =
    (·, s) <$> hears N ν E' key (.inr y) h := by
  simp only [hears]
  rw [serve_map, serve_port, W.result, port_map, Functor.map_map, Functor.map_map]
theorem calls_plays {o : Q → Bool} {c : Bytes ⊕ F.Turn Z → Bool} {c' : (Bytes ⊕ F.Turn Z) ⊕ p.Party × ℕ → Bool} (hc : ∀ x, c' (.inl x) = c x)
    (store : ∀ i v y, (E.store i v y).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x w, (E.start j x w).Calls o (c (.inr (.start j x))).toNat) (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    {P : Y → F.Hearer Z β B (Bytes × Sig)} {n} (h : ∀ w, (P w).Calls c' n) : (plays N ν μ E P).Calls o n :=
  calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.bind_le (a := 1 * n) (b := 0)
    (Calls.serve (fun
      | .inl x, s => hc x ▸ calls_hosting N E store result draw start pass _ x s
      | .inr y, s => ((calls_port (result y.1 y.2)).mono (Nat.zero_le _)).map) (h _) _)
    (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) (by omega)))
end Ports

/-! ## From messages to the functionality -/
theorem plays_bare (P : Y → F.MailHearer C C' (Bytes × Sig)) : Prod.fst <$> (plays N ν μ (F.mailPorts C C') P).serve (Enters.bare X.profile X.matching)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩ =
      plays N ν μ (barePorts F C C') fun w => throughHeard X (P w) := by
  refine plays_serve N _ ?_ P
  have W := mail_bridge X
  have mail (key : Key) (z : F.Mail C C') (h s) : (hosting ν N (F.mailPorts C C') key (.inr (.engine z)) h).serve
      (lift (lift (Enters.bare X.profile X.matching))) s = (fun r => ((r.1, h), r.2)) <$> port (Enters.bare X.profile X.matching z.call s) := by
    show Prog.serve _ (_ <$> _) _ = _
    rw [serve_map, serve_port]
    exact congrArg _ (congrArg _ (serve_call ..))
  rintro key (c | y) h s
  swap
  · exact (ask_serve N W key y h s).trans (by simp only [serve_map, serve_call, Functor.map_map])
  refine Eq.trans ?_ (congrArg _ (serve_deaf N key (throughMove X c s) h).symm)
  show (hosting ν N (F.mailPorts C C') key c h).serve _ s = _
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  · simp only [hosting, throughMove, serve_map, serve_hashed, serve_call, Functor.map_map]
  · exact (turn_hash N (E := F.mailPorts C C') (E' := barePorts F C C') key h s z).trans (by simp only [throughMove, serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_key N W key h s a b).trans (by simp only [throughMove, serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_draw N W key h s j).trans (by simp only [throughMove, serve_map, serve_call, Functor.map_map]; rfl)
  · refine (turn_start N W key h s ν j x).trans ?_
    simp only [throughMove, serve_seq, serve_call, _root_.map_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨_ | ⟨rid, n⟩, h'⟩ := r
    · rfl
    · simp only [Option.elim, serve_map, serve_acts, port_map, Functor.map_map]
  · exact (turn_collect N W key h s j n).trans (by simp only [throughMove, serve_map, serve_call, Functor.map_map]; rfl)
  · rfl
  · exact (turn_late N (E := F.mailPorts C C') (E' := barePorts F C C') key h s x m).trans
      (by simp only [throughMove, serve_map, serve_call, Functor.map_map]; rfl)
  · rw [mail]
    cases z with
    | hash z => rfl
    | fix | join | reply | verdict => exact serve_acts' N key _ h
theorem plays_passing (P : Y → F.RunHearer C C' (Bytes × Sig)) :
    (plays N ν μ (barePorts F C C') P).via (Enters.passing fun _ => ()) = plays N ν μ (F.runPorts C C') P := by
  have W : Bridge (fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') (fun _ => ()) c) (barePorts F C C') (F.runPorts C C')
      fun _ _ y s => pure (y, s) :=
    ⟨fun _ _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call .., fun j x w s => (serve_call ..).trans <| by
      refine congrArg _ (funext fun a => ?_); cases a <;> rfl⟩
  have := plays_serve N (ν := ν) (μ := μ) (b := fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') (fun _ => ()) c) (E := barePorts F C C')
    (E' := F.runPorts C C') () (t := fun c s => (·, s) <$> call c) ?_ P
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  intro key c h s
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with (z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z) | y
  · simp only [hears, hosting, serve_map, serve_hashed, Functor.map_map]
  · exact turn_hash N (E := barePorts F C C') (E' := F.runPorts C C') key h s z
  · exact turn_key N W key h s a b
  · exact turn_draw N W key h s j
  · refine (turn_start N W key h s ν j x).trans ((congrArg _ (funext fun r => ?_)).trans (bind_pure_comp ..))
    obtain ⟨_ | y, h'⟩ := r <;> rfl
  · exact turn_collect N W key h s j n
  · rfl
  · exact turn_late N (E := barePorts F C C') (E' := F.runPorts C C') key h s x m
  · cases z <;> rfl
  · exact ask_serve N W key y h s
theorem few_plays {P : Y → F.MailHearer C C' (Bytes × Sig)} {h h' h'' m b} (hb : ∀ w, HeardCalls (P w) h h' h'' m b) :
    Few Call.taken b (plays N ν μ (F.mailPorts C C') P) ∅ := by
  let o : (F.setting C C').Call → Bool := fun | .start .. => true | _ => false
  let f := onLeft (U := Table.Val (R := F.rings)) (onLeft (U := fun _ : Bytes => Out) (Call.taken (G := F.setting C C')))
  have ho (c r) (h : (f c r).isSome) : inCode o c := by
    rcases c with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _ <;> first | rfl | cases h
  refine few_aside _ (few_aside _ fun kw => few_serve (fun c s S k hk => ?_) (fun r S e => Few.bind ho
    (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) fun _ => e) (hb _).names _)
  rcases c with c | y
  swap
  · exact Few.bind ho (calls_port (F := F) (o := o) (Calls.call_zero rfl 0)).map fun r => few_less (hk r)
  let st : Bytes ⊕ F.Turn (F.Mail C C') → Bool := fun | .inr (.start ..) => true | _ => false
  have quiet (h : st c = false) := Few.bind ho
    ((calls_hosting N (ν := ν) (F.mailPorts C C') (o := o) (c := st) (fun _ _ _ => Calls.call_zero rfl _)
      (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_one _)
      (by rintro (_ | _ | _ | _ | _) <;> exact Calls.call_zero rfl _) kw.1 c s).mono (by rw [h]; rfl)) fun r => few_less (hk r)
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, x | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  case inr.start.inl =>
    simp only [hears, hosting, turnWith]
    split_ifs
    · split
      · exact few_less (hk _)
      · exact fun y a => by cases a <;> exact hk _
    · exact fun a => by cases a <;> exact hk _
  case inr.start.inr => exact fun a => by cases a <;> exact hk _
  all_goals exact quiet rfl
theorem toRuns (good : ProgramsGood) (engine : SeedEngine.Realizes) {P : Y → F.MailHearer C C' (Bytes × Sig)} {k h h' h'' m b} (J : Joined X k)
    (hP : ∀ w, HeardCalls (P w) h h' h'' m b) : (real X.profile).Pr (plays N ν μ (F.mailPorts C C') P) ≤
      (func X.profile X.matching).Pr (plays N ν μ (F.runPorts C C') fun w => throughHeard X (P w)) + bound X.profile ⟨h'', m, m, m, b⟩ k 1 := by
  have counts : (⟨h'', m, m, m, b⟩ : Setting.Counts).Bound (plays N ν μ (F.mailPorts C C') P) := by
    refine ⟨calls_plays N (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ fun w => (hP w).engine, calls_plays N (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ fun w => (hP w).moves,
      calls_plays N (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ fun w => (hP w).moves, calls_plays N (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ fun w => (hP w).moves, few_plays N hP⟩
    all_goals first
      | exact fun _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
      | exact fun _ _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
      | (rintro (_ | _ | _ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)
  have e := engine _ J.setting X.profile X.matching (good p F C C' X J.profile J.frame J.rules J.setting.within).1 k 1 J.fields.1
    (fun c _ => J.fields.2 c) (.inl rfl) Prop _ _ counts
  have : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (_ → Unit))
  have ideal_eq : (ideal X.profile X.matching).Pr (plays N ν μ (F.mailPorts C C') P) =
      (func X.profile X.matching).Pr (plays N ν μ (F.runPorts C C') fun w => throughHeard X (P w)) := by
    rw [Env.Pr, Env.Pr, Enters.ideal_law _ _ (fun _ => ()), plays_bare, ← plays_passing, Enters.passing_law]
  rw [← ideal_eq, Env.Pr, Env.Pr, ← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e

/-! ## From the functionality to ideal batches -/
section Over
open Over Core Normal
/-- A question is the call for what a helper gets. -/
def lower : (c : (Bytes ⊕ F.Turn (F.setting C C').Adv) ⊕ p.Party × ℕ) →
    Prog (Core.Q F C C') (Core.QV F C C') (Two (Two (fun _ => Out) (Turn.Reply (F.Dg × ℕ) (Adv.Ans _))) (fun _ => Prop) c)
  | .inl c => call (R := Core.QV F C C') (.inl (.inl c))
  | .inr y => (· ≠ none) <$> call (R := Core.QV F C C') (.inr (.helper y.1 y.2))
/-- The adversary with the last test. -/
def tested (P : F.RunHearer C C' (Bytes × Sig)) (pk : PK) : Prog (Core.Q F C C') (Core.QV F C C') Prop := do
  let r ← P.via lower
  let y : Option Public × List Bytes ← call (R := Core.QV F C C') (.inl (.inr ()))
  pure ((← accepts (fun z => call (R := Core.QV F C C') (.inl (.inl (.inl z)))) 55 pk r.1 r.2) ∧ y.1 ≠ none ∧ r.1 ∉ y.2)
variable [D : Draws]
theorem odds_eq {σ : Type} (P : F.RunHearer C C' (Bytes × Sig)) (pk : PK) (κ : (x : Core.Q F C C') → σ → O F C C' (Core.QV F C C' x × σ)) (book : σ → Book p)
    (h₁ : ∀ z s, κ (.inl (.inl (.inl z))) s = (·, s) <$> hashed z) (h₂ : ∀ s, κ (.inl (.inr ())) s = pure (((book s).key, (book s).signed), s)) (s : σ) (T) :
    odds (tested P pk) (under (ro Over.ν) κ) (s, T) = mean (lawWith (ro Over.ν) (P.serve (fun c s => (lower c).serve κ s) s) T) fun r =>
      mean (lawWith (ro Over.ν) ((accepts call 55 pk r.1.1.1 r.1.1.2).via hashed) r.2) fun y =>
        ind (y.1 ∧ (book r.1.2).key ≠ none ∧ r.1.1.1 ∉ (book r.1.2).signed) := by
  have := mean_lawWith_serve (ro Over.ν) κ (tested P pk) s T fun r => ind r.1.1
  rw [Core.odds, ← this, tested, serve_seq, serve_via, mean_lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨⟨msg, σ'⟩, s'⟩, T'⟩ := r
  simp only [serve_seq, serve_call, h₂, pure_bind]
  rw [accepts_via, serve_hashes _ hashed _ fun z s => by rw [serve_call, h₁]]
  simp only [serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure]
omit D in
theorem serve_beside {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (c : Q) → σ → Prog Q' R' (R c × σ)} {h' : (c : Q) → σ × τ → Prog Q' R' (R c × σ × τ)}
    {k : τ} (e : ∀ c u, h' c (u, k) = (fun r => (r.1, r.2, k)) <$> h c u) (P : Prog Q R α) (u : σ) :
    P.serve h' (u, k) = (fun r => (r.1, r.2, k)) <$> P.serve h u := by
  induction P using Prog.induction_do generalizing u with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, e, bind_map_left, _root_.map_bind, ih]
theorem left_star (P : Y → F.RunHearer C C' (Bytes × Sig)) (t) :
    (mean (lawWith (under (ro (Setting.Hash.law _)) (starCode X)) (plays N (Draws.law p) μ (F.runPorts C C') P) (first t, fun _ => none))
      fun r => ind r.1) = mean μ fun kw => odds (tested (P kw.2) kw.1.pub.pk) (coreL N X kw.1) (({}, first t), fun _ => none) := by
  rw [plays, mean_aside, mean_aside]
  refine ((mean_map _ _ fun r => ind r.1).symm.trans (congrArg (mean · _) (runs_abs X _ _ _ _ _))).trans ?_
  rw [J_none]
  refine (mean_lawWith_serve (ro Over.ν) (runsCode X) _ _ _ fun r => ind r.1.1).symm.trans ?_
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun key => ?_)
  let κ : (x : Core.Q F C C') → Left F C C' → O F C C' (Core.QV F C C' x × Left F C C') := fun
    | .inl x, u => hostCode (left N X key.1) (·.1.desk.book) x u | .inr x, u => extraL N key.1 x u
  rw [show coreL N X key.1 = under (ro Over.ν) κ from funext₂ fun x u => by rcases x with ((z | x) | x) | x <;> rfl,
    odds_eq _ _ κ (·.1.desk.book) (fun _ _ => rfl) fun _ => rfl, serve_seq, serve_serve_pair, bind_map_left, mean_lawWith_seq]
  congr 2
  · congr 1; funext x s
    rcases x with (z | x) | y
    · simp only [hears, hosting, lower, serve_map, Frame.hashed, serve_call, runsCode, Functor.map_map]; rfl
    · rw [← serveRuns_eq, lower, serve_call]; rfl
    · obtain ⟨s, f⟩ := s
      simp only [hears, lower, serve_map, serve_call, port, runPorts, via_call, runsCode, user, κ, extraL, Functor.map_map]
      cases f.stand y.1 y.2 <;> simp
  · funext r
    obtain ⟨⟨⟨msg, σ'⟩, s', f⟩, T'⟩ := r
    simp only [serve_seq]
    rw [accepts_via, serve_hashes _ hashed _ fun z s => by rw [Frame.hashed, serve_call]; rfl]
    simp only [serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure]
theorem right_normal (P : Y → F.RunHearer C C' (Bytes × Sig)) :
    Pr (gameBy (C := C) (C' := C') N μ fun w => translateHeard N X (P w)) =
      (mean μ fun kw => odds (tested (P kw.2) kw.1.pub.pk) (coreT N X kw.1) startR).toReal := by
  rw [Common.Pr, law_eq_lazy, ← mean_ind_true, Blur.lazy_ro, mean_map, gameBy, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun ⟨key, u⟩ => ?_))
  rw [mean_lawWith_seq, mean_aside]
  rw [mean_lawWith_serve]
  rw [Frame.translateHeard, mean_lawWith_map, mean_aside]
  let φ (r : ((Bytes × Sig) × F.Copy C C') × Wire.State (R := F.rings) × Tab (ZV F C C')) : ℝ≥0∞ :=
    mean (lawWith (ro Over.ν) ((accepts call 55 key.pub.pk r.1.1.1 r.1.1.2).via hashed) r.2.2) fun y =>
      ind (y.1 ∧ r.2.1.1.book.key ≠ none ∧ r.1.1.1 ∉ r.2.1.1.book.signed)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ φ).symm.trans (congrArg (mean · φ) (wire_abs N _ _ _ key _ _))).trans ?_)
  · obtain ⟨⟨⟨msg, σ'⟩, s⟩, a, ⟨W, V⟩, c, b⟩ := r
    simp only [φ, onH, mean_map, mean_lawWith_seq, mean_lawWith_pure]
  rw [J_none]
  refine (mean_lawWith_serve (ro Over.ν) (wireCode N key) _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans ?_
  let κ : (x : Core.Q F C C') → Core.Right F C C' → O F C C' (Core.QV F C C' x × Core.Right F C C') := fun
    | .inl x, u => (fun r => (r.1, r.2, u.2)) <$> hostCode (served N key (Copy.move N X)) (·.2.1.book) x u.1 | .inr x, u => extraT N key x u
  have e : coreT N X key = under (ro Over.ν) κ := funext₂ fun x u => by
    rcases x with x | x
    · simp only [wider, Core.beside, host_eq, under, κ, lawWith_map, PMF.map_comp]; rfl
    · rfl
  rw [e, startR, odds_eq _ _ κ (·.1.2.1.book) (fun _ _ => by simp only [κ, hostCode, Functor.map_map]) fun _ => rfl, serve_serve_pair, mean_lawWith_map]
  refine Eq.symm ((congrArg (fun x => mean (lawWith _ x _) _) (serve_beside (fun c u => ?_) _ _)).trans (mean_lawWith_map ..))
  rcases c with (z | x) | y
  · simp only [lower, κ, hostCode, serve_map, Frame.relay, serve_call, wireCode, Functor.map_map]
  · simp only [lower, κ, hostCode, serve_call]; rw [← serveWire_eq]; rfl
  · obtain ⟨c, w⟩ := u
    simp only [lower, κ, Core.extraT, extraR, serve_map, serve_call, serve_pure, map_pure]
    cases c.func.stand y.1 y.2 <;> simp
theorem toWire (g : Given X) (P : Y → F.RunHearer C C' (Bytes × Sig)) :
    (func X.profile X.matching).Pr (plays N (Draws.law p) μ (F.runPorts C C') P) ≤ Pr (gameBy (C := C) (C' := C') N μ fun w => translateHeard N X (P w)) := by
  rw [Env.Pr, ← mean_ind_true, starLeft D p F C C' X g, right_normal]
  refine ENNReal.toReal_mono (mean_ne_top _ fun kw => (mean_mono _ fun _ _ => ind_le_one _).trans (mean_const _ _).le) ?_
  refine le_trans (le_of_eq (congrArg _ (funext fun τ => congrArg _ (funext fun t => @left_star p F C C' N X Y μ (D.withTau F τ) P t)))) ?_
  simp only [← @tauRight D p F C C' X N _ _ g]
  rw [mean_comm μ]
  refine mean_mono _ fun τ _ => ?_
  rw [← mean_comm μ]
  exact mean_mono _ fun kw _ => (@coreLeft (D.withTau F τ) p F C C' X N kw.1 _ g).trans
    (((@coreSim_holds (D.withTau F τ) p F C C' X N kw.1 g).trans (@coreRight (D.withTau F τ) p F C C' X N kw.1 g)) Prop _ ind ind_le_one)
end Over

/-! ## Calls -/
theorem costs (u v w : ℕ) {P : F.MailHearer C C' α} {n} (h : Costs (Sum.elim (onMail u v w) fun _ => 0) P n) :
    Costs (onWire u v w) (translateHeard N X (throughHeard X P)) n := by
  have step (c s) : Costs (onRun u v w) (throughMove X c s) (onMail u v w c) := by
    have sim {β : Type} {x : (F.setting C C').Acts β} {k} (hx : x.Calls Enters.isEnter k) : Costs (onRun (F := F) (C := C) (C' := C') u v w)
        (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z)))
        ((4 * u + F.perMove * w) * k) := Costs.via (fun z => Costs.call le_rfl) ((Costs.of_calls hx).times _)
    have o := Enters.only_enter (G := F.setting C C')
    rcases c with z | z | _ | j | ⟨j, x⟩ | _ | _ | _ | z | k | _ | _ | _
    all_goals simp only [throughMove]
    any_goals exact Costs.map (Costs.call le_rfl)
    · refine Costs.bind (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
      obtain _ | ⟨rid, n⟩ := a
      · trivial
      · exact (sim (Enters.started_calls ..)).map
    · exact (sim (Enters.fix_calls o ..)).le (Nat.zero_le _)
    · exact (sim (Enters.join_calls o (k := 1) (fun _ _ => le_rfl) ..)).le (Nat.mul_one _).le
    · exact (sim (Enters.reply_calls o (k := 1) (fun _ _ => le_rfl) ..)).le (Nat.mul_one _).le
    · exact (sim (Enters.verdict_calls o ..)).le (Nat.zero_le _)
  have mid : Costs (Sum.elim (onRun u v w) fun _ => 0) (throughHeard X P) n := by
    refine Costs.map (Costs.serve ?_ h _)
    rintro (c | y) s
    exacts [Costs.via (fun z => Costs.call le_rfl) (step c s), Costs.map (Costs.call le_rfl)]
  refine Costs.map (costs_aside _ (Costs.serve ?_ mid _))
  rintro ((z | x) | y) s
  exacts [Costs.map (Costs.call le_rfl), costs_move N X u v w x s, trivial]
theorem calls {P : F.MailHearer C C' α} {h h' h'' m b} (hP : HeardCalls P h h' h'' m b) :
    (translateHeard N X (throughHeard X P)).Calls (h + 4 * m) h' (F.perMove * m) := by
  have k (u v w) : Costs (onWire u v w) (translateHeard N X (throughHeard X P)) (u * h + v * h' + (4 * u + F.perMove * w) * m) :=
    costs N X u v w (((((Costs.of_calls hP.hash).times u).add ((Costs.of_calls hP.late).times v)).add ((Costs.of_calls hP.moves).times _)).mono
      (by rintro ((z | z | _ | _ | _ | _ | _ | _ | z | _ | _ | _ | _) | _) <;> simp [onMail]) le_rfl)
  refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by omega)), costs_iff.1 ((k 0 1 0).mono ?_ (by omega)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
  all_goals rintro (z | z | _) <;> simp [onWire]
end Heard
open Heard

theorem heardOnEngine_of (good : ProgramsGood) (engine : SeedEngine.Realizes) (wire : Wire.Joined) (counts : JoinedCounts) : HeardOnEngine :=
  fun p F C C' X N d => by
  refine ⟨fun P => ?_, fun P k h h' h'' m b ε a s J ok hP => ?_⟩
  · rw [onMessagesHeard, onMessagesShown, pr_same _ (heard_same N _), pr_same _ (shown_same N _ _), plays, playOn]
    simp only [serve_deaf]
  intro m'
  have c (w) := Heard.calls N X (hP w)
  have g := good p F C C' X J.profile J.frame J.rules J.setting.within
  refine ⟨?_, fun key => ((counts p C C'.1 N _ h' m' key).2 F.rings).1 _ c⟩
  rw [onMessagesHeard, pr_same _ (heard_same N _), add_comm, ← Deploy.bound_eq X]
  refine (Heard.toRuns N X good engine J hP).trans (add_le_add (le_trans ?_ ((wire p F.rings C C'.1 N).2 d _ _ _ _ ε a s ok J.setting.within C'.2 c)) le_rfl)
  refine (@Heard.toWire p F C C' N X _ _ (drawsBy d.draw) ⟨J.profile, J.frame, J.setting, J.rules, g.1, g.2⟩ _).trans_eq (Hash.pr_same ?_)
  rw [Joined.Second.shown_eq]
  refine .trans (.sample_bind _ _ _) (.right _ fun key => .trans (.sample_map _ _ _) (.right _ fun w => .of_eq ?_))
  congr! 3
  funext x s; rcases x with x | x <;> rfl

end MoulinCores.Run
