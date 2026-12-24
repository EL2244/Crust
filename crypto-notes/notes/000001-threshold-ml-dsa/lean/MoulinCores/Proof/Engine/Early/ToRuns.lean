import MoulinCores.Proof.Engine.Early.Plan

/-! # Early calls for weights: from messages to the functionality -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog Swap
open scoped ENNReal
namespace Soon
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
  {ν : Vec 5 Short → PMF Pair} {Y α : Type} {μ : PMF (Key × Y)}

section Ports
variable {Q Q' Z Z' β β' σ U U' : Type} {A : Q → Type} {A' : Q' → Type} {B : Z → Type} {B' : Z' → Type} {V : U → Type} {V' : U' → Type}
/-- The game under a host. -/
def plays (μ : PMF (Key × Y)) (κ : Key → (c : U) → F.Home C C' × Steps p → F.Code Q A (V c × F.Home C C' × Steps p)) (P : Y → Prog U V (Bytes × Sig)) :
    Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let kw ← sample μ
  let r ← (P kw.2).serve (κ kw.1) ({}, 0)
  pure ((← accepts hashed 55 kw.1.pub.pk r.1.1 r.1.2) ∧ r.2.1.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.1.desk.book.signed)
theorem early_same (E : Ports F C C' Q A Z β B) (always sent) (P : Opened → F.Eager Z β B (Bytes × Sig)) :
    (playEarly ν N E always sent P).Same (plays ((ideal Stock.key).bind fun key => (opened key.2.1).map (key, ·)) (early ν N E always sent) P) := by
  refine same_aside _ (same_aside _ fun σ g s => ?_)
  simp only [lawWith_sample_seq, PMF.bind_map, PMF.bind_bind, comp_def]
theorem plays_serve {b : (c : Q) → σ → Prog Q' A' (A c × σ)} (s : σ) {κ : Key → (c : U) → F.Home C C' × Steps p → F.Code Q A (V c × F.Home C C' × Steps p)}
    {κ' : Key → (c : U') → F.Home C C' × Steps p → F.Code Q' A' (V' c × F.Home C C' × Steps p)} {t : (c : U) → σ → Prog U' V' (V c × σ)}
    (e : ∀ key c h s, (κ key c h).serve (lift (lift b)) s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (t c s).serve (κ' key) h) (P : Y → Prog U V (Bytes × Sig)) :
    Prod.fst <$> (plays μ κ P).serve b s = plays μ κ' fun w => Prod.fst <$> (P w).serve t s := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  rw [plays, plays, aside_serve, aside_serve, out, out]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, Swap.swap (e _), serve_map, serve_pure, map_pure]
  rfl
theorem calls_plays {o : Q → Bool} {c : U → Bool} {κ : Key → (c : U) → F.Home C C' × Steps p → F.Code Q A (V c × F.Home C C' × Steps p)}
    (hκ : ∀ key x s, (κ key x s).Calls (inCode o) (1 * (c x).toNat)) {P : Y → Prog U V (Bytes × Sig)} {n} (h : ∀ w, (P w).Calls c n) : (plays μ κ P).Calls o n :=
  calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.bind_le (a := 1 * n) (b := 0) (Calls.serve (hκ _) (h _) _)
    (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) (by omega)))
/-- On the calls of `Engine/Game` the host is the old one, beside the counts. -/
theorem early_old (E : Ports F C C' Q A Z β B) (always key) (c : Bytes ⊕ F.Turn Z) (h k) :
    early ν N E always (fun _ _ => none) key (.inl (.inl c)) (h, k) = (fun r => (r.1, r.2, k)) <$> hosting ν N E key c h := by
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  · simp only [early, hosting, Functor.map_map]
  case inr.engine => exact (Functor.map_map (·, h) (fun r => (r.1, r.2, k)) (port (E.pass z))).symm
  all_goals rfl
/-- The counts after a call of `Engine/Game`. -/
def later (sent : (z : Z) → B z → Option (p.Party × ℕ)) (s : F.Front) (k : Steps p) : (c : Bytes ⊕ F.Turn Z) → Two (fun _ => Out) (Turn.Reply β B) c → Steps p
  | .inr (.engine z), r => (sent z r).elim k fun y => s.took k y.1 y.2
  | _, _ => k
theorem early_later (E : Ports F C C' Q A Z β B) (always sent key) (c : Bytes ⊕ F.Turn Z) (h : F.Home C C') (k) :
    early ν N E always sent key (.inl (.inl c)) (h, k) = (fun r => (r.1, r.2, later sent h.toFront k c r.1)) <$> hosting ν N E key c h := by
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  · simp only [early, hosting, Functor.map_map]; rfl
  case inr.engine => exact (Functor.map_map (·, h) (fun r => (r.1, r.2, later (β := β) sent h.toFront k (.inr (.engine z)) r.1)) (port (E.pass z))).symm
  all_goals rfl
theorem calls_early (E : Ports F C C' Q A Z β B) {always sent} {o : Q → Bool} {c : Bytes ⊕ F.Turn Z → Bool} {c' : F.Heard Z ⊕ Early → Bool}
    (hc : ∀ x, c' (.inl (.inl x)) = c x) (store : ∀ i v y, (E.store i v y).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0)
    (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat) (start : ∀ j x w, (E.start j x w).Calls o (c (.inr (.start j x))).toNat)
    (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat) (key : Key) :
    ∀ x s, (early ν N E always sent key x s).Calls (inCode o) (1 * (c' x).toNat) := by
  rintro ((x | y) | a | ⟨a, v⟩) ⟨h, k⟩
  · rw [early_later, hc]; exact (calls_hosting N E store result draw start pass key x h).map
  · exact ((calls_port (result y.1 y.2)).mono (Nat.zero_le _)).map
  · trivial
  · exact Calls.ite (Calls.call_zero rfl _).map trivial
end Ports

/-- The host beside the functionality. -/
def running {Q : Type} {A : Q → Type} (ν : Vec 5 Short → PMF Pair) (E : Ports F C C' Q A (F.setting C C').Adv (F.Dg × ℕ) (Adv.Ans _)) (key : Key) :
    (c : F.RunCall C C') → F.Home C C' × Steps p → F.Code Q A (c.Reply × F.Home C C' × Steps p)
  | .inl c, s => early ν N E False (fun _ _ => none) key c s
  | .inr y, s => pure ((), s.1, s.1.took s.2 y.1 y.2)
theorem hosting_bare (key : Key) (c h s) : (hosting ν N (F.mailPorts C C') key c h).serve (lift (lift (Enters.bare X.profile X.matching))) s =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (throughMove X c s).serve (hosting ν N (barePorts F C C') key) h := by
  have W := mail_bridge X
  have mail (z : F.Mail C C') : (hosting ν N (F.mailPorts C C') key (.inr (.engine z)) h).serve
      (lift (lift (Enters.bare X.profile X.matching))) s = (fun r => ((r.1, h), r.2)) <$> port (Enters.bare X.profile X.matching z.call s) := by
    show Prog.serve _ (_ <$> _) _ = _
    rw [serve_map, serve_port]
    exact congrArg _ (congrArg _ (serve_call ..))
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
theorem plays_bare (P : Y → F.MailEager C C' (Bytes × Sig)) :
    Prod.fst <$> (plays μ (early ν N (F.mailPorts C C') False Mail.sent) P).serve (Enters.bare X.profile X.matching)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩ =
      plays μ (running N ν (barePorts F C C')) fun w => throughEarly X (P w) := by
  refine plays_serve _ ?_ P
  have W := mail_bridge X
  have up (key : Key) {γ : Type} (x : F.RunPlayer C C' γ) (h k) : (x.via fun z => call (R := RunCall.Reply) (.inl (.inl (.inl z)))).serve
      (running N ν (barePorts F C C') key) (h, k) = (fun r => (r.1, r.2, k)) <$> x.serve (hosting ν N (barePorts F C C') key) h := by
    rw [serve_via]
    exact Heard.serve_beside (fun c u => by rw [serve_call]; exact early_old N _ _ key c u k) x h
  rintro key ((c | y) | e) ⟨h, k⟩ s
  · have old := hosting_bare N X (ν := ν) key c h s
    rcases c with z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
    case inr.engine =>
      have b : (early ν N (F.mailPorts C C') False Mail.sent key (.inl (.inl (.inr (.engine z)))) (h, k)).serve (lift (lift (Enters.bare X.profile X.matching))) s =
          (fun r => ((r.1, h, (Mail.sent z r.1).elim k fun y => h.took k y.1 y.2), r.2)) <$> port (Enters.bare X.profile X.matching z.call s) := by
        show Prog.serve _ (_ <$> _) _ = _
        rw [serve_map, serve_port]
        exact congrArg _ (congrArg _ (serve_call ..))
      have a : (throughMove X (.inr (.engine z)) s).serve (hosting ν N (barePorts F C C') key) h =
          (·, h) <$> port (Enters.bare X.profile X.matching z.call s) := by
        cases z with
        | hash z => rfl
        | fix | join | reply | verdict => exact serve_acts N key _ h
      simp only [b, throughCall, serve_seq, up, a, bind_map_left, _root_.map_bind]
      rw [← bind_pure_comp]
      refine congrArg _ (funext fun r => ?_)
      cases Mail.sent z r.1 <;> rfl
    all_goals
      simp only [throughCall, up, Functor.map_map]
      refine Eq.trans ?_ ((congrArg (Functor.map fun r => ((r.1.1, r.1.2, k), r.2)) old).trans (Functor.map_map ..))
      simp only [early, hosting, serve_map, Functor.map_map]
  · simp only [early, throughCall, running, serve_map, serve_call, serve_port, W.result, port_map, Functor.map_map]
  · cases e
    · rfl
    · simp only [early, throughCall, running, serve_map, serve_call]
      split_ifs
      · rw [serve_map, serve_look]; simp only [Functor.map_map]
      · rfl
theorem plays_passing (P : Y → F.RunEager C C' (Bytes × Sig)) :
    (plays μ (running N ν (barePorts F C C')) P).via (Enters.passing fun _ => ()) = plays μ (running N ν (F.runPorts C C')) P := by
  have W : Bridge (fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') (fun _ => ()) c) (barePorts F C C') (F.runPorts C C')
      fun _ _ y s => pure (y, s) :=
    ⟨fun _ _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call .., fun j x w s => (serve_call ..).trans <| by
      refine congrArg _ (funext fun a => ?_); cases a <;> rfl⟩
  have := plays_serve (μ := μ) (b := fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') (fun _ => ()) c) () (κ := running N ν (barePorts F C C'))
    (κ' := running N ν (F.runPorts C C')) (t := fun c s => (·, s) <$> call c) ?_ P
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  have old (key c h s) : (hosting ν N (barePorts F C C') key c h).serve
      (lift (lift fun c (s : Unit) => (·, s) <$> Enters.passing (G := F.setting C C') (fun _ => ()) c)) s = (·, s) <$> hosting ν N (F.runPorts C C') key c h := by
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
  rintro key c ⟨h, k⟩ s
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with ((c | y) | a | ⟨a, v⟩) | y
  · simp only [running, early_old, serve_map, old, Functor.map_map]
  · simp only [running, early, serve_map, serve_port, W.result, port_map, Functor.map_map]
  · rfl
  · simp only [running, early]
    split_ifs
    · rw [serve_map, serve_look]; simp only [Functor.map_map]
    · rfl
  · rfl
theorem few_plays {always m'} {P : Y → F.MailEager C C' (Bytes × Sig)} {h h' h'' m b e} (hb : ∀ w, CallsBeside m' (P w) h h' h'' m b e) :
    Few Call.taken b (plays μ (early ν N (F.mailPorts C C') always Mail.sent) P) ∅ := by
  let o : (F.setting C C').Call → Bool := fun | .start .. => true | _ => false
  let f := onLeft (U := Table.Val (R := F.rings)) (onLeft (U := fun _ : Bytes => Out) (Call.taken (G := F.setting C C')))
  have ho (c r) (h : (f c r).isSome) : inCode o c := by
    rcases c with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _ <;> first | rfl | cases h
  refine few_aside _ (few_aside _ fun kw => few_serve (fun c s S k hk => ?_) (fun r S e => Few.bind ho
    (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) fun _ => e) (hb _).names _)
  let st : Bytes ⊕ F.Turn (F.Mail C C') → Bool := fun | .inr (.start ..) => true | _ => false
  let st' : F.Heard (F.Mail C C') ⊕ Early → Bool := fun | .inl (.inl c) => st c | _ => false
  have quiet (h : st' c = false) := Few.bind ho
    ((calls_early N (ν := ν) (F.mailPorts C C') (always := always) (sent := Mail.sent) (o := o) (c := st) (c' := st') (fun _ => rfl) (fun _ _ _ => Calls.call_zero rfl _)
      (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_one _)
      (by rintro (_ | _ | _ | _ | _) <;> exact Calls.call_zero rfl _) kw.1 c s).mono (by rw [h]; rfl)) fun r => few_less (hk r)
  rcases c with ((z | z | ⟨a, b⟩ | j | ⟨j, x | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z) | y) | y
  case inl.inl.inr.start.inl =>
    simp only [early, turnWith]
    split_ifs
    · split
      · exact few_less (hk _)
      · exact fun y a => by cases a <;> exact hk _
    · exact fun a => by cases a <;> exact hk _
  case inl.inl.inr.start.inr => exact fun a => by cases a <;> exact hk _
  all_goals exact quiet rfl
theorem toRuns (good : ProgramsGood) (engine : SeedEngine.Realizes) {m'} {P : Y → F.MailEager C C' (Bytes × Sig)} {k h h' h'' m b e} (J : Joined X k)
    (hP : ∀ w, CallsBeside m' (P w) h h' h'' m b e) : (real X.profile).Pr (plays μ (early ν N (F.mailPorts C C') False Mail.sent) P) ≤
      (func X.profile X.matching).Pr (plays μ (running N ν (F.runPorts C C')) fun w => throughEarly X (P w)) + bound X.profile ⟨h'', m, m, m, b⟩ k 1 := by
  have counts : (⟨h'', m, m, m, b⟩ : Setting.Counts).Bound (plays μ (early ν N (F.mailPorts C C') False Mail.sent) P) := by
    refine ⟨calls_plays (calls_early N _ (fun _ => rfl) ?_ ?_ ?_ ?_ ?_) fun w => (hP w).engine,
      calls_plays (calls_early N _ (fun _ => rfl) ?_ ?_ ?_ ?_ ?_) fun w => (hP w).moves, calls_plays (calls_early N _ (fun _ => rfl) ?_ ?_ ?_ ?_ ?_) fun w => (hP w).moves,
      calls_plays (calls_early N _ (fun _ => rfl) ?_ ?_ ?_ ?_ ?_) fun w => (hP w).moves, few_plays N hP⟩
    all_goals first
      | exact fun _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
      | exact fun _ _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
      | (rintro (_ | _ | _ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)
  have e := engine _ J.setting X.profile X.matching (good p F C C' X J.profile J.frame J.rules J.setting.within).1 k 1 J.fields.1
    (fun c _ => J.fields.2 c) (.inl rfl) Prop _ _ counts
  have : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (_ → Unit))
  have ideal_eq : (ideal X.profile X.matching).Pr (plays μ (early ν N (F.mailPorts C C') False Mail.sent) P) =
      (func X.profile X.matching).Pr (plays μ (running N ν (F.runPorts C C')) fun w => throughEarly X (P w)) := by
    rw [Env.Pr, Env.Pr, Enters.ideal_law _ _ (fun _ => ()), plays_bare, ← plays_passing, Enters.passing_law]
  rw [← ideal_eq, Env.Pr, Env.Pr, ← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e
end Soon
end MoulinCores.Run
