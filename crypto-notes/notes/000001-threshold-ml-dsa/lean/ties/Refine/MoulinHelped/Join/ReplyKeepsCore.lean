import Refine.MoulinHelped.Join.FrameCore
import Refine.MoulinHelped.Join.LinkedTidy
open MoulinHelped
noncomputable section
namespace Refine.Helped.Cored
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg
variable {G : Setup} {k : Kit G} {X : Tables} {ch : Pick}

def Stands (s s' : State G) : Prop := s'.sessions = s.sessions ∧ s'.attemptsSpent = s.attemptsSpent ∧ (∀ e ∈ s.runs, ∃ e' ∈ s'.runs, e'.transcript.task = e.transcript.task) ∧
  ∃ new, s'.reports = new ++ s.reports
theorem Stands.refl (s : State G) : Stands s s := ⟨rfl, rfl, fun e h => ⟨e, h, rfl⟩, [], rfl⟩
theorem Stands.trans {a b c : State G} (h : Stands a b) (h' : Stands b c) : Stands a c := by
  obtain ⟨a1, a2, a3, n, a4⟩ := h; obtain ⟨b1, b2, b3, m, b4⟩ := h'
  exact ⟨b1.trans a1, b2.trans a2, fun e he => let ⟨e', u, v⟩ := a3 e he; let ⟨e'', x, y⟩ := b3 e' u; ⟨e'', x, y.trans v⟩,
    m ++ n, by rw [b4, a4, List.append_assoc]⟩
theorem tasks_set {l : List (OnlineRun G)} {c a b} (ha : l[c]? = some a) (e : b.transcript.task = a.transcript.task) :
    ∀ x ∈ l, ∃ y ∈ l.set c b, y.transcript.task = x.transcript.task := fun x hx => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  by_cases u : c = i
  · subst u
    obtain rfl : a = x := Option.some.inj (ha.symm.trans hi)
    exact ⟨b, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1), e⟩
  · exact ⟨x, List.mem_of_getElem? ((List.getElem?_set_ne u).trans hi), rfl⟩
theorem settle_stands (w) (c : ℕ) {t : MoulinHelped.Task G} {P : KeyInfo → Prop} {E} (F : PostCommit G (Option ReadyBatch)) (hF : Tidy t P E F) (s : State G) :
    All (fun y => Stands s y.2) (State.settle (hooks w) c F s) := by
  induction F generalizing s with
  | done b =>
    refine .ret ⟨rfl, rfl, fun x hx => ?_, [], rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    refine ⟨_, List.mem_of_getElem? (i := i) (by rw [List.getElem?_modify, hi]; rfl), ?_⟩
    split <;> rfl
  | fail => exact .ret (.refl s)
  | send m k _ =>
    simp only [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact .ret (.refl s)
    · exact .ret ⟨rfl, rfl, tasks_set e (by rw [e]; rfl), [], rfl⟩
  | ask x k ih =>
    simp only [State.settle]
    rcases s.runs[c]? with _ | a
    · exact .ret (.refl s)
    refine All.bind (V := fun y => Stands s y.2) ?_ fun y v => (ih y.1 (hF.2.1 _) y.2).mono fun _ => v.trans
    cases x
    case spend => exact absurd rfl (hF.2.2 _ _ _)
    case store => exact .ret (.refl s)
    case report => exact .ret ⟨rfl, rfl, fun e h => ⟨e, h, rfl⟩, [_], rfl⟩
    all_goals exact (all_true _).map fun _ _ => .refl s
theorem enter_stands (w) (e : Entry G) (s : State G) : All (fun y => Stands s y.2) (State.enter (hooks w) e s) := by
  have fin {t : MoulinHelped.Task G} (p : PostCommit G (Option ReadyBatch)) (hp : Tidy t (fun _ => True) ⊤ p) (a) :
      All (fun y => Stands s y.2) (State.settle (hooks w) s.runs.length p { s with runs := s.runs ++ [a] }) :=
    (settle_stands w _ p hp _).mono fun _ => Stands.trans ⟨rfl, rfl, fun x h => ⟨x, List.mem_append_left _ h, rfl⟩, [], rfl⟩
  unfold State.enter
  dsimp only
  split <;> rename_i u
  · rw [bind_map_left]; exact (all_true _).bind fun _ _ => fin (t := e.transcript.task) _ (t_map _ (by rw [u]; exact t_keying _ _ _ _ _ fun _ _ => trivial)) _
  · exact fin (t := e.transcript.task) _ (t_map _ (t_loading _ _ _ _ _)) _
  · exact fin (t := e.transcript.task) _ (t_map _ (by rw [u]; exact t_resharing _ _ _ _ _ fun _ => trivial)) _
theorem early_stands (v) (w : World G) (c : ℕ) (a : PrepRun G) (F : PreCommit G (PrepResult G)) (s : State G) :
    All (fun y => Stands s y.2) ((w.settle (mode (hooks v) fun _ _ _ => pure 0) c a F).run s) := by
  cases F
  case done κ =>
    simp only [World.settle, World.commit]
    rcases Transcript.sid _ with _ | I
    · exact .ret (.refl s)
    simp only [Option.elim]
    split <;> exact (enter_stands v _ s).map fun _ e => e
  all_goals exact .ret (.refl s)
def Stepped : StepCall G → Prop | .move (.online .look) | .reply .. | .next .. | .fastNext .. => True | _ => False
theorem core_stands (x : StepCall G) (hx : Stepped x) (z : GameState G) (h : Tidied z.1.committed z.2) (hw : Waited z.2) :
    All (fun y => Stands z.2 y.2.2) (x.answer z) := by
  obtain ⟨w, s⟩ := z
  rcases x with (_ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)) | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ <;> try exact hx.elim
  · exact .ret (.refl s)
  · simp only [StepCall.answer]
    repeat' split
    all_goals first | exact .ret (.refl s) | exact (early_stands _ _ _ _ _ s).map fun _ h => h
  · simp only [StepCall.answer]
    repeat' split
    all_goals try exact .ret (.refl s)
    next a ha _ y hy =>
    have h' : Stands s { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } :=
      ⟨rfl, rfl, tasks_set ha rfl, [], rfl⟩
    refine All.map (V := fun y => Stands s y.2) ?_ fun _ h => h
    rcases y with y | F
    · exact .ret h'
    refine (settle_stands (fun _ => drawWideMask) _ (t := a.transcript.task) (P := Stamp w.committed a.transcript.task a.party a.own.1) (E := Poolless a.transcript.task) _ ?_ _).mono fun _ => h'.trans
    simp only [Run.heard, Run.take, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
    obtain ⟨kf, hk, ⟨m, b⟩, -, u⟩ := hy
    dsimp only at u
    generalize (if m.spread = true then p.received false else r.list) = lst at u
    split at u
    · cases u
    · generalize Finset.min (α := Party G) _ = o at u
      cases o <;> cases u
      exact h a (List.mem_of_getElem? ha) kf hk _ _
  · refine (onward_core c r x w s).mono ?_
    rintro ⟨_, _, _⟩ ⟨-, rfl | ⟨a, ha, g⟩⟩
    · exact .refl _
    obtain ⟨-, u, v, -⟩ := g.picky hw
    refine Stands.trans (b := takes s c a r) ⟨rfl, rfl, tasks_set ha rfl, [], rfl⟩ ⟨v, g.met, ?_, [], u⟩
    rcases g.runs with e | ⟨b, _, hb, e⟩ <;> rw [e]
    exacts [fun x h => ⟨x, h, rfl⟩, tasks_set hb rfl]
def indexed (w : World G) : List (Party G × MoulinHelped.Task G) := w.runs.map fun a => (a.party, a.transcript.task)
theorem indexed_set {w w' : World G} {c a b} (ha : w.runs[c]? = some a) (e : w'.runs = w.runs.set c b)
    (u : b.party = a.party) (v : b.transcript.task = a.transcript.task) : indexed w' = indexed w := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  rw [indexed, e, List.map_set, u, v, indexed, ← List.map_set (f := fun a : PrepRun G => (a.party, a.transcript.task)), List.set_getElem_self]
theorem core_indexed (x : StepCall G) (hx : Stepped x) (z : GameState G) : All (fun y => indexed y.2.1 = indexed z.1) (x.answer z) := by
  obtain ⟨w, s⟩ := z
  rcases x with (_ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)) | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ <;> try exact hx.elim
  · exact .ret rfl
  · simp only [StepCall.answer]
    split
    swap
    · exact .ret rfl
    next a ha =>
    split
    swap
    · exact .ret (indexed_set ha rfl rfl rfl)
    next F _ =>
    refine All.map (V := fun y => indexed y.1.2 = indexed w) ?_ fun _ h => h
    cases F
    case done κ =>
      simp only [World.settle, World.commit]
      rcases Transcript.sid _ with _ | I
      · exact .ret (indexed_set ha rfl rfl rfl)
      simp only [Option.elim]
      split <;> exact (enter_more _ _ s).map fun _ _ => indexed_set ha rfl rfl rfl
    all_goals exact .ret (indexed_set ha rfl rfl rfl)
  · simp only [StepCall.answer]
    repeat' split
    all_goals first | exact .ret rfl | exact (all_true _).map fun _ _ => rfl
  · exact (all_true _).map fun _ _ => rfl

def Plain : SecretCall G → Prop | .enc _ => False | _ => True
theorem Asks.keepsP {Q σ α : Type} {R : Q → Type} {A : Q → Prop} {ans : (q : Q) → σ → Feed → R q × σ × Feed} {I : σ → Prop}
    (h : ∀ q s f, A q → I s → I (ans q s f).2.1) {p : Prog Q R α} (hp : Asks A p) :
    ∀ s f, I s → I (runP ch ans p s f).2.1 := by
  induction hp with
  | ret => exact fun _ _ a => a
  | ask a _ ih => exact fun s f i => ih _ _ _ (h _ s f a i)
  | draw _ ih => intro s f i; unfold runP; split; split; all_goals exact ih _ _ _ i
theorem asks_each {Q α : Type} {R : Q → Type} {A : Q → Prop} : ∀ (n : ℕ) (g : Fin n → Prog Q R α), (∀ i, Asks A (g i)) →
    Asks A (each n g)
  | 0, _, _ => .ret
  | n + 1, _, h => (h 0).bind fun _ => (asks_each n _ fun i => h i.succ).bind fun _ => .ret
def Unringed : KemCall G ⊕ Fun → Prop | .inl (.enc _) => False | _ => True
theorem safe_asks (s : Safe G) (x : SecretCall G) (hx : Plain x) : Asks Unringed (s.answer k true x) := by
  have one (f : Fun) : Asks Unringed (.ask (.inr f) .ret : Sf G f.Ans) := .ask trivial fun _ => .ret
  have dec (h ct) : Asks Unringed (Safe.ringed (.dec h ct) : Sf G _) := .ask trivial fun _ => .ret
  have source (s : Safe G) : Asks Unringed (s.source true) :=
    Asks.bind (.draw fun _ => .ret) fun _ => (one _).bind fun _ => .ret
  have next (s : Safe G) (n) : Asks Unringed (s.next true n) := by
    refine Asks.map ?_ _
    split
    exacts [source s, .ret]
  cases x with
  | enc => exact hx.elim
  | ask | hash => exact .ask trivial fun _ => .ret
  | hedge | disclose => exact .ret
  | source => exact (source s).map _
  | nonce => exact next s _
  | seed => exact (next s _).map _
  | pair => exact (dec ..).bind fun _ => (one _).bind fun _ => (one _).bind fun _ => .ret
  | outside => exact (dec ..).bind fun _ => (one _).map _
  | draws n x =>
    simp only [Safe.answer]
    cases x.input
    exacts [.ret, (one _).map _]
  | dither => exact (asks_each _ _ fun _ => by exact one _).map _
  | wideMask => exact (source s).bind fun _ => (next _ _).bind fun _ => (asks_each _ _ fun _ => by exact one _).map _
  | refused n x =>
    rcases x with x | ⟨y, h⟩ <;> simp only [Safe.answer]
    · cases x.input
      exacts [.ret, (one _).map _]
    · exact (one _).map _
  | _ => exact (one _).map _

theorem safe_pk (s : Safe G) (x : SecretCall G) (hx : Plain x) : Frame.Alw (·.2.pk = s.pk) (s.answer k true x) := by
  have source (s : Safe G) : Frame.Alw (·.pk = s.pk) (s.source true) :=
    (Frame.Alw.any _).bind fun _ _ => (Frame.Alw.any _).bind fun _ _ => .pure rfl
  have next (s : Safe G) (n) : Frame.Alw (·.2.pk = s.pk) (s.next true n) := by
    refine Frame.Alw.map (P := (·.pk = s.pk)) ?_ fun _ h => h
    split
    exacts [source s, .pure rfl]
  cases x with
  | enc => exact hx.elim
  | ask | hash => exact .ask fun _ => .ret rfl
  | hedge | disclose => exact .pure rfl
  | source => exact (source s).map fun _ h => h
  | nonce => exact next s _
  | seed => exact (next s _).map fun _ h => h
  | pair => exact (Frame.Alw.any _).bind fun _ _ => (Frame.Alw.any _).bind fun _ _ => (Frame.Alw.any _).bind fun _ _ => .pure rfl
  | outside => exact (Frame.Alw.any _).bind fun _ _ => .all _ fun _ => rfl
  | draws n x =>
    simp only [Safe.answer]
    cases x.input
    exacts [.pure rfl, .all _ fun _ => rfl]
  | wideMask => exact (source s).bind fun _ g => (next _ _).bind fun _ h => .all _ fun _ => h.trans g
  | refused n x =>
    rcases x with x | ⟨y, h⟩ <;> simp only [Safe.answer]
    · cases x.input
      exacts [.pure rfl, .all _ fun _ => rfl]
    · exact .all _ fun _ => rfl
  | _ => exact .all _ fun _ => rfl

theorem safe_keeps (x : SecretCall G) (hx : Plain x) (b : Safe G × KemState G) (f : Feed) :
    (safeAt k X ch x b f).2.1.2 = b.2 ∧ (safeAt k X ch x b f).2.1.1.pk = b.1.pk := by
  refine ⟨(safe_asks (k := k) b.1 x hx).keepsP (I := fun r : KemState G => r = b.2) ?_ b.2 f rfl, (safe_pk b.1 x hx).runP ch _ _ _⟩
  rintro ((_ | _) | _) r f a e
  exacts [a.elim, e, e]

def Firm (b b' : Under G) : Prop := Stands b.1.2 b'.1.2 ∧ indexed b'.1.1 = indexed b.1.1 ∧ b'.2.2 = b.2.2 ∧ b'.2.1.pk = b.2.1.pk
theorem Firm.refl (b : Under G) : Firm b b := ⟨.refl _, rfl, rfl, rfl⟩
theorem Firm.trans {a b c : Under G} (h : Firm a b) (h' : Firm b c) : Firm a c :=
  ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
def Replying : Vault G → Prop | .look | .step .. | .audit .. => True | .sec x _ => Plain x | _ => False
theorem vault_firm (v : Vault G) (hv : Replying v) (b : Under G) (f : Feed) (h : Tidied b.1.1.committed b.1.2) (hw : Waited b.1.2) :
    Firm b (vaultAt k X ch v b f).2.1 := by
  let A : StepCall G ⊕ SecretCall G → Prop := Sum.elim Stepped Plain
  have sec (x : SecretCall G) (h : Plain x) : Asks A (safely x) := .ask h fun _ => .ret
  have arc (l : Link G) (o i j) : Asks A (l.streamsFor o i j) := by
    refine (asks_mapM (fun u => Asks.seq (Asks.map ?_ _) ?_) _).bind fun _ => .ret <;> dsimp only <;> split_ifs <;>
      first | exact sec _ (by trivial) | exact .ret
  have asks : Asks A (v.answer false) := by
    cases v <;> try exact hv.elim
    case look => exact Asks.map (.ask trivial fun _ => .ret) _
    case step l r p =>
      simp only [Vault.answer]
      rcases l.runBelow with e' | e'
      · refine (asks_mapM (fun j => ((arc ..).map _).seq (arc ..)) _).bind fun _ => ?_
        split_ifs <;> refine Asks.bind (by first | exact .ret | exact asks_mapM (fun _ => by apply sec; trivial) _) fun _ =>
          Asks.bind (by first | exact .ret | exact sec _ (by trivial)) fun _ => Asks.ask (by trivial) fun _ => .ret
      · simp only [Sum.elim]
        split
        exacts [(asks_pads (A := A) (fun _ _ _ => trivial) l).bind fun _ => .ask trivial fun _ => .ret, .ask trivial fun _ => .ret]
    case audit l b => exact (asks_mapM (fun _ => by apply sec; trivial) _).map _
    case sec => exact sec _ hv
  refine (asks.keeps (I := fun b' : Under G => (Tidied b'.1.1.committed b'.1.2 ∧ Waited b'.1.2) ∧ Firm b b') ?_ b f ⟨⟨h, hw⟩, .refl _⟩).2
  rintro (x | x) s f a ⟨i, m⟩
  · have made : Made x := by
      rcases x with (_ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)) | _ | _ | _ | _ <;> first | exact a.elim | trivial
    let ans := fun (q : Box.Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)
    exact ⟨⟨(core_tidy x made s.1 i.1).run ch ans () f, (core_waited x made s.1 i.2).run ch ans () f⟩,
      m.trans ⟨(core_stands x a s.1 i.1 i.2).run ch ans () f, (core_indexed x a s.1).run ch ans () f, rfl, rfl⟩⟩
  · exact ⟨i, m.trans ⟨.refl _, rfl, safe_keeps x a s.2 f⟩⟩
end Refine.Helped.Cored
