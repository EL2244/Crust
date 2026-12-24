import RobustTables.Proof.PassesJoined.Outer
import RobustTables.Proof.Blame.OrdersMake
import RobustTables.Proof.Blame.WatchRecord
import RobustTables.Proof.Run.Note

/-! # Blame with joined accounts and the run on messages: items are made and named alike -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
namespace Ordering
open MoulinCores (coupled_seq coupled_binds)
open RobustTables.Blame (until_bind coupled_supp coupled_left mem_path)
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {u u' u'' : Sim J C} {v : Ideal X} {α β γ δ : Type} {D : ℤ}
open RobustTables.Blame.Ordering (coupled_pure note_made note_names)
variable {Z : J.Cheats C} {b : Keys J.Y} {N : J.Net Z.σ} {N' : X.Net (cheats U w Z (extras g) b).σ}

theorem known_later (i : Upheld U w key g u) (i' : Upheld U w key g u') (l : Grows u u') (h : u.board.known ≠ none) : u'.board.known ≠ none := by
  have a : u.board.known = u.track.known := i.tracks.2.1
  have a' : u'.board.known = u'.track.known := i'.tracks.2.1
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (a ▸ h)
  rw [a', l.known x e]; nofun
section Peeping
open Blame.Watching (safely_serve safely_via safely_all)
/-- The steps of runs that read no values. -/
def Asking : Asks J C → Prop | .inl _ => True | .inr x => ∃ z, x = .ask z
theorem serve_same {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} {ok : Z → Prop} {P : α → Prop} {h h' : (x : Z) → σ → Prog Z' V' (V x × σ)} (e : ∀ x s, ok x → h x s = h' x s)
    {c : Prog Z V α} (hc : Safely ok P c) (s : σ) : c.serve h s = c.serve h' s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l c ih => exact congrArg (Prog.draw l) (funext fun y => ih y (hc y) s)
  | ask x c ih =>
    show h x s >>= _ = h' x s >>= _
    rw [e x s hc.1]
    exact congrArg _ (funext fun r => ih r.1 (hc.2 r.1) r.2)
def askingOver : (Asks J C ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (J.accounting C) → Prop | .inl (.inl z) => Asking z | .inl (.inr _) => True | .inr _ => False
theorem asking_port {c : Prog (Asks J C) Asks.Val α} (h : Safely Asking (fun _ => True) c) : Safely askingOver (fun _ => True) (port c : J.Over C _ _ α) :=
  safely_via (ok := fun | .inl z => Asking z | .inr _ => True) (by rintro (z | z) e <;> exact ⟨e, fun _ => trivial⟩)
    (safely_via (P := fun _ => True) (k := fun z => call (R := Two Asks.Val (Scheme.Call.Reply J.Y.Γ p.N)) (.inl z)) (fun _ e => And.intro e fun _ => trivial) h)
theorem asking_lift (c : Peeps X α) : Safely Asking (fun _ => True) (lift c : Prog (Asks J C) Asks.Val α) :=
  safely_via (ok := fun _ => True) (P := fun _ => True) (k := fun z => call (R := Asks.Val) (.inl z)) (fun _ _ => And.intro trivial fun _ => trivial) (safely_all (fun _ => trivial) c)
theorem asking_inside {e : Extras J C} {told x} (h : Peeping x) (s) : Safely askingOver (fun _ => True) (inside U e told x s) := by
  rcases x with z | x
  · exact (asking_port (asking_lift _)).map fun _ _ => trivial
  cases x with
  | move x =>
    rcases x with x | x
    · exact (asking_port (asking_lift _)).map fun _ _ => trivial
    · cases x with
      | ask z => exact asking_port ⟨⟨z, rfl⟩, fun _ => trivial⟩
      | _ => exact h.elim
  | ask z =>
    refine Safely.map (P := fun _ => True) (Safely.map (P := fun _ => True) (asking_port ?_) fun _ _ => trivial) fun _ _ => trivial
    cases z with
    | pad l x k => exact Safely.ite (fun _ => (asking_lift _).map fun _ _ => trivial) fun _ => trivial
    | _ => trivial
  | pairs => trivial
  | keys => exact ⟨trivial, fun _ => trivial⟩
  | secret j => exact Safely.map (P := fun _ => True) (Safely.ite (fun _ => And.intro trivial fun _ => trivial) fun _ => trivial) fun _ _ => trivial
  | _ => exact h.elim
/-- The calls of the cheaters do not read the values `e_u`. -/
theorem within_peeping {e : Extras J C} {F told v v'} {c : J.Player C α} (h : Safely Peeping (fun _ => True) c) {s} : within U w e F v told c s = within U w e F v' told c s := by
  unfold within
  refine congrArg _ (serve_same (ok := Asking) (P := fun _ => True) ?_ (safely_serve (ok := fun | .inl z => Asking z | .inr _ => True) ?_
    (safely_serve (ok := askingOver) ?_ (safely_serve (fun _ s h => asking_inside h s) h _) _) _) _)
  · rintro (z | _) s h
    · rfl
    · obtain ⟨z, rfl⟩ := h; rfl
  · rintro (z | z) s e
    · exact ⟨e, fun _ => trivial⟩
    · cases z <;> first | trivial | exact fun _ => trivial
  · rintro ((z | z) | z) s e
    exacts [⟨e, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, e.elim]
end Peeping
theorem laid_slot (y) (m : Wire.Named X.R) : (J.placed y m).slot = (trim (J.placed y m)).slot := rfl
/-- The move that names points. -/
theorem name_move (k : Kit J C U ε) {y m n} (i : Upheld U w key g u) (near : Near D u v) (first : y = none → u.oath.fixed ≠ none ∧ u.board.known ≠ none) :
    Pair U w Q key g (Knit.does (.move (.inl (.name y (J.placed y m) n)))) (Firm.play (.name y (trim (J.placed y m)) n)) u v fun _ u' _ v' => Upheld U w key g u' ∧ Near D u' v' ∧ Grows u u' ∧
      heldOf u' = heldOf u ∧ opened u'.state = opened u.state ∧ u'.front = u.front.note u.state.2.1.desk.book.made (.name y (trim (J.placed y m)) n) := by
  have e : lawWith (onMove U Q key g) (Firm.play (.name y (trim (J.placed y m)) n)) v =
      .pure ((), v.1 + (0, 0, 1), v.2.1.note v.2.2.1.desk.book.made (.name y (trim (J.placed y m)) n), v.2.2) :=
    (lawWith_call (onMove U Q key g) (.inr (.name y (trim (J.placed y m)) n)) v).trans (PMF.pure_map ..)
  unfold Pair
  rw [e]
  refine coupled_pure fun ⟨r, u'⟩ hr => ?_
  have s := acts_does (mem_path.1 hr)
  obtain ⟨l, h⟩ := k.keeps p X J C U w Q ε key g k.fine k.ok (.inr (.move (.inl (.name y (J.placed y m) n)))) u r u' trivial i (by cases y; exacts [first rfl, trivial]) s
  obtain ⟨-, a, -, -, a'⟩ := k.moves p X J C U w Q ε key g k.fine k.ok u u' i
  obtain ⟨-, e₁, e₂⟩ := a' y m n r s
  have c : u'.count = u.count + (0, 0, 1) := (k.recorded p X J C U w Q ε key g k.fine k.ok (.inr (.move (.inl (.name y (J.placed y m) n)))) u r u' s).1
  have most := k.ok.ledger.room.2.2.1
  refine h.imp_right fun i' => ⟨i', ⟨?_, ?_, ?_, ?_⟩, l, (a _ r s).1, by rw [e₁]; rfl, e₂⟩
  · have f : u.state.1 = v.2.1 := congrArg (·.1) near.state
    have f' : u.state.2.1.desk.book.made = v.2.2.1.desk.book.made := congrArg (·.2.1.desk.book.made) near.state
    rw [e₁, f, f']
    exact Prod.ext rfl (congrArg (·.2) near.state)
  · rw [c]; exact near.hash
  · rw [c]; exact near.tries.trans (by simp)
  · have := near.others
    rw [c]; simp only [Prod.snd_add]; push_cast; nlinarith
/-- The cheaters name the points of `C⁺`. -/
theorem Mid.naming (k : Kit J C U ε) {y : Option Item} (made : ∀ z ∈ y, z ∈ u.state.2.1.desk.book.made) (first : y = none → u.oath.fixed ≠ none ∧ u.board.known ≠ none)
    (m : Mid key D N u N' v) : Pair U w Q key g (Knit.naming Z y N) (Firm.naming (cheats U w Z (extras g) b) y N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' ∧ u'.front.names y ≠ none := by
  refine (m.clerk k (x := .name y) rfl (k.fits (.word (.name y)) N u.state _)).bind k ?_
  rintro ⟨a, M⟩ u₁ ⟨a', M'⟩ v₁ ⟨⟨o, T, rfl⟩, rfl, e₂, e₃, i, n, l, f, -⟩
  have made₁ : ∀ z ∈ y, z ∈ u₁.state.2.1.desk.book.made := fun z hz => l.later.made (made z hz)
  refine (name_move k i n fun e => ?_).bind k ?_
  · obtain ⟨x, hw⟩ := Option.ne_none_iff_exists'.1 (first e).1
    exact ⟨by simp [l.fixed x hw], known_later m.inv i l (first e).2⟩
  rintro _ u₂ _ v₂ ⟨i₂, n₂, l₂, h₂, o₂, f₂⟩
  have names := note_names (F := u₁.front) (m := trim (J.placed y a.1)) (n := a.2) made₁
  rw [← f₂] at names
  refine .pure ⟨laid_slot .., ⟨i₂, n₂, by rw [h₂, o₂]; exact e₂, congrArg (· ∪ _) (e₃.trans m.fixed), ?_, fun z hz => ?_, m.off,
    fun c hc => begun_later m.inv i₂ (grows_trans l l₂) (m.begun c hc)⟩, grows_trans l l₂, names.1⟩
  · rw [f₂, f, ← m.front]
    exact note_made (fun _ _ => trivial) made₁
  · exact (names.2 _ hz).imp (fun e => m.named z (f ▸ e)) Eq.symm
/-- A call of `Signers`. -/
theorem Mid.signers (k : Kit J C U ε) (x : Call p) (hx : ∀ a c, x ≠ .nonce a c) (m : Mid key D N u N' v) :
    Pair U w Q key g (Knit.signers x) (Firm.signers x) u v fun a u' a' v' => a = a'.1 ∧ Mid key D N u' N' v' ∧ Grows u u' ∧
      Plays C U.1 Q key (low g) (Firm.signers x) u.state a' u'.state := by
  rw [Knit.signers, Firm.signers, passed_play]
  refine Pair.left ((m.move k (x := .late (.call x fun _ => {})) ⟨⟨id, fun _ _ _ e => by cases e⟩, (fun _ _ _ e => by cases e), fun _ _ _ e => by cases e; exact hx _ _ rfl⟩).mono ?_)
  rintro _ u' a' v' ⟨rfl, m', l, s, -⟩
  exact ⟨rfl, m', l, (path_call (x := Sum.inr _) (R := Two (fun _ => Out) Firm.Move.Reply)).2 s⟩
/-- A call whose reply the cheaters hear. -/
theorem Mid.aloud (k : Kit J C U ε) {x : Call p} (hx : x ≠ .key) (hx' : ∀ a c, x ≠ .nonce a c) (m : Mid key D N u N' v) :
    Pair U w Q key g (Knit.aloud Z x N) (Firm.aloud (cheats U w Z (extras g) b) x N') u v fun a u' a' v' => Mid key D a.2 u' a'.2 v' ∧ Grows u u' ∧
      ∃ r s, Plays C U.1 Q key (low g) (Firm.signers x) u.state r s ∧ Later s u'.state := by
  refine (m.signers k x hx').bind k ?_
  rintro _ u₁ r v₁ ⟨rfl, m₁, l₁, s⟩
  refine (m₁.tell k (x := .hear x r.1) (by cases x <;> first | rfl | exact (hx rfl).elim | exact (hx' _ _ rfl).elim)
    (by intro _; cases x <;> first | rfl | exact (hx' _ _ rfl).elim)).bind k fun a u₂ a' v₂ ⟨_, m₂, l₂⟩ => ?_
  exact .pure ⟨m₂, grows_trans l₁ l₂, r, _, s, l₂.later⟩
/-- The making of a nonce. The simulated reply hides `e_u`, and the cheaters of the ideal run note it. -/
theorem Mid.nonce (k : Kit J C U ε) (marg : Marginal) (a c) (m : Mid key D N u N' v) :
    Pair U w Q key g (Knit.aloud Z (.nonce a c) N) (Firm.aloud (cheats U w Z (extras g) b) (.nonce a c) N') u v fun y u' y' v' => Mid key D y.2 u' y'.2 v' ∧ Grows u u' ∧
      ∃ r s, Plays C U.1 Q key (low g) (Firm.signers (.nonce a c)) u.state r s ∧ Later s u'.state := by
  let x : X.Move := .late (.call (.nonce a c) fun _ => {})
  have one : Pair U w Q key g (Knit.does (.move (.inl x))) (Firm.play x) u v fun y u' y' v' => y = some y' ∧ Upheld U w key g u' ∧ Near D u' v' ∧
      Grows u u' ∧ heldOf u' = heldOf u ∧ u'.front = u.front ∧ opened u'.state = heard (X := X) (opened u.state) (.hear (.nonce a c) y'.1) ∧
      Moves C U.1 Q key (low g) (.inr x) u.state y' u'.state := by
    have c : Coupled (fun (r : Option x.Reply × X.State) (r' : x.Reply × Ideal X) => r.1 = some r'.1 ∧ bare r.2 = bare r'.2.2 ∧
        r'.2.1 = v.1 + (0, 0, 1) ∧ (r'.1, r.2) ∈ (Common.fixed (low g) (Firm.move C U.1 Q key x u.state)).support) 1 0
        ((onDeed U w Q key g (.inr (.move (.inl x))) u).map fun r => (r.1, r.2.state)) ((onMove U Q key g (.inr x) v).map id) := by
      rw [Outside.deed_move (marg p X J C U w Q ε key g k.fine k.ok) ⟨id, fun _ _ _ e => by simp only [x] at e; cases e⟩, PMF.map_id]
      simp only [x, Course.shownMoved, fixed_map, PMF.map_comp]
      exact Coupled.map ((coupled_supp (Blame.move_coupled (C := C) (C' := U.1) (Q := Q) (key := key) (Knitting.low g) (x := x) id m.near.state)).mono
        (fun r r' c => ⟨by rw [← c.1.1], c.1.2, rfl, by rw [← c.1.1]; exact c.2.1⟩) le_rfl le_rfl)
    unfold Pair
    rw [Knit.does, Firm.play, lawWith_call, lawWith_call]
    refine (coupled_supp c.of_map).mono (fun r r' ⟨⟨e₁, e₂, e₃, e₄⟩, hr, _⟩ => ?_) le_rfl le_rfl
    obtain ⟨l, h⟩ := k.keeps p X J C U w Q ε key g k.fine k.ok (.inr (.move (.inl x))) u r.1 r.2 trivial m.inv trivial hr
    obtain ⟨-, s₁, -, s₂, -⟩ := k.moves p X J C U w Q ε key g k.fine k.ok u r.2 m.inv
    have n := ((Run.noted X C Unit (byFun (Knitting.low g)) U.1 Q key).2 x u.state () m.inv.runs.run ((r'.1, r.2.state), ()) (by
      rw [Sworn.law_byFun]; exact (PMF.mem_support_map_iff ..).2 ⟨_, e₄, rfl⟩)).2.2
    refine h.imp_right fun i => ⟨e₁, i, Outside.near_after k.ok.ledger.room.2.2.1 m.near (.inr (.inr rfl)) e₂ e₃
      (k.recorded p X J C U w Q ε key g k.fine k.ok _ u r.1 r.2 hr).1, l, (s₁ x r.1 hr).1, (s₂ _ _ _ r.1 hr).1, ?_, e₄⟩
    have := congrArg Course.Notebook.e n
    obtain ⟨⟨_ | y, y'⟩, v'⟩ := r' <;> exact this
  rw [Knit.aloud, Knit.signers, Firm.aloud, Firm.signers, passed_play, bind_map_left]
  refine one.bind k ?_
  rintro _ u₁ r v₁ ⟨rfl, i, n, l, h, f, o, s⟩
  let M : X.Net (cheats U w Z (extras g) b).σ := { N' with own := (N, heldOf u₁, opened u₁.state) }
  have m₁ : Mid key D N u₁ M v₁ := ⟨i, n, rfl, m.fixed, f ▸ m.front, f ▸ m.named, m.off, fun c hc => begun_later m.inv i l (m.begun c hc)⟩
  let y : X.Word := .hear (.nonce a c) r.1
  have t := m₁.clerk (Q := Q) k (x := y) (f := id) (c := Knit.tell Z (.word (.hear (.nonce a c) r.1)) N) (id_map _).symm (k.fits _ N u₁.state _)
  have same : Firm.tell (cheats U w Z (extras g) b) y M = Firm.tell (cheats U w Z (extras g) b) y N' := by
    have z : heard (opened u₁.state) y = heard (opened u.state) y := by
      rw [o]; obtain ⟨_ | r, _⟩ := r
      exacts [rfl, update_idem ..]
    simp only [Firm.tell, M, m.held, h, z]
    rw [within_peeping (v := opened u₁.state) (v' := opened u.state) (c := Onward.clerk Z y N) ((k.tells p X J C Z (.word (.hear (.nonce a c) r.1)) N u.state fun _ => False).mono (fun _ e => e.2) fun _ _ => trivial)]
  rw [same] at t
  refine t.bind k ?_
  rintro ⟨y₂, _⟩ u₂ y' v₂ ⟨⟨o', T, rfl⟩, -, e₂, e₃, i₂, n₂, l₂, f₂, calm⟩
  refine .pure ⟨⟨i₂, n₂, e₂.trans ?_, e₃.trans m.fixed, f₂ ▸ m₁.front, f₂ ▸ m₁.named, m.off, fun c hc => begun_later i i₂ l₂ (m₁.begun c hc)⟩, grows_trans l l₂, r, _,
    (path_call (x := Sum.inr _) (R := Two (fun _ => Out) Firm.Move.Reply)).2 s, l₂.later⟩
  rw [opened_calm calm, o]
  obtain ⟨_ | r, _⟩ := r
  exacts [rfl, congrArg (fun e => (_, _, e)) (update_idem ..)]
theorem keyed_later (h : u.state.2.1.desk.book.key ≠ none) (l : Grows u u') : u'.state.2.1.desk.book.key ≠ none := by
  obtain ⟨x, hw⟩ := Option.ne_none_iff_exists'.1 h
  simp [l.later.key x hw]
theorem Mid.making (k : Kit J C U ε) (marg : Marginal) (y : Item) (keyed : u.state.2.1.desk.book.key ≠ none) (m : Mid key D N u N' v) :
    Pair U w Q key g (Knit.making Z y N) (Firm.making (cheats U w Z (extras g) b) y N') u v fun a u' a' v' => Mid key D a u' a' v' ∧ Grows u u' ∧
      y ∈ u'.state.2.1.desk.book.made := by
  cases y with
  | attempt a =>
    refine (m.tell k (x := .cover a) rfl).bind k ?_
    rintro ⟨c, M⟩ u₁ ⟨_, M'⟩ v₁ ⟨rfl, m₁, l₁⟩
    exact .map ((m₁.nonce k marg a c).mono fun _ _ _ _ ⟨m₂, l₂, _, _, s, l⟩ =>
      ⟨m₂, grows_trans l₁ l₂, l.made (Sound.Keep.made_by (.inl ⟨_, _, rfl, rfl⟩) (keyed_later keyed l₁) s)⟩)
  | kit a =>
    refine (m.tell k (x := .pool a) rfl).bind k ?_
    rintro ⟨c, M⟩ u₁ ⟨_, M'⟩ v₁ ⟨rfl, m₁, l₁⟩
    exact .map ((m₁.aloud k (x := .kit a c) nofun nofun).mono fun _ _ _ _ ⟨m₂, l₂, _, _, s, l⟩ =>
      ⟨m₂, grows_trans l₁ l₂, l.made (Sound.Keep.made_by (.inr (.inl ⟨_, _, rfl, rfl⟩)) (keyed_later keyed l₁) s)⟩)
  | coin a =>
    exact .map ((m.aloud k (x := .coin a) nofun nofun).mono fun _ _ _ _ ⟨m₂, l₂, _, _, s, l⟩ =>
      ⟨m₂, l₂, l.made (Sound.Keep.made_by (.inr (.inr ⟨_, rfl, rfl⟩)) keyed s)⟩)
/-- The items of a batch. -/
theorem Mid.make (k : Kit J C U ε) (marg : Marginal) (n : Name) (keyed : u.state.2.1.desk.book.key ≠ none) (m : Mid key D N u N' v) :
    Pair U w Q key g (Knit.network Z (.inr (.make n)) N) (Firm.network C (cheats U w Z (extras g) b) (.inr (.make n)) N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  refine Pair.foldlM k (I := fun (a : (Name → X.R.Slot) × J.Net Z.σ) u' (a' : (Name → X.R.Slot) × X.Net (cheats U w Z (extras g) b).σ) v' =>
    a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u') ?_ ⟨rfl, m, grows_refl _⟩
  rintro y ⟨s, M⟩ u₁ ⟨_, M'⟩ v₁ ⟨rfl, m₁, l₁⟩
  refine (m₁.making k marg y (keyed_later keyed l₁)).bind k fun M₂ u₂ M₂' v₂ ⟨m₂, l₂, made⟩ => ?_
  refine (m₂.naming k (y := some y) (fun z hz => by cases hz; exact made) nofun).bind k ?_
  rintro ⟨t, M₃⟩ u₃ ⟨_, M₃'⟩ v₃ ⟨rfl, m₃, l₃, -⟩
  exact .pure ⟨rfl, m₃, grows_trans l₁ (grows_trans l₂ l₃)⟩

end Ordering

end RobustTables.Passes.Onward
