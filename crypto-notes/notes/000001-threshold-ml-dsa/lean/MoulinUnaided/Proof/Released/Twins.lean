import MoulinUnaided.Proof.Released.Sends
import MoulinUnaided.Proof.Many.Last
import Common.Threshold.Abort
/-! # On real messages, the game with late notes runs in step with the game with early notes -/
noncomputable section
namespace MoulinUnaided.Released
open Common Common.Threshold Common.Channels Moulin Classical Function Finset Suite
open IdealSigner (Oracle)

/-! ## Logs that differ in their releases alone -/
section
variable {O O' : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'}
def plainNote : Note τ → Bool := fun y => !(y matches .release _)
theorem mem_notes {w : Log S} {i n y} : y ∈ w.notes i n ↔ w.Noted i n y := by
  rw [Log.notes, List.mem_flatMap]
  constructor
  · rintro ⟨_ | _, h, m⟩
    · dsimp only at m; split_ifs at m with e
      · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
      · cases m
    · cases m
  · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
theorem notes_add {w : Log S} {i n x o l j k} : (w.add (.step i n x o l)).notes j k = (if i = j ∧ n = k then l else []) ++ w.notes j k := by
  simp only [Log.notes, Log.add, List.flatMap_cons]; congr
structure Near (w : Log S) (w' : Log S') : Prop where
  card : S.card w.pub = S'.card w'.pub
  given : S.given w.pub = S'.given w'.pub
  echo : S.echo = S'.echo
  twin : Twin w w'
  notes : ∀ i n, (w.notes i n).filter plainNote = (w'.notes i n).filter plainNote
namespace Near
variable {w : Log S} {w' : Log S'} (e : Near w w') {M : Model S} {M' : Model S'} (b : Bear M M')
include e
theorem symm : Near w' w := ⟨e.card.symm, e.given.symm, e.echo.symm, ⟨e.twin.1.symm, e.twin.2.symm⟩, fun i n => (e.notes i n).symm⟩
theorem noted (i n y) (h : plainNote y = true) : w.Noted i n y = w'.Noted i n y := by
  have := congrArg (y ∈ ·) (e.notes i n)
  simpa only [List.mem_filter, h, and_true, mem_notes] using this
theorem key (i n k) : w.Noted i n (.key k) = w'.Noted i n (.key k) := e.noted _ _ _ rfl
theorem erased (i n k) : w.Noted i n (.erased k) = w'.Noted i n (.erased k) := e.noted _ _ _ rfl
theorem token (i n k) : w.Noted i n (.token k) = w'.Noted i n (.token k) := e.noted _ _ _ rfl
theorem party : w.Party = w'.Party := by unfold Log.Party; rw [e.card]
theorem born : w.Born = w'.Born := by unfold Log.Born; simp only [e.given, e.party, e.twin.2, e.key]
theorem clean : w.Clean = w'.Clean := by unfold Log.Clean; simp only [e.party, e.twin.1]
theorem serves : w.Serves = w'.Serves := by
  unfold Log.Serves Log.Holds Log.Approved Log.Echoed; simp only [e.given, e.party, e.twin.2, e.key, e.erased, e.token, e.echo]
include b
theorem honest : M.Honest w = M'.Honest w' := by unfold Model.Honest; simp only [e.party, e.twin.1, e.erased, b.2]
theorem enough : M.Enough w = M'.Enough w' := by unfold Model.Enough; rw [e.honest b]
theorem fit : M.Fit w = M'.Fit w' := by unfold Model.Fit; rw [e.honest b, b.1]
theorem agreed : M.Agreed w = M'.Agreed w' := by unfold Model.Agreed; rw [e.enough b, e.party, e.twin.2]
theorem reach {s h₀ h} (r : M.Reach w s h₀ h) : M'.Reach w' s h₀ h := by
  induction r with
  | first => exact .first
  | next _ a ih => exact .next ih (e.agreed b ▸ a)
theorem line {s h₀ h} (r : M.Line w s h₀ h) : M'.Line w' s h₀ h := by
  induction r with
  | first => exact .first
  | next _ a c p ih => exact .next ih (e.agreed b ▸ a) c (by simpa only [e.party, e.twin.2, e.key] using p)
theorem protects {s h} (p : M.Protects w s h) : M'.Protects w' s h :=
  ⟨e.born ▸ p.1, fun h' r => e.fit b ▸ p.2 h' (e.symm.reach ⟨b.1.symm, b.2.symm⟩ r)⟩
theorem live {s p r} (l : M.Live w s p r) : M'.Live w' s p r := by
  refine ⟨e.twin.1 ▸ l.1, e.twin.2 ▸ l.2.1, ?_, ?_, e.protects b l.2.2.2.2.1, e.line b l.2.2.2.2.2⟩
  · have := l.2.2.1; unfold Log.Ready at this ⊢; rwa [← e.clean, ← e.serves]
  · have := l.2.2.2.1; unfold Model.Fitting at this ⊢; rwa [← e.clean, ← b.1]
end Near
theorem line_reach {M : Model S} {w s h₀ h} (r : M.Line w s h₀ h) : M.Reach w s h₀ h := by
  induction r with
  | first => exact .first
  | next _ a _ _ ih => exact .next ih a
end

/-! ## One move in both games -/
variable {f : Functions} {Q : Caps} {α : Type}
abbrev Later (f : Functions) (Q : Caps) := Real (protocol Q) (suite f)
theorem step_late (i n x s) : (Later f Q).step i n x () s =
    (fun r => ((r.1.1, notes n (x.map id (·.1)) s.1 r.1.2), r.2)) <$> (Early f Q).step i n x () s := by
  have e (ok e) : (protocol Q).inStep (suite f) (RO' := Oracle.Answer) (fun x => call x) ok e =
      (MoulinUnaided.protocol Q).inStep (suite f) (RO' := Oracle.Answer) (fun x => call x) ok e := by
    funext y t; rcases y with (_ | _) | _ <;> rfl
  simp only [e, Common.serve_map, _root_.map_bind, bind_map_left, map_pure]
  rfl
theorem wired_allows {P : Protocol τ Oracle Oracle.Answer rounds} {w : Log (Real P (suite f))} {i n x} : (wired (capped P.onBoard Q)).allows w i n x ↔
    (attempts fun c => x.map id (·.1) = .inl c ∨ ∃ i n, w.Started i n c).encard ≤ Q.attempts := by
  have s : (plain w).Started = w.Started := by
    funext i n t
    simp only [Log.Started, plain, List.mem_map, eq_iff_iff]
    constructor
    · rintro ⟨_, _, ⟨_, _, x | x, o, l⟩ | _, h, e⟩ <;> cases e; exact ⟨_, _, h⟩
    · rintro ⟨o, l, h⟩; exact ⟨_, _, _, h, rfl⟩
  simp only [wired, capped, s]
/-- The late log after a step with the reply r. -/
def after (c : Config (Early f Q)) (w : Log (Later f Q)) (i n : ℕ) (x) (r : (Move.step (S := Early f Q) i n x).Reply) : Log (Later f Q) :=
  Option.elim r w fun o => w.add (.step i n x o.1 (notes n (x.map id (·.1)) (c.state i).1 o.2))
theorem answer_step {c : Config (Early f Q)} {w : Log (Later f Q)} (h : Twin c.log w) (i n x) :
    (wired (board Q)).answer (S := Later f Q) (.step i n x) ⟨w, c.state, c.shared⟩ =
    (fun r => (Option.map (fun o => (o.1, notes n (x.map id (·.1)) (c.state i).1 o.2)) r.1,
      (⟨after c w i n x r.1, r.2.state, r.2.shared⟩ : Config (Later f Q)))) <$> (wired (MoulinUnaided.model Q)).answer (S := Early f Q) (.step i n x) c := by
  have link (bad i) : (Later f Q).link bad i = (Early f Q).link bad i := funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
  have e : (¬ w.Corrupt i ∧ (wired (board Q)).allows (S := Later f Q) w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)) ↔
      ¬ c.log.Corrupt i ∧ (wired (MoulinUnaided.model Q)).allows (S := Early f Q) c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
    rw [board, MoulinUnaided.model, wired_allows, wired_allows, ← h.1, ← h.2]
  by_cases q : ¬ c.log.Corrupt i ∧ (wired (MoulinUnaided.model Q)).allows (S := Early f Q) c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)
  · refine (if_pos (e.2 q)).trans (Eq.trans ?_ (congrArg _ (if_pos q).symm))
    have s := step_late (f := f) (Q := Q) i n x (c.state i)
    show (sample (PMF.pure ()) >>= fun _ => ((Later f Q).step i n x () (c.state i)).serve ((Later f Q).link w.Corrupt i) c.shared >>= _) =
      _ <$> (sample (PMF.pure ()) >>= fun _ => ((Early f Q).step i n x () (c.state i)).serve ((Early f Q).link c.log.Corrupt i) c.shared >>= _)
    generalize (Later f Q).step i n x () (c.state i) = p at s ⊢
    generalize (Early f Q).step i n x () (c.state i) = p' at s ⊢
    subst s
    rw [link, ← h.1, _root_.map_bind]
    refine congrArg _ (funext fun _ => ?_)
    erw [Common.serve_map, bind_map_left, _root_.map_bind]; rfl
  · refine (if_neg (mt e.1 q)).trans (Eq.trans ?_ (congrArg _ (if_neg q).symm)); rfl
theorem answer_ideal {c : Config (Early f Q)} {w : Log (Later f Q)} (h : Twin c.log w) (a z) :
    (wired (board Q)).answer (S := Later f Q) (.ideal a z) ⟨w, c.state, c.shared⟩ =
    (fun r => (r.1, (⟨w, r.2.state, r.2.shared⟩ : Config (Later f Q)))) <$> (wired (MoulinUnaided.model Q)).answer (S := Early f Q) (.ideal a z) c := by
  by_cases q : ∀ i ∈ a, c.log.Corrupt i
  · refine (if_pos (h.1 ▸ q)).trans (Eq.trans ?_ (congrArg _ (if_pos q).symm))
    simp only [← h.1, Functor.map_map]; rcases z with _ | _ <;> rfl
  · refine (if_neg (h.1 ▸ q)).trans (Eq.trans ?_ (congrArg _ (if_neg q).symm)); rfl

/-- What holds in each reachable state of the early game, with the late log w beside it. -/
structure Inv (c : Config (Early f Q)) (w : Log (Later f Q)) : Prop where
  named : Named c.log.Corrupt c.shared.1.1
  tidy : ∀ i, Tidy i (c.state i).1 (c.state i).2.sent
  first : ∀ i n sid a msg k V, (c.state i).1.runs n = some (.online sid a msg k V) → c.log.Noted i n (.release [])
  signer : ∀ i n y, c.log.Noted i n (.release y) → ∃ r, c.log.Started i n (.sign r) ∧ i ∈ r.signers
  one : ∀ i n t t', c.log.Started i n t → c.log.Started i n t' → t = t'
  near : Near c.log w
  late : ∀ i n y, w.Noted i n (.release y) → c.log.Noted i n (.release []) ∧ ∃ σ e o l, .step i n (.inr (.sum σ, e)) o l ∈ c.log.events
  exact : ∀ i n x o l y, .step i n x o l ∈ w.events → .release y ∈ l → (∃ σ e, x = .inr (.sum σ, e)) ∧ ∃ v, o.2 = [.padded v]
variable {c : Config (Early f Q)} {w : Log (Later f Q)}
theorem filter_notes {n x m l} : (notes n x m l).filter plainNote = l.filter plainNote := by
  rw [notes]
  change (l.filter plainNote ++ _).filter plainNote = _
  cases releases n x m <;> simp [show ∀ y, plainNote (.release y) = false from fun _ => rfl]
theorem Inv.step (I : Inv c w) (i n x) : Leaves (fun r => Inv r.2 (after c w i n x r.1) ∧
    ∀ o ∈ r.1, earlier f x o.1.2 (notes n (x.map id (·.1)) (c.state i).1 o.2) = o.2)
    ((wired (MoulinUnaided.model Q)).answer (S := Early f Q) (.step i n x) c) := by
  rw [Model.answer]
  split_ifs with ok
  swap; · exact ⟨I, nofun⟩
  refine Core.leaves_seq _ fun _ => Hop.leaves_bind (step_leaves (I.tidy i) I.named x) fun ⟨⟨⟨o, l⟩, u⟩, z⟩ ⟨g, td, ⟨t, T, len⟩, pad⟩ => ?_
  have up {j k y} (q : c.log.Noted j k y) : (c.log.add (.step i n x o l)).Noted j k y := noted_add.2 (.inl q)
  have st {P : ℕ → Machine × (suite f).Local → Prop} (j) (h₁ : P i u) (h₂ : j ≠ i → P j (c.state j)) :
      P j (@update _ _ (fun _ _ => propDecidable _) c.state i u j) := by
    by_cases e : j = i
    · subst e; rw [@update_self _ _ (fun _ _ => propDecidable _)]; exact h₁
    · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ e]; exact h₂ e
  have inl {y} (e : x.map id (·.1) = .inl y) : x = .inl y := by cases x; exacts [congrArg _ (Sum.inl.inj e), nomatch e]
  refine ⟨⟨corrupt_add.symm ▸ g, fun j => st (P := fun j u => Tidy j u.1 u.2.sent) j td fun _ => I.tidy j,
    fun j k => st (P := fun j u => ∀ sid a msg y V, u.1.runs k = some (.online sid a msg y V) → (c.log.add (.step i n x o l)).Noted j k (.release []))
      j (fun sid a msg y V q => ?_) fun _ _ _ _ _ _ q => up (I.first _ _ _ _ _ _ _ q), fun j k y q => ?_, fun j k t t' q q' => ?_,
    ⟨rfl, rfl, rfl, ⟨corrupt_add.trans (I.near.twin.1.trans corrupt_add.symm), ?_⟩, fun j k => ?_⟩, fun j k y q => ?_, fun j k x' o' l' y q m => ?_⟩, ?_⟩
  · rcases T with ⟨S, -⟩ | ⟨_, _, _, _, _, _, -, -, -, e, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, -, run, -, e, -⟩
    · exact up (I.first _ _ _ _ _ _ _ (S.old _ _ _ _ _ _ q))
    · rcases set_online (e ▸ q :) with ⟨rfl, -⟩ | ⟨-, q⟩
      exacts [noted_add.2 (.inr ⟨rfl, rfl, List.mem_cons_self⟩), up (I.first _ _ _ _ _ _ _ q)]
    · rcases set_online (e ▸ q :) with ⟨rfl, -⟩ | ⟨-, q⟩
      exacts [up (I.first _ _ _ _ _ _ _ run), up (I.first _ _ _ _ _ _ _ q)]
  · rcases noted_add.1 q with v | ⟨rfl, rfl, v⟩
    · exact (I.signer _ _ _ v).imp fun _ => .imp_left fun q => started_add.2 (.inl q)
    rcases T with ⟨-, -, b, -⟩ | ⟨_, _, _, _, b, _, e, ld, -⟩ | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, e, -⟩
    · exact (b _ v).elim
    · exact ⟨_, started_add.2 (.inr ⟨rfl, rfl, inl e⟩), ((I.tidy _).held.loaded _ _ ld).1⟩
    · cases (show l = [] from e) ▸ v
  · rcases started_add.1 q with v | ⟨e₁, e₂, v⟩ <;> rcases started_add.1 q' with v' | ⟨e₃, e₄, v'⟩
    · exact I.one _ _ _ _ v v'
    · exact (ok.2.2 (by rw [v']; rfl) _ (e₃ ▸ e₄ ▸ v)).elim
    · exact (ok.2.2 (by rw [v]; rfl) _ (e₁ ▸ e₂ ▸ v')).elim
    · exact Sum.inl.inj (v.symm.trans v')
  · funext j k t; exact propext (started_add.trans (I.near.twin.2 ▸ started_add.symm))
  · simp only [after, Option.elim, notes_add, List.filter_append, I.near.notes]
    split_ifs; exacts [by rw [filter_notes], rfl]
  · rcases noted_add.1 q with v | ⟨rfl, rfl, v⟩
    · exact (I.late _ _ _ v).imp up fun ⟨_, _, _, _, q⟩ => ⟨_, _, _, _, List.mem_cons_of_mem _ q⟩
    obtain ⟨σ, _, _, _, _, _, _, e, run, -⟩ := releases_eq (release_mem v)
    refine ⟨up (I.first _ _ _ _ _ _ _ run), ?_⟩
    rcases x with _ | ⟨y, p⟩ <;> cases e
    exact ⟨_, _, _, _, List.mem_cons_self⟩
  · rcases List.mem_cons.1 q with q | q
    swap; · exact I.exact _ _ _ _ _ _ q m
    cases q
    obtain ⟨σ, _, _, _, _, _, _, e, -⟩ := releases_eq (release_mem m)
    refine ⟨?_, pad _ (release_mem m)⟩
    rcases x with _ | ⟨y, p⟩ <;> cases e
    exact ⟨_, _, rfl⟩
  · rintro _ ⟨⟩
    unfold earlier
    change List.filter plainNote _ ++ _ = l
    rw [filter_notes]
    rcases T with ⟨-, -, b, -, s⟩ | ⟨_, _, _, _, _, _, e, -, -, -, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, e, -, -, -, -, rfl, -⟩
    · rw [if_neg, List.append_nil, List.filter_eq_self]
      · intro y hy; cases y <;> first | rfl | exact (b _ hy).elim
      · rintro ⟨u, v⟩
        rcases x with (_ | _ | r | _ | _) | _ <;> first | cases u | skip
        rw [s ⟨r, rfl⟩] at len
        exact v (List.length_eq_zero_iff.1 len)
    · rw [inl e, if_pos ⟨rfl, fun u => by rw [u] at len; cases len⟩]; rfl
    · rcases x with _ | _ <;> first | cases e | skip
      rw [if_neg fun u => nomatch u.1]; rfl
theorem Inv.ideal (I : Inv c w) (a z) : Leaves (fun r => Inv r.2 w) ((wired (MoulinUnaided.model Q)).answer (S := Early f Q) (.ideal a z) c) := by
  rw [Model.answer]
  split_ifs
  swap; · exact I
  refine Leaves.map _ (Leaves.mono (P := fun r => Named c.log.Corrupt r.2.1.1) ?_ fun _ g =>
    ⟨g, I.tidy, I.first, I.signer, I.one, I.near, I.late, I.exact⟩)
  rcases z with y | y
  · refine Leaves.map _ ?_
    rw [via_self]
    exact (prep_leaves a y I.named).mono fun _ q => q.1
  · exact Core.leaves_map _ fun _ => I.named
theorem corrupt_early (i) : (wired (MoulinUnaided.model Q)).answer (S := Early f Q) (.corrupt i) c = pure (none, c) := by
  simp only [Model.answer, wired, false_and, if_false]
theorem corrupt_late (i) (c : Config (Later f Q)) : (wired (board Q)).answer (S := Later f Q) (.corrupt i) c = pure (none, c) := by
  simp only [Model.answer, wired, false_and, if_false]
theorem inv_start (C : Finset ℕ) (s) : Inv (f := f) (Q := Q) ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, .init _), (.empty, s), .init _, fun _ => none⟩
    ⟨(), C.toList.map .corrupt⟩ := by
  have no {S : Scheme τ Oracle Oracle.Answer} (i n) : (⟨(), C.toList.map .corrupt⟩ : Log S).notes i n = [] := by simp [Log.notes]
  exact ⟨nofun, fun _ => tidy_init, nofun, fun _ _ _ q => by simp [Log.Noted] at q, fun _ _ _ _ q => by simp [Log.Started] at q,
    ⟨rfl, rfl, rfl, ⟨by funext; simp [Log.Corrupt], by funext; simp [Log.Started]⟩, fun _ _ => by rw [no, no]⟩,
    fun _ _ _ q => by simp [Log.Noted] at q, fun _ _ _ _ _ _ q => by simp at q⟩

/-! ## The two games -/
/-- The late state is the early one with another log. -/
def Beside' (c : Config (Early f Q)) (c' : Config (Later f Q)) : Prop := c' = ⟨c'.log, c.state, c.shared⟩ ∧ Inv c c'.log
theorem stepExact (h : Exact) : StepExact := fun f Q i n x e s y r => by
  obtain ⟨z, val, sid, t, a, msg, σ, v, W, D, dw, q⟩ := h i n _ _ y r
  refine ⟨z, val, sid, t, a, msg, σ, v, W, D, dw, congrArg (_ >>= ·) (funext fun b => ?_)⟩
  show (Prog.serve _ (_ <$> s.1.step i n (.inr x)) _ >>= _) = _
  rw [q]
  refine congrArg (Prog.ask _) (funext fun A => ?_)
  show ((protocol Q).code (suite f) (_ >>= _) >>= _) = _
  rw [Protocol.code, via_bind, LawfulMonad.bind_assoc]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  have : notes n (.inr x) s.1 [] = [.release y] := by rw [notes, r]; rfl
  rw [← this]; rfl
theorem wireExact : WireExact := fun f Q C A s => by
  refine (Leaves.serve (B := fun c' => ∃ c, Beside' c c') _ (fun x ⟨w, _, _⟩ ⟨c, e, I⟩ => ?_) _ _ ⟨_, rfl, inv_start C s⟩).mono
    fun _ ⟨_, _, I⟩ => I.exact
  cases e
  cases x with
  | oracle z => exact fun _ => ⟨c, rfl, I⟩
  | step i n x => rw [answer_step I.near.twin]; exact Leaves.map _ ((I.step i n x).mono fun r q => ⟨r.2, rfl, q.1⟩)
  | corrupt i => rw [corrupt_late]; exact ⟨c, rfl, I⟩
  | ideal a z => rw [answer_ideal I.near.twin]; exact Leaves.map _ ((I.ideal a z).mono fun r q => ⟨r.2, rfl, q⟩)
open Many in
theorem play_sim (C : Finset ℕ) (A : Adversary (Early f Q) α) : Sim (fun r r' => r.1 = r'.1 ∧ Beside' r.2 r'.2)
    ((wired (MoulinUnaided.model Q)).play C A) ((wired (board Q)).play C fun w => (A w).via (fromEarly f Q)) := by
  refine .draw _ fun s => ?_
  show Sim _ (Prog.serve _ _ _) (Prog.serve _ (Prog.via _ _) _)
  rw [serve_via]
  refine Sim.serve (Rel := Beside') (fun x c ⟨w, _, _⟩ _ ⟨e, I⟩ => ?_) _ (Prog.Calls.none _ 0) ⟨rfl, inv_start C s⟩
  cases e
  cases x <;> simp only [fromEarly, Common.serve_map, serve_call]
  · exact .ask _ fun _ => .ret ⟨rfl, rfl, I⟩
  · rw [answer_step I.near.twin, Functor.map_map]
    refine ((Sim.refl _).leaves (I.step ..)).right fun ⟨o, c'⟩ _ ⟨e, q, u⟩ => e ▸ .ret ⟨?_, rfl, q⟩
    cases o; exacts [rfl, congrArg (fun l => some (_, l)) (u _ rfl).symm]
  · rw [corrupt_early, corrupt_late]; exact .ret ⟨rfl, rfl, I⟩
  · rw [answer_ideal I.near.twin]
    exact ((Sim.refl _).leaves (I.ideal ..)).right fun _ _ ⟨e, q⟩ => e ▸ .ret ⟨rfl, rfl, q⟩
theorem half_le {Z : Type} {V : Z → Type} {p q : Prog Z V Prop} (h : Many.Half (· → ·) p q) : p.Le q := by
  have := h .ret .ret fun _ _ => .ret
  rwa [show p.bind .ret = p from bind_pure p, show q.bind .ret = q from bind_pure q] at this
/-- A goal of the early game that gives a goal of the late game in related states is reached at most as often. -/
theorem adv_le {win : Goal (Early f Q) α} {win' : Goal (Later f Q) α} (C : Finset ℕ) (A : Adversary (Early f Q) α) {P : α × Config (Early f Q) → Prop}
    (l : Leaves P ((wired (MoulinUnaided.model Q)).play C A)) (h : ∀ a c c', Inv c c'.log → P (a, c) → Many.Half (· → ·) (win a c) (win' a c')) :
    (wired (MoulinUnaided.model Q)).adv (.random Oracle.law) C win A ≤ (wired (board Q)).adv (.random Oracle.law) C win' fun w => (A w).via (fromEarly f Q) :=
  Prog.Le.pr _ (half_le (((play_sim C A).1.leaves l).bind fun ⟨a, c⟩ ⟨_, c'⟩ ⟨⟨e, b⟩, p⟩ => by cases e; exact h a c c' b.2 p))
theorem forged_half {c' : Config (Later f Q)} (I : Inv c c'.log) {P P'} (a : Forgery τ)
    (h : (wired (board Q)).Protects c'.log true a.origin → P c.log a → P' c'.log a) :
    Many.Half (· → ·) ((wired (MoulinUnaided.model Q)).forged 4 P a c) ((wired (board Q)).forged 4 P' a c') :=
  ((Many.Half.refl _).map (U := fun u v => u → v ∧ (wired (board Q)).Protects c'.log true a.origin) fun _ _ e u =>
    have := I.near.protects (M := wired (MoulinUnaided.model Q)) (M' := wired (board Q)) ⟨rfl, rfl⟩ u.2
    ⟨⟨e ▸ u.1, this⟩, this⟩).map fun _ _ e u => ⟨(e u.1).1, h (e u.1).2 u.2⟩
theorem wireStronger : WireStronger := fun f Q C A => adv_le C A (Core.leaves_true _) fun a c c' I _ => forged_half I a fun _ new y h l ⟨r, p, en, all, _⟩ => by
  have b : Bear (wired (MoulinUnaided.model Q) : Model (Early f Q)) (wired (board Q) : Model (Later f Q)) := ⟨rfl, rfl⟩
  have up {j} (q : c'.log.Released y j r) : c.log.Answered j r :=
    let ⟨i, e, n, s, q⟩ := q; ⟨[], i, e, n, I.near.twin.2 ▸ s, (I.late _ _ _ q).1⟩
  refine new h (I.near.symm.line ⟨rfl, rfl⟩ l) ⟨r, p, ?_, fun j m hon => up (all j m (I.near.honest b ▸ hon)), fun _ j _ ⟨_, i, e, n, s, q⟩ => ⟨?_, nofun⟩⟩
  · rw [I.near.enough b]
    exact en.trans (card_le_card fun j m => mem_filter.2 ⟨(mem_filter.1 m).1, (mem_filter.1 m).2.imp_left up⟩)
  · obtain ⟨r', s', m⟩ := I.signer _ _ _ q
    cases I.one _ _ _ _ s s'
    exact e ▸ m
end MoulinUnaided.Released
