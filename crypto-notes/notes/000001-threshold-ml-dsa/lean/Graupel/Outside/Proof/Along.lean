import Graupel.Outside.Proof.Hosts
/-! The two games go along until untrue bytes pass -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Common.Hop (eval eval_pure eval_bind eval_map eval_call eval_each eval_via fixed_eval noDraw_pure noDraw_bind noDraw_map noDraw_via noDraw_call noDraw_each)
open scoped ENNReal

section General
variable {Q α β σ τ : Type} {R : Q → Type}
theorem coupled_support {Rel : α → β → Prop} {I : α → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (h : ∀ a ∈ p.support, I a) : Coupled (fun a b => Rel a b ∧ I a) 1 0 p p' := fun F F' h1 hF =>
  (mean_mono p (g' := fun a => if I a then F a else 0) fun a ha => by rw [if_pos (h a ha)]).trans
    (c _ F' (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b r => by
      split_ifs with i; exacts [hF a b ⟨r, i⟩, zero_le])
/-- Two hosts that agree until the first is bad. -/
theorem until_first {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  have bad (c : Prog Q R α) {β : Type} (l : PMF β) (Rel : α × σ → β → Prop) (s) (hb : Bad s) :
      Coupled (fun r r' => Bad r.2 ∨ Rel r r') 1 0 (lawWith h c s) l := fun F F' _ hF => by
    rw [one_mul, add_zero]
    refine mean_le _ fun a ha => le_mean _ fun b _ => hF a b (.inl (lawWith_inv (Inv := Bad) stays c hb a ha))
  induction c generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun b b' e => by subst e; exact ih b hs
  | ask x k ih =>
    simpa [lawWith] using (hh x s t hs).bind (f := fun r => lawWith h (k r.1) r.2)
      (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · exact bad _ _ _ _ e
        · have := ih r.1 e2; rwa [e1] at this ⊢
end General

variable {Λ : Form} {D : Finset Member} {C : Finset Party} {g : (z : Oracle) → z.Ans} {k : Λ.W.Dealt} {table : Table}
  {P : Party → Secrets}
variable (g) in
def Wrong (state : Party → Λ.State) : Prop := ∃ i, Took g { (state i).base.secrets with id := i } (state i)
theorem wrong_set {st : Party → Λ.State} {i u} (keep : Keeps (st i) u) (b : Wrong g st) : Wrong g (setAt st i u) := by
  obtain ⟨j, l, hl, no⟩ := b
  refine ⟨j, l, ?_⟩
  by_cases e : j = i
  · subst e; rw [setAt_self, keep.1]; exact ⟨keep.2.2 l hl, no⟩
  · rw [setAt_of_ne e]; exact ⟨hl, no⟩
theorem wrong_new {st : Party → Λ.State} {u p} (e : u.base.secrets = p) (t : Took g p u) : Wrong g (setAt st p.id u) :=
  ⟨p.id, by rw [setAt_self, e]; exact t⟩
theorem near_set {st : Party → Λ.State} {st' v x i u s v'} (h : ∀ j, Near g x (P j) (st j) (st' j) (v j)) (n : Near g x (P i) u s v')
    (j) : Near g x (P j) (setAt st i u j) (setAt st' i s j) (update v i v' j) := by
  by_cases e : j = i
  · subst e; rw [setAt_self, setAt_self, update_self]; exact n
  · rw [setAt_of_ne e, setAt_of_ne e, update_of_ne e]; exact h j
theorem eval_untrue (state : Party → Λ.State) : eval g (Λ.Untrue state) = Wrong g state := by
  unfold Form.Untrue Wrong Took TrueLine
  rw [eval_map, eval_each]
  simp only [eval_mapM, eval_map, List.mem_map]
  exact propext (exists_congr fun i => ⟨fun ⟨_, ⟨l, m, e⟩, n⟩ => ⟨l, m, e ▸ n⟩, fun ⟨l, m, n⟩ => ⟨_, ⟨l, m, rfl⟩, n⟩⟩)
theorem quiet_untrue (state : Party → Λ.State) : NoDraw (Λ.Untrue state) := noDraw_map _ (noDraw_each fun _ =>
  quiet_mapM (fun _ => noDraw_map _ (noDraw_bind (quiet_blocks _ _) fun _ => quiet_output _ _ _)) _)
theorem hostL_inl (s : Left (Λ := Λ) D) (z) : hostL g (.oracle (.inl z)) s = .pure (g z, s) := rfl
theorem hostR_inl (w : Right k.1) (z) : hostR D C g k table (.oracle (.inl z)) w = .pure (g z, w) := rfl
theorem hostL_inr (s : Left (Λ := Λ) D) (z) : hostL g (.oracle (.inr z)) s = (ro G.dist z s.2).map fun r => (r.1, s.1, r.2) := by
  rcases e : s.2 z with _ | v
  · rw [ro_none _ e, PMF.map_comp]
    show fixed g (_ <$> (keeps G.dist (.inr z) s.2).bind _) = _
    simp only [keeps, e]; rfl
  · rw [ro_some _ e, PMF.pure_map]
    show fixed g (_ <$> (keeps G.dist (.inr z) s.2).bind _) = _
    simp only [keeps, e]; rfl
theorem hostR_inr (w : Right k.1) (z) : hostR D C g k table (.oracle (.inr z)) w =
    (ro G.dist z w.1.2).map fun r => (r.1, (w.1.1, r.2), w.2) := by
  rcases e : w.1.2 z with _ | v
  · rw [ro_none _ e, PMF.map_comp]
    show fixed g (_ <$> Prog.serve _ (_ <$> (keeps G.dist (.inr z) w.1.2).bind _) _) = _
    simp only [keeps, e]; rfl
  · rw [ro_some _ e, PMF.pure_map]
    show fixed g (_ <$> Prog.serve _ (_ <$> (keeps G.dist (.inr z) w.1.2).bind _) _) = _
    simp only [keeps, e]; rfl
theorem hostL_corrupt (s : Left (Λ := Λ) D) (i) : hostL g (.corrupt i) s = .pure (none, s) := by
  unfold hostL answerL
  rw [show (Λ.model D).answer (.corrupt i) s.1.1 = pure (none, s.1.1) from congrArg pure (if_neg fun c => c.1)]; rfl
theorem hostR_corrupt (w : Right k.1) (i) : hostR D C g k table (.corrupt i) w = .pure (none, w) := rfl
theorem wrong_stays (x : Move (Λ.scheme D)) (s : Left (Λ := Λ) D) (b : Wrong g s.1.1.state) :
    ∀ r ∈ (hostL g x s).support, Wrong g r.2.1.1.state := by
  have pure {y : x.Reply} : ∀ r ∈ (PMF.pure (y, s)).support, Wrong g r.2.1.1.state := fun r e =>
    (PMF.mem_support_pure_iff _ _).1 e ▸ b
  rcases x with (z | z) | ⟨i, r, c⟩ | i | ⟨c, x⟩
  · exact pure
  · rw [hostL_inr]; rintro _ e; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 e; exact b
  · rw [hostL_step]; split_ifs
    swap; · exact pure
    rintro _ e; obtain ⟨a, m, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 e
    exact wrong_set (move_keeps i c a m) b
  · rw [hostL_corrupt]; exact pure
  · rw [hostL_ideal]; split_ifs
    swap; · exact pure
    rintro _ e; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 e; exact b

variable (C g k P) in
structure Inv (s : Left (Λ := Λ) D) (w : Right k.1) : Prop where
  shared : s.1.1.shared = (k, w.1.1.2)
  table : s.2 = w.1.2
  record : s.1.2 = w.2.2
  log : SameLog s.1.1.log w.2.1.log
  corrupt : s.1.1.log.Corrupt = (· ∈ C)
  near : ∀ i, Near g k.1 (P i) (s.1.1.state i) (w.2.1.state i) (w.1.1.1 i)
/-- The entry of the record for one attempt, on two ciphertexts. -/
def entryOf (read : ℕ → Ciphertext → ℕ) (F : Primitives Λ.E) (p : Secrets) (i : Party) (r : ℕ) (view : Digest) (a : Attempt)
    (c : Challenge) (l : Fin P4) (ctv ctb : Ciphertext) : Option Release.Entry :=
  if read P4 ctv = l ∧ read Graupel.P ctb = 0 then some (i, r, ⟨view, a, F.hash (.lock (F.hash (.ciphertext ctv))
    fun j => F.hash (.half (Λ.V.switch p.id p.table j (if j = 4 then ctb else minusValue ctv l)).2))⟩,
    ⟨view, a, F.hash (.ciphertext (p.table.ctResponse c))⟩) else none
theorem entries_left {s : Config (Λ.scheme D)} {i : Party} {u : Λ.State} (hu : s.state i = u) {r v' z o n t rid view live}
    (e : u.base.run r = .told t rid view live) :
    Λ.entries D s (.step i r (.inr (.values v', z))) (some (.responseShares o, n)) = (List.finRange 56).filterMap fun a =>
      (live a).bind fun kk => (v' a).bind fun l => entryOf (Release.plaintext (fun j => (s.state j : Λ.State).base) t.signers)
        (Λ.named u.entries) u.base.secrets i r ((Λ.named u.entries).hash (.values view v')) a kk.2.2 l
        (if i ∈ Λ.light ∧ ¬ Λ.lists.ahead then u.kept r a else Λ.V.value u.base.secrets.table kk.1.block.2.1 a.position kk.2.2)
        (if i ∈ Λ.light ∧ ¬ Λ.lists.ahead then (z.cts a).ct else
          Λ.V.reject u.base.secrets.table kk.1.block.2.1 a.position (rangeOf l)) := by
  subst hu
  simp only [Form.entries, e, entryOf]
theorem entries_right {x : Λ.W.Entries} {b : Config (Graupel.scheme (Λ.named x) Λ.T Λ.N)} {i : Party} {u : Graupel.State Λ.E}
    (hu : b.state i = u) {r v' o n t rid view live} (e : u.run r = .told t rid view live) :
    Release.entries (Λ.named x) Λ.T Λ.N b (.step i r (.inr (.values v'))) (some (.responseShares o, n)) =
      (List.finRange 56).filterMap fun a => (live a).bind fun kk => (v' a).bind fun l =>
        entryOf (Release.plaintext b.state t.signers) (Λ.named x) u.secrets i r ((Λ.named x).hash (.values view v')) a kk.2.2 l
          (Λ.V.value u.secrets.table kk.1.block.2.1 a.position kk.2.2)
          (Λ.V.reject u.secrets.table kk.1.block.2.1 a.position (rangeOf l)) := by
  subst hu
  simp only [Release.entries, e]
  refine congrArg (List.filterMap · (List.finRange 56)) (funext fun a => congrArg (Option.bind _) (funext fun _ =>
    congrArg (Option.bind _) (funext fun _ => ?_)))
  unfold entryOf
  exact if_congr Iff.rfl rfl rfl
theorem entries_idle {x : Λ.W.Entries} {s : Config (Λ.scheme D)} {b : Config (Graupel.scheme (Λ.named x) Λ.T Λ.N)} {i : Party}
    {r v' z o n} (e : ∀ t rid view live, (s.state i : Λ.State).base.run r ≠ .told t rid view live)
    (e' : ∀ t rid view live, (b.state i : Graupel.State Λ.E).run r ≠ .told t rid view live) :
    Λ.entries D s (.step i r (.inr (.values v', z))) (some (.responseShares o, n)) =
      Release.entries (Λ.named x) Λ.T Λ.N b (.step i r (.inr (.values v'))) (some (.responseShares o, n)) := by
  simp only [Form.entries, Release.entries]
attribute [irreducible] entryOf
theorem entries_eq {s : Config (Λ.scheme D)} {b : Config (Graupel.scheme (Λ.named k.1) Λ.T Λ.N)} {v : Party → Seen}
    (near : ∀ i, Near g k.1 (P i) (s.state i) (b.state i) (v i)) {i} (id : (P i).id = i) {r c c' o n} (h : Handed c c' o)
    (read : ReadOn g (P i) (s.state i) r c o) :
    Λ.entries D s (.step i r c) (some (o, n)) = Release.entries (Λ.named k.1) Λ.T Λ.N b (.step i r c') (some (o, n)) := by
  rcases h with rfl | ⟨-, -, rfl | rfl⟩
  rotate_left
  iterate 2 rcases c with _ | ⟨y, _⟩ <;> rcases c' with _ | y' <;> (try cases y) <;> (try cases y') <;> rfl
  rcases c with _ | ⟨y, z⟩
  · rfl
  cases y <;> try rfl
  cases o <;> try rfl
  rename_i v' _
  have plain : Release.plaintext (fun j => (s.state j : Λ.State).base) = Release.plaintext b.state := by
    funext S m ct; unfold Release.plaintext
    simp only [fun j => ((near j).secrets.1.trans (near j).secrets.2.1.symm : (s.state j : Λ.State).base.secrets = _)]
  obtain ⟨e1, e2, e3⟩ := (near i).secrets
  have h := near i
  unfold Near at h
  rw [id] at h
  have runs : (b.state i : Graupel.State Λ.E).run r = if i ∈ Λ.light then mendRun (trueAt g (P i) (s.state i))
      ((s.state i : Λ.State).base.run r) else (s.state i : Λ.State).base.run r := by
    split_ifs at h ⊢ <;> rw [h.1]; rfl
  by_cases e : ∃ t rid view live, (s.state i : Λ.State).base.run r = .told t rid view live
  swap
  · refine entries_idle (by simpa using e) fun t rid view live c => e ?_
    rw [runs] at c
    revert c
    rcases (s.state i : Λ.State).base.run r with _ | _ | _ | _ | _ | _ <;> split_ifs <;> intro c <;>
      first | exact ⟨_, _, _, _, rfl⟩ | cases c
  obtain ⟨t, rid, view, live, e⟩ := e
  rw [e] at runs
  refine (entries_left rfl e).trans ?_
  rw [plain, e1, e3]
  by_cases l : i ∈ Λ.light
  swap
  · rw [if_neg l] at runs
    simp only [l, false_and, if_false]
    refine Eq.trans ?_ (entries_right rfl runs).symm
    rw [e2]
  rw [if_pos l] at runs h
  refine Eq.trans ?_ (entries_right rfl runs).symm
  rw [e2]
  have run := h.2.runs r
  rw [e] at run
  refine List.filterMap_congr fun a _ => ?_
  rcases el : live a with _ | kk
  · rw [Option.map_none, Option.bind_none, Option.bind_none]
  rcases ev : v' a with _ | l'
  · rw [Option.map_some, Option.bind_some, Option.bind_some, Option.bind_none, Option.bind_none]
  have now : (kk, l') ∈ nowOf live v' a := by unfold nowOf; rw [el, ev]; rfl
  rw [Option.map_some, Option.bind_some, Option.bind_some, Option.bind_some, Option.bind_some]
  by_cases ah : Λ.lists.ahead
  · rw [if_neg fun c => c.2 ah, if_neg fun c => c.2 ah, run.2.1 a kk el ah]; simp only [keptWith]
  · rw [if_pos ⟨l, ah⟩, if_pos ⟨l, ah⟩, (run.2.2 ah).2.2 a kk el, (read (id.symm ▸ l)).resolve_left ah t rid view live e a _ now]
    simp only [keptWith]
theorem along (hP : ∀ i, (P i).id = i ∧ (P i).table = table ∧
      (P i).handle = (Λ.named k.1).hash (.sharing (P i).table.toPublished Λ.T Λ.N))
    (x : Move (Λ.scheme D)) (s : Left (Λ := Λ) D) (w : Right k.1) (h : Inv C g k P s w) :
    Coupled (fun r r' => Wrong g r.2.1.1.state ∨ r.1 = r'.1 ∧ Inv C g k P r.2 r'.2) 1 0 (hostL g x s) (hostR D C g k table x w) := by
  rcases x with (z | z) | ⟨i, r, c⟩ | i | ⟨c, x⟩
  · exact .pure (.inr ⟨rfl, h⟩)
  · rw [hostL_inr, hostR_inr, h.table]
    exact coupled_maps _ _ _ fun _ _ => .inr ⟨rfl, h.shared, rfl, h.record, h.log, h.corrupt, h.near⟩
  · obtain ⟨id, tab, handle⟩ := hP i
    have right := hostR_step (D := D) (C := C) g k table w (P i) tab r c
    have step := move_follows (r := r) (keys := (P i).keys) (test := testAt k i) handle (h.near i) c
    rw [id] at right step
    obtain ⟨e1, e2, e3⟩ := (h.near i).secrets
    rw [right, hostL_step]
    erw [base_step]
    rw [e1, e2, e3, h.shared]
    generalize hc : handed g k.1 (P i) (w.1.1.1 i) r (testAt k i) c = c' at step ⊢
    have hand : Handed c c'.1 .refused := by
      rw [← hc]; rcases c with _ | ⟨_, _⟩
      · exact .inl rfl
      · simp only [handed]; split_ifs <;> exact .inr ⟨rfl, rfl, .inr rfl⟩
    have goes : Goes s.1.1.log i r c ↔ GoesB w.2.1.log i r c'.1 := by
      unfold Goes GoesB
      rw [h.log.alike.corrupt, h.log.allows hand, h.log.alike.started]
      rcases hand with e | ⟨e, e', -⟩
      · rw [← e]; cases c <;> rfl
      · rcases c with _ | _ <;> rcases c' with ⟨_ | _, _⟩ <;> first | rfl | exact absurd e Bool.false_ne_true | exact absurd e' Bool.false_ne_true
    by_cases go : Goes s.1.1.log i r c
    swap
    · rw [if_neg go, if_neg (goes.not.1 go)]
      refine couple_congr rfl (PMF.pure_map ..) (.pure (.inr ⟨rfl, ?_⟩))
      dsimp only
      rw [after_none, Function.update_eq_self]; exact h
    rw [if_pos go, if_pos (goes.1 go)]
    refine couple_congr rfl (PMF.map_comp ..) ((coupled_support step (move_keeps i c)).mono (fun a b e => ?_) le_rfl le_rfl).map
    obtain ⟨took | ⟨same, near, hd, read⟩, keep⟩ := e
    · exact .inl (id ▸ wrong_new (keep.1.trans e1) took)
    refine .inr ⟨by rw [same]; rfl, rfl, h.table, ?_, ?_, ?_, fun j => ?_⟩
    · dsimp only [Function.comp]; rw [entries_eq h.near id hd read, h.record, same]
    · dsimp only [Function.comp]; rw [← same]; exact h.log.add hd
    · rw [← h.corrupt]; funext j; simp [Log.Corrupt, Log.add]
    · exact near_set h.near near j
  · rw [hostL_corrupt]; exact .pure (.inr ⟨rfl, h⟩)
  · rw [hostL_ideal, hostR_ideal, h.corrupt, h.shared]
    by_cases go : ∀ i ∈ c, i ∈ C
    · erw [if_pos go, if_pos go]
      exact coupled_maps _ _ _ fun _ _ => .inr ⟨rfl, rfl, h.table, h.record, h.log, h.corrupt, h.near⟩
    · erw [if_neg go, if_neg go]; exact .pure (.inr ⟨rfl, h⟩)
end Graupel.Outside
