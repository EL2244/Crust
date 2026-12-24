import ExactSeeds.SlotBatch.Proof.Joined.WholeSingleReads
import ExactSeeds.SlotBatch.Proof.Joined.KeysOneCode
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsReads
/-! # The parties that ask for labels run the code of the parties under one key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Single
open Classical Finset Function Common Setup
open SlotRuns (Engine Wire)
open SlotRuns.Engine (front wires)
open SlotRuns.Proof.Hop (via_front sideVia quiet_bind bind_quiet)
open SeedEngine.Setting (Call)
open Protocol (Local)
open Keys (truePoints)
open Keys.One (rules_same front_plain front_same front_cold rules_cold Blind image_standIn map_two)
open WholeCounts (isAct isAct_cases hostOn_other)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s s' : Pair} {i : G.H}

theorem via_quiet {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {g g' : (x : Q) → Prog Q' R' (R x)}
    (e : ∀ x, o x = false → g x = g' x) {p : Prog Q R α} (h : p.Calls o 0) : p.via g = p.via g' := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih =>
    have c : o x = false := by have := h.1; cases ox : o x <;> simp_all
    show (g x).bind _ = (g' x).bind _
    rw [e x c]
    exact congrArg _ (funext fun r => ih r (by simpa using h.2 r))
def isFix : J.E.Call → Bool
  | .fix _ => true
  | _ => false
theorem host_noFix {str} {x : J.Calls} (n : ∀ t u k, x ≠ .inr (.fix t u k)) (st : J.State) :
    (host H C a s str x st).Calls (onEngine isFix) 0 := by
  have wait {c : Prop} [Decidable c] {y : Option J.Book} {k : J.Book → J.Code (J.Answer × J.State)}
      (hk : ∀ B, (k B).Calls (onEngine isFix) 0) :
      (if c then y.elim (pure (.refused, st)) k else pure (.refused, st)).Calls (onEngine isFix) 0 :=
    .ite (by cases y; exacts [trivial, hk _]) trivial
  rcases x with (z | z) | x
  · exact (quiet_engine rfl).map
  · exact (quiet_oracle z).map
  cases x <;> simp only [host]
  case fix => exact absurd rfl (n _ _ _)
  case draw i => exact quiet_bind (quiet_engine rfl) fun _ => by split <;> trivial
  case start i x =>
    cases J.request x _ _
    · trivial
    · refine quiet_bind (quiet_rules ..) fun _ => ?_
      split
      · exact quiet_bind (quiet_engine rfl) fun _ => by split <;> trivial
      · trivial
  case join i b y =>
    exact wait fun B => quiet_bind (quiet_engine rfl) fun _ => by
      split
      exacts [quiet_ends .., trivial]
  case round i b y =>
    exact wait fun B => quiet_bind (quiet_engine rfl) fun _ => by
      split
      exacts [quiet_ends .., trivial]
  case verdict i b y => exact wait fun B => quiet_bind (quiet_engine rfl) fun _ => quiet_bind (quiet_engine rfl) fun _ => quiet_ends ..
  case fail => exact wait fun B => quiet_ends ..
  case run i r =>
    cases own _ r
    · exact trivial
    · simp only [Option.elim]
      split_ifs
      exacts [quiet_acts .., trivial]
  case closeAttempt i x => cases item _ x; exacts [trivial, quiet_acts ..]
  case drop i k x => cases item _ x; exacts [trivial, quiet_acts ..]
  all_goals exact quiet_acts ..

/-- The state with the known streams and points `k`. -/
def named (k : G.Streams × (G.H → G.Wires)) (st : J.State) : J.State := { st with known := st.known.map fun _ => k }
variable {k : G.Streams × (G.H → G.Wires)} {st : J.State} {str str' : J.State → G.H → G.Streams}
theorem ends_same (e : image a.2 s = image a.2 s') (b B out) :
    ends H C a s (named k st) i b B out = (fun r => (r.1, named k r.2)) <$> ends H C a s' st i b B out := by
  have fold (reqs) (l : List (Protocol.Ask Γ.N noRule)) (m : ∀ x ∈ l, Label.Mild x) (p) :
      l.foldlM (fun m x => Prod.snd <$> rules (J := J) H C a s i reqs x m) p =
        l.foldlM (fun m x => Prod.snd <$> rules (J := J) H C a s' i reqs x m) p := by
    induction l generalizing p with
    | nil => simp only [List.foldlM_nil]
    | cons x l ih =>
      rw [List.foldlM_cons, List.foldlM_cons, rules_same e _ (.inl (m x List.mem_cons_self))]
      exact congrArg _ (funext fun p => ih (fun z hz => m z (List.mem_cons_of_mem _ hz)) p)
  unfold ends
  simp only [map_bind]
  rw [← fold]
  · rfl
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · trivial
    · cases out with
      | none => exact nomatch hx
      | some o => exact Label.unused_mild i _ _ _ x hx
theorem acts_plain (e : image a.2 s = image a.2 s') {x} (m : Label.Mild x) :
    acts H C a s str (named k st) i (.plain x) = (fun r => (r.1, named k r.2)) <$> acts H C a s' str' st i (.plain x) := by
  unfold acts
  have := front_plain (S := side H C a s str (named k st) i) (S' := side H C a s' str' st i) (Q₀ := Empty) (R₀ := fun _ => Unit)
    (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s') (fun x m => funext (rules_same e _ (.inl m))) m
    ((st.party i).mem, (st.party i).mind)
  simp only [e]
  rw [Functor.map_map, ← this]
  rfl
theorem host_blind (e : image a.2 s = image a.2 s') {x : J.Calls} (b : Blind x) :
    host H C a s str x (named k st) = (fun r => (r.1, named k r.2)) <$> host H C a s' str' x st := by
  have wait {i b} {f f' : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, f B = (fun r => (r.1, named k r.2)) <$> f' B) :
      (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, named k st)) f
        else pure (.refused, named k st)) = (fun r => (r.1, named k r.2)) <$>
      (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, st)) f'
        else pure (.refused, st)) := by
    split_ifs
    · cases (st.party i).books[b]?
      exacts [rfl, hk _]
    · rfl
  rcases x with (z | z) | ask
  · simp only [host]; rw [map_two]
  · simp only [host]; rw [map_two]
  cases ask with
  | fix | run | approved | reply => exact b.elim
  | draw i =>
    simp only [host, map_bind]
    exact congrArg _ (funext fun o => by cases o <;> rfl)
  | start i x =>
    simp only [host]
    show Option.elim (J.request x (st.party i).books.length (byName (st.party i).books)) _ _ = _
    cases J.request x (st.party i).books.length (byName (st.party i).books) with
    | none => rfl
    | some r =>
      simp only [Option.elim_some, map_bind]
      rw [rules_same e _ (.inr ⟨_, _, rfl⟩)]
      refine congrArg _ (funext fun ⟨o, p⟩ => ?_)
      cases o <;> try rfl
      simp only [map_bind]
      exact congrArg _ (funext fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl)
  | join i b y | round i b y =>
    refine wait fun B => ?_
    rw [map_bind]
    exact congrArg _ (funext fun o => by cases o; exacts [ends_same e .., rfl, rfl])
  | verdict i b y =>
    refine wait fun B => ?_
    simp only [map_bind]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun o => ends_same e ..))
  | fail i b => exact wait fun B => ends_same e ..
  | approve i | closeRun i | restart i => exact acts_plain e trivial
  | closeAttempt i x | drop i _ x =>
    simp only [host]
    show Option.elim (item (st.party i).books x) _ _ = _
    cases item (st.party i).books x
    exacts [rfl, acts_plain e trivial]

/-- No party has a batch or a view. -/
def Empty' (st : J.State) : Prop := ∀ i, (st.party i).books = [] ∧ (st.party i).sights = []
variable {Q : Type} {R : Q → Type} {lift : (y : J.E.Call ⊕ G.Hash) → Prog Q R (Two (Call.Ans J.E) Engine.Hash.Ans y)}
  {read : J.State → G.H → G.Sight → Prog Q R G.Streams} {g : (c : Q) → J.Code (R c)} {O : (l : Use G) → l.Ans}
theorem points_named (c : st.known ≠ none) :
    (named k st).points a s i = points (st.party i).books (truePoints J a.2 s k.2 i) := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 c
  funext c w
  simp only [State.points, points, named, hz]
  split
  · rename_i q
    funext n
    simp only [keyPoints, truePoints, q, true_and]
    rfl
  · rfl
theorem close_named (c : st.known ≠ none) (u : G.Sight) :
    Close i u (got (valueAt C O k.1) st i u) (reads C (Use.table O) (named k st) i) := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 c
  have : reads C (Use.table O) (named k st) i = labelled (st.party i).books ((Use.table O).mix C k.1) := by
    simp only [reads, named, hz]; rfl
  exact this ▸ close_got fun l h => valueAt_mix h
/-- **The two codes agree** on each ask but the one that names streams. -/
theorem host_same (hl : ∀ c, onEngine isFix c = false → (lift c).via g = call c)
    (hr : ∀ i u, (read st i u).via g = pure (got (valueAt C O k.1) st i u)) {x : J.Calls} (n : ∀ t u k, x ≠ .inr (.fix t u k))
    (c : st.known ≠ none ∨ Empty' st) :
    host H C a s (reads C (Use.table O)) x (named k st) = (fun r => (r.1, named k r.2)) <$>
      (hostOn lift H C (a, image a.2 s) (truePoints J a.2 s k.2) read x st).via g := by
  have ru (i x p) : ((rules (J := J) H C a (standIn (image a.2 s)) i (st.party i).mem.reqs x p).via lift).via g =
      rules H C a (standIn (image a.2 s)) i (st.party i).mem.reqs x p := by
    rw [via_via]
    exact (via_quiet (o := fun _ => true) nofun (quiet_rules ..)).trans (via_self _)
  have act {i} {z : G.Ask noRule} (m : (∃ r l, z = .start i r l) ∨ (∃ n y, z = .approved i n y) ∨ ∃ n e y, z = .reply i n e y) :
      front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s)
        (side H C a s (reads C (Use.table O)) (named k st) i) (.inr z) ((st.party i).mem, (st.party i).mind) =
      (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => lift (.inr z)) (fun z => pure (H z)) (a, image a.2 s)
        (sideOn lift H C (a, image a.2 s) (truePoints J a.2 s k.2) read st i) (.inr z) ((st.party i).mem, (st.party i).mind)).via g := by
    rw [via_front]
    have e₁ : (fun z => (lift (.inr z)).via g) = oracle := funext fun z => hl _ rfl
    have e₂ : (fun y : Empty => (y.elim : Prog Q R Unit).via g) = (·.elim) := funext nofun
    simp only [e₁, e₂, via_pure]
    rcases c with c | c
    · refine front_same _ _ _ _ (fun x m => funext fun p => ?_) ?_ ?_ ?_ ?_ m _
      · exact (rules_same (image_standIn _ _).symm _ (.inl m) p).trans (ru i x p).symm
      all_goals simp only [side, sideOn, sideVia, via_map, hr, map_pure, points_named c]
      · funext _ _ u p
        refine congrArg (fun f => pure (f, p)) (funext fun v => ?_)
        split_ifs with h
        exacts [((close_named c u).out v (ne_of_mem_erase h.2)).symm, rfl]
      · funext _ _ u y p
        rw [sum_congr rfl fun l hl => (close_named (O := O) (k := k) c u).into l (ne_of_mem_erase hl)]
      · funext _ _ u y p
        rw [(close_named c u).toward]
      · funext _ _ u y p
        rw [(close_named c u).message]
    · have q : (st.party i).mem.reqs = [] := by simp [Party.mem, (c i).1]
      rw [front_cold (H := H) (i := i) (c i).2 (m.imp_left fun ⟨r, l, e⟩ => ⟨r, l, e, ?_⟩),
        front_cold (H := H) (i := i) (c i).2 (m.imp_left fun ⟨r, l, e⟩ => ⟨r, l, e, ?_⟩)]
      · exact (ru i _ _).trans ((congrArg (rules H C a _ i · _ _) q).trans (rules_cold ..))
      · exact (congrArg (rules H C a s i · _ _) q).trans (rules_cold ..)
  have fin {i} {z : G.Ask noRule} (m : (∃ r l, z = .start i r l) ∨ (∃ n y, z = .approved i n y) ∨ ∃ n e y, z = .reply i n e y) :
      acts H C a s (reads C (Use.table O)) (named k st) i z = (fun r => (r.1, named k r.2)) <$> Prog.via g
        ((fun y => (Answer.of J y.1, st.put i { st.party i with mind := y.2.2, sights := y.2.1.runs i })) <$>
          front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => lift (.inr z)) (fun z => pure (H z)) (a, image a.2 s)
            (sideOn lift H C (a, image a.2 s) (truePoints J a.2 s k.2) read st i) (.inr z) ((st.party i).mem, (st.party i).mind)) := by
    rw [via_map, map_two, ← act m]; rfl
  cases h : isAct x
  · have b : Blind x := by
      rcases x with _ | ask
      · trivial
      · cases ask <;> first | trivial | exact absurd rfl (n _ _ _) | cases h
    rw [hostOn_other h, via_via, via_quiet hl (host_noFix n st), via_self]
    exact host_blind (image_standIn _ _).symm b
  obtain ⟨i, r, rfl⟩ | ⟨i, n, y, rfl⟩ | ⟨i, n, e, y, rfl⟩ := isAct_cases h
  · simp only [host, hostOn]
    show Option.elim (own (st.party i).books r) _ _ = _
    cases own (st.party i).books r with
    | none => rfl
    | some x =>
      show (if Admits (st.party i).books x r.plan then _ else _) = _
      simp only [Option.elim]
      split_ifs
      exacts [fin (.inl ⟨_, _, rfl⟩), rfl]
  · exact fin (.inr (.inl ⟨_, _, rfl⟩))
  · exact fin (.inr (.inr ⟨_, _, _, rfl⟩))
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Single
