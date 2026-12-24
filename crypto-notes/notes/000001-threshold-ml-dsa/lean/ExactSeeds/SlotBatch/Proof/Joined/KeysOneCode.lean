import ExactSeeds.SlotBatch.Proof.Joined.KeysPlan
import ExactSeeds.SlotBatch.Proof.Joined.UsableMoved
import ExactSeeds.SlotBatch.Proof.Joined.RelabelRules
import Common.Regularity.Proof.Ring
/-! # The parties on stored points run the code of the parties under one key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys.One
open Classical Finset Function Common Setup
open SlotRuns (Engine Wire)
open SlotRuns.Engine (front memory closes speaks wires)
open Protocol (Local)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s s' : Pair} {i : G.H}

theorem image_standIn (A : Mat) (t : Vec 6 Fq) : Common.image A (standIn t) = t := by
  have z : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
  have w : modq (standIn t).2 = t := funext fun k => (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
  show A.app (modq 0) + modq _ = t
  rw [z, w, Regularity.app_zero, zero_add]
theorem map_two {Q α β γ : Type} {R : Q → Type} (f : α → β) (g : β → γ) (p : Prog Q R α) : g <$> f <$> p = (fun a => g (f a)) <$> p :=
  Functor.map_map ..
/-- The rules read the key through `t` only. -/
theorem rules_same (e : image a.2 s = image a.2 s') (reqs) {x} (m : Label.Mild x ∨ ∃ j b, x = .join j b) (p) :
    rules (J := J) H C a s i reqs x p = rules H C a s' i reqs x p := by
  have z (r st) : Protocol.settle (Q := J.E.Call ⊕ G.Hash) (R := Two (SeedEngine.Setting.Call.Ans J.E) Engine.Hash.Ans) Γ noRule
      (trueValues Γ.N noRule Γ.σ a.2 s) r st = Protocol.settle Γ noRule (trueValues Γ.N noRule Γ.σ a.2 s') r st := by
    simp only [Protocol.settle, trueValues]
  rcases m with m | ⟨j, b, rfl⟩
  swap
  · simp only [rules, memory, Protocol.host]
  cases x with
  | start | approved => simp only [rules, memory, z]
  | approve | verdict | closeRun | closeAttempt | drop | restart => simp only [rules, memory, Protocol.host]
  | reply j n x =>
    simp only [rules, memory, e]
    split
    · simp only [map_bind]
      refine congrArg _ (funext fun c => ?_)
      split
      · simp only [trueValues, pure_bind, map_pure]
      · simp only [map_pure]
    · rfl
  | _ => exact m.elim

section Front
variable {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out) (pk : Online.Key) {S S' : G.Side ρ Q R τ}
theorem front_plain (c : ∀ x, Label.Mild x → S.rules x = S'.rules x) {x} (m : Label.Mild x) (u) :
    front up oracle hash pk S (.inr (.plain x)) u = front up oracle hash pk S' (.inr (.plain x)) u := by
  cases x <;> first | exact m.elim | (simp only [front]; try rw [c _ m])
theorem front_same (c : ∀ x, Label.Mild x → S.rules x = S'.rules x) (c₁ : S.macs = S'.macs) (c₂ : S.admits = S'.admits)
    (c₃ : S.passes = S'.passes) (c₄ : S.sends = S'.sends) {x : G.Ask ρ}
    (m : (∃ r l, x = .start i r l) ∨ (∃ n y, x = .approved i n y) ∨ ∃ n e y, x = .reply i n e y) (u) :
    front up oracle hash pk S (.inr x) u = front up oracle hash pk S' (.inr x) u := by
  rcases m with ⟨r, l, rfl⟩ | ⟨n, y, rfl⟩ | ⟨n, e, y, rfl⟩
  · simp only [front, speaks, c (.start i r) trivial, c₁, c₄]
  · simp only [front, speaks, closes, c (.approved i n) trivial, c (.closeRun i n) trivial, c₂, c₄]
  · simp only [front, speaks, closes, fun z => c (.reply i n z) trivial, c (.closeRun i n) trivial, c₃, c₄]
end Front

/-- The state with the points `y` of `C⁺` on the key. -/
def keyed (y : G.H → G.Wires) (st : J.State) : J.State := { st with known := st.known.map fun z => (z.1, y) }
variable {y : G.H → G.Wires} {st : J.State} {str str' : J.State → G.H → G.Streams}
theorem ends_same (e : image a.2 s = image a.2 s') (b B out) :
    ends H C a s (keyed y st) i b B out = (fun r => (r.1, keyed y r.2)) <$> ends H C a s' st i b B out := by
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
    acts H C a s str (keyed y st) i (.plain x) = (fun r => (r.1, keyed y r.2)) <$> acts H C a s' str' st i (.plain x) := by
  unfold acts
  have := front_plain (S := side H C a s str (keyed y st) i) (S' := side H C a s' str' st i) (Q₀ := Empty) (R₀ := fun _ => Unit)
    (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s') (fun x m => funext (rules_same e _ (.inl m))) m
    ((st.party i).mem, (st.party i).mind)
  simp only [e]
  rw [Functor.map_map, ← this]
  rfl
/-- The asks that read no points and no streams, other than the one that names them. -/
def Blind : J.Calls → Prop
  | .inr (.fix ..) | .inr (.run ..) | .inr (.approved ..) | .inr (.reply ..) => False
  | _ => True
theorem host_blind (e : image a.2 s = image a.2 s') {x : J.Calls} (b : Blind x) :
    host H C a s str x (keyed y st) = (fun r => (r.1, keyed y r.2)) <$> host H C a s' str' x st := by
  have wait {i b} {k k' : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, k B = (fun r => (r.1, keyed y r.2)) <$> k' B) :
      (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, keyed y st)) k
        else pure (.refused, keyed y st)) = (fun r => (r.1, keyed y r.2)) <$>
      (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, st)) k'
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

variable {hid : G.Streams} {key : G.H → G.Wires}
/-- With named streams and true points, the two sides compute the same. -/
theorem points_keyed (k : st.known ≠ none) (t : key i = truePoints J a.2 s y i) :
    (keyed y st).points a s i = points (st.party i).books (key i) := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 k
  funext c w
  simp only [State.points, points, keyed, hz, t]
  split
  · rename_i q
    funext n
    simp only [keyPoints, truePoints, q, true_and]
    rfl
  · rfl
theorem reads_keyed : reads C hid (keyed y st) i = reads C hid st i := by
  simp only [reads, keyed]
  cases st.known <;> rfl
theorem front_keyed (k : st.known ≠ none) (t : key i = truePoints J a.2 s y i) {x : G.Ask noRule}
    (m : (∃ r l, x = .start i r l) ∨ (∃ n y, x = .approved i n y) ∨ ∃ n e y, x = .reply i n e y) (u) :
    front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s)
      (side H C a s (reads C hid) (keyed y st) i) (.inr x) u =
    front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s)
      (sideOn call H C (a, image a.2 s) key (fun st i _ => pure (reads C hid st i)) st i) (.inr x) u := by
  refine front_same _ _ _ _ (fun x m => funext fun p => ?_) ?_ ?_ ?_ ?_ m u
  · exact (rules_same (image_standIn _ _).symm _ (.inl m) p).trans (via_self _).symm
  all_goals simp only [side, sideOn, reads_keyed, points_keyed k t, map_pure]
/-- With no books and no views, the three acts of a run are refused. -/
theorem front_cold {Q : Type} {R : Q → Type} {o : (z : G.Hash) → Prog Q R z.Ans} {pk} {S : G.Side noRule Q R (Local Γ.N)}
    {m : G.Mem noRule} {p} (e : m.runs i = []) {x : G.Ask noRule}
    (c : (∃ r l, x = .start i r l ∧ S.rules (.start i r) p = pure (.refused, p)) ∨ (∃ n y, x = .approved i n y) ∨
      ∃ n e y, x = .reply i n e y) :
    front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) o (fun z => pure (H z)) pk S (.inr x) (m, p) = pure (.refused, m, p) := by
  rcases c with ⟨r, l, rfl, c⟩ | ⟨n, y, rfl⟩ | ⟨n, _, y, rfl⟩
  · simp only [front, c]; split_ifs <;> rfl
  all_goals simp only [front, e, List.getElem?_nil]
theorem rules_cold (r : RunReq Γ.N) (p) : rules (J := J) H C a s i [] (.start i r) p = pure (.refused, p) := by
  simp only [rules, memory]
  rw [if_neg]
  · rfl
  · rintro ⟨-, -, -, -, -, ne, -, -, -, -, -, ⟨_, -, f⟩, -⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨_, q, -⟩ := f x (List.mem_append_left _ hx)
    simp at q
/-- **The two codes agree.** -/
theorem host_same {x : J.Calls} (n : ∀ t u k, x ≠ .inr (.fix t u k))
    (c : ∀ ask i, x = .inr ask → ask.party = some i →
      (st.known ≠ none ∧ key i = truePoints J a.2 s y i) ∨ ((st.party i).books = [] ∧ (st.party i).sights = [])) :
    host H C a s (reads C hid) x (keyed y st) = (fun r => (r.1, keyed y r.2)) <$>
      hostOn call H C (a, image a.2 s) key (fun st i _ => pure (reads C hid st i)) x st := by
  have act {i} {z : G.Ask noRule} (c : (st.known ≠ none ∧ key i = truePoints J a.2 s y i) ∨
      ((st.party i).books = [] ∧ (st.party i).sights = []))
      (m : (∃ r l, z = .start i r l) ∨ (∃ n y, z = .approved i n y) ∨ ∃ n e y, z = .reply i n e y) :
      front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s)
        (side H C a s (reads C hid) (keyed y st) i) (.inr z) ((st.party i).mem, (st.party i).mind) =
      front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s)
        (sideOn call H C (a, image a.2 s) key (fun st i _ => pure (reads C hid st i)) st i) (.inr z)
        ((st.party i).mem, (st.party i).mind) := by
    rcases c with c | c
    · exact front_keyed c.1 c.2 m _
    · have q : (st.party i).mem.reqs = [] := by simp [Party.mem, c.1]
      rw [front_cold (H := H) (i := i) c.2 (m.imp_left fun ⟨r, l, e⟩ => ⟨r, l, e, ?_⟩),
        front_cold (H := H) (i := i) c.2 (m.imp_left fun ⟨r, l, e⟩ => ⟨r, l, e, ?_⟩)]
      · simp only [sideOn, q, rules_cold]; rfl
      · exact (congrArg (rules H C a s i · _ _) q).trans (rules_cold ..)
  have fin {i} {z : G.Ask noRule} (c : (st.known ≠ none ∧ key i = truePoints J a.2 s y i) ∨
      ((st.party i).books = [] ∧ (st.party i).sights = []))
      (m : (∃ r l, z = .start i r l) ∨ (∃ n y, z = .approved i n y) ∨ ∃ n e y, z = .reply i n e y) :
      acts H C a s (reads C hid) (keyed y st) i z = (fun r => (r.1, keyed y r.2)) <$>
        (fun y => (Answer.of J y.1, st.put i { st.party i with mind := y.2.2, sights := y.2.1.runs i })) <$>
          front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s)
            (sideOn call H C (a, image a.2 s) key (fun st i _ => pure (reads C hid st i)) st i) (.inr z)
            ((st.party i).mem, (st.party i).mind) := by
    rw [map_two, ← act c m]; rfl
  by_cases b : Blind x
  · rw [host_blind (s' := standIn (image a.2 s)) (str' := fun _ _ => Classical.arbitrary _) (image_standIn _ _).symm b]
    refine congrArg _ ?_
    rcases x with (z | z) | ask
    · exact (via_self _).symm
    · exact (via_self _).symm
    · cases ask <;> first | exact b.elim | exact (via_self _).symm
  rcases x with _ | ask
  · exact absurd trivial b
  cases ask with
  | fix => exact absurd rfl (n _ _ _)
  | run i r =>
    simp only [host, hostOn]
    show Option.elim (own (st.party i).books r) _ _ = _
    cases own (st.party i).books r with
    | none => rfl
    | some x =>
      show (if Admits (st.party i).books x r.plan then _ else _) = _ <$> if _ then _ else _
      split_ifs
      exacts [fin (c _ i rfl rfl) (.inl ⟨_, _, rfl⟩), rfl]
  | approved i n z => exact fin (c _ i rfl rfl) (.inr (.inl ⟨_, _, rfl⟩))
  | reply i n e z => exact fin (c _ i rfl rfl) (.inr (.inr ⟨_, _, _, rfl⟩))
  | _ => exact absurd trivial b
theorem host_fix (t u k) : host H C a s (reads C hid) (.inr (.fix t u y)) (keyed y st) = (fun r => (r.1, keyed y r.2)) <$>
    hostOn call H C (a, image a.2 s) key (fun st i _ => pure (reads C hid st i)) (.inr (.fix t u k)) st := by
  refine Eq.trans ?_ (congrArg _ (via_self _).symm)
  simp only [host]
  by_cases c : st.known = none
  · rw [if_pos c, if_pos (by simp [keyed, c]), Functor.map_map]; rfl
  · rw [if_neg c, if_neg (by simpa [keyed] using c)]; rfl
end ExactSeeds.SlotBatch.Joined.Proof.Keys.One
