import Aggregate.Outer.Proof.Compile
import Aggregate.Outer.Proof.Reader.Caps
open Aggregate.Iop.Compile Aggregate.Iop.Fields Aggregate.Outer.Proof Aggregate.Reader

/-! # Chains whose identifier is no value of the hash -/

noncomputable section
namespace Aggregate.More
open Classical Function Aggregate.Iop Aggregate.Iop.Chains Aggregate.Iop.Compile Aggregate.Outer
open Compressed (DB)

/-! ## Cells with fixed values -/
section Preset
variable {C V : Type} (S : SysFR C V) (shared : S.Label → Prop) (D₀ : DB C V)

/-- The database with the values of D₀ at the shared labels. -/
def fill (D : DB C V) : DB C V := fun c => if shared (S.label c) then D₀ c else D c
/-- The chains of S, which read D₀ at the shared labels. -/
def preset : SysFR C V :=
  { S with
    field c p := if shared p then none else S.field c p
    rd D ch := {c ∈ S.rd (fill S shared D₀ D) ch | ¬ shared (S.label c)}
    bad D ch := S.bad (fill S shared D₀ D) ch }

variable {S shared D₀}
theorem fill_update {j : C} (h : ¬ shared (S.label j)) (D : DB C V) (o : Option V) :
    fill S shared D₀ (update D j o) = update (fill S shared D₀ D) j o := by
  funext c
  by_cases e : c = j
  · subst e; simp [fill, h]
  · simp [fill, update_of_ne e]
theorem fill_shared {j : C} (h : shared (S.label j)) (D : DB C V) (o : Option V) :
    fill S shared D₀ (update D j o) = fill S shared D₀ D := by
  funext c
  by_cases e : c = j
  · subst e; simp [fill, h]
  · simp [fill, update_of_ne e]

theorem preset_meets [Fintype V] {N : NumsFR} (hN : N.Ok) (hcv : ∀ p, shared p → S.lkind p ≠ .cv)
    (hfield : ∀ c p, shared (S.label c) → S.field c p = none)
    (one : ∀ c c', shared (S.label c) → shared (S.label c') → D₀ c ≠ none → D₀ c' ≠ none → c = c') (hM : MeetsFR S N) :
    MeetsFR (preset S shared D₀) N ∧ ∀ D, S.sys.PP (fill S shared D₀ D) → (preset S shared D₀).sys.PP D := by
  have st : ∀ D, S.sys.ST (fill S shared D₀ D) → (preset S shared D₀).sys.ST D := by
    rintro D ⟨c, c', u, u', h1, h2, h3, h4, h5⟩
    have h4' : S.label c = S.label c' := h4
    by_cases hs : shared (S.label c)
    · have hs' : shared (S.label c') := h4' ▸ hs
      simp only [fill, if_pos hs, if_pos hs'] at h2 h3
      exact absurd (one c c' hs hs' (by simp [h2]) (by simp [h3])) h1
    · have hs' : ¬ shared (S.label c') := h4' ▸ hs
      simp only [fill, if_neg hs, if_neg hs'] at h2 h3
      exact ⟨c, c', u, u', h1, h2, h3, h4, h5⟩
  refine ⟨⟨hM.keys, fun c => ?_, fun c => by simp [preset, hM.own], fun D ch hb => ?_, fun D ch j hst hj => ?_,
    fun D j hj => ?_, fun D ch j u hst hb hj hl hu => ?_, fun D ch hst hb => (hM.labels _ ch (mt (st D) hst) hb).mono
      fun _ h => h.1, fun D ch hst hb => (Set.encard_le_encard fun _ h => h.1).trans (hM.size _ ch (mt (st D) hst) hb),
    fun E ch j hst hb hj => ?_⟩, ?_⟩
  · have sub : ∀ p, (preset S shared D₀).field c p ≠ none → S.field c p ≠ none := fun p h e => h (by simp [preset, e])
    exact ⟨le_trans (Set.encard_le_encard fun p h => And.intro (sub p h.1) h.2) (hM.fields c).1,
      le_trans (Set.encard_le_encard fun p h => And.intro (sub p h.1) h.2) (hM.fields c).2⟩
  · obtain ⟨h1, h2, h3⟩ := hM.inside _ ch hb
    exact ⟨⟨h1, fun hs => hcv _ hs h2⟩, h2, fun c hc => by simpa [fill, hc.2] using h3 c hc.1⟩
  · by_cases hs : shared (S.label j)
    · simp only [preset, DB.drop, fill_shared hs, and_self]
    · obtain ⟨h1, h2⟩ := hM.lemmaL (fill S shared D₀ D) ch j (mt (st D) hst) fun hc => hj ⟨hc, hs⟩
      simp only [preset, DB.drop, fill_update hs] at h1 h2 ⊢
      rw [h1, h2]
      exact ⟨Iff.rfl, rfl⟩
  · by_cases hs : shared (S.label j)
    · refine (chance_none ?_).le.trans hN.1
      rintro u ⟨ch, h1, _⟩
      exact h1.2.2.2 hs
    · refine le_trans (chance_le' ?_) (hM.last (fill S shared D₀ D) j (by simp [fill, hs, hj]))
      rintro u ⟨ch, ⟨h1, h2, h3⟩, h4⟩
      have e : fill S shared D₀ (D.put j u) = (fill S shared D₀ D).put j u := fill_update hs _ _
      exact ⟨ch, ⟨fun h => h1 (st _ (e ▸ h)), e ▸ h2, e ▸ h3.1⟩, h4⟩
  · obtain ⟨c, h1, h2⟩ := hM.held _ ch j u (mt (st D) hst) hb hj.1 hl (by simp [fill, hj.2, hu])
    have hn : ¬ shared (S.label c) := fun hs => by simp [hfield c _ hs] at h2
    exact ⟨c, by simpa [fill, hn] using h1, by simpa [preset, hj.2] using h2⟩
  · by_cases hs : shared (S.label j)
    · refine (chance_none fun u hu => hu.2.2 hs).le.trans ?_
      split_ifs
      exacts [hN.2.1.trans hN.2.2.1, le_rfl]
    · refine le_trans (chance_le' ?_) (hM.removal _ ch j (mt (st E) hst) hb (by simp [fill, hs, hj]))
      rintro u ⟨h1, h2⟩
      have e : fill S shared D₀ (E.put j u) = (fill S shared D₀ E).put j u := fill_update hs _ _
      exact ⟨fun h => h1 (st _ (e ▸ h)), e ▸ h2.1⟩
  · rintro D (h | ⟨-, ch, h⟩)
    · exact .inl (st D h)
    · exact (_root_.em _).imp_right fun hn => ⟨hn, ch, h⟩
end Preset

/-! ## A game whose first message points to one fixed list -/
section Free
variable {T : Sorts} (G : Game T) (u₀ : T.Val)

/-- The game in which each first message names the value u₀. -/
def free : Game T := { G with V c := { G.V c with kd _ := G.cv u₀ } }

variable {G u₀} {D D' : DB (Cell T) T.Val} (h : ∀ c, c.label ≠ .keys → D' c = D c)
theorem free_field (c : Cell T) {p : Label} (hp : p ≠ .keys) : (free G u₀).field c p = G.field c p := by
  cases c <;> cases p <;> first | rfl | exact absurd rfl hp
theorem last_label (ch : Chain T) : ch.last.label ≠ .keys := by cases ch <;> exact nofun

include h
theorem free_linked : ∀ {ch}, G.Linked D ch → (free G u₀).Linked D' ch
  | .first _ _, _ => trivial
  | .next ch _ _ _, ⟨h1, h2, u, h3, h4⟩ => ⟨free_linked h1, h2, u, (h _ (last_label ch)).trans h3, h4⟩
theorem free_past : ∀ ch, ((free G u₀).past D' ch).map (fun a => (a.1.msg, a.2)) = (G.past D ch).map fun a => (a.1.msg, a.2)
  | .first _ _ => rfl
  | .next ch _ _ _ => by
    simp only [Game.past, List.map_append, free_past ch, h _ (last_label ch)]
    cases D ch.last <;> rfl
theorem free_accepted {r : Run T} (h0 : D' (.keys r.list) = some u₀) (ha : G.Accepted D r) :
    (free G u₀).Accepted D' r := by
  obtain ⟨⟨h1, h2, h3⟩, u, h4, h5⟩ := ha
  refine ⟨⟨free_linked h h1, h2, fun c hc => ?_⟩, u, (h _ (last_label _)).trans h4, by rw [free_past h]; exact h5⟩
  obtain ⟨f, v, c', a1, a2, a3⟩ := h3 c hc
  by_cases hk : c.label = .keys
  · cases c <;> cases hk
    obtain rfl : _ = r.list := hc
    refine ⟨trivial, u₀, c', h0, a2, ?_⟩
    cases c' <;> simp only [Game.field, Cell.label, reduceCtorEq] at a3 ⊢
    split_ifs at a3 ⊢
    rfl
  · exact ⟨by cases c <;> exact f, v, c', (h c hk).trans a1, a2, by
      rw [free_field _ hk, a3]; cases c <;> rfl⟩
theorem free_reads {ch : Chain T} {c : Cell T} (hc : c.label ≠ .keys) : (free G u₀).Reads D' ch c ↔ G.Reads D ch c := by
  have par : ∀ (G : Game T) (c' : Cell T) p k, G.field c' p = some k → c'.label ≠ .keys := fun G c' p k e hk => by
    cases c' <;> cases hk
    cases p <;> cases e
  constructor <;> intro r
  · induction r with
    | own m => exact .own m
    | @down c' c u _ f e a ih => exact .down (ih (par _ _ _ _ a)) (by cases c <;> exact f) ((h c hc).symm.trans e) (by
        rw [← free_field (u₀ := u₀) _ hc, a]; cases c <;> rfl)
  · induction r with
    | own m => exact .own m
    | @down c' c u _ f e a ih => exact .down (ih (par _ _ _ _ a)) (by cases c <;> exact f) ((h c hc).trans e) (by
        rw [free_field _ hc, a]; cases c <;> rfl)
theorem free_flat (ch : Chain T) : (free G u₀).flat D' ch = G.flat D ch := by
  have e : ∀ t x, (fun row => (free G u₀).Reads D' ch (.leaf t x row)) = fun row => G.Reads D ch (.leaf t x row) :=
    fun t x => funext fun _ => propext (free_reads h nofun)
  unfold Game.flat
  congr 1
  funext t x
  have key : ∀ (A : Prop) [Decidable A] (P Q : T.Row → Prop), P = Q → (if h : A ∧ ∃ r, P r then h.2.choose else G.fill) =
      if h : A ∧ ∃ r, Q r then h.2.choose else G.fill := fun _ _ _ _ e => by rw [e]
  exact key _ _ _ (e t x)
omit h in
theorem free_rules [Fintype T.Val] [Fintype T.Y] {N : NumsFR} (hR : Rules G N) : Rules (free G u₀) N :=
  ⟨hR.digs, hR.cvs, hR.streams, fun c => ⟨(hR.rb c).init, (hR.rb c).step, (hR.rb c).final⟩, hR.exact, hR.roots, hR.lines,
    hR.rounds, hR.places⟩
end Free

/-- **Compilation with a free identifier.** Let a failure show, in the copy under some key, a run on the list l₀ that the
game accepts once the list is given some value, while extraction fails. Then the check has both bounds. -/
theorem compile_free {T : Sorts} {I Stmt : Type} [Fintype (Cell T)] [Fintype I] [Fintype T.Val] [Nonempty T.Val]
    [Fintype T.Y] {G : Game T} {N : NumsFR} (X : Compiled (Option I × Cell T) T.Val Stmt) {c : ℕ} (l₀ : T.Keys)
    (hR : Rules G N) (hN : N.Ok) (hX : X.Fails c fun R D => ∃ k r R₁, r.list = l₀ ∧
      (∀ c : Cell T, c.label ≠ .keys → R (some k, c) = R₁ c) ∧ G.Accepted R₁ r ∧
      ¬ G.Finds (fun c => D (some k, c)) r.chain l₀) : X.Bounds N c := by
  obtain ⟨u₀⟩ := ‹Nonempty T.Val›
  let D₀ : DB (Cell T) T.Val := fun c => if c = .keys l₀ then some u₀ else none
  obtain ⟨hM, hP⟩ := preset_meets (S := (free G u₀).system) (shared := (· = Label.keys)) (D₀ := D₀) hN
    (by rintro _ rfl h; cases h) (fun c p h => by cases c <;> first | (cases p <;> rfl) | cases h)
    (fun c c' _ _ h h' => (by_contra fun e => h (if_neg e) : c = _).trans (by_contra fun e => h' (if_neg e) : c' = _).symm)
    (root_step T _ N (free_rules hR) hN).1
  obtain ⟨hM', hP'⟩ := keyedCalls _ _ I _ (fun _ => False) N hN (fun _ h => h.elim) (fun _ _ h => h.elim) hM
  refine compile_chains _ _ _ N _ X c hM' hN ⟨hX.1, fun x π R D h1 hw h2 => ?_⟩
  obtain ⟨k, r, R₁, rfl, e, ha, hf⟩ := hX.2 x π R D h1 hw h2
  have off : ∀ (B : DB (Cell T) T.Val) c, c.label ≠ .keys → fill (free G u₀).system (· = Label.keys) D₀ B c = B c :=
    fun B c hc => if_neg hc
  refine hP' k D (hP _ ((root_accept T _ N (fill _ _ D₀ fun c => R (some k, c)) _ (free_rules hR) fun c v hv => ?_).1
    ⟨r, free_accepted (fun c hc => (off _ c hc).trans (e c hc)) ((if_pos rfl).trans (if_pos rfl)) ha, fun h => hf ?_⟩))
  · unfold fill at hv ⊢
    split_ifs at hv ⊢
    exacts [hv, by simpa [view, place, tag] using hw _ v hv]
  · unfold Game.Finds at h ⊢
    rwa [free_flat (D := fun c => D (some k, c)) fun c hc => (off _ c hc).trans (by simp [view, place, tag])] at h

/-! ## The verifier hashes no list -/
open Aggregate.Reader

/-- No call is on a list. -/
def NoList {O : Type} : Calls O → Prop
  | .ret _ => True
  | .call c n => c.label ≠ .keys ∧ ∀ v, NoList (n v)
theorem NoList.bind {O O' : Type} {f : O → Calls O'} (hf : ∀ x, NoList (f x)) : ∀ {p : Calls O}, NoList p → NoList (p.bind f)
  | .ret _, _ => hf _
  | .call _ _, h => ⟨h.1, fun v => NoList.bind hf (h.2 v)⟩
theorem NoList.ends {O : Type} {R R' : Log} (h : ∀ c : Cell Srt, c.label ≠ .keys → R c = R' c) {o : O} :
    ∀ {p : Calls O}, NoList p → p.Ends R o → p.Ends R' o
  | .ret _, _, e => e
  | .call c _, hp, ⟨u, hu, e⟩ => ⟨u, (h c hp.1).symm.trans hu, NoList.ends h (hp.2 u) e⟩

/-- The same for a step. -/
def Apart {A : Type} (a : Act A) : Prop := ∀ t, NoList (a t)
variable {A B : Type}
theorem Apart.bind {a : Act A} {f : A → Act B} (ha : Apart a) (hf : ∀ x, Apart (f x)) : Apart (a >>= f) := fun t =>
  NoList.bind (fun r => match r with
    | none => trivial
    | some x => hf x.1 x.2) (ha t)
theorem apart_of_free {a : Act A} {P} (h : Spends 1 a 0 P) : Apart a := fun t => by
  have := h t
  cases e : a t with
  | ret _ => trivial
  | call c _ => rw [e] at this; exact absurd this.1 (by cases c <;> simp [wt])
theorem apart_pure (x : A) : Apart (pure x : Act A) := fun _ => trivial
theorem apart_draws {C : Type} (gv : ℕ) (d : Decode C) : Apart (draws gv d) :=
  (apart_of_free (spends_nonce gv)).bind fun _ t => by
    by_cases h : d.w ≤ 102
    · simp only [dif_pos h]
      exact ⟨last_label _, fun _ => trivial⟩
    · simp only [dif_neg h]
      trivial
theorem apart_walk : ∀ (p : Circuit.Rounds.Prot A) (ss : List WordReading.Step) (gs : List ℕ), Apart (walk p ss gs)
  | .done o, _, _ => by rw [walk]; cases o <;> exact fun _ => trivial
  | .send M k, ss, gs => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [walk.eq_def]; exact fun _ => trivial
    · rw [walk]
      split
      · exact (apart_of_free (spends_recv d)).bind fun _ => apart_walk _ _ _
      · exact fun _ => trivial
    · rw [walk.eq_def]; exact fun _ => trivial
  | .chal C μ k, ss, gs => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [walk.eq_def]; exact fun _ => trivial
    · rw [walk.eq_def]; exact fun _ => trivial
    · rcases gs with _ | ⟨gv, gs⟩
      · rw [walk.eq_def]; exact fun _ => trivial
      · rw [walk]
        split
        · exact (apart_draws gv d).bind fun _ => apart_walk _ _ _
        · exact fun _ => trivial
theorem apart_loop {f : A → Act B} (h : ∀ x, Apart (f x)) : ∀ (l : List A) (acc : List B), Apart (List.mapM.loop f l acc)
  | [], _ => apart_pure _
  | a :: l, acc => (h a).bind fun y => apart_loop h l (y :: acc)
theorem apart_foldl {f : A → B → Act A} (h : ∀ a x, Apart (f a x)) : ∀ (l : List B) (a : A), Apart (l.foldlM f a)
  | [], _ => apart_pure _
  | x :: l, a => (h a x).bind fun y => apart_foldl h l y
theorem apart_leaf (tree : Compile.Tree) (x) : Apart (hashLeaf tree x) := fun _ => ⟨nofun, fun _ => trivial⟩
theorem apart_node (tree : Compile.Tree) (h x) : Apart (hashNode tree h x) := fun _ => ⟨nofun, fun _ => trivial⟩
theorem apart_climb (tree : Compile.Tree) (depth : ℕ) (rows : List (ℕ × List Word)) (root : Dig) : Apart (climb tree depth rows root) :=
  (apart_loop (apart_leaf tree) _ _).bind fun _ =>
    (apart_foldl (fun known _ => Apart.bind (fun t => by obtain ⟨o, e⟩ := quiet_paired known t; rw [e]; trivial) fun _ =>
      apart_loop (apart_node tree _) _ _) _ _).bind fun _ => apart_of_free (spends_need _)
theorem apart_levels (cols : ℕ) (om0 : (ℕ → E2) → E2) : ∀ (ls : List Lv) (i before : ℕ) (root : Dig)
    (st : St E2 5), Apart (Reader.levels cols om0 i before ls root st)
  | [], _, _, _, _ => fun _ => trivial
  | [lv], i, before, root, st => by
    rw [Reader.levels]
    exact (apart_walk _ _ _).bind fun _ => (apart_of_free (spends_recv _)).bind fun _ => (apart_draws _ _).bind fun d =>
      (apart_of_free (spends_need _)).bind fun _ => (apart_of_free (spends_rows d.2.1 _ _)).bind fun _ =>
        (apart_climb _ _ _ _).bind fun _ => apart_walk _ _ _
  | lv :: lv' :: more, i, before, root, st => by
    rw [Reader.levels]
    exact (apart_walk _ _ _).bind fun _ => (apart_of_free (spends_recv _)).bind fun _ => (apart_draws _ _).bind fun _ =>
      (apart_of_free (spends_need _)).bind fun _ => (apart_of_free (spends_recv _)).bind fun _ =>
      (apart_draws _ _).bind fun d => (apart_of_free (spends_need _)).bind fun _ =>
      (apart_of_free (spends_rows d.2.1 _ fun _ w => w)).bind fun _ => (apart_climb _ _ _ _).bind fun _ =>
        apart_levels cols om0 _ _ _ _ _
theorem core5_noList (b S kd cols id st π) : NoList (Reader.outerCheck b S kd cols id st π) := by
  unfold Reader.outerCheck
  dsimp only
  split
  · exact NoList.bind (f := fun r => .ret (Option.map Prod.snd r)) (fun _ => trivial) (((apart_of_free (spends_recv _)).bind fun _ =>
      (apart_of_free (spends_recv _)).bind fun _ => (apart_draws _ _).bind fun _ => (apart_of_free (spends_need _)).bind
      fun _ => (apart_of_free (spends_recv _)).bind fun _ => (apart_walk _ _ _).bind fun _ =>
      (apart_levels cols _ _ _ _ _ _).bind fun _ t => apart_of_free (spends_need _) t : Apart (afterStatement S kd cols)) _)
  · trivial

end Aggregate.More
