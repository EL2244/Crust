import KeyMoves.Bytes.Proof.FileKit

/-! # Bytes and symbols: an answer is filed -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {u : Store F} {b : Book F} {s s' : State (On T)}
  {tr : List (State (On T))} {k : ℕ → T.V} {p n j z : ℕ} {q q' : Request (On T)} {K : Com (On T)} {a a' : KeyMoves.Answer (On T)}
abbrev Came (T : Sorts) := ℕ × Cell (On T) × Wrap (On T)
theorem filter_rel {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {P : α → Bool} {P' : β → Bool} (e : ∀ x y, R x y → P x = P' y) :
    List.Forall₂ (fun x y => R x y ∧ P x = true) (l.filter P) (l'.filter P') := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    simp only [List.filter_cons, ← e _ _ r]; split
    exacts [.cons ⟨r, ‹_›⟩ ih, ih]
namespace Case
theorem Maps.or {α β : Type} {R : α → β → Prop} {g g'} (h : X.Maps b (fun _ => R) g g') (f : X.Fine b) {l l'}
    (e : List.Forall₂ (fun y y' => X.Name b y.1 y'.1 ∧ R y.2 y'.2) l l') : X.Maps b (fun _ => R) (fun d => (l.lookup d).or (g d)) fun n => (l'.lookup n).or (g' n) := by
  refine ⟨fun d n a => ?_, fun d c => ?_, fun n c => ?_⟩
  · have := lookup_rel e f a
    generalize l.lookup d = x, l'.lookup n = y at this
    cases this
    exacts [.some ‹_›, h.rel d n a]
  · rcases m : l.lookup d with _ | x
    · exact h.left d (by simpa [m] using c)
    · obtain ⟨y, -, r⟩ := forall₂_right e.flip (mem_of_lookup m); exact ⟨_, r.1⟩
  · rcases m : l'.lookup n with _ | x
    · exact h.right n (by simpa [m] using c)
    · obtain ⟨y, -, r⟩ := forall₂_right e (mem_of_lookup m); exact ⟨_, r.1⟩
/-- The stream over the salt of a cell. -/
abbrev saltKey (X : Case F) (p : Place) (q' : Request (On T)) (d : ℕ) (ct : Ct (On T)) : KeyMoves.Key (On T) :=
  .prf (ct.open p) (X.G.H (.saltPad q' q'.ct.target d ct))
/-- A cell of an answer and its reading. -/
def Cell (X : Case F) (S : Term T → Prop) (b : Book F) (p : Place) (own : Prop) (q q' : Request (On T)) (o : Option (Ct (On T))) (y c : Came T) : Prop :=
  X.Name b y.1 c.1 ∧ c.2.1 = y.2.1 ∧ ∀ ct ∈ o, own → y.1 ∈ q.names → X.Opened S b (X.saltKey p q' c.1 ct) y.2.2 c.2.2
theorem file_ends {G G' ev cells y₀} (hy : tagsOnly y₀ = true) (h : X.Base C k u s s' tr) (mem : member (F := F) s p = Bytes.need (some (K, j, G))) (asked : (s.place p).asked n = some (q, z))
    (mem' : val X.t (s'.member X.G.D p) = some (X.G.com K, j, G')) (w : X.Waits u.book s s' p n K j q z q') (wire : ∀ c ∈ a.ct, c = ⟨0, .own (Bytes.bits c.secret)⟩)
    (ha : X.Stays u.book (·.answer X.G (q.K = K) a) a') (claims : ∀ y ∈ a.claims, ∃ d, X.Name u.book y.2.1 d) (hc : ∀ c ∈ a.ct, ∃ c', X.Stays u.book (·.ct X.G c) c')
    (good : X.Pass u.signed ev (.tag (X.tagKey q'.ct.secret) (.answer q' (a'.ct.map fun _ => p) a')) →
      s'.Tagged X.G.D q'.ct.secret (.answer q' (a'.ct.map fun _ => p) { a' with cells }) ∧ (∀ c ∈ cells, s'.Wrapped X.G.D c.2.2) ∧
      List.Forall₂ (X.Cell (X.Calm s' tr) u.book p (q.K = K) q q' a'.ct) a.cells cells) : X.Ends (X.Calm s' tr) u (file X.G.P s ev p n a)
      (if X.Pass u.signed ev (.tag (X.tagKey q'.ct.secret) (.answer q' (a'.ct.map fun _ => p) a')) then val X.t (KeyMoves.file X.G.D s' p n { a' with cells }) else none)
      (X.Post C i u s' tr y₀ fun _ _ => False) := by
  have e : a' = u.book.answer X.G (q.K = K) a := (ha _ le_rfl h.fine).symm
  have cl : List.Forall₂ (fun y y' => y'.1 = X.G.com y.1 ∧ X.Name u.book y.2.1 y'.2.1 ∧ y'.2.2 = y.2.2) a.claims a'.claims := by
    rw [e, Book.answer, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun y m => let ⟨_, c⟩ := claims y m; ⟨rfl, fun v l g => (c v l g).trans (c _ le_rfl h.fine).symm, rfl⟩
  simp only [file, KeyMoves.file, mem, asked, val_bind, mem', w.asked, val_some?, Option.bind_some, val_guard]
  refine .given (a := (K, j, G)) (Q := fun _ => True) (.pure trivial) fun u₀ n₀ _ => .given (a := (q, z)) (Q := fun _ => True) (.pure trivial) fun u₁ n₁ _ => ?_
  replace n₁ := n₀.trans n₁
  refine .given (w.encaps h n₁) fun u₂ n₂ _ => ?_
  replace n₂ := n₁.trans n₂
  refine .given (tagged_gives ((w.word h.fine ha).up n₂.le) ((w.under h.fine _ _).up n₂.le)) fun u₃ n₃ _ => ?_
  rw [n₂.signed]
  replace n₃ := n₂.trans n₃
  by_cases pass : X.Pass u.signed ev (.tag (X.tagKey q'.ct.secret) (.answer q' (a'.ct.map fun _ => p) a'))
  swap
  · rw [if_neg pass]
    exact Ends.bind (o := (none : Option Unit)) (g := fun _ => none) (R := fun _ _ _ => True) (by unfold _root_.guard; rw [if_neg (by simp [pass])]; exact Ends.failure) nofun
  obtain ⟨tagged, wrapped, rel⟩ := good pass
  rw [if_pos pass]
  refine .bind (Sim.guard ?_) fun u₄ _ _ _ n₄ _ => ?_
  · simp only [pass, decide_true, true_and, tagged, eq_true wrapped, and_true, w.side]
    rw [e]
    simp only [Book.answer, List.map_map, List.forall_mem_map, X.G.com_inj.eq_iff]
    exact and_congr_left' (by rw [← List.nodup_map_iff h.fine.name_inj, List.map_map]; rfl)
  replace n₄ := n₃.trans n₄
  have last {v : Store F} (nx : X.Next (X.Calm s' tr) u v) {l l' : List (ℕ × KeyMoves.Cell (On T) × Option (KeyMoves.Key (On T)))}
      (r : List.Forall₂ (fun y y' => X.Name v.book y.1 y'.1 ∧ y'.2.1 = y.2.1 ∧ Option.Rel (X.Key v.book) y.2.2 y'.2.2) l l') :=
    load_same (C := C) (i := i) (o := []) hy h nx rfl ((h.rel.up nx.fine nx.le).put (p := p)
      (x := { s.place p with
        asked := update (s.place p).asked n none, claims := (s.place p).claims ++ a.claims.map fun y => (y.1, z % 256, y.2)
        cells := fun name => update ((s.place p).cells name) (z % 256) ((l.lookup name).or ((s.place p).cells name (z % 256))) })
      (x' := { s'.place p with
        asked := update (s'.place p).asked n none, claims := (s'.place p).claims ++ a'.claims.map fun y => (y.1, z % 256, y.2)
        cells := fun name => update ((s'.place p).cells name) (z % 256) ((l'.lookup name).or ((s'.place p).cells name (z % 256))) })
      { (h.rel.place p).up nx.fine nx.le with
        asked := fun m => by
          by_cases c : m = n
          · subst c; simp only [update_self]; exact .none
          · simp only [update_of_ne c]; exact ((h.rel.place p).up nx.fine nx.le).asked m
        claims := List.rel_append ((h.rel.place p).up nx.fine nx.le).claims (by
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact cl.imp fun _ _ c => ⟨c.1, rfl, c.2.1.up nx.le, c.2.2⟩)
        cells := fun m => by
          by_cases c : m = z % 256
          · subst c; simp only [update_self]; exact (((h.rel.place p).up nx.fine nx.le).cells _).or nx.fine r
          · simp only [update_of_ne c]; exact ((h.rel.place p).up nx.fine nx.le).cells m }) rfl rfl
  have ec : a'.ct = a.ct.map (u.book.ct X.G) := by rw [e]; rfl
  rcases c : a.ct with _ | ct <;> simp only [ec, c, Option.map_none, Option.map_some, val_bind, val_pure, Option.bind_some, pure_bind, val_mapM', val_read]
  · exact .pure (last n₄ .nil)
  obtain ⟨ct', hct⟩ := hc ct c
  rw [show u.book.ct X.G ct = ct' from hct _ le_rfl h.fine]
  rw [c, Option.map_some, show u.book.ct X.G ct = ct' from hct _ le_rfl h.fine] at ec
  rw [wire ct c] at hct ⊢
  refine .given (decaps_gives w.sits.lt (hct.up n₄.le) (ct_ok h hct)) fun u₅ n₅ _ => ?_
  replace n₅ := n₄.trans n₅
  by_cases own : q.K = K
  swap
  · rw [if_neg own, if_neg (w.side ▸ mt X.G.com_inj.eq_iff.1 own)]; exact .pure (last n₅ .nil)
  rw [if_pos own, if_pos (w.side.trans (congrArg _ own))]
  refine .bind (Sim.mapM (R := fun v (y y' : ℕ × KeyMoves.Cell (On T) × Option (KeyMoves.Key (On T))) => X.Name v y.1 y'.1 ∧ y'.2.1 = y.2.1 ∧ Option.Rel (X.Key v) y.2.2 y'.2.2)
    (filter_rel rel fun y c r => decide_eq_decide.2 ((request_parts w.req h.fine).2.2.2 _ _ r.1))
    (fun _ _ _ _ l r => ⟨r.1.up l, r.2.1, rel_mono r.2.2 fun _ _ c => c.up l⟩) fun v nv y _ c _ ⟨⟨name, same, opened⟩, sel⟩ => ?_)
    fun v _ _ _ nv r => .pure (last (n₅.trans nv) r)
  replace nv := n₅.trans nv
  obtain ⟨st, opens⟩ := opened ct' ec own (by simpa using sel)
  refine .given (file_pad w h.fine own name hct nv.le) fun v₁ m₁ _ => .given (file_stream w h.fine own name hct (nv.trans m₁).le) fun v₂ m₂ has => ?_
  obtain ⟨l, g⟩ := opens v₂ ((nv.trans m₁).trans m₂).le has
  exact .given g fun v₃ m₃ r => .pure ⟨name.up (((nv.trans m₁).trans m₂).trans m₃).le, by rw [same]; rfl, (if_pos st).symm ▸ r⟩
end Case

end KeyMoves.Bytes
