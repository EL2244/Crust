import KeyMoves.Bytes.Proof.RunKit
import KeyMoves.Bytes.Proof.PlanKeeps
import KeyMoves.Proof.SetupLoads

/-! # Bytes and symbols: pieces, pads and points of loads -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {k : ℕ → T.V} {u v : Store F} {s s' : State (On T)} {tr : List (State (On T))}
  {p j d d' : ℕ} {b : Book F} {S : Term T → Prop} {y : Act (On T)} {a c : KeyMoves.Setup (On T)}

theorem load_same (hy : tagsOnly y = true) (base : X.Base C k u s s' tr) (nx : X.Next S u v) {o o' z z'} (vals : o = o') (rel : X.Rel v.book z z')
    (logs : z'.logs = s'.logs) (bound : z'.bound = s'.bound) : X.Post C i u s' tr y (fun _ _ => False) v (o, [], z) (o', z') :=
  Post.tags hy base nx.wf nx.fine nx.le vals rel bound (t := []) (by rw [logs, List.append_nil]) nofun (l := []) (by rw [logs, List.append_nil]) nofun nx.signed rfl
/-- The last call is one signature. -/
theorem load_sign [Easy S] (hy : tagsOnly y = true) (base : X.Base C k u s s' tr) (nx : X.Next S u v) {w w' z z'} (h : X.Word v.book w w')
    (e : (Term.hash w').plain = true) (rel : X.Rel u.book z z') (logs : z'.logs = s'.logs) (bound : z'.bound = s'.bound) :
    X.Ends S v (sign p w >>= fun σ => pure ([], [σ], z)) (some ([], z'.sign X.G.D p [w'])) (X.Post C i u s' tr y fun _ _ => False) := fun wf good => by
  rw [Case.run_bind] at good ⊢
  have := sign_ends (S := S) (p := p) h e wf
  generalize X.run (sign p w) v = r at good this
  obtain ⟨_ | σ, v'⟩ := r <;> obtain ⟨w₁, gr, m⟩ := this good
  · exact m.elim
  have le := nx.le.trans gr.le
  exact ⟨w₁, gr, Post.tags hy base w₁ ⟨good, w₁.fit⟩ le rfl ((rel.up ⟨good, w₁.fit⟩ le).logs _) bound (t := []) (by rw [← logs, List.append_nil]; rfl) nofun
    (l := [(p, X.G.H w')]) (logs ▸ rfl) (by simpa using ⟨w', rfl, m.2⟩) (nx.signed ▸ congrArg Prod.snd m.1) (nx.signed ▸ congrArg Prod.fst m.1)⟩
theorem Case.Gives.known {α : Type} {c : Code F α} {a : α} {Q} (h : X.Gives S u c a Q) : X.Sim S u c (some a) fun _ => Eq := by
  rw [← bind_pure c]; exact Sim.given h fun _ _ _ => .pure rfl
theorem load_value [Easy S] {x x' w w'} (hk : X.Key u.book x x') (h : X.Word u.book w w') (f : (w' matches .seed .. | .link ..) = true) :
    X.Gives S u (value x w) (X.t (some x', X.G.H w')) fun _ => True := by
  cases w' <;> first | cases f; done | exact value_gives h (under_plain hk (by simp [Scene.aim]) (by simp [Scene.paired]))
theorem word_seed {U use use'} (e : X.Name b d d') (h : X.Stays b (·.use X.G use) use') : X.Word b (.seed d U use) (.seed d' U use') :=
  fun c le g => by simp only [Book.word, (e c le g :), (h c le g :)]
theorem word_link {l m use use'} (e : X.Name b d d') (h : X.Stays b (·.pairUse X.G use) use') : X.Word b (.link d l m use) (.link d' l m use') :=
  fun c le g => by simp only [Book.word, (e c le g :), (h c le g :)]
theorem use_shift (e : X.Name b d d') : X.Stays b (·.use X.G (.shift d)) (.shift d') := fun c le g => congrArg _ (e c le g)
theorem use_mask (e : X.Name b d d') : X.Stays b (·.use X.G (.mask d)) (.mask d') := fun c le g => congrArg _ (e c le g)
theorem use_blind (e : X.Name b d d') : X.Stays b (·.use X.G (.blind d j)) (.blind d' j) := fun c le g => congrArg (Use.blind · j) (e c le g)
theorem use_pad (e : X.Name b d d') : X.Stays b (·.pairUse X.G (.pad d)) (.pad d') := fun c le g => congrArg _ (e c le g)
theorem use_verdict (e : X.Name b d d') : X.Stays b (·.pairUse X.G (.verdict d j)) (.verdict d' j) := fun c le g => congrArg (PairUse.verdict · j) (e c le g)
theorem word_claim {K t} (e : X.Name b d d') : X.Word b (.claim K j t d) (.claim (X.G.com K) j t d') := fun c le g => by simp only [Book.word, (e c le g :)]
theorem word_genesis {g g'} (h : X.Stays b (·.genesis X.G g) g') : X.Word b (.genesis g) (.genesis g') := fun c le f => by simp only [Book.word, (h c le f :)]
theorem word_order {o o'} (h : X.Stays b (·.order X.G o) o') : X.Word b (.order o) (.order o') := fun c le f => by simp only [Book.word, (h c le f :)]
theorem word_chain {e} (h : X.Name b d d') : X.Word b (.chain d e) (.chain d' e) := fun c le f => by simp only [Book.word, (h c le f :)]
theorem word_padded (h : X.Name b d d') : X.Word b (.padded d) (.padded d') := fun c le f => by simp only [Book.word, (h c le f :)]
theorem word_bare {g g' K R R' shift r r'} (hg : X.Name b g g') (hR : X.Name b R R') (h : X.Name b d d') (hr : X.Name b r r') :
    X.Word b (.bare g K R d shift r) (.bare g' (X.G.com K) R' d' shift r') := fun c le f => by simp only [Book.word, (hg c le f :), (hR c le f :), (h c le f :), (hr c le f :)]
/-- A digest with the name that it has from now on. -/
theorem name_gives {w w'} (h : X.Word u.book w w') (e : S (.hash w')) : X.Gives S u (hash w) (X.str (.hash w')) (X.Name · (X.str (.hash w')) (X.G.H w')) :=
  (order_gives h e).mono fun _ n q => stays_name q n.wf.fit
theorem order_calm {b₀ : Book F} (h : ∀ σ, b₀.Has σ → X.Open s' σ) (o) : X.Calm s' tr (.hash (.order (b₀.order X.G o))) := by
  refine ⟨fun nc m => ?_, id, nofun⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
  unfold Book.nonce; split
  · next e => exact .inr (h (.nonce ..) (by
      unfold Book.find at e; split at e
      · next f => obtain ⟨r, m, -⟩ := f.choose_spec; rw [Option.some.inj e] at m; exact Option.isSome_iff_exists.2 ⟨r, m⟩
      · cases e))
  · exact .inl (Nat.le_add_right ..)

variable [Easy S] {M : Type} [AddCommGroup M]
theorem drawn_sim [Module T.A M] (h : X.Setup u.book j a c) (e : X.Name u.book d d') {use use'} (hu : X.Stays u.book (·.use X.G use) use') (R part) :
    X.Sim S u (drawn (M := M) a R d (F.design.forest a.K a.kind a.L) j use part) (val X.t (c.drawn X.G.D R d' (F.design.forest a.K a.kind a.L) j use' part))
      fun _ => Eq := by
  rw [Setup.drawn, sumOver, val_map, val_mapM']
  refine Sim.map (Sim.mapM (P := Eq) (R := fun _ => Eq) (List.forall₂_refl _) (fun _ _ _ _ _ => id) fun u' n U m _ _ e' => e' ▸ ?_) fun _ _ _ _ _ r => by
    rw [List.forall₂_eq_eq_eq] at r; rw [r]
  obtain ⟨m, nj⟩ := List.mem_filter.1 m
  exact ((load_value ((h.node U (List.mem_filter.1 m).1 (by simpa using nj)).up n.le) (word_seed (e.up n.le) (hu.up n.le)) rfl).map _).known
theorem padding_sim (h : X.Setup u.book j a c) (e : X.Name u.book d d') {use use'} (hu : X.Stays u.book (·.pairUse X.G use) use') {Z : List ℕ}
    (hZ : ∀ l ∈ Z, l ∈ a.L) (part) : X.Sim S u (padding (M := M) a d Z j use part) (val X.t (c.padding X.G.D d' Z j use' part)) fun _ => Eq := by
  rw [Setup.padding, sumOver, val_map, val_mapM']
  refine Sim.map (Sim.mapM (P := Eq) (R := fun _ => Eq) (List.forall₂_refl _) (fun _ _ _ _ _ => id) fun u' n l m _ _ e' => e' ▸ ?_) fun _ _ _ _ _ r => by
    rw [List.forall₂_eq_eq_eq] at r; rw [r]
  obtain ⟨m, nj⟩ := List.mem_filter.1 m
  exact ((load_value ((h.pair l (mem_erase.2 ⟨by simpa using nj, hZ l m⟩)).up n.le) (word_link (e.up n.le) (hu.up n.le)) rfl).map _).known
theorem barePoint_sim (h : X.Rel u.book s s') {R R'} (hR : X.Name u.book R R') (e : X.Name u.book d d') :
    X.Sim S u (barePoint s p R d) (val X.t (s'.barePoint X.G.D p R' d')) fun _ => Eq := .intro fun _ f => by
  simp only [barePoint, State.barePoint, val_bind, val_some?, val_guard, val_map]
  refine (admitted_sim h f e).bind ?_
  rintro u₁ ⟨a, j, y⟩ ⟨c, _, _⟩ - n ⟨-, -, -, r, ⟨⟩, ey⟩
  obtain rfl : y = F.design.forest a.K a.kind a.L := ey
  refine (Sim.need (lookup_rel (h.place p).rows f hR)).bind fun u₂ row row' _ n₂ q => (Sim.guard (by rw [r.kind])).bind fun u₃ _ _ _ n₃ _ => ?_
  have le := (n.le.trans n₂.le).trans n₃.le
  exact (drawn_sim (r.up le) (e.up le) (use_shift (hR.up le)) _ _).map fun _ _ _ _ _ t => by rw [t, q.1]

end KeyMoves.Bytes
