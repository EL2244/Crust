import KeyMoves.Bytes.Proof.LoadsPadded

/-! # Bytes and symbols: a member holds a key on signatures -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

/-- An act whose tests are the claims of a member's list on one name, with no pads ahead. -/
theorem hold_ok {x : Act (On T)} {p : Place} {Q : Finset ℕ} (name : Book F → Com (On T) → Genesis (On T) → ℕ) (code : Com (On T) → Genesis (On T) → Code F ℕ)
    (h₁ : ∀ s, needs X.G.P s x = member s p >>= fun z => claims z.1 Q .loaded <$> code z.1 z.2.2) (h₂ : ∀ s, pads' (F := F) X.G.P s x = pure ())
    (h₃ : ∀ (b₀ : Book F) s' (v : View T), Tr.needs X.G v (b₀.act X.G s' x) =
      pure ((val 0 (v.state.member X.G.D p)).elim [] fun z => claims z.1 Q .loaded (name b₀ z.1 z.2.2)) ∧ Tr.mend X.G v x (b₀.act X.G s' x) = pure (b₀.act X.G s' x))
    (gives : ∀ {k u s s' tr b₀}, X.Start C k u s s' tr b₀ x → ∀ v K G G', u.book ≤ v.book → X.Stays v.book (·.genesis X.G G) G' →
      ∃ d, X.Gives (X.Calm s' tr) v (code K G) d (X.Name · d (name b₀ (X.G.com K) G')))
    (steps : ∀ {k u s s' tr b₀} ev, X.Start C k u s s' tr b₀ x → ∀ u₁, X.Base C k u₁ s s' tr → u.book ≤ u₁.book → let y := b₀.act X.G s'.veil x
      X.Steps C i k u₁ s s' tr x y y ev ((val X.t (s'.member X.G.D p)).elim [] fun z => claims z.1 Q .loaded (name b₀ z.1 z.2.2))) : X.StepOk C i x := by
  intro k u s s' tr b₀ ev st y
  have e : ((val X.t (s'.member X.G.D p)).bind fun z => some (claims z.1 Q .loaded (name b₀ z.1 z.2.2))).getD [] =
    (val X.t (s'.member X.G.D p)).elim [] fun z => (claims z.1 Q .loaded (name b₀ z.1 z.2.2) : List (Need T)) := by cases val X.t (s'.member X.G.D p) <;> rfl
  refine ⟨(val X.t (s'.member X.G.D p)).bind fun z => some (claims z.1 Q .loaded (name b₀ z.1 z.2.2)), fun _ => False, fun _ => True, fun _ y' _ => y' = y, ?_, ?_,
    fun b e' v hv _ _ _ => ?_, nofun, fun u₁ _ => h₂ s ▸ Tries.pure, fun b e v _ _ _ _ _ => (h₃ ..).2 ▸ .pure fun _ _ => ⟨rfl, nofun⟩, fun _ _ _ e => e ▸ act_shape ..,
    fun u₁ y' _ b le _ _ c _ => by rw [c, e]; exact steps ev st u₁ b le⟩
  · rw [h₁]
    refine (member_sim st.base.rel).bind ?_
    rintro u₁ ⟨K, j, G⟩ ⟨K', _, G'⟩ - n ⟨(rfl : K' = X.G.com K), -, -, -, -, g⟩
    obtain ⟨d, h⟩ := gives st u₁ K G G' n.le (g.up n.le)
    rw [← bind_pure_comp]; exact Sim.given h fun _ _ q => .pure (claims_tied q)
  · rcases c : val X.t (s'.member X.G.D p) with _ | z
    · simp
    · exact (claims_length (st.base.trace.seat_ok List.mem_cons_self (Can.of_val c).member.seat).2.2.2.1).trans (by omega)
  · rw [(h₃ ..).1, hv, veil_member_val _ _ _ X.t, e]; exact .pure fun _ _ => rfl
theorem hold_ends {X : Case F} {C i k u v s s' tr y p K d d' Q w w' ev} (hy : tagsOnly y = true) (b : X.Base C k u s s' tr) (n : X.Next (X.Calm s' tr) u v)
    (e : X.Name v.book d d') (r : X.Work v.book w w')
    (pr : (∀ y ∈ claims (X.G.com K) Q .loaded d', X.Pass u.signed ev y) → ∀ y ∈ claims (X.G.com K) Q .loaded d', X.Proved s' y) :
    X.Ends (X.Calm s' tr) v (hold s ev p K d Q w) ((if (∀ y ∈ claims (X.G.com K) Q .loaded d', X.Pass u.signed ev y) ∧
      ∀ l ∈ Q, s'.Signed X.G.D (X.G.com K) l (.claim (X.G.com K) l .loaded d') then some () else none).bind fun _ =>
        some ([], s'.put p { s'.place p with works := update (s'.place p).works d' (some w') })) (X.Post C i u s' tr y fun _ _ => False) := by
  refine Ends.bind (n.signed ▸ claims_sim e (n.signed ▸ pr)) fun v' _ _ _ n' _ => ?_
  have rel := b.rel.up n'.fine (n.trans n').le
  exact .pure (load_same hy b (n.trans n') rfl (rel.put { rel.place p with works := (rel.place p).works.update n'.fine (e.up n'.le) (.some (r.up n'.le)) }) rfl rfl)
theorem step_holdBare (p R d v r Q) : X.StepOk C i (.holdBare p R d v r Q) := by
  have gives {k u s s' tr b₀} (st : X.Start C k u s s' tr b₀ (.holdBare p R d v r Q)) (w : Store F) (K G G') (le : u.book ≤ w.book)
      (g : X.Stays w.book (·.genesis X.G G) G') : ∃ z, X.Gives (X.Calm s' tr) w (hash (.genesis G) >>= fun g => hash (.bare g K R d v r)) z
        (X.Name · z (X.G.H (.bare (X.G.H (.genesis G')) (X.G.com K) (b₀.name X.G R) (b₀.name X.G d) v (b₀.name X.G r)))) :=
    ⟨_, (name_gives (word_genesis g) (Easy.of _ rfl)).bind fun _ n q => name_gives (word_bare q ((st.kept.mono (by simp [Act.strings])).name.up (le.trans n.le))
      ((st.kept.mono (by simp [Act.strings])).name.up (le.trans n.le)) ((st.kept.mono (by simp [Act.strings])).name.up (le.trans n.le))) (Easy.of _ rfl)⟩
  refine hold_ok X C i (p := p) (Q := Q) (fun b₀ K G => X.G.H (.bare (X.G.H (.genesis G)) K (b₀.name X.G R) (b₀.name X.G d) v (b₀.name X.G r))) _
    (fun _ => by simp only [needs, map_bind]) (fun _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩) gives fun {k u s s' tr b₀} ev st u₁ b le pr => ⟨fun _ _ => False, .of ?_⟩
  have hR : X.Name u₁.book R (b₀.name X.G R) := (st.kept.mono (by simp [Act.strings])).name.up le
  have hd : X.Name u₁.book d (b₀.name X.G d) := (st.kept.mono (by simp [Act.strings])).name.up le
  generalize hN : Option.elim _ [] _ = N at pr ⊢
  rw [show (if (∀ n ∈ N, X.Pass u₁.signed ev n) ∧ _ then _ else none) = (val X.t (s'.member X.G.D p)).bind fun z =>
    (val X.t (s'.admitted X.G.D p (b₀.name X.G d))).bind fun c => (if Q ⊆ c.1.L ∧ 2 * z.1.f + 1 ≤ #Q then some () else none).bind fun _ =>
      let kid := X.G.H (.bare (X.G.H (.genesis z.2.2)) z.1 (b₀.name X.G R) (b₀.name X.G d) v (b₀.name X.G r))
      (if (∀ n ∈ N, X.Pass u₁.signed ev n) ∧ ∀ l ∈ Q, s'.Signed X.G.D z.1 l (.claim z.1 l .loaded kid) then some () else none).bind fun _ =>
        some ([], s'.put p { s'.place p with works := update (s'.place p).works kid (some ⟨b₀.name X.G d, .shift (b₀.name X.G R), v⟩) }) by
    simp only [Book.act, KeyMoves.step, KeyMoves.holdBare, State.hold, Tr.Capped, val_bind, val_guard, val_pure]
    by_cases c : ∀ n ∈ N, X.Pass u₁.signed ev n
    exacts [by simp [eq_true c], by simp [eq_false c]]]
  refine Ends.bind (member_sim b.rel) ?_
  rintro u₂ ⟨K, j, G⟩ ⟨K', _, G'⟩ hz n₂ ⟨(rfl : K' = X.G.com K), -, -, -, -, g⟩
  rw [hz] at hN; subst hN
  refine Ends.bind (admitted_sim b.rel b.fine hd) ?_
  rintro u₃ ⟨a, _, _⟩ c - n₃ ⟨-, -, -, q, -⟩
  refine Ends.bind (Sim.guard (by rw [q.L, Scene.com_f])) fun u₄ _ _ _ n₄ _ => ?_
  have n := (n₂.trans n₃).trans n₄
  obtain ⟨z, h⟩ := gives st u₄ K G G' (le.trans n.le) (g.up n.le)
  rw [← bind_assoc]
  exact .given h fun u₅ n₅ e => hold_ends rfl b (n.trans n₅) e ⟨hd.up (n.trans n₅).le, use_shift (hR.up (n.trans n₅).le), rfl⟩ pr
theorem step_holdPadded (p o e Q) : X.StepOk C i (.holdPadded p o e Q) := by
  have tail {S : Term T → Prop} [Easy S] {w : Store F} {d d'} (h : X.Name w.book d d') : ∃ z, X.Gives S w (hash (.chain d e) >>= fun g => hash (.padded g)) z
      (X.Name · z (X.G.H (.padded (X.G.H (.chain d' e))))) :=
    ⟨_, (name_gives (word_chain h) (Easy.of _ rfl)).bind fun _ _ q => name_gives (word_padded q) (Easy.of _ rfl)⟩
  refine hold_ok X C i (p := p) (Q := Q) (fun b₀ _ _ => X.G.H (.padded (X.G.H (.chain (X.G.H (.order (b₀.order X.G o))) e))))
    (fun _ _ => hash (.order o) >>= fun d => hash (.chain d e) >>= fun g => hash (.padded g)) (fun _ => by simp only [needs, map_bind]) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun st w _ _ _ le _ => ⟨_, (name_gives (word_order ((st.kept.mono (by simp [Act.strings])).order.up le)) (order_calm st.open o)).bind
      fun _ _ q => (name_gives (word_chain q) (Easy.of _ rfl)).bind fun _ _ q => name_gives (word_padded q) (Easy.of _ rfl)⟩)
    fun {k u s s' tr b₀} ev st u₁ b le pr => ⟨fun _ _ => False, .of ?_⟩
  have ho : X.Stays u₁.book (·.order X.G o) (b₀.order X.G o) := (st.kept.mono (by simp [Act.strings])).order.up le
  have calm := order_calm (tr := tr) st.open o
  generalize hN : Option.elim _ [] _ = N at pr ⊢
  rw [show (if (∀ n ∈ N, X.Pass u₁.signed ev n) ∧ _ then _ else none) = let o' := b₀.order X.G o; (val X.t (s'.member X.G.D p)).bind fun z =>
    (val X.t (s'.admitted X.G.D p o'.su)).bind fun c =>
      (if c.1.kind ≠ .pairs ∧ o'.gen = X.G.H (.genesis z.2.2) ∧ o'.K = z.1 ∧ Q ⊆ o'.preparers.toFinset ∧ z.1.f + 1 ≤ #Q then some () else none).bind fun _ =>
      let kid := X.G.H (.padded (X.G.H (.chain (X.G.H (.order o')) e)))
      (if (∀ n ∈ N, X.Pass u₁.signed ev n) ∧ ∀ l ∈ Q, s'.Signed X.G.D z.1 l (.claim z.1 l .loaded kid) then some () else none).bind fun _ =>
        some ([], s'.put p { s'.place p with works := update (s'.place p).works kid (some ⟨o'.su, .mask (X.G.H (.order o')), e⟩) }) by
    simp only [Book.act, KeyMoves.step, KeyMoves.holdPadded, State.hold, Tr.Capped, val_bind, val_guard, val_pure]
    by_cases c : ∀ n ∈ N, X.Pass u₁.signed ev n
    exacts [by simp [eq_true c], by simp [eq_false c]]]
  dsimp only
  generalize b₀.order X.G o = o' at ho calm hN ⊢
  obtain ⟨gen, com, -, su, prep, -⟩ := order_parts ho b.fine
  refine Ends.bind (member_sim b.rel) ?_
  rintro u₂ ⟨K, j, G⟩ ⟨K', _, G'⟩ hz n₂ ⟨(rfl : K' = X.G.com K), -, -, -, -, g⟩
  rw [hz] at hN; subst hN
  refine Ends.bind (admitted_sim b.rel b.fine su) ?_
  rintro u₃ ⟨a, _, _⟩ c - n₃ ⟨-, -, -, q, -⟩
  have n := n₂.trans n₃
  refine .given (name_gives (word_order (ho.up n.le)) calm) fun u₄ n₄ q₄ => ?_
  replace n := n.trans n₄
  refine .given (name_gives (word_genesis (g.up n.le)) (Easy.of _ rfl)) fun u₅ n₅ q₅ => ?_
  replace n := n.trans n₅
  refine Ends.bind (Sim.guard (by rw [q.kind, Name.iff (gen.up n.le) q₅ n.fine, com, X.G.com_inj.eq_iff, prep, Scene.com_f])) fun u₆ _ _ _ n₆ _ => ?_
  replace n := n.trans n₆
  obtain ⟨z, h⟩ := tail (S := X.Calm s' tr) (q₄.up (n₅.le.trans n₆.le))
  rw [← bind_assoc]
  exact .given h fun u₇ n₇ f => hold_ends rfl b (n.trans n₇) f ⟨su.up (n.trans n₇).le, use_mask (q₄.up ((n₅.le.trans n₆.le).trans n₇.le)), rfl⟩ pr

end KeyMoves.Bytes
