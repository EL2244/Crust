import KeyMoves.Bytes.Proof.SetupAdmit

/-! # Bytes and symbols: entries and Accept -/
noncomputable section
namespace KeyMoves.Bytes.Setups
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {S : Term T → Prop} {u : Store F} {b : Book F}

theorem _root_.KeyMoves.Bytes.Case.Ends.last {α β γ : Type} {c : Code F α} {R : Store F → α → Unit → Prop} {R' : Store F → γ → β → Prop} {j : α → γ} {z : β}
    (h : X.Ends S u c (some ()) R) (k : ∀ v a, X.Wf v → X.Fine v.book → X.Grows S u v → R v a () → R' v (j a) z) :
    X.Ends S u (c >>= fun a => Pure.pure (j a)) (some z) R' := fun w good => by
  have e : X.run (c >>= fun a => Pure.pure (j a)) u = ((X.run c u).1.map j, (X.run c u).2) := by rw [Case.run_bind]; cases (X.run c u).1 <;> rfl
  rw [e] at good ⊢
  obtain ⟨w', g, m⟩ := h w good
  refine ⟨w', g, ?_⟩
  revert m; rcases (X.run c u).1 with _ | a <;> intro m
  exacts [m, k _ _ w' ⟨good, w'.fit⟩ g m]
theorem stays_mark {n W k} (h : b.Has (.mark n W k)) (f : X.Fit b) : X.Stays b (·.mark X.G n W (.own (X.str (.mark n W k)))) k := fun b' l g => by
  simp [Book.mark, Book.via, stays_found h f (s := X.str (.mark n W k)) rfl b' l g]
theorem stays_print {n j l k} (h : b.Has (.print n j l k)) (f : X.Fit b) : X.Stays b (·.print X.G n j l (.own (X.str (.print n j l k)))) k := fun b' l' g => by
  simp [Book.print, Book.via, stays_found h f (s := X.str (.print n j l k)) rfl b' l' g]
theorem mem_members {y : Layout} {W} (h : W ∈ y.members) : W ∈ y.nodes := (List.mem_filter.1 h).1
theorem entry_gives [Easy S] {p n l m : ℕ} {r r' : Run (On T)} {y : Layout} {g g'} (h : X.Run u.book p r r') (fine : r'.Fine X.G.D p n) (h2 : 2 ≤ r.step)
    (zero : 0 ∈ X.miss ∧ 0 ∈ X.lost) (nodes : X.Nodes u.book y r.me.index g g') :
    X.Gives S u (entry { r with step := m, node := g } y l) (({ r' with step := m, node := g' }.entry X.G.D y l).1, X.dig ({ r' with step := m, node := g' }.entry X.G.D y l).2)
      fun b => ∃ w, ({ r' with step := m, node := g' }.entry X.G.D y l).2 = X.G.H w ∧ b.Has (.hash w) := .intro fun _ f => by
  have fl := h.fields f
  have rid := fl.rid h2
  refine (Gives.mapM (j := fun W => (W, Key.own (X.str (.mark r'.rid W (g' W))))) (Q := fun W b => b.Has (.mark r'.rid W (g' W))) (fun _ => .has _) fun u₁ n₁ W hW =>
    (mark_gives ((nodes W (mem_members (List.mem_filter.1 hW).1) ?_).up n₁.le) (rid.up n₁.le)).map _).bind fun u₁ n₁ q₁ => ?_
  · have := (List.mem_filter.1 hW).2
    simp only [decide_eq_true_eq] at this
    rcases le_total r.me.index l with c | c
    exacts [min_eq_left c ▸ this.1, max_eq_left c ▸ this.2]
  refine (pairKey_gives (h.up n₁.le) fine h2 zero).bind fun u₂ n₂ q₂ => ?_
  refine (print_gives (key_of q₂ n₂.wf.fit) (rid.up (n₁.le.trans n₂.le))).bind fun u₃ n₃ q₃ => ?_
  refine (hash_gives (w' := .entry r'.rid (min r.me.index l) (max r.me.index l)
    ((y.members.filter fun W => min r.me.index l ∉ W ∧ max r.me.index l ∉ W).map fun W => (W, g' W)) (r'.pairKey X.G.D l)) fun b' le g => ?_).bind fun u₄ n₄ q₄ => ?_
  · have l₁ : u₁.book ≤ b' := (n₂.le.trans n₃.le).trans le
    simp only [Book.word, rid b' (n₁.le.trans l₁) g, List.map_map, stays_print q₃ n₃.wf.fit b' le g]
    congr 1
    exact List.map_congr_left fun W hW => by simp [stays_mark (q₁ W hW) n₁.wf.fit b' l₁ g]
  · simp only [Run.entry, Scene.D_H, dig_H]
    rw [← fl.me] at q₄ ⊢
    exact .pure (Q := fun b => ∃ w, X.G.H _ = X.G.H w ∧ b.Has (.hash w)) ⟨_, rfl, q₄⟩
theorem name_dig {n} (h : ∃ w, n = X.G.H w ∧ b.Has (.hash w)) (f : X.Fit b) : X.Name b (X.dig n) n := by
  obtain ⟨w, rfl, q⟩ := h; rw [dig_H]; exact stays_name q f
theorem update_at {α : Type} (g : ℕ → ℕ → α) (a j : ℕ) (x : ℕ → α) : (fun d => update g a x d j) = update (g · j) a (x j) := by
  funext d; by_cases c : d = a
  · subst c; simp
  · simp [c]
theorem mem_pairs {l l'} (h : X.Stays b (·.pairs X.G l) l') (f : X.Fine b) {z d n} (e : X.Name b d n) : (z, d) ∈ l ↔ (z, n) ∈ l' := by
  rw [← h b le_rfl f, ← e b le_rfl f]
  simp only [Book.pairs, List.mem_map, Prod.mk.injEq, f.name_inj.eq_iff]
  exact ⟨fun c => ⟨_, c, rfl, rfl⟩, fun ⟨_, c, a, d⟩ => a ▸ d ▸ c⟩

theorem accept_ok (p n l) : X.StepOk C i (.accept p n l) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le _ => by
  intro y
  have hl : X.Stays u₁.book (·.pairs X.G l) (b₀.pairs X.G l) := ((st.kept.mono (by simp [Act.strings])).pairs).up le
  refine ⟨fun _ _ => False, .intro fun _ f => ?_⟩
  simp only [y, Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, accept, KeyMoves.accept, val_bind]
  refine .bind (setupRun_sim b.rel f) ?_
  rintro u₂ ⟨r, K, kind, z⟩ ⟨r', _⟩ - n₂ ⟨live, h4, ⟨I, hI, hI'⟩, rfl, hz⟩
  dsimp only at live h4 hI hI' hz ⊢
  subst hz
  have fine := b.trace.fine (.head live.run')
  have fl := live.rel.fields f
  have nodes := live.rel.node _ _ _ hI h4
  have e : (b₀.pairs X.G l).map Prod.fst = l.map Prod.fst := by simp [Book.pairs]
  simp only [val_guard, val_pure, fl.me, fl.sets, e]
  rw [show ∀ (P Q : Prop) [Decidable P] [Decidable Q] (o : Unit → Option (List (Val (On T)) × State (On T))), (if P ∧ Q then some () else none).bind o =
    (if P then some () else none).bind fun _ => (if Q then some () else none).bind o from fun P Q _ _ o => by by_cases P <;> simp [*]]
  refine .bind (.guard .rfl) fun u₃ _ _ _ n₃ _ => ?_
  have l₃ : u₁.book ≤ u₃.book := n₂.le.trans n₃.le
  refine .bind ((Sim.all (p := fun j => r'.entry X.G.D (F.design.forest K kind r.sets.1) j ∈ b₀.pairs X.G l) fun v nv j _ =>
    ⟨some (decide (r'.entry X.G.D (F.design.forest K kind r.sets.1) j ∈ b₀.pairs X.G l)), ?_, by simp⟩).iff (by simp only [mem_rising])) fun u₄ _ _ _ n₄ _ => ?_
  · refine ((entry_gives (m := r.step) (live.rel.up (l₃.trans nv.le)) fine (by omega) b.zero (nodes.up (l₃.trans nv.le))).map _).simTo fun v' nv' q => ?_
    exact decide_eq_decide.2 (mem_pairs (hl.up ((l₃.trans nv.le).trans nv'.le)) nv'.fine (name_dig q nv'.wf.fit))
  have l₄ : u₁.book ≤ u₄.book := l₃.trans n₄.le
  have rid := fl.rid (by omega)
  refine .given (hash_gives (w' := .su r'.rid (b₀.pairs X.G l)) fun b' le g => by simp only [Book.word, rid b' (l₄.trans le) g, hl b' (l₄.trans le) g]) fun u₅ n₅ q₅ => ?_
  have l₅ : u₁.book ≤ u₅.book := l₄.trans n₅.le
  refine .given (Gives.mapM (j := fun j => (j, X.own (r'.pairKey X.G.D j))) (fun _ => .has _) fun v nv j _ =>
    (pairKey_gives (live.rel.up (l₅.trans nv.le)) fine (by omega) b.zero).map _) fun u₆ n₆ q₆ => .of ?_
  have su := (stays_name q₅ n₅.wf.fit).up n₆.le
  refine (sign_ends (w' := .claim (X.G.com K) r.me.index .accept (X.G.H (.su r'.rid (b₀.pairs X.G l)))) fun b' le g => by
    simp only [Book.word, su b' le g]).last fun v a w g gr ⟨sg, q⟩ => ?_
  have lv : u₁.book ≤ v.book := (l₅.trans n₆.le).trans gr.le
  rw [show u₆.signed = u₁.signed by rw [n₆.signed, n₅.signed, n₄.signed, n₃.signed, n₂.signed]] at sg
  refine Post.tags rfl b w g lv rfl ?_ rfl (List.append_nil _).symm nofun rfl (by simpa using ⟨_, rfl, q⟩) (congrArg Prod.snd sg) (congrArg Prod.fst sg)
  obtain ⟨K', j, sits⟩ := live.sits
  have seat := b.trace.seatOfRun List.mem_cons_self live.run'
  have hj : j = r.me.index := by rw [sits.seat', fl.me] at seat; simpa using congrArg (·.map Prod.snd) seat
  have one : X.Setup v.book r.me.index
      ⟨K, kind, r.sets.1, r.rid, fun j => ((List.map (fun j => (j, X.own (r'.pairKey X.G.D j))) (rising (r.sets.1.erase r.me.index))).lookup j).getD (.own 0), r.node, false⟩
      ⟨X.G.com K, kind, r.sets.1, r'.rid, r'.pairKey X.G.D, r'.node, false⟩ := ⟨rfl, rfl, rfl, rfl, rid.up lv, fun j hj => by
        dsimp only; rw [lookup_map_pair, if_pos (mem_rising.2 hj)]; exact (key_of (q₆ j (mem_rising.2 hj)) n₆.wf.fit).up gr.le, nodes.up lv⟩
  have rel := (b.rel.up g lv).putRun (p := p) (n := n) .none
  have su' := su.up gr.le
  refine { rel.setups ((rel.place p).setups.update g su' (.some (show X.Setup v.book _ _ _ by simpa [sits.seat, hj] using one))) with accepted := fun j => ?_ }
  have := (rel.accepted j).update g su' (x := update (s.past.accepted _) r.me.index (some _) j) (y := update (s'.past.accepted _) r.me.index (some _) j) (by
    by_cases c : j = r.me.index
    · subst c; rw [update_self, update_self]; exact .some one
    · rw [update_of_ne c, update_of_ne c]; exact (rel.accepted j).rel _ _ su')
  convert this using 1 <;> exact update_at ..

end KeyMoves.Bytes.Setups
