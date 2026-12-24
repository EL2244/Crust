import KeyMoves.Bytes.Proof.LoadsKit

/-! # Bytes and symbols: round 1 and Verdict of the padded load -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

theorem order_parts {X : Case F} {b : Book F} {o o'} (h : X.Stays b (·.order X.G o) o') (f : X.Fine b) : X.Name b o.gen o'.gen ∧ o'.K = X.G.com o.K ∧
    X.Name b o.source o'.source ∧ X.Name b o.su o'.su ∧ o'.preparers = o.preparers ∧ o'.salts = o.salts.map (b.nonce X.G) :=
  ⟨fun c l g => congrArg Order.gen (h c l g), (congrArg Order.K (h b le_rfl f)).symm, fun c l g => congrArg Order.source (h c l g),
    fun c l g => congrArg Order.su (h c l g), (congrArg Order.preparers (h b le_rfl f)).symm, (congrArg Order.salts (h b le_rfl f)).symm⟩
theorem step_sendTerm (p o) : X.StepOk C i (.sendTerm p o) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le _ => ⟨fun _ _ => False, .of <| by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, sendTerm, KeyMoves.sendTerm, val_bind, val_pure, val_guard, val_some?]
  have ho : X.Stays u₁.book (·.order X.G o) (b₀.order X.G o) := (st.kept.mono (by simp [Act.strings])).order.up le
  have calm := order_calm (tr := tr) st.open o
  generalize b₀.order X.G o = o' at ho calm
  obtain ⟨gen, com, source, su, prep, salts⟩ := order_parts ho b.fine
  refine Ends.bind (member_sim b.rel) ?_
  rintro u₂ ⟨K, j, G⟩ ⟨K', _, G'⟩ - n₂ ⟨(rfl : K' = X.G.com K), ⟨⟩, sits, -, -, g⟩
  refine Ends.bind (admitted_sim b.rel b.fine su) ?_
  rintro u₃ ⟨a, j', y⟩ ⟨c, _, _⟩ - n₃ ⟨⟨_, sits'⟩, -, -, r, ⟨⟩, ey⟩
  obtain rfl : y = F.design.forest a.K a.kind a.L := ey
  obtain ⟨-, (rfl : j = j')⟩ := Prod.mk.inj (Option.some.inj (sits.seat.symm.trans sits'.seat))
  refine Ends.bind (Sim.need (b.rel.place p).salt) ?_
  rintro u₄ ⟨nc, src, d⟩ ⟨nc', src', d'⟩ - n₄ ⟨hn, hs, hd⟩
  refine Ends.bind (Sim.need (lookup_rel (b.rel.place p).rows b.fine source)) fun u₅ row row' _ n₅ q => ?_
  have n := ((n₂.trans n₃).trans n₄).trans n₅
  refine .given (name_gives (word_genesis (g.up n.le)) (Easy.of _ rfl)) fun u₆ n₆ q₆ => ?_
  replace n := n.trans n₆
  refine Ends.bind (Sim.guard ?_) fun u₇ _ _ _ n₇ t => ?_
  · dsimp only at r hn hs hd ⊢
    rw [Name.iff (gen.up n.le) q₆ n.fine, com, X.G.com_inj.eq_iff, prep, r.L, salts, List.length_map, Prod.mk.injEq, Prod.mk.injEq, Name.iff source hs b.fine,
      Name.iff su hd b.fine, ← hn _ le_rfl b.fine, List.zip_map_right]
    simp only [List.mem_map, Prod.exists, Prod.map, id, Prod.mk.injEq, b.fine.nonce_inj.eq_iff, exists_eq_right_right, exists_eq_right]
    rfl
  replace n := n.trans n₇
  refine .given (name_gives (word_order (ho.up n.le)) calm) fun u₈ n₈ q₈ => ?_
  replace n := n.trans n₈
  refine Ends.bind (drawn_sim (r.up n.le) (hd.up n.le) (use_mask q₈) _ _) ?_
  rintro u₉ m _ - n₉ rfl
  replace n := n.trans n₉
  rw [prep]
  refine Ends.bind (padding_sim (r.up n.le) (hd.up n.le) (use_pad (q₈.up n₉.le)) t.1.2.2.2.2.1 _) ?_
  rintro v pad _ - n' rfl
  replace n := n.trans n'
  have rel := b.rel.up n.fine n.le
  exact .pure (load_same rfl b n (by rw [q.1]; rfl) (rel.put { rel.place p with
    salt := .none, loads := (rel.place p).loads.update n.fine (q₈.up (n₉.le.trans n'.le)) (.some ⟨ho.up n.le, by rw [q.1], .none⟩) }) rfl rfl)⟩
theorem verdict_sim {X : Case F} {S : Term T → Prop} [Easy S] {u : Store F} {j a c d d' m m' g g'} (h : X.Setup u.book j a c) (e : X.Name u.book d d')
    (hm : X.Name u.book m m') (hg : X.Name u.book g g') {Z : List ℕ} (hZ : ∀ l ∈ Z, l ∈ a.L) (R : Rings (On T)) (x : ℕ) (f : T.B → T.B → T.B) :
    X.Sim S u (drawn a R d (F.design.forest a.K a.kind a.L) j (.blind m x) (·.1.2) >>= fun A => padding a d Z j (.verdict g x) (·.1.2) >>= fun B => pure (f A B))
      ((val X.t (c.drawn X.G.D R d' (F.design.forest a.K a.kind a.L) j (.blind m' x) (·.1.2))).bind fun A =>
        (val X.t (c.padding X.G.D d' Z j (.verdict g' x) (·.1.2))).bind fun B => some (f A B)) fun _ => Eq := by
  refine (drawn_sim h e (use_blind hm) _ _).bind ?_
  rintro v A _ - n rfl
  refine (padding_sim (h.up n.le) (e.up n.le) (use_verdict (hg.up n.le)) hZ _).bind ?_
  rintro _ B _ - - rfl
  exact .pure rfl
theorem step_sendVerdict (p d e) : X.StepOk C i (.sendVerdict p d e) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le _ => ⟨fun _ _ => False, .of <| by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, sendVerdict, KeyMoves.sendVerdict, val_bind, val_pure, val_guard, val_some?,
    val_read, val_mapM', Option.bind_some]
  have hd : X.Name u₁.book d (b₀.name X.G d) := (st.kept.mono (by simp [Act.strings])).name.up le
  generalize b₀.name X.G d = d' at hd
  refine Ends.bind (Sim.need ((b.rel.place p).loads.rel _ _ hd)) fun u₂ l l' el n₂ ⟨ho, wire, last⟩ => ?_
  obtain ⟨-, -, -, su, prep, -⟩ := order_parts ho b.fine
  refine Ends.bind (admitted_sim b.rel b.fine su) ?_
  rintro u₃ ⟨a, j, y⟩ ⟨c, _, _⟩ - n₃ ⟨⟨K, sits⟩, -, ec, r, ⟨⟩, ey⟩
  obtain rfl : y = F.design.forest a.K a.kind a.L := ey
  obtain ⟨rfl, -, -, -, -, c', ec', -, -, sub, -⟩ := b.trace.load_ok X.G.H_inj (.head _) el sits.seat'
  cases ec.symm.trans ec'
  refine Ends.bind (Sim.guard (by generalize l.last = x, l'.last = x' at last; cases last <;> rfl)) fun u₄ _ _ _ n₄ _ => ?_
  have n := (n₂.trans n₃).trans n₄
  refine .given (name_gives (word_chain (hd.up n.le)) (Easy.of _ rfl)) fun u₅ n₅ q₅ => ?_
  refine .given (name_gives (w' := .weights _) (fun c l g => congrArg _ (q₅ c l g)) (Easy.of _ rfl)) fun u₆ n₆ q₆ => .given (weights_gives q₆) fun u₇ n₇ _ => ?_
  replace n := ((n.trans n₅).trans n₆).trans n₇
  replace q₅ := q₅.up (n₆.le.trans n₇.le)
  rw [prep, wire] at *
  have term {v : Store F} (m : X.Next (X.Calm s' tr) u₇ v) := verdict_sim (S := X.Calm s' tr) (r.up (n.trans m).le) (su.up (n.trans m).le) (hd.up (n.trans m).le)
    (q₅.up m.le) (r.L ▸ sub) (F.at p)
  refine Ends.bind (Sim.mapM (P := Eq) (R := fun _ => Eq) (List.forall₂_refl _) (fun _ _ _ _ _ => id) fun u' m x _ _ _ e => e ▸ term m x _) fun u₈ out _ _ n₈ e => ?_
  rw [List.forall₂_eq_eq_eq] at e; subst e
  refine Ends.bind (term n₈ j _) ?_
  rintro v own _ - n₉ rfl
  replace n := (n.trans n₈).trans n₉
  have rel := b.rel.up n.fine n.le
  exact .pure (load_same rfl b n rfl (rel.put { rel.place p with
    loads := (rel.place p).loads.update n.fine (hd.up n.le) (.some ⟨ho.up n.le, rfl, .some ⟨q₅.up (n₈.le.trans n₉.le), rfl⟩⟩) }) rfl rfl)⟩
theorem step_testVerdict (p d e) : X.StepOk C i (.testVerdict p d e) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le _ => ⟨fun _ _ => False, .of <| by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, testVerdict, KeyMoves.testVerdict, val_bind, val_pure, val_some?]
  have hd : X.Name u₁.book d (b₀.name X.G d) := (st.kept.mono (by simp [Act.strings])).name.up le
  refine Ends.bind (seat_sim b.rel) ?_
  rintro u₂ ⟨K, j⟩ _ - n₂ ⟨rfl, -⟩
  refine Ends.bind (Sim.need ((b.rel.place p).loads.rel _ _ hd)) fun u₃ l l' _ n₃ r => Ends.bind (Sim.need r.2.2) ?_
  rintro u₄ ⟨g, own⟩ ⟨g', _⟩ - n₄ ⟨hg, ⟨⟩⟩
  have n := (n₂.trans n₃).trans n₄
  have rel := b.rel.put (x := { s.place p with loads := update (s.place p).loads d none })
    (x' := { s'.place p with loads := update (s'.place p).loads (b₀.name X.G d) none }) { b.rel.place p with loads := (b.rel.place p).loads.update b.fine hd .none }
  dsimp only
  split
  · simp only [bind_map_left, map_bind, bind_assoc]
    exact .given (name_gives (word_padded (hg.up n.le)) (Easy.of _ rfl)) fun u₅ n₅ q => load_sign rfl b (n.trans n₅) (word_claim q) rfl rel rfl rfl
  · rw [pure_bind]; exact .pure (load_same rfl b n rfl (rel.up n.fine n.le) rfl rfl)⟩

end KeyMoves.Bytes
