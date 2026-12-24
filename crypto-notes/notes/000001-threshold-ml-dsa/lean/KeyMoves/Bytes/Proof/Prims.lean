import KeyMoves.Bytes.Proof.PrimsKem

/-! # The calls of honest code, one by one -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {S : Term T → Prop} {u : Store F} {k k' : KeyMoves.Key (On T)} {w w' : KeyMoves.Word (On T)} {p n i j d : ℕ} {K : Com (On T)}
variable [Easy S]
theorem hash_gives (h : X.Word u.book w w') (e : (Term.hash w').plain = true := by rfl) : X.Gives S u (hash w) (X.str (.hash w')) (·.Has (.hash w')) :=
  order_gives h (Easy.of _ e)
theorem prf_gives (h : X.Word u.book w w') (hk : X.Under u.book k w' k') (e : (Term.hash w').plain = true := by rfl) :
    X.Gives S u (prf k w) (X.own (.prf k' (X.G.H w'))) fun b => b.Has (.key (.prf k' (X.G.H w'))) ∧ b.Has (.hash w') :=
  (hash_gives h e).bind fun v n q => ((stays_gives (σ := .key (.prf k' (X.G.H w'))) (fun b le g => by
    simp only [Book.term, (stays_name q n.wf.fit b le g :), (hk b (n.le.trans le) g :)]) rfl rfl (Easy.of _ rfl) nofun).mono fun _ n' q' => ⟨q', q.up n'.le⟩).map _
theorem mac_gives (h : X.Word u.book w w') (hk : X.Under u.book k w' k') (e : (Term.hash w').plain = true := by rfl) :
    X.Gives S u (mac k w) (X.str (.mac k' (X.G.H w'))) fun b => b.Has (.mac k' (X.G.H w')) ∧ b.Has (.hash w') :=
  (hash_gives h e).bind fun v n q => (stays_gives (σ := .mac k' (X.G.H w')) (fun b le g => by
    simp only [Book.term, (stays_name q n.wf.fit b le g :), (hk b (n.le.trans le) g :)]) rfl rfl (Easy.of _ rfl) nofun).mono fun _ n' q' => ⟨q', q.up n'.le⟩
theorem value_gives (h : X.Word u.book w w') (hk : X.Under u.book k w' k') (e : (Term.hash w').plain = true := by rfl)
    (e' : (w' matches .weights _) = false := by rfl) : X.Gives S u (Bytes.value k w) (X.t (some k', X.G.H w')) fun _ => True :=
  (hash_gives h e).bind fun v n q => (val_gives (y := .inl (some k', X.G.H w')) (fun b le g => by
    simp only [Book.spot, (stays_name q n.wf.fit b le g :), (hk b (n.le.trans le) g :), X.G.word_H]
    cases w' <;> first | rfl | cases e') nofun).mono fun _ _ _ => trivial
theorem ownValue_gives (h : X.Word u.book w w') (e : (Term.hash w').plain = true := by rfl) : X.Gives S u (ownValue w) (X.t (none, X.G.H w')) fun _ => True :=
  (hash_gives h e).bind fun v n q => (val_gives (y := .inl (none, X.G.H w')) (fun b le g => by
    simp only [Book.spot, (stays_name q n.wf.fit b le g :)]) nofun).mono fun _ _ _ => trivial
theorem nonce_gives (hp : p < F.n) : X.Gives S u (nonce p n) (0, X.str (.nonce p n)) (·.Has (.nonce p n)) :=
  ((stays_gives (σ := .nonce p n) (fun _ _ _ => by simp [Book.term, hp]) rfl rfl (Easy.of _ rfl) nofun).map _).map _
theorem seed_gives : X.Gives S u (fresh 1 p n) (X.own (.seed p n)) (·.Has (.key (.seed p n))) :=
  (stays_gives (σ := .key (.seed p n)) (fun _ _ _ => by simp [Book.term]) rfl rfl (Easy.of _ rfl) nofun).map _
theorem salts_gives : X.Gives S u (fresh 2 p 0) (X.own (.salts p)) (·.Has (.key (.salts p))) :=
  (stays_gives (σ := .key (.salts p)) (fun _ _ _ => by simp [Book.term]) rfl rfl (Easy.of _ rfl) nofun).map _
theorem half_gives {t nc nc' r r'} (h : X.Key u.book k k') (hn : X.Stays u.book (·.nonce X.G nc) nc') :
    X.Gives S u (Bytes.str (.key t (Bytes.bits k) nc r r')) (X.str (.half t k' nc' r r')) (·.Has (.half t k' nc' r r')) :=
  stays_gives (fun b le g => by simp only [Book.term, (h b le g :), (hn b le g :)]) rfl rfl (Easy.of _ rfl) nofun
theorem seedHash_gives (hp : p < F.n) : X.Gives S u (seedHash p n ⟨false, i⟩) (.own (X.str (.seed p n i))) (·.Has (.seed p n i)) :=
  seed_gives.bind fun _ _ q => (nonce_gives hp).bind fun v n' q' => (stays_gives (σ := .seed p n i) (fun b le g => by
    simp only [Book.term, Bytes.bits, (stays_key (q.up n'.le) n'.wf.fit b le g :), (stays_nonce q' n'.wf.fit b le g :), and_self, if_true])
    rfl rfl (Easy.of _ rfl) nofun).map _
theorem mark_gives {W} (h : X.Key u.book k k') (hn : X.Name u.book d n) :
    X.Gives S u (Bytes.str (.mark d W (Bytes.bits k))) (X.str (.mark n W k')) (·.Has (.mark n W k')) :=
  stays_gives (fun b le g => by simp only [Book.term, (h b le g :), (hn b le g :)]) rfl rfl (Easy.of _ rfl) nofun
theorem print_gives (h : X.Key u.book k k') (hn : X.Name u.book d n) :
    X.Gives S u (Bytes.str (.print d i j (Bytes.bits k))) (X.str (.print n i j k')) (·.Has (.print n i j k')) :=
  stays_gives (fun b le g => by simp only [Book.term, (h b le g :), (hn b le g :)]) rfl rfl (Easy.of _ rfl) nofun
theorem tagged_gives {ev} (h : X.Word u.book w w') (hk : X.Under u.book k w' k') (e : (Term.hash w').plain = true := by rfl) :
    X.Gives S u (tagged ev k w) (decide (X.Pass u.signed ev (.tag k' w'))) fun _ => True :=
  (hash_gives h e).bind fun _ n _ => (mac_gives (h.up n.le) (hk.up n.le) e).bind fun _ _ _ => (Gives.pure trivial).eq (by simp only [Pass]; congr)
omit [Easy S] in
theorem signed_sim {ev} (h : X.Word u.book w w') (e : S (.hash w')) : ∃ o : Option Bool, X.Sim S u (signed ev K j w) o (fun v a c => a = c ∧ v.book.Has (.hash w')) ∧
    (o = some true ↔ X.Pass u.signed ev (.sig (X.G.com K) j w')) ∧ (o = none ↔ K.line j = none) := by
  unfold signed
  rcases l : K.line j with _ | x
  · exact ⟨none, Ends.failure, by simp [Pass, l], by simp⟩
  refine ⟨some (X.G.strict u.signed x.2 (X.str (.hash w')) (ev (X.str (.hash w')))), ?_, ?_, by simp⟩
  · refine Sim.given (a := x) (Q := fun _ => True) (.pure trivial) fun u₁ n₁ _ => Sim.given (order_gives (h.up n₁.le) e) fun v n q w _ => ?_
    rw [run_ask]
    exact ⟨w, .refl, rfl, by rw [← (n₁.trans n).signed]; rfl, q⟩
  · simp [Pass, l, show X.G.vkBack (X.G.lineIn K x).2 = x.2 from congrArg Prod.snd (X.G.back_lineIn x)]
theorem sign_ends (h : X.Word u.book w w') (e : (Term.hash w').plain = true := by rfl) : X.Ends S u (sign p w) (some ()) fun v a _ =>
    ([a], v.signed) = X.signs [(p, X.G.H w')] u.signed ∧ v.book.Has (.hash w') := Ends.given (hash_gives h e) fun v n q w _ => by
  rw [run_ask]
  exact ⟨⟨w.fit, w.named, w.strs, w.terms, w.vals, w.seen, w.coins, w.links⟩, ⟨le_rfl, fun _ => .inl, rfl, fun _ _ => id, fun _ _ => .inl, fun _ => .inl, fun _ => .inl⟩,
    by simp only [signs, dig_H, ← n.signed]; rfl, q⟩
end Case

end KeyMoves.Bytes
