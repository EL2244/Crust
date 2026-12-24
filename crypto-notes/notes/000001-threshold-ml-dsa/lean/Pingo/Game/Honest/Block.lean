import Pingo.Game.Honest.Opening

/-! # Pingo, an honest run: steps 8 and 9, and Combine -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
open JointTest (parts)
variable {Γ : Family} {Y : Crew Γ} {w w' : World Γ} {x : Ready Γ} {z : Ideal Γ} {b k : Serial} {s : Pair} {u : Opened Γ}
  {y : Slot Γ → Serial → Dig} {r : Slot Γ → Picks} {a : Slot Γ → Secret Γ} {c : Fin 64 × Pick}
namespace Crew
/-- The end of a run in the world `w`. -/
abbrev E (Y : Crew Γ) (w : World Γ) (s : Pair) : End Γ := ⟨Y.g, Y.p, w.st, w.z, s⟩
theorem Store.part (h : Y.Store w) (n : ℕ) (j : Place Γ) : (Y.E w s).part Y.J n j = Y.part (Y.J.L.S j) (Y.J.L.team n) := by
  rw [End.part, (h _).2]
variable (Y x z b k u y r a) in
/-- What Score leaves of attempt `k`. -/
def Drawn : Prop := u.pick k = chooseOf (hashOf Y.g) Γ.rules Y.p.key Y.mu (u.sum k) ∧
  u.sum k = ∑ i, JointTest.cells (image Y.p.key.1.2 (parts (a i).nonce)) ∧ ∀ i, u.o k i = (r i k).elim 0 (·.2) ∧
    ∃ h, (Y.X (Y.J.seat b i)).Nonced z.tapes x.pid x.tr b (y i) k (a i) h ∧
      (Y.X (Y.J.seat b i)).Scored z.tapes x.pid x.tr b k ((u.pick k).map (·.2)) h (a i) (r i k)
theorem Scored.drawn (h : Y.Scored x z b u w y r) (hk : k < Y.J.L.size) :
    ∃ a, Y.Drawn x z b k u y r a ∧ ∀ i, (Y.V w (Y.J.seat b i)).att b k = some (a i) :=
  let ⟨p, a, q, e⟩ := h.each k hk; ⟨a, ⟨p, q, fun i => ⟨h.o k i, (e i).2⟩⟩, fun i => (e i).1⟩
theorem Drawn.opens (few : Γ.row.active ≤ Γ.row.T) (d : Y.Drawn x z b k u y r a) (f : Y.Fleet x z w) (hb : b < Y.J.L.blocks)
    (hk : k < Y.J.L.size) (coins : x.coins = z.coins x.pid Y.J.L) (kept : ∀ i, (Y.V w (Y.J.seat b i)).att b k = some (a i)) :
    (Y.E w s).Opens Y.J x b k u a := by
  obtain ⟨p, q, e⟩ := d
  have sent i (some : (u.pick k).isSome) (void : ¬ Γ.tw.void (twistOf Y.g x.tr b k (Y.J.party b i))) :
      u.o k i = Coin.shown (a i).score (Coin.mask (Y.J.seat b i) (bitsAt z.tapes Y.J.L x.pid b k (Y.J.seat b i))) := by
    obtain ⟨o, h', -, ⟨-, v | v⟩ | ⟨-, c', -, -, n⟩⟩ := e i
    · exact absurd v void
    · rw [Option.map_eq_none_iff] at v; rw [v] at some; cases some
    · rw [o, n]; rfl
  refine ⟨kept, fun i => ?_, q, ?_, ?_, by rw [show (Y.E w s).ideal = z from f.z]; exact sent, fun some void => ?_⟩
  · obtain ⟨-, h', ⟨⟨h, n₁, n₂⟩, -⟩, sc⟩ := e i
    rw [f.store.part]
    refine ⟨h, h', n₁, n₂, fun c hc v => ?_⟩
    rcases sc with ⟨-, v' | v'⟩ | ⟨-, c', hc', n, -⟩
    · exact absurd v' v
    · rw [hc] at v'; cases v'
    · rw [hc] at hc'; cases hc'; exact n
  · rw [p]; exact ((gives_digest _ _ _).bind (gives_steer _ _ _ _ _)).fixed
  · rw [p]; exact ((gives_digest _ _ _).bind (gives_choose _ _ _ _ _)).fixed
  · have o := funext fun i => sent i some (void i)
    rw [o, coins, Ideal.coins, if_pos ⟨hb, hk⟩, show (Y.E w s).ideal = z from f.z]
    exact window_total few Y.J.j b _ (fun j => (Coin.mask j (bitsAt z.tapes Y.J.L x.pid b k j) : ℕ)) _
variable (Y x z b k u y a c) in
/-- The proof in slot `i` is the one that an honest prover sends. -/
def Sends (i : Slot Γ) (π : Proof) : Prop := ¬ Γ.tw.void (twistOf Y.g x.tr b k (Y.J.party b i)) ∧
  Proved Y.g Y.J.L (Y.J.seat b i) z.tapes (Y.part (Y.J.party b i) (Y.J.L.team b)) (End.name Y.J x b k u c i)
    (publicOf c.2.c (twistOf Y.g x.tr b k (Y.J.party b i)) (u.o k i)) (a i) π ∧
  π.path = pathOf (nodeAt Y.g x.pid b (Y.J.party b i)) (placed Y.J.L (y i)) Y.J.L.depth 0 (2 ^ Y.J.L.depth + k)
theorem Sends.tested {i : Slot Γ} {π : Proof} (h : Y.Sends x z b k u y a c i π) (dev : Relation.dev Γ.row ≤ 0.17)
    (d : Y.Drawn x z b k u y r a) (hc : u.pick k = some c) (hb : b < Y.J.L.blocks) (hk : k < Y.J.L.size)
    (κ : (x.m (Y.J.seat b i)).kappa = (Y.X (Y.J.seat b i)).kappas z.tapes x.pid)
    (root : (x.m (Y.J.seat b i)).root b = some (treeOf (nodeAt Y.g x.pid b (Y.J.party b i)) (placed Y.J.L (y i)) Y.J.L.depth 1))
    (fair : Draws (Γ := Γ) Y.p.key.1.2 (Y.part (Y.J.party b i) (Y.J.L.team b))) :
    let t := itemAt Y.g Y.J.L x.pid x.m x.tr u.ct b k c.2 (u.o k i) (Y.J.seat b i) π
    Tested Y.g Y.J.L x.pid x.m x.tr b k (Y.J.seat b i) π ∧ Relation.Holds Γ.row t.P (t.values z.tapes Y.J.L) ∧
      (t.values z.tapes Y.J.L).score t.P = (a i).score ∧ t.delta z.tapes Y.J.L = 0 := by
  obtain ⟨void, pr, path⟩ := h
  obtain ⟨p, -, e⟩ := d
  obtain ⟨o, h', ⟨⟨h, n₁, n₂⟩, leaf⟩, ⟨-, v | v⟩ | ⟨-, c', hc', n₃, n₄⟩⟩ := e i
  · exact absurd v void
  · rw [hc] at v; cases v
  rw [hc] at hc' p; cases hc'
  obtain ⟨t₁, t₂, t₃⟩ := pr.checks dev fun ϱ hϱ => by
    have := fair _ _ void (chooseOf_some p.symm).1 _ n₁ _ n₂ _ n₃ ϱ hϱ
      (Relation.masks (Y.J.seat b i) (masksAt z.tapes Y.J.L (End.name Y.J x b k u c i) (Y.J.seat b i))).sums
    rw [o, n₄]
    exact (congrArg (fun m => Squares.Secrets.Honest _ Γ.row (publicOf _ _ (Coin.shown (a i).score m)))
      (mask_sums z.tapes Y.J.L (End.name Y.J x b k u c i) (Y.J.seat b i) _ (a i) ϱ)).mp this
  have e : ((x.m (Y.J.seat b i)).kappa (turnOf (Y.J.seat b i) b)).getD 0 = fun t => (Y.part (Y.J.party b i) (Y.J.L.team b)).kappa t +
      (Relation.masks (Y.J.seat b i) (masksAt z.tapes Y.J.L (End.name Y.J x b k u c i) (Y.J.seat b i))).kappa t := by
    rw [κ, Ctx.kappas, if_pos ⟨uses_turnOf _ _ hb, (active_turnOf _ _ _).2 (active_seat Y.J.j b i)⟩, team_turnOf]; rfl
  unfold itemAt Tested
  rw [e]
  refine ⟨⟨t₁, path ▸ length_pathOf .., ?_, void⟩, t₃⟩
  obtain ⟨_, -, -, -, salt, -⟩ := pr
  rw [root, path, List.take_of_length_le (length_pathOf ..).le, ← climb_root _ _ _ hk, leaf, salt, t₂]
  rfl
theorem answers (fit : Y.J.Fit Y.C) (f : Y.Fleet x z w) (key : Y.p.key.2 = image Y.p.key.1.2 s) (sound : (Y.E w s).Sound Y.J)
    (d : Y.Drawn x z b k u y r a) (hc : u.pick k = some c) {v : Answered Γ}
    (checks : ∀ i, (Y.E w s).Checks Y.J x b k u c i (v.π i) (a i).score)
    (keys : ∀ i, Keeps i → v.keys i = keyAt z.tapes Y.J.L v.vw (Y.J.seat b i))
    (sum : v.sum = ∑ i, (modq (parts (a i).nonce).1 + scale c.2.c (Y.part (Y.J.party b i) (Y.J.L.team b)).share)) :
    (Y.E w s).Answers Y.J x b k u c v a := by
  obtain ⟨⟨-, few, -⟩, signers, -, -, -, len⟩ := fit
  have sum' : v.sum = modq (∑ i, parts (a i).nonce).1 + scale c.2.c (modq s.1 + Y.J.off Y.p.more (Y.J.L.team b)) := by
    have := (sound b).1
    simp only [f.store.part, sum_actives few Y.J.j] at this
    rw [sum, sum_add_distrib, ← scale_sum, this, Prod.fst_sum, modq_sum]
  have resp : Y.J.response Y.p b (u.sum k) c.2.c v.sum = modq (offset Y.p (u.sum k) + (∑ i, parts (a i).nonce).1 + scale c.2.c s.1) := by
    rw [Job.response, sum', modq_add, modq_add, modq_scale, scale_add]; abel
  refine ⟨⟨sum', resp, ?_, ?_⟩, checks, fun i h => (keys i h).trans (by rw [← f.z]), fun σ h => ?_⟩
  rotate_left
  · dsimp only
    intro h₁ h₂ h₃
    rw [Job.signature]
    exact combine_some h₁ h₂ h₃
  · rw [Option.mem_def, Job.signature] at h
    exact (combine_accepts len (d.1.symm.trans hc) h).fixed
  obtain ⟨δ, hδ, e⟩ := cells_near univ fun i => image Y.p.key.1.2 (parts (a i).nonce)
  rw [card_univ, Fintype.card_fin] at hδ e
  refine ⟨δ, hδ, ?_⟩
  have := rounded_eq Y.p.key.1 s c.2.c (offset Y.p (u.sum k)) (∑ i, parts (a i).nonce)
  rw [← key, image_sum, e, ← d.2.1] at this
  dsimp only
  rw [resp, JointTest.Rules.point, signers]
  refine this.trans ?_
  simp only [offset, modq_add, modq_sub, neg_add_eq_sub]
  abel
theorem can_closing (fit : Y.J.Fit Y.C) (f : Y.Fleet x z w) (key : Y.p.key.2 = image Y.p.key.1.2 s) (sound : (Y.E w s).Sound Y.J)
    (hb : b < Y.J.L.blocks) (coins : x.coins = z.coins x.pid Y.J.L) (κ : ∀ j, (x.m j).kappa = (Y.X j).kappas z.tapes x.pid)
    (sc : Y.Scored x z b u w y r) (calls : End.Calls Y.J x b k u c) {t : Tried Γ} (h : Can Y.rel (Y.J.closing b u k c) w t w') :
    Y.Fleet x z w' ∧ Y.Frame b w w' ∧ (Y.E w' s).Ends Y.J x b t := by
  have ⟨⟨sz, few, dev⟩, _⟩ := fit
  have inj := seat_inj few Y.J.j b
  obtain ⟨hk, hc, call⟩ := calls
  obtain ⟨a, d, kept⟩ := sc.drawn hk
  rw [Job.closing] at h
  -- Prove
  obtain ⟨v₁, w₁, r₁, c₁⟩ := can_bind.1 h
  obtain ⟨f₁, F₁, o₁, p₁⟩ := round_block inj f rfl hb
    (Step := fun i o u' v => v = Y.V w (Y.J.seat b i) ∧ (o = .none ∧ (Γ.tw.void (twistOf Y.g x.tr b k (Y.J.party b i)) ∨
      Fails Y.J.L (Y.J.seat b i) z.tapes (Y.part (Y.J.party b i) (Y.J.L.team b)) (End.name Y.J x b k u c i)
        (publicOf c.2.c (twistOf Y.g x.tr b k (Y.J.party b i)) (u.o k i)) (a i)) ∨
      ∃ π, o = some (.proof π) ∧ u' = .proved u.ct k c.2 (u.o k i) π ∧ Y.Sends x z b k u y a c i π))
    (fun i ok o u' t _ h => by
      rw [sc.state, blocking] at h
      obtain ⟨e, h', -, ⟨n, v | v⟩ | ⟨v, c', hc', -, n⟩⟩ := d.2.2 i
      · rw [n] at h; obtain ⟨e, rfl⟩ := can_pure.1 h
        exact ⟨rfl, .refl _ _, rfl, .inl ⟨congrArg Prod.fst e, .inl v⟩⟩
      · rw [hc] at v; cases v
      rw [hc] at hc'; cases hc'
      rw [n] at h e
      rw [Option.elim_some] at h e
      dsimp only at h e
      rw [← e] at h
      obtain ⟨rfl, q⟩ := can_proving (X := Y.X _) (x := Y.pool x _) (b := b) (k := k) (o := u.o k)
        (fun p e => by rw [inj e]) call.2 (kept i) h
      exact ⟨rfl, .refl _ _, rfl, q.imp (fun q => ⟨q.1, .inr q.2⟩) fun ⟨π, q₁, q₂, q₃, q₄⟩ => ⟨π, q₁, q₂, v, q₃, q₄⟩⟩) r₁
  choose o q₁ V₁ e₁ using p₁
  have kept₁ i : (Y.V w₁ (Y.J.seat b i)).att b k = some (a i) := by rw [V₁]; exact kept i
  by_cases all : ∀ i, o i ≠ .none
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 all
    have n : v₁ i = .none := by rw [q₁, not_not.1 hi]; rfl
    rw [needs_none n] at c₁
    obtain ⟨rfl, rfl⟩ := can_pure.1 c₁
    refine ⟨f₁, F₁, ⟨hk, hc, call⟩, a, d.opens few f₁ hb hk coins kept₁, ⟨i, n⟩, fun i e => ?_⟩
    rcases e₁ i with ⟨-, q⟩ | ⟨π, q, -⟩
    · unfold End.Excused
      rw [f₁.store.part, show (Y.E w' s).ideal = z from f₁.z]; exact q
    · rw [q₁, q] at e; cases e
  replace e₁ i := (e₁ i).resolve_left fun q => all i q.1
  choose π e₁ B₁ sends using e₁
  rw [needs_some (u := π) fun i => by rw [q₁, e₁]; rfl] at c₁
  have tested i := (sends i).tested dev d hc hb hk (κ _) (sc.root i)
    (by simpa only [f.store.part] using (sound b).2 _ (mem_actives.2 (active_seat Y.J.j b i)))
  -- Answer
  obtain ⟨v₂, w₂, r₂, c₂⟩ := can_bind.1 c₁
  generalize hv : viewOf Y.g ⟨u.ct, k, c.2.ct, u.o k, π⟩ = vw
  let sn : Scene Γ := ⟨u.ct, k, vw.2, fun i => itemAt Y.g Y.J.L x.pid x.m x.tr u.ct b k c.2 (u.o k i) (Y.J.seat b i) (π i)⟩
  obtain ⟨f₂, F₂, -, p₂⟩ := round_block injective_id f₁ rfl hb
    (Step := fun j o _ v => v = Y.V w₁ j ∧ o = some (.answer
      (fun i => if Keeps i then some (sn.partAt z.tapes Y.J.L vw.1 (Y.J.seat b i) j) else .none)
      (if Γ.Active b j then some (responseOf Y.g z.tapes Y.J.L vw.1 b c.2.c j (Y.part (Y.J.L.S j) (Y.J.L.team b))
        (((Y.V w₁ j).att b k).elim 0 (·.nonce))) else .none)))
    (fun j ok o u' t _ h => by
      have g := (gives_answering (X := Y.X j) (x := Y.pool x (Y.B w₁ j)) (s := (Y.V w₁ j, z)) (m := x.m) (tr := x.tr) (ct := u.ct) hk call.2
        (chooseOf_some (d.1.symm.trans hc)).2.1 fun i => (tested i).1).map (·, Block.used (Γ := Γ))
      have h' : Can (Y.X j).rel ((·, Block.used) <$> answer Y.J.L j (Y.pool x (Y.B w₁ j)) x.m x.tr b k c.2.ct (u.o k) π u.ct)
          (Y.V w₁ j, z) (o, u') t := by
        by_cases n : Γ.Active b j
        · obtain ⟨i, rfl⟩ : ∃ i, Y.J.seat b i = j := n
          rw [id, B₁, blocking, if_pos ⟨rfl, rfl, fun p e => by rw [inj e]; exact ⟨rfl, rfl⟩⟩] at h
          exact h
        · rw [id, (o₁ j fun i e => n (e ▸ active_seat Y.J.j b i)).1, sc.idle j n, blocking] at h
          rw [(o₁ j fun i e => n (e ▸ active_seat Y.J.j b i)).1]
          exact h
      obtain ⟨e, rfl⟩ := (g _ _).1 h'
      exact ⟨rfl, .refl _ _, rfl, by subst hv; exact congrArg Prod.fst e⟩) r₂
  choose _ q₂ V₂ e₂ using p₂
  rw [needs_some fun j => by rw [q₂, e₂]; rfl] at c₂
  replace c₂ := (gives_query _).seq.1 c₂
  rw [show Y.g (.view _) = vw from hv] at c₂
  extract_lets keys at c₂
  have hkeys i (h : Keeps i) : keys i = keyAt z.tapes Y.J.L vw.1 (Y.J.seat b i) := by
    simp only [keys, if_pos h, Option.getD_some]
    exact parts_sum sz sn (fun i => (tested i).2.2.2) _ _
  replace c₂ := (Gives.every fun i => Gives.ite (c := Keeps i) (v := lockOf Y.g vw.1 (Y.J.party b i) (keys i))
    (fun _ => gives_oracle (.lock vw.1 (Y.J.party b i) (keys i))) fun _ => .pure 0).seq.1 c₂
  obtain ⟨rfl, rfl⟩ := can_pure.1 c₂
  have kept₂ i : (Y.V w' (Y.J.seat b i)).att b k = some (a i) := (congrArg (·.att b k) (V₂ (Y.J.seat b i))).trans (kept₁ i)
  refine ⟨f₂, F₁.trans F₂, ⟨hk, hc, call⟩, a, d.opens few f₂ hb hk coins kept₂, answers fit f₂ key
    (fun n => by simpa only [f₂.store.part, f.store.part] using sound n) d hc (fun i => ⟨_, (gives_coins _ _).fixed, ?_⟩) hkeys ?_⟩
  · rw [show (Y.E w' s).ideal = z from f₂.z]; exact (tested i).2
  · dsimp only
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (responses_sum few Y.J.j b (pairAt z.tapes Y.J.L (.mask vw.1))
      (fun i => lockOf Y.g vw.1 (Y.J.party b i) (keyAt z.tapes Y.J.L vw.1 (Y.J.seat b i))) _)
    rw [if_pos (active_seat Y.J.j b i), kept₁]
    split_ifs with h
    · rw [hkeys i h]; rfl
    · rfl
end Crew
end Pingo.Honest
