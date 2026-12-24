import Refine.Pingo.Proof.Plays.Codec
/-! # The frame of a step of a block -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ}

/-- v' differs from v in block b alone. -/
def Apart (b : Serial) (v v' : Vault Γ) : Prop := ∀ c, c ≠ b → v'.att c = v.att c ∧ v'.sd c = v.sd c
theorem Apart.rfl {b : Serial} {v : Vault Γ} : Apart b v v := fun _ _ => ⟨_root_.rfl, _root_.rfl⟩
theorem Apart.put {b : Serial} {v v' : Vault Γ} (h : Apart b v v') (k x) : Apart b v (v'.put b k x) := fun c hc => by
  simpa [Vault.put, Function.update_of_ne hc] using h c hc
theorem SameBlock.apart {pid tr v v' b c x y} (h : W.SameBlock pid tr v c x y) (ha : Apart b v v') (hc : c ≠ b) : W.SameBlock pid tr v' c x y := by
  obtain ⟨e1, e2⟩ := ha c hc
  cases x <;> cases y <;> simp only [World.SameBlock, World.Holds, e1, e2] at h ⊢ <;> exact h

/-- What a ready pool gives to a step of block b. -/
structure Ready (W : World Γ) (v : Vault Γ) (x : Pool) (u : MPool Γ) (m : Place Γ → MRoots Γ) (tr : Dig) (b : Serial) : Prop where
  (pid : x.pid = ofFn u.pid) (coins : x.coins = W.putCoins u.coins) (lt : b < W.L.blocks)
  (block : W.SameBlock u.pid tr v b x.blocks[b.val]! (u.block b))
  (shaped : ∀ p, (m p).Shaped W.L p) (own : W.Own u.pid (m W.K.j))
/-- The outcome r of the step of block b is one of the model's. -/
def Matches (W : World Γ) (ok : ℕ → Option (Approval Γ)) (v : Vault Γ) (u : MPool Γ) (m : Place Γ → MRoots Γ) (tr : Dig) (b : Serial) (y : In Γ)
    (r : Except Abort ((Bytes × Block) × Bytes)) : Prop :=
  ∃ out y' v', Act' W b none (_root_.Pingo.blocking W.key W.L W.K.j u m tr b ok y (u.block b)) v (out, y') v' ∧ Apart b v v' ∧
    match r, out with
    | .ok r, some said => W.SameBlock u.pid tr v' b r.1.2 y' ∧ W.Says b (.ready { u with block := Function.update u.block b y' } m tr) r.1.1 said
    | .error _, none => y' = .used
    | _, _ => False
theorem Matches.refuse {ok v u m tr} {b : Serial} {y e} (h : Act' W b none (_root_.Pingo.blocking W.key W.L W.K.j u m tr b ok y (u.block b)) v (none, .used) v) :
    Matches W ok v u m tr b y (.error e) := ⟨none, .used, v, h, Apart.rfl, _root_.rfl⟩

theorem split_two (b : Serial) (body : Bytes) : ¬ (two b.val ++ body).length < 2 ∧ number ((two b.val ++ body).take 2) = b ∧
    (two b.val ++ body).drop 2 = body := by
  have := two_length b.val
  exact ⟨by simp; omega, by rw [List.take_left' this, number_two b.2], List.drop_left' this⟩
theorem pool_set {tr v v' x u} {b : Serial} (h : W.SamePool tr v x u) (hb : b < W.L.blocks) (ha : Apart b v v') {blk y'}
    (hy : W.SameBlock u.pid tr v' b blk y') :
    W.SamePool tr v' { x with blocks := x.blocks.set b blk } { u with block := Function.update u.block b y' } := by
  obtain ⟨h1, h2, h3, h4, h0, h5⟩ := h
  refine ⟨h1, h2, h3, by simpa using h4, h0, fun c hc => ?_⟩
  have lc : c.val < x.blocks.length := h4 ▸ hc
  dsimp only
  by_cases e : c = b
  · subst e
    rw [getElem!_pos _ _ (by simpa using lc), List.getElem_set_self, Function.update_self]; exact hy
  · rw [getElem!_pos _ _ (by simpa using lc), List.getElem_set_ne (fun q => e (Fin.ext q.symm)), Function.update_of_ne e,
      ← getElem!_pos x.blocks c.val lc]
    exact SameBlock.apart (h5 c hc) ha e
theorem block_follows {ok s z v} {y : In Γ} {b : Serial} {body f} (hs : W.Same v s z) (hy : y.block = some b)
    (h : ∀ x u m tr, z = .ready u m tr → Ready W v x u m tr b →
      ∀ r ∈ (f x (ofFn tr) (ofFn fun p => W.readRoots (m p)) b.val x.blocks[b.val]! body).run, Matches W ok v u m tr b y r) :
    ∀ r ∈ blocking f (two b.val ++ body) s, W.Gives ok (W.result (two b.val ++ body) s) r z v y := by
  intro r hr
  obtain ⟨s1, s2, s3⟩ := split_two b body
  have stay (e) (hz : z.step W.key ok W.L W.K.j y = pure (none, z)) : W.Gives ok (W.result (two b.val ++ body) s) (.error e, s) z v y :=
    ⟨none, z, v, by rw [hz]; exact Does.ret _ _, hs, trivial⟩
  cases s <;> cases z <;> try exact hs.elim
  case ready.ready x tr n u m tr' =>
    obtain ⟨hp, rfl, rfl, hm, ho⟩ := hs
    simp only [blocking, if_neg s1, s2, s3] at hr
    by_cases c : b < W.L.blocks
    · rw [if_neg (by rw [hp.2.2.2.1]; exact not_le.2 c)] at hr
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨out, y', v', d, ha, hmatch⟩ := h x u m tr' rfl ⟨hp.1, hp.2.2.1, c, hp.2.2.2.2.2 b c, hm, ho⟩ q hq
      refine ⟨out, .ready { u with block := Function.update u.block b y' } m tr', v', ?_, ?_⟩
      · simp only [MStage.step, hy, if_pos c, Option.elim]; exact d.on _
      · rcases q with e | q <;> rcases out with _ | said <;> try exact hmatch.elim
        · cases hmatch; exact ⟨⟨pool_set hp c ha trivial, rfl, rfl, hm, ho⟩, trivial⟩
        · exact ⟨⟨pool_set hp c ha hmatch.1, rfl, rfl, hm, ho⟩, by simpa only [hy, Option.elim] using hmatch.2⟩
    · rw [if_pos (by rw [hp.2.2.2.1]; exact not_lt.1 c)] at hr
      cases hr; exact stay _ (by simp only [MStage.step, hy, if_neg c])
  all_goals (cases hr; exact stay _ (by simp only [MStage.step, hy]))
/-- A reply of a step of a block comes from a ready pool that has the block. -/
theorem block_ok {s z v f x r s'} (hs : W.Same v s z) (h : blocking f x s = some (.ok r, s')) : ∃ (b : Serial) (body : Bytes) (p : Pool) (u : MPool Γ)
    (m : Place Γ → MRoots Γ) (tr : Dig) (q : (Bytes × Block) × Bytes), x = two b.val ++ body ∧ z = .ready u m tr ∧ Ready W v p u m tr b ∧
    (f p (ofFn tr) (ofFn fun p => W.readRoots (m p)) b.val p.blocks[b.val]! body).run = some (.ok q) := by
  cases s <;> try cases h
  rename_i p tr n
  cases z <;> try exact hs.elim
  rename_i u m tr'
  obtain ⟨hp, rfl, rfl, hm, ho⟩ := hs
  simp only [blocking] at h
  split_ifs at h with c1 c2 <;> try cases h
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 h
  have t := two_number (a := x.take 2) (by simp; omega)
  have c : (⟨number (x.take 2), t.2⟩ : Serial) < W.L.blocks := by rw [hp.2.2.2.1] at c2; exact not_le.1 c2
  rcases q with _ | q <;> cases e
  exact ⟨⟨_, t.2⟩, x.drop 2, p, u, m, tr', q, by rw [t.1]; simp, rfl, ⟨hp.1, hp.2.2.1, c, hp.2.2.2.2.2 _ c, hm, ho⟩, hq⟩

/-- The two claims for the requests that c marks. -/
def FollowsAt (Γ : Family) (c : In Γ → Prop) : Prop := ∀ (W : World Γ) ok fresh s z v y x, c y → W.Agree → W.Same v s z → W.Approved ok y →
  W.Encodes z y x → ∀ r ∈ W.step ok fresh y x s, W.Gives ok (W.result x s) r z v y
def DecodesAt (Γ : Family) (c : In Γ → Prop) : Prop := ∀ (W : World Γ) ok fresh s z v y x r s', c y → W.Agree → W.Same v s z →
  W.step ok fresh y x s = some (.ok r, s') → ∃ y', W.step ok fresh y' = W.step ok fresh y ∧ (W.Approved ok y → W.Approved ok y') ∧ W.Encodes z y' x

/-! ## Scores and the window -/
theorem score_lt (o : Coin.Score) : o.val < 2 ^ 13 := ZMod.val_lt o
theorem fwd_scores (o : Slot Γ → Coin.Score) : Fwd (many Γ.row.active score') (ofFn fun a => (o a).val) (World.scores o) :=
  fwd_manyFn score' (fun a => (o a).val) two fun a => fwd_score (score_lt _)
theorem scores_ok {s l r} (h : (many Γ.row.active score' s).run = some (.ok (l, r))) :
    ∃ o : Slot Γ → Coin.Score, l = ofFn (fun a => (o a).val) ∧ s = World.scores o ++ r := by
  obtain ⟨a, rfl, c, rfl⟩ := many_ok score' (· < 2 ^ 13) two (fun _ _ _ => score_ok) h
  have e (i) : ((a i : ℕ) : Coin.Score).val = a i := ZMod.val_cast_of_lt (c i)
  exact ⟨fun i => a i, by simp only [e], by simp only [World.scores, e]⟩
theorem ofFn_bang {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (i : Fin n) : (ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]
theorem flat_bang {α : Type} [Inhabited α] (f : ℕ → List α) (n : ℕ) (hf : ∀ b, (f b).length = n) (m b k : ℕ) (hb : b < m) (hk : k < n) :
    ((List.range m).flatMap f)[b * n + k]! = (f b)[k]! := by
  induction m with
  | zero => omega
  | succ m ih =>
    have l : ((List.range m).flatMap f).length = m * n := by simp [List.length_flatMap, hf]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with c | rfl
    · have : b * n + k < m * n := by nlinarith
      rw [← ih c]; simp [List.getElem?_append_left (l ▸ this)]
    · rw [getElem!_def, getElem!_def, List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left]
theorem window_iff (A : W.Agree) {v x u m tr b} (h : Ready W v x u m tr b) (k : Serial) (hk : k < W.L.size) (o : Slot Γ → Coin.Score) :
    W.K.Window x b k (ofFn fun a => (o a).val) ↔ Pingo.Passes u b k o := by
  have e : x.coins[b.val * W.K.size + k.val]! = (u.coins b k).val := by
    rw [h.coins, A.layout.2.2.1, World.putCoins, flat_bang _ _ (by simp) _ _ _ h.lt hk, getElem!_pos _ _ (by simpa using hk)]
    simp
  simp only [Signer.Window, Pingo.Passes, e, ofFn_bang, ZMod.natCast_zmod_val]
theorem fwd_attempt (A : W.Agree) (k : Serial) (hk : k < W.L.size) : Fwd W.K.attempt k.val (two k.val) := fun r => by
  rw [Signer.attempt, (fwd_num k.2).next, need_yes (by rw [A.layout.2.2.1]; exact hk)]; rfl
theorem attempt_no (A : W.Agree) (k : Serial) (hk : ¬ k < W.L.size) {γ : Type} (f : ℕ → P γ) (r) :
    ((W.K.attempt >>= f) (two k.val ++ r)).run = some (.error .Refused) := by
  rw [run_bind, Signer.attempt, (fwd_num k.2).next, need_no (by rw [A.layout.2.2.1]; exact hk)]; rfl
theorem attempt_ok {s k r} (h : (W.K.attempt s).run = some (.ok (k, r))) : k < 2 ^ 16 ∧ s = two k ++ r := by
  obtain ⟨a, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  obtain ⟨-, rfl⟩ := need_ok h2
  exact num_ok h1
end Pl

end Refine.Pingo
