import Refine.Glaze.Proof.Good
import Refine.Glaze.Proof.Passed
/-! # Each step keeps the invariant -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
variable {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {p : Pool}

theorem BlockGood.congr {p' : Pool} {b : ℕ} {x : Block} (h : BlockGood Γ ρ p b x) (h1 : p'.set = p.set) (h2 : p'.place = p.place)
    (h3 : Live Γ ρ p b → Live Γ ρ p' b) : BlockGood Γ ρ p' b x := by
  cases x <;> simp only [BlockGood, BoundOk, h1, h2] at h ⊢
  · exact h3 h
  · exact ⟨h3 h.1, h.2⟩
  · exact ⟨h3 h.1, h.2⟩
  · exact h

theorem PoolGood.toss_ne (h : PoolGood O Γ κ ρ p) {b : ℕ} (hb : b < p.blocks) (hx : p.state[b]! ≠ .fresh) : p.toss ≠ none := by
  intro e
  have hl : b < p.state.length := h.each.2.2 ▸ hb
  exact hx (h.early e _ (by rw [getElem!_pos _ b hl]; exact List.getElem_mem hl))

/-- A pool that moves on before its MAC check. -/
theorem PoolGood.relink (h : PoolGood O Γ κ ρ p) (l : Link) (hl : p.link ≠ .started) (hg : LinkGood p l) :
    PoolGood O Γ κ ρ { p with link := l } :=
  { h with lists := fun _ => h.lists hl
           link := by cases l <;> exact hg
           state := fun b hb => (h.state b hb).congr rfl rfl id }

theorem PoolGood.put (h : PoolGood O Γ κ ρ p) {b : ℕ} (ht : p.toss ≠ none) {x : Block} (hx : BlockGood Γ ρ p b x) :
    PoolGood O Γ κ ρ (p.put b x) :=
  { h with
    each := ⟨h.each.1, h.each.2.1, by simpa [Pool.put] using h.each.2.2⟩
    link := by have := h.link; revert this; show LinkGood p p.link → LinkGood _ p.link; cases p.link <;> exact id
    early := fun e => (ht e).elim
    state := fun c hc => by
      have hl : c < p.state.length := h.each.2.2 ▸ hc
      by_cases e : b = c
      · subst e
        have : (p.put b x).state[b]! = x := by simp [Pool.put, hl]
        rw [this]; exact hx.congr rfl rfl id
      · have : (p.put b x).state[c]! = p.state[c]! := by simp [Pool.put, hl, e]
        rw [this]; exact (h.state c hc).congr rfl rfl id }

theorem Live.wipe {b c : ℕ} (h : Live Γ ρ p c) (e : c ≠ b) : Live Γ ρ (p.wipe Γ b) c := by
  intro k hk
  have hn : ¬ (b * Γ.perBlock ≤ c * Γ.perBlock + k ∧ c * Γ.perBlock + k < (b + 1) * Γ.perBlock) := by
    rintro ⟨h1, h2⟩
    rcases Nat.lt_or_gt_of_ne e with l | l
    · have : (c + 1) * Γ.perBlock ≤ b * Γ.perBlock := Nat.mul_le_mul_right _ l
      rw [Nat.add_mul] at this; omega
    · have : (b + 1) * Γ.perBlock ≤ c * Γ.perBlock := Nat.mul_le_mul_right _ l
      omega
  have : (p.wipe Γ b).fixed[c * Γ.perBlock + k]! = p.fixed[c * Γ.perBlock + k]! := by
    simp only [Pool.wipe, List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx, hn, if_false]
    cases p.fixed[c * Γ.perBlock + k]? <;> rfl
  rw [this]; exact h k hk

/-- Wiping keeps the invariant if the block no longer reads what it fixed. -/
theorem PoolGood.wipe (h : PoolGood O Γ κ ρ p) {b : ℕ} (hx : BlockGood Γ ρ (p.wipe Γ b) b p.state[b]!) :
    PoolGood O Γ κ ρ (p.wipe Γ b) :=
  { h with
    attempts := by simpa [Pool.wipe] using h.attempts
    each := ⟨by simpa [Pool.wipe] using h.each.1, h.each.2.1, h.each.2.2⟩
    salts := fun s hs => by
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
      split
      · simp
      · exact h.salts _ (List.getElem_mem hi)
    tree := by simpa [Pool.wipe] using h.tree
    link := by
      have := h.link; revert this; show LinkGood p p.link → LinkGood _ p.link
      cases p.link <;> simp [LinkGood, Pool.wipe]
    state := fun c hc => by
      by_cases e : c = b
      · subst e; exact hx
      · exact (h.state c hc).congr rfl rfl fun l => l.wipe e }

theorem put_state (h : PoolGood O Γ κ ρ p) {b : ℕ} (hb : b < p.blocks) (x : Block) : (p.put b x).state[b]! = x := by
  have hl : b < p.state.length := h.each.2.2 ▸ hb
  simp [Pool.put, hl]

theorem PoolGood.spend (h : PoolGood O Γ κ ρ p) {b : ℕ} (hb : b < p.blocks) (ht : p.toss ≠ none) :
    PoolGood O Γ κ ρ ((p.put b .used).wipe Γ b) :=
  (h.put ht (x := .used) trivial).wipe (by rw [put_state h hb]; trivial)

theorem make_good (hs : Shaped O Γ ρ) {s : Signer} {msg seed id set blocks coins}
    (ha : admit O Γ κ s msg = .ok (id, set, blocks, coins))
    (hm : (Pool.make O Γ κ id set (set.idxOf κ.id) blocks coins seed).Gives p) : PoolGood O Γ κ ρ p := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, held, -, -, -, -, a10, a11, -⟩ := admit_ok ha
  obtain ⟨-, m2, m3, m4, m5, ⟨i, m6⟩, m7, m8, m9, m10, ⟨leaves, m11, m12⟩, m13, m14, m15⟩ := make_ok hm
  obtain ⟨f1, f2⟩ := draws_all (P := ρ.fixed) (hs.fix _) m6
  have hp : set.idxOf κ.id < set.length := List.idxOf_lt_length_of_mem a9
  have hd : (p.digests ++ leaves).length = p.blocks + p.coins.length := by rw [List.length_append, m8, m11, m4, m5]
  refine ⟨a8, ?_, ?_, ?_, ?_, ?_, fun x hx => (m10 x hx).le, ?_, fun e => (e m13).elim, by rw [m13]; exact m14, ?_, ?_⟩
  · rw [m2]; exact ⟨a7, a1, a2, a5, fun j hj => ⟨a6 j hj, a3 j hj⟩⟩
  · rw [m2, m3]; exact ⟨hp, by rw [getElem!_pos set _ hp]; exact List.getElem_idxOf hp⟩
  · rw [m4]; exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul a11), a4, Nat.pos_of_ne_zero (right_ne_zero_of_mul a11)⟩
  · rw [m4, m5]; exact ⟨a10, f1, m9⟩
  · rw [m4, m15]; exact ⟨m7, m8, by simp⟩
  · rw [m12, ← hd]; exact levels_lengths _ _
  · rw [m15]; exact fun _ x hx => List.eq_of_mem_replicate hx
  · intro b hb
    have : p.state[b]! = .fresh := by rw [m15]; simp [m4 ▸ hb]
    rw [this]
    intro k hk
    have hl : b * Γ.perBlock + k < p.fixed.length := by
      have : (b + 1) * Γ.perBlock ≤ blocks * Γ.perBlock := Nat.mul_le_mul_right _ (m4 ▸ hb)
      rw [Nat.add_mul] at this
      dsimp only at f1
      omega
    rw [getElem!_pos p.fixed _ hl]
    exact f2 _ (List.getElem_mem hl)

theorem attempt_ok (hs : Shaped O Γ ρ) {seed f k i x j} (hf : ρ.fixed p.fixed[k]!) (h : p.attempt O κ seed f k i = some (x, j)) :
    ρ.latent x.1 ∧ NonceOk Γ x.2.y := by
  unfold Pool.attempt at h
  obtain ⟨rot, h1, g1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨lat, i1⟩, h2, g2⟩ := Option.bind_eq_some_iff.1 g1
  obtain ⟨⟨nonce, i2⟩, h3, g3⟩ := Option.bind_eq_some_iff.1 g2
  cases g3
  have l := hs.latent _ _ _ _ _ hf (hs.expand _ _ _ _ h1) _ h2
  have n := hs.nonce _ _ _ l _ h3
  exact ⟨l, n.1, n.2.1⟩

theorem commit_good (hs : Shaped O Γ ρ) (h : PoolGood O Γ κ ρ p) {msg seed r p'} (e : (p.commit O Γ κ msg seed).Gives (r, p')) :
    PoolGood O Γ κ ρ p' := by
  obtain ⟨b, t, drawn, i, -, hb, h1, h2, h3, -, rfl⟩ := commit_ok e
  have live : Live Γ ρ p b := by have := h.state b hb; rwa [h1] at this
  refine h.put (by simp [h2]) ⟨live, ?_⟩
  refine foldlM_option (fun k (x : List (Latent × Nonce) × ℕ) => x.1.length = k ∧ ∀ y ∈ x.1, ρ.latent y.1 ∧ NonceOk Γ y.2.y) h3
    (by simp) fun k hk a c ha hc => ?_
  obtain ⟨⟨y, j⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
  refine ⟨by simp [ha.1], fun z hz => ?_⟩
  rcases List.mem_append.1 hz with hz | hz
  · exact ha.2 z hz
  · obtain rfl := List.mem_singleton.1 hz
    exact attempt_ok hs (live k hk) hy

theorem reveal_good (h : PoolGood O Γ κ ρ p) {msg M r p'} (hm : msg.length < 2 ^ 32) (e : p.reveal O Γ msg M = .ok (r, p')) :
    PoolGood O Γ κ ρ p' := by
  obtain ⟨b, cms, sums, t, drawn, cm, -, h1, h2, hb, h3, h4, -, rfl⟩ := reveal_ok e
  have := h.state b hb
  rw [h4] at this
  exact h.put (by simp [h3]) ⟨this.1, this.2, ⟨h1, by show sums.length < _; omega⟩, .inl rfl⟩

theorem score_good (hs : Shaped O Γ ρ) (h : PoolGood O Γ κ ρ p) {msg seed r p'} (e : (p.score O Γ κ msg seed).Gives (r, p')) :
    PoolGood O Γ κ ρ p' := by
  obtain ⟨b, seeds, drawn, bd, cells, scores, i, -, hb, h1, -, -, h2, h3, -, rfl⟩ := score_ok e
  have := h.state b hb
  rw [h1] at this
  refine h.put (h.toss_ne hb (by simp [h1])) ⟨this.1, this.2.1, this.2.2.1, .inr ⟨by simpa using (openSums_length h2).1, ?_, ?_⟩⟩
  · refine foldlM_run (fun k (x : List F × ℕ) => x.1.length = k) h3 rfl fun k _ a c ha hc => ?_
    unfold scoreTurn at hc
    split at hc
    · obtain rfl := run_pure.1 hc; simp [ha]
    · obtain ⟨y, -, g⟩ := run_bind.1 hc
      obtain rfl := run_pure.1 g; simp [ha]
  · intro x hx y hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact hs.steer _ _ _ y hy

theorem prove_good (h : PoolGood O Γ κ ρ p) {msg seed r p'} (e : p.prove O Γ κ msg seed = some (r, p')) :
    PoolGood O Γ κ ρ p' := by
  rcases prove_cases e with ⟨-, rfl⟩ | ⟨b, k, sent, drawn, bd, hc, e⟩
  · exact h
  obtain ⟨-, c1, hb, hk, c2, c3⟩ := called_ok hc
  have ht := h.toss_ne hb (by simp [c2])
  rcases e with ⟨-, rfl⟩ | ⟨out, links, -, ho, rfl⟩
  · exact h.spend hb ht
  obtain ⟨pick, t, o1, o2, o3, -, -⟩ := openLeaf_ok ho
  have := h.state b hb
  rw [c2] at this
  obtain ⟨-, ⟨d1, d2⟩, d3, d4⟩ := this
  have hl : k < drawn.length := d1 ▸ hk
  have hx : BlockGood Γ ρ p b (.proved drawn[k]!.2.y links bd k sent) :=
    ⟨by rw [getElem!_pos _ k hl]; exact (d2 _ (List.getElem_mem hl)).2, d3, d4.resolve_left c3, hk, c1, o2, o3, by simp [o1]⟩
  exact (h.put ht hx).wipe (by rw [put_state h hb]; exact hx)

theorem answer_good (h : PoolGood O Γ κ ρ p) {msg r p'} (e : p.answer O Γ κ msg = some (r, p')) : PoolGood O Γ κ ρ p' := by
  rcases answer_cases e with ⟨-, rfl⟩ | ⟨y, links, bd, k, sent, -, -, hb, h1, rfl, -⟩
  · exact h
  · exact h.put (h.toss_ne hb (by simp [h1])) trivial

theorem Good.onPool {σ σ' : Signer} {f : Pool → Step Pool Bytes} {r} (h : Good O Γ κ ρ σ) (e : σ.onPool f = some (r, σ'))
    (hf : ∀ p p' r, PoolGood O Γ κ ρ p → f p = some (r, p') → PoolGood O Γ κ ρ p') : Good O Γ κ ρ σ' := by
  rcases onPool_cases e with ⟨-, -, rfl⟩ | ⟨p, p', h1, h2, rfl⟩
  · exact h
  · rintro _ ⟨⟩; exact hf p p' r (h p h1) h2
theorem Good.keep {σ σ' : Signer} {f : Pool → Run (Bytes × Pool)} {r} (h : Good O Γ κ ρ σ)
    (e : (σ.onPool fun p => Run.keep p (f p)) = some (r, σ'))
    (hf : ∀ p p' r, PoolGood O Γ κ ρ p → (f p).Gives (r, p') → PoolGood O Γ κ ρ p') : Good O Γ κ ρ σ' :=
  h.onPool e fun p p' _ hp e => by
    rcases keep_cases e with ⟨-, rfl⟩ | ⟨a, -, e⟩
    · exact hp
    · exact hf p p' a hp e

/-- Each step keeps the invariant. -/
theorem Good.step (hs : Shaped O Γ ρ) {σ σ' : Signer} {c : Call} {r} (h : Good O Γ κ ρ σ) (hc : c.Short)
    (e : σ.step O Γ κ c = some (r, σ')) : Good O Γ κ ρ σ' := by
  cases c with
  | takeCoins c => cases e; exact h
  | retire b =>
    refine h.keep e fun p p' r hp e => ?_
    obtain ⟨⟨u, x⟩, h1, h2⟩ := ex_map.1 (run_except.1 e)
    obtain ⟨-, rfl⟩ := Prod.mk.inj h2
    obtain ⟨hb, ht, rfl⟩ := retire_ok h1
    exact hp.spend hb (Option.isSome_iff_ne_none.1 ht)
  | start msg seed =>
    simp only [Signer.step, Signer.start] at e
    split at e
    · cases e; exact h
    · rcases keep_cases e with ⟨-, rfl⟩ | ⟨a, -, g⟩
      · exact h
      · obtain ⟨p, h1, g1⟩ := run_bind.1 g
        obtain ⟨-, rfl⟩ := Prod.mk.inj (run_pure.1 g1)
        rintro _ ⟨⟩
        exact make_good hs ‹_› h1
  | echo msg =>
    refine h.keep e fun p p' r hp e => ?_
    obtain ⟨h1, a, b, c, h2, h3, h4, rfl⟩ := echo_ok (run_except.1 e)
    have := hp.link
    rw [h1] at this
    exact { hp with lists := fun _ => ⟨h2, h3, h4⟩, link := this, state := fun b hb => (hp.state b hb).congr rfl rfl id }
  | toss msg =>
    refine h.keep e fun p p' r hp e => ?_
    obtain ⟨h1, seed, lambda, rfl⟩ := tossed_ok e
    have := hp.link
    rw [h1] at this
    exact hp.relink _ (by simp [h1]) ⟨this, by simp⟩
  | link msg =>
    refine h.keep e fun p p' r hp e => ?_
    obtain ⟨t, links, h1, h2, rfl⟩ := openLinks_ok (run_except.1 e)
    have := hp.link
    rw [h1] at this
    exact hp.relink _ (by simp [h1]) ⟨this.1, h2.trans this.2⟩
  | check msg seed =>
    refine h.keep e fun p p' r hp e => ?_
    obtain ⟨t, share, salt, commit, h1, rfl⟩ := check_ok e
    have := hp.link
    rw [h1] at this
    exact hp.relink _ (by simp [h1]) this
  | settle msg =>
    refine h.keep e fun p p' r hp e => ?_
    obtain ⟨t, share, salt, commit, commits, h1, h2, rfl⟩ := settle_ok (run_except.1 e)
    have := hp.link
    rw [h1] at this
    exact hp.relink _ (by simp [h1]) ⟨this.1, this.2, h2⟩
  | ready msg =>
    obtain e := Option.some.inj e
    unfold Signer.ready at e
    split at e
    · cases e; exact h
    · rename_i p hp
      split at e
      · cases e; exact h
      · rename_i t sum ho
        split at e
        · cases e
          rintro _ ⟨⟩
          obtain ⟨commits, h1⟩ := opened_ok ho
          have g := h p hp
          have := g.link
          rw [h1] at this
          exact { g with lists := fun _ => g.lists (by simp [h1]), link := ⟨t, rfl, this.2.1⟩, early := nofun
                         state := fun b hb => (g.state b hb).congr rfl rfl id }
        · cases e; nofun
  | commit msg seed => exact h.keep e fun p p' r hp e => commit_good hs hp e
  | reveal msg M => exact h.keep e fun p p' r hp e => reveal_good hp hc (run_except.1 e)
  | score msg seed => exact h.keep e fun p p' r hp e => score_good hs hp e
  | prove msg seed => exact h.onPool e fun p p' r hp e => prove_good hp e
  | answer msg => exact h.onPool e fun p p' r hp e => answer_good hp e

end Refine.Glaze
