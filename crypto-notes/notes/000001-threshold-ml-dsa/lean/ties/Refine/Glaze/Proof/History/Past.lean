import Refine.Glaze.Proof.History.Folds
import Refine.Glaze.Proof.History.Requests
/-! # What the history holds for a pool and for each block -/
noncomputable section
namespace Refine.Glaze.History
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

variable (O : Outside) (Γ : Setting) (κ : Key) {ρ : Ranges}

/-- The part of a pool that the steps of a block leave as it is. -/
def core (p : Pool) : Pool := { p with coins := [], fixed := [], seeds := [], salts := [], state := [] }
def saltOf (p : Pool) (seed : Bytes) : Bytes := read (stream O.H "glaze/check-salt" [seed, p.id, two κ.id]) 0 32

section
variable (p : Pool) (o : Origin) (t : Toss)
/-- The events and facts up to each step of the pool. l lists the events. -/
def Upto3 (l : List Event) : Prop := ∃ m₂ m₃ x,
  l = [(.echo m₂, .ok o.made.tossSecret), (.toss m₃, .ok (putFours (o.coins.shares.map (·.link t.lambda))))] ∧
  Echoed p o.made m₂ ∧ Unveiled O p "glaze/toss-commit" p.tossCommits x m₃ ∧ Seeded O Γ p t x
def Upto4 (l : List Event) : Prop := ∃ l₀, l = l₀ ++ [(.link (putFours t.links), .ok o.made.checkSecret)] ∧
  Upto3 O Γ p o t l₀ ∧ t.links.length = o.coins.shares.length
def Upto5 (share : F3) (salt own : Bytes) (l : List Event) : Prop := ∃ l₀ m₅ seed y rho pad,
  l = l₀ ++ [(.check m₅ seed, .ok own)] ∧ Upto4 O Γ p o t l₀ ∧ Unveiled O p "glaze/check-toss-commit" p.checkCommits y m₅ ∧
  Weighed O κ p t y rho pad ∧ share = checkShare o.coins.shares t.lambda t.links rho + pad ∧ salt = saltOf O κ p seed ∧
  own = checkCommit O.H p.id κ.id share salt
def Upto6 (commits : List Bytes) (l : List Event) : Prop := ∃ l₀ m₆ share salt own,
  l = l₀ ++ [(.settle m₆, .ok (putF3 share ++ salt))] ∧ Upto5 O Γ κ p o t share salt own l₀ ∧
  Lists 64 p.set.length commits m₆ ∧ commits[p.place]! = own
def Upto7 (l : List Event) : Prop := ∃ l₀ m₇ commits, l = l₀ ++ [(.ready m₇, .ok [])] ∧ Upto6 O Γ κ p o t commits l₀ ∧
  SumToZero O p commits m₇
end
def Said (p : Pool) (o : Origin) (l : List Event) : Link → Prop
  | .started => l = []
  | .echoed => ∃ m₂, l = [(.echo m₂, .ok o.made.tossSecret)] ∧ Echoed p o.made m₂
  | .tossed t => Upto3 O Γ p o t l ∧ t.links.length = o.coins.shares.length
  | .opened t => Upto4 O Γ p o t l
  | .committed t share salt own => Upto5 O Γ κ p o t share salt own l
  | .settling t commits => Upto6 O Γ κ p o t commits l
  | .ready => ∃ t ∈ p.toss, Upto7 O Γ κ p o t l
/-- The pool keeps the secrets and commitments that Pool1 made. -/
def Same (p made : Pool) : Prop := p.tossSecret = made.tossSecret ∧ p.tossCommit = made.tossCommit ∧
  p.checkSecret = made.checkSecret ∧ p.checkCommit = made.checkCommit

/-- What the events since the start of the pool hold for block b in each of its states. -/
def Hist (p : Pool) (o : Origin) (h : List Event) (b : ℕ) : Block → Prop
  | .committed drawn padSeed cm => ∃ t ∈ p.toss, ∃ s₁ out₁, [(.commit (p.id ++ two b) s₁, .ok out₁)].Sublist h ∧
      cm = out₁.take 64 ∧
      ∀ k < Γ.perBlock, Drew O Γ κ p t b k o.made s₁ out₁ padSeed drawn[k]!.1 drawn[k]!.2
  | .bound drawn bd => ∃ t ∈ p.toss, ∃ s₁ out₁ m₂ M padSeed,
      (∀ k < Γ.perBlock, Drew O Γ κ p t b k o.made s₁ out₁ padSeed drawn[k]!.1 drawn[k]!.2) ∧
      Binds O Γ p t b bd m₂ M (out₁.take 64) ∧
      ((bd.picks = [] ∧ [(.commit (p.id ++ two b) s₁, .ok out₁), (.reveal m₂ M, .ok padSeed)].Sublist h) ∨
        bd.picks ≠ [] ∧ ∃ m₃ s₃, [(.commit (p.id ++ two b) s₁, .ok out₁), (.reveal m₂ M, .ok padSeed),
          (.score m₃ s₃, .ok (putF bd.scores))].Sublist h ∧ Steered O Γ p b bd m₃ ∧
          ∀ k < Γ.perBlock, Scores O κ p b k bd s₃ drawn[k]!.1 o.coins.shares[b * Γ.perBlock + k]!.e)
  | .proved y links bd k sent => ∃ t ∈ p.toss, ∃ s₁ out₁ m₂ M padSeed m₃ s₃ s₄ out₄ lat nonce,
      [(.commit (p.id ++ two b) s₁, .ok out₁), (.reveal m₂ M, .ok padSeed), (.score m₃ s₃, .ok (putF bd.scores)),
        (.prove (p.id ++ two b ++ two k ++ putF sent) s₄, .ok out₄)].Sublist h ∧ Nonce.y nonce = y ∧
      Drew O Γ κ p t b k o.made s₁ out₁ padSeed lat nonce ∧ Binds O Γ p t b bd m₂ M (out₁.take 64) ∧
      Steered O Γ p b bd m₃ ∧ Scores O κ p b k bd s₃ lat o.coins.shares[b * Γ.perBlock + k]!.e ∧
      links = o.coins.shares[b * Γ.perBlock + k]!.link t.lambda
  | _ => True
/-- The pool holds the coin and the fixed values of attempt i as Pool1 left them. -/
def Holding (p : Pool) (o : Origin) (i : ℕ) : Prop := p.coins[i]! = o.coins.shares[i]! ∧ p.fixed[i]! = o.made.fixed[i]!
def Keeps (p : Pool) (o : Origin) (b : ℕ) : Block → Prop
  | .proved .. | .used => True
  | _ => ∀ k < Γ.perBlock, Holding p o (b * Γ.perBlock + k)
def Each (p : Pool) (o : Origin) (h : List Event) (b : ℕ) (x : Block) : Prop :=
  Hist O Γ κ (core p) o h b x ∧ Keeps Γ p o b x
def Past (h : List Event) (p : Pool) : Prop := ∃ o : Origin, o.Of O Γ κ h (core p) ∧ Same p o.made ∧
  (∃ l, l.Sublist o.later ∧ Said O Γ κ (core p) o l p.link) ∧ (p.toss = none → p.coins = o.coins.shares) ∧
  ∀ b < p.blocks, Each O Γ κ p o o.later b p.state[b]!

variable {O Γ κ}
/-- The origin after one more event. -/
def after (o : Origin) (e : Event) : Origin := { o with later := o.later ++ [e] }
theorem of_after {o : Origin} {h p p' e} (k : o.Of O Γ κ h p) (n : ¬ Started e) (h1 : p'.id = p.id) (h2 : p'.set = p.set)
    (h3 : p'.place = p.place) (h4 : p'.blocks = p.blocks) (h5 : p'.tree = p.tree) : (after o e).Of O Γ κ (h ++ [e]) p' := by
  obtain ⟨⟨h₀, r, h₁, a1, rfl⟩, a2, a3, a4, a5, a6, a7⟩ := k
  refine ⟨⟨h₀, r, h₁, a1, by simp [after]⟩, fun y hy => ?_, by rw [h1, h2, h3, h4]; exact a3, h5.trans a4,
    by rw [h1, h2, h4]; exact a5, by rw [h1, h2]; exact a6, by unfold Pool.Seated; rw [h2, h3]; exact a7⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact a2 y hy
  · cases List.mem_singleton.1 hy; exact n
theorem said_after {p o l x} (e : Event) (k : Said O Γ κ p o l x) : Said O Γ κ p (after o e) l x := by cases x <;> exact k
theorem Hist.more {p o h b x} (e : Event) (k : Hist O Γ κ p o h b x) : Hist O Γ κ p (after o e) (h ++ [e]) b x := by
  have up {l : List Event} (s : l.Sublist h) : l.Sublist (h ++ [e]) := s.trans (List.sublist_append_left _ _)
  cases x with
  | committed =>
    obtain ⟨t, ht, s₁, o₁, h1, r⟩ := k
    exact ⟨t, ht, s₁, o₁, up h1, r⟩
  | bound =>
    obtain ⟨t, ht, s₁, o₁, m₂, M, ps, h3, h4, r⟩ := k
    refine ⟨t, ht, s₁, o₁, m₂, M, ps, h3, h4, r.imp (fun r => ⟨r.1, up r.2⟩) ?_⟩
    rintro ⟨n, m₃, s₃, h5, r⟩
    exact ⟨n, m₃, s₃, up h5, r⟩
  | proved =>
    obtain ⟨t, ht, s₁, o₁, m₂, M, ps, m₃, s₃, s₄, o₄, lat, nonce, h1, r⟩ := k
    exact ⟨t, ht, s₁, o₁, m₂, M, ps, m₃, s₃, s₄, o₄, lat, nonce, up h1, r⟩
  | _ => trivial

/-- An event that is no start and changes at most block b. -/
theorem Past.next {h p p' e} (b : ℕ) (k : Past O Γ κ h p) (h1 : ¬ Started e) (hc : core p' = core p)
    (h0 : p.toss = none → p'.coins = p.coins) (hst : ∀ b' ≠ b, p'.state[b']! = p.state[b']!)
    (hk : ∀ b' ≠ b, ∀ k < Γ.perBlock, p'.coins[b' * Γ.perBlock + k]! = p.coins[b' * Γ.perBlock + k]! ∧
      p'.fixed[b' * Γ.perBlock + k]! = p.fixed[b' * Γ.perBlock + k]!)
    (hx : b < p.blocks → ∀ o h₂, Each O Γ κ p o h₂ b p.state[b]! → Each O Γ κ p' (after o e) (h₂ ++ [e]) b p'.state[b]!) :
    Past O Γ κ (h ++ [e]) p' := by
  obtain ⟨o, a1, a2, ⟨l, a3, a4⟩, a5, a6⟩ := k
  have f {α : Type} (g : Pool → α) : g (core p') = g (core p) := congrArg g hc
  refine ⟨after o e, of_after a1 h1 (f (·.id)) (f (·.set)) (f (·.place)) (f (·.blocks)) (f (·.tree)),
    ⟨(f (·.tossSecret)).trans a2.1, (f (·.tossCommit)).trans a2.2.1, (f (·.checkSecret)).trans a2.2.2.1,
      (f (·.checkCommit)).trans a2.2.2.2⟩,
    ⟨l, a3.trans (List.sublist_append_left _ _), by rw [hc, show p'.link = p.link from f (·.link)]; exact said_after e a4⟩,
    fun z => ?_, fun b' hb => ?_⟩
  · have z : p.toss = none := (f (·.toss)).symm.trans z
    exact (h0 z).trans (a5 z)
  · rw [show p'.blocks = p.blocks from f (·.blocks)] at hb
    by_cases n : b' = b
    · subst n; exact hx hb _ _ (a6 b' hb)
    · obtain ⟨k1, k2⟩ := a6 b' hb
      rw [hst b' n]
      refine ⟨by rw [hc]; exact k1.more e, ?_⟩
      cases z : p.state[b']! <;> rw [z] at k2 <;>
        first | trivial | exact fun k hk' => ⟨(hk b' n k hk').1.trans (k2 k hk').1, (hk b' n k hk').2.trans (k2 k hk').2⟩

/-- One of the six steps of the pool extends what was said by its own event. -/
theorem Said.early {p p' o l c out} (g : PoolGood O Γ κ ρ p) (e : Early O Γ κ p c out p') (ht : p.tree = o.made.tree)
    (hs : Same p o.made) (hc : p.toss = none → p.coins = o.coins.shares) (k : Said O Γ κ (core p) o l p.link) :
    Said O Γ κ (core p') o (l ++ [(c, .ok out)]) p'.link ∧ p'.id = p.id ∧ p'.set = p.set ∧ p'.place = p.place ∧
      p'.tree = p.tree ∧ Same p' o.made ∧ p'.fixed = p.fixed := by
  have gl := g.link
  cases e with
  | echo e =>
    obtain ⟨h1, rfl, ⟨all, b1, b2, b3, b4, b5, b6, b7⟩, _, _, _, rfl⟩ := echo_told e
    rw [h1] at k
    cases k
    exact ⟨⟨_, by rw [hs.1]; rfl, all, b1, b2, b3, b4, ht ▸ b5, hs.2.1 ▸ b6, hs.2.2.2 ▸ b7⟩, rfl, rfl, rfl, rfl, hs, rfl⟩
  | toss e =>
    obtain ⟨h1, x, t, b1, b2, b3, rfl, rfl⟩ := tossed_told e
    rw [h1] at k gl
    obtain ⟨m₂, rfl, k⟩ := k
    rw [hc gl] at b3
    exact ⟨⟨⟨m₂, _, x, by rw [b3]; rfl, k, b1, b2⟩, by rw [b3]; simp⟩, rfl, rfl, rfl, rfl, hs, rfl⟩
  | link e =>
    obtain ⟨t, links, h1, b1, rfl, rfl, rfl⟩ := openLinks_told e
    rw [h1] at k
    exact ⟨⟨l, by rw [hs.2.2.1], k.1, b1.trans k.2⟩, rfl, rfl, rfl, rfl, hs, rfl⟩
  | check e =>
    obtain ⟨t, y, rho, pad, h1, b1, b2, b3, rfl⟩ := check_told e
    rw [h1] at k gl
    exact ⟨⟨l, _, _, y, rho, pad, rfl, k, b1, b2, by rw [hc gl.1], rfl, b3⟩, rfl, rfl, rfl, rfl, hs, rfl⟩
  | settle e =>
    obtain ⟨t, share, salt, own, commits, h1, b1, b2, rfl, rfl⟩ := settle_told e
    rw [h1] at k
    exact ⟨⟨l, _, share, salt, own, rfl, k, b1, b2⟩, rfl, rfl, rfl, rfl, hs, rfl⟩
  | ready e =>
    obtain ⟨commits, h1, b1⟩ := opened_told e
    rw [h1] at k
    exact ⟨⟨_, rfl, l, _, commits, rfl, k, b1⟩, rfl, rfl, rfl, rfl, hs, rfl⟩

theorem wipe_fixed {p : Pool} {b b' k : ℕ} (n : b ≠ b') (hk : k < Γ.perBlock) :
    (p.wipe Γ b).fixed[b' * Γ.perBlock + k]! = p.fixed[b' * Γ.perBlock + k]! := by
  have out : ¬ (b * Γ.perBlock ≤ b' * Γ.perBlock + k ∧ b' * Γ.perBlock + k < (b + 1) * Γ.perBlock) := by
    rintro ⟨h1, h2⟩
    rcases Nat.lt_or_gt_of_ne n with h | h
    · have := Nat.mul_le_mul_right Γ.perBlock (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
    · have := Nat.mul_le_mul_right Γ.perBlock (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one, Nat.add_mul] at this; omega
  simp only [Pool.wipe, List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx]
  cases p.fixed[b' * Γ.perBlock + k]? <;> simp [out]

theorem Past.step (S : Shaped O Γ ρ) {h σ σ' c r} (m : Moves O Γ κ ρ h σ) (g : Good O Γ κ ρ σ) (t : Turn O Γ κ σ c r σ')
    (o : ∀ p ∈ σ.pool, Past O Γ κ h p) : ∀ p ∈ σ'.pool, Past O Γ κ (h ++ [(c, r)]) p := by
  have still (n : ¬ Started (c, r)) : ∀ p ∈ σ.pool, Past O Γ κ (h ++ [(c, r)]) p := fun p hp =>
    (o p hp).next p.blocks n rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun a => (lt_irrefl _ a).elim
  have gone {p : Pool} (hp : σ.pool = some p) {b} (hb : b < p.blocks) (ht : p.toss.isSome) (n : ¬ Started (c, r)) :
      Past O Γ κ (h ++ [(c, r)]) ((p.put b .used).wipe Γ b) :=
    (o p hp).next b n rfl (fun z => by simp [z] at ht) (fun _ z => put_other p z.symm)
      (fun _ z _ hk => ⟨wipe_coins z.symm hk, wipe_fixed z.symm hk⟩) fun _ _ _ _ => by
      rw [show ((p.put b .used).wipe Γ b).state = (p.put b .used).state from rfl, put_same p ((g p hp).each.2.2 ▸ hb)]
      exact ⟨trivial, trivial⟩
  cases t with
  | same => exact still (by cases c <;> exact id)
  | coins => exact still id
  | spent => exact still id
  | ended => simp
  | @start m' s out c p l hc h1 h2 h3 h5 h6 h7 h8 h9 _ _ _ _ h10 h11 =>
    rintro _ ⟨⟩
    obtain ⟨h₀, r, h₁, rfl, k⟩ := m.coins _ hc
    refine ⟨⟨c, m', s, p, []⟩, ⟨⟨h₀, r, h₁, fun e he => (k e he).2, by rw [h8]⟩, by simp, h7, rfl, h10,
      ⟨h2.symm, h3.symm, h9⟩, h11⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨[], .refl _, by rw [h5]; rfl⟩, fun _ => h1, fun b hb => ?_⟩
    have : p.state[b]! = .fresh := by rw [h6]; simp [hb]
    rw [this]
    exact ⟨trivial, fun k _ => ⟨by rw [h1], rfl⟩⟩
  | @early c out p p' hp _ h2 _ h4 _ h6 h7 h8 h9 =>
    rintro _ ⟨⟩
    obtain ⟨o, a1, a2, ⟨l, a3, a4⟩, a5, a6⟩ := o p hp
    have none : p.toss = none := by
      by_contra z
      rw [ready_of (g p hp) (Option.isSome_iff_ne_none.2 z)] at h4
      simp [stage] at h4
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := Said.early (g p hp) h9 a1.2.2.2.1 a2 a5 a4
    refine ⟨after o _, of_after a1 h2 b2 b3 b4 h6 b5, b6, ⟨_, a3.append (.refl _), said_after _ b1⟩,
      fun _ => h7.trans (a5 none), fun b hb => ?_⟩
    rw [h6] at hb
    have := (a6 b hb).2
    rw [h8]
    rw [fresh_of (g p hp) h4 hb] at this ⊢
    exact ⟨trivial, fun k hk => ⟨h7 ▸ (this k hk).1, b7 ▸ (this k hk).2⟩⟩
  | retire hp hb ht => rintro _ ⟨⟩; exact gone hp hb ht id
  | unproved hp hb hs => rintro _ ⟨⟩; exact gone hp hb (toss_of (g _ hp) hb hs) id
  | @commit m' s out p p' hp e =>
    rintro _ ⟨⟩
    obtain ⟨b, t, drawn, j, h0, hb, hs, ht, hd, rfl, rfl⟩ := commit_ok e
    obtain rfl := commit_request h0
    have gp := g p hp
    obtain ⟨-, each⟩ := drawFold_each (show drawFold O Γ κ p t _ b Γ.perBlock = _ from hd)
    have live := gp.state _ hb
    rw [hs] at live
    have hcm (x) : (padCommit O.H p.id κ.id b x).length = 64 := by simp [padCommit, digest, Mldsa.read]
    refine (o p hp).next b id rfl (fun _ => rfl) (fun _ z => put_other p z.symm) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ o h₂ k => ?_
    rw [hs] at k
    rw [put_same p (gp.each.2.2 ▸ hb)]
    refine ⟨⟨t, ht, s, _, List.sublist_append_right _ _, (List.take_left' (hcm _)).symm, fun i hi =>
      ⟨rfl, List.take_left' (hcm _), ?_, ?_⟩⟩, k.2⟩
    · obtain ⟨place, e0, -, e⟩ := drawFold_chain (show drawFold O Γ κ p t _ b Γ.perBlock = _ from hd)
      refine ⟨place, (drawn[·]!), e0, rfl, fun n hn => ?_⟩
      have a := e n (by omega)
      unfold Pool.attempt at a ⊢
      rw [(k.2 n (by omega)).2] at a
      exact a
    · rw [← hcm]
      refine part_of _ _ _ _ i hi fun k hk => ?_
      obtain ⟨i, i', a⟩ := each k hk
      obtain ⟨rot, a1, i'', a2, a3⟩ := attempt_inv a
      have l1 := S.latent _ _ _ _ _ (live k hk) (S.expand _ _ _ _ a1) _ a2
      have l2 := (S.nonce _ _ _ l1 _ a3).2.2.1
      rw [pack_length, List.length_zipWith, l2]
      simp only [cellPad, List.length_map, List.length_range, min_self, Setting.cells]
      rw [show Γ.k * 256 * Γ.bits = 8 * (Γ.k * 32 * Γ.bits) by ring]
      omega
  | @reveal m' M out p p' hp e =>
    rintro _ ⟨⟩
    obtain ⟨b, cms, sums, t, drawn, cm, h0, -, -, hb, ht, hs, hc, rfl⟩ := reveal_ok e
    have gp := g p hp
    refine (o p hp).next b id rfl (fun _ => rfl) (fun _ z => put_other p z.symm) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ o h₂ k => ?_
    rw [hs] at k
    rw [put_same p (gp.each.2.2 ▸ hb)]
    obtain ⟨⟨t', ht', s₁, o₁, a1, a2, a3⟩, k⟩ := k
    obtain rfl : t = t' := Option.mem_unique ht ht'
    exact ⟨⟨t, ht, s₁, o₁, m', M, out, a3, ⟨reveal_request h0, hc.trans a2, rfl, rfl⟩, .inl ⟨rfl, a1.append (.refl _)⟩⟩, k⟩
  | @score m' s out p p' hp e =>
    rintro _ ⟨⟩
    obtain ⟨b, seeds, drawn, bd, cells, scores, j, h00, hb, hs, h0, ho, hc, hf, rfl, rfl⟩ := score_ok e
    have gp := g p hp
    have hl := openSums_length hc
    have hne : cells ≠ [] := by have := gp.blocks.2.2; rintro rfl; simp at hl; omega
    refine (o p hp).next b id rfl (fun _ => rfl) (fun _ z => put_other p z.symm) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ o h₂ k => ?_
    rw [hs] at k
    rw [put_same p (gp.each.2.2 ▸ hb)]
    obtain ⟨⟨t, ht, s₁, o₁, m₂, M, ps, a3, a4, a5⟩, k⟩ := k
    rcases a5 with ⟨-, a5⟩ | ⟨n, -⟩
    · refine ⟨⟨t, ht, s₁, o₁, m₂, M, ps, a3, a4, .inr ⟨by simpa using hne, m', s, a5.append (.refl _),
        ⟨seeds, cells, score_request h00, fun l hl => ?_, hc, rfl⟩, fun i hi => ?_⟩⟩, k⟩
      · have hl' : l < p.set.length := hl
        show padCommit O.H p.id p.set[l]! _ _ = bd.cms[l]!
        simpa [hl'] using opens_each ho l hl'
      · rw [show (after o _).coins = o.coins from rfl, ← (k i hi).1]
        exact scoreFold_places (show (scoreFold O Γ κ p _ drawn _ b Γ.perBlock).run = _ from hf) hi
    · exact (n h0).elim
  | @prove m' s out p b k sent drawn bd links hp hc e =>
    rintro _ ⟨⟩
    obtain ⟨h00, -, hb, hk, hs, h0⟩ := called_ok hc
    obtain rfl := prove_request h00
    obtain ⟨-, -, t, ht, rfl⟩ := openLeaf_inv e
    have gp := g p hp
    refine (o p hp).next b id rfl (fun z => by rw [z] at ht; cases ht) (fun _ z => put_other (p.wipe Γ _) z.symm)
      (fun _ z _ hk => ⟨wipe_coins z.symm hk, wipe_fixed z.symm hk⟩) fun _ o h₂ z => ?_
    rw [hs] at z
    rw [put_same (p.wipe Γ _) (show _ < p.state.length from gp.each.2.2 ▸ hb)]
    obtain ⟨⟨t', ht', s₁, o₁, m₂, M, ps, a3, a4, a5⟩, z⟩ := z
    obtain rfl : t = t' := Option.mem_unique ht ht'
    rcases a5 with ⟨n, -⟩ | ⟨-, m₃, s₃, a5, a7, a8⟩
    · exact (h0 n).elim
    · exact ⟨⟨t, ht, s₁, o₁, m₂, M, ps, m₃, s₃, s, out, _, _, a5.append (.refl _), rfl, a3 k hk, a4, a7, a8 k hk,
        by rw [(z k hk).1]; rfl⟩, trivial⟩
  | @answer m' r p y links bd k sent hp hb hs e =>
    rintro _ ⟨⟩
    refine (o p hp).next _ (by cases r <;> exact id) rfl (fun _ => rfl) (fun _ z => put_other p z.symm)
      (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ => ?_
    rw [put_same p ((g p hp).each.2.2 ▸ hb)]
    exact ⟨trivial, trivial⟩

theorem Moves.past (S : Shaped O Γ ρ) {h σ} (m : Moves O Γ κ ρ h σ) : ∀ p ∈ σ.pool, Past O Γ κ h p := by
  induction m with
  | new => simp
  | step m g t ih => exact Past.step S m g t ih

end Refine.Glaze.History
