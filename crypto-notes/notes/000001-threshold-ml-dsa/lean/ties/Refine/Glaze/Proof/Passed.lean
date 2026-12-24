import Refine.Glaze.Proof.Invert
/-! # What each step has checked when it gives a value -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)
variable {O : Outside} {Γ : Setting} {κ : Key} {p p' : Pool} {msg seed r : Bytes}

theorem admit_ok {s : Signer} {id set blocks coins} (h : admit O Γ κ s msg = .ok (id, set, blocks, coins)) :
    set.length = Γ.signers ∧ set.length < 2 ^ 16 ∧ (∀ j ∈ set, j < 2 ^ 16) ∧ blocks < 2 ^ 16 ∧ set.Pairwise (· < ·) ∧
    (∀ j ∈ set, j < Γ.n) ∧ set = κ.set ∧ κ.Fits O Γ ∧ κ.id ∈ set ∧ ∃ held, s.coins = some held ∧ held.pool = id ∧
      held.set = set ∧ held.shares = coins ∧ coins.length = blocks * Γ.perBlock ∧ blocks * Γ.perBlock ≠ 0 ∧ s.last ≠ some id := by
  unfold admit at h
  obtain ⟨⟨id', set', blocks'⟩, hp, h⟩ := ex_bind.1 h
  simp only [ex_bind, need_ok, orElse_ok, ex_pure, exists_const, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, -, h5, held, h6, -, ⟨h7, h8, h9, h10, h11⟩, rfl, rfl, rfl, rfl⟩ := h
  rw [Parse.all_ok] at hp
  simp only [Parse.bind_some, Parse.guard_some, Parse.pure_some, Prod.mk.injEq] at hp
  obtain ⟨_, _, -, t, _, ht, _, _, ⟨rfl, rfl⟩, x, _, hx, n, _, hn, ⟨-, rfl, rfl⟩, -⟩ := hp
  have l := Parse.many_shape hx
  have := Parse.num_lt ht
  have := Parse.num_lt hn
  refine ⟨by simp [l.1], by simp only [List.length_map, l.1]; omega, fun j hj => ?_, by omega, h1, h2, h3, h4, h5, held, h6, h7,
    h8, rfl, h9, h10, h11⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hj
  have := number_lt b
  rw [l.2.1 b hb] at this
  omega

theorem make_ok {id set place blocks coins} (h : (Pool.make O Γ κ id set place blocks coins seed).Gives p) :
    p.id = id ∧ p.set = set ∧ p.place = place ∧ p.blocks = blocks ∧ p.coins = coins ∧
    (∃ i, draws (O.fix (stream O.H "glaze/pool" [seed, id, two κ.id])) coins.length 0 = some (p.fixed, i)) ∧
    p.seeds.length = blocks ∧ p.digests.length = blocks ∧ p.salts.length = coins.length ∧ (∀ s ∈ p.salts, s.length = Γ.salt) ∧
    (∃ leaves : List Bytes, leaves.length = coins.length ∧ p.tree = levels O.H (p.digests ++ leaves)) ∧
    p.link = .started ∧ p.toss = none ∧ p.state = .replicate blocks .fresh := by
  unfold Pool.make at h
  obtain ⟨⟨fixed, i⟩, h1, h⟩ := run_bind.1 h
  obtain ⟨digests, h2, h⟩ := run_bind.1 h
  obtain ⟨leaves, h3, h⟩ := run_bind.1 h
  obtain rfl := run_pure.1 h
  have l2 := mapM_length h2
  have l3 := mapM_length h3
  refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨i, run_option.1 h1⟩, by simp, by simpa using l2, by simp, fun s hs => ?_,
    ⟨leaves, by simpa using l3, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
  simp [Mldsa.read]

theorem echo_ok (h : p.echo msg = .ok (r, p')) : p.link = .started ∧ ∃ a b c : List Bytes, a.length = p.set.length ∧
    b.length = p.set.length ∧ c.length = p.set.length ∧
    p' = { p with roots := a, tossCommits := b, checkCommits := c, link := .echoed } := by
  unfold Pool.echo at h
  split at h
  · simp only [ex_bind, need_ok, ex_pure, Prod.mk.injEq] at h
    obtain ⟨all, -, -, -, -, rfl⟩ := h
    exact ⟨‹_›, _, _, _, by simp, by simp, by simp, rfl⟩
  · exact (ex_throw.1 h).elim

theorem tossed_ok (h : (p.tossed O Γ msg).Gives (r, p')) : p.link = .echoed ∧ ∃ seed lambda,
    p' = { p with link := .tossed ⟨seed, lambda, p.coins.map (·.link lambda)⟩ } := by
  unfold Pool.tossed at h
  split at h
  · simp only [run_bind, run_pure, Prod.mk.injEq] at h
    obtain ⟨x, -, lambda, -, -, rfl⟩ := h
    exact ⟨‹_›, _, _, rfl⟩
  · exact (run_throw.1 h).elim

theorem openLinks_ok (h : p.openLinks msg = .ok (r, p')) : ∃ t links, p.link = .tossed t ∧ links.length = t.links.length ∧
    p' = { p with link := .opened { t with links } } := by
  unfold Pool.openLinks at h
  split at h
  · simp only [ex_bind, ex_pure, Prod.mk.injEq] at h
    obtain ⟨all, -, -, rfl⟩ := h
    exact ⟨_, _, ‹_›, by simp, rfl⟩
  · exact (ex_throw.1 h).elim

theorem check_ok (h : (p.check O κ msg seed).Gives (r, p')) : ∃ t share salt commit, p.link = .opened t ∧
    p' = { p with link := .committed t share salt commit } := by
  unfold Pool.check at h
  split at h
  · simp only [run_bind, run_pure, Prod.mk.injEq] at h
    obtain ⟨x, -, rho, -, pad, -, -, rfl⟩ := h
    exact ⟨_, _, _, _, ‹_›, rfl⟩
  · exact (run_throw.1 h).elim

theorem settle_ok (h : p.settle msg = .ok (r, p')) : ∃ t share salt commit commits, p.link = .committed t share salt commit ∧
    commits.length = p.set.length ∧ p' = { p with link := .settling t commits } := by
  unfold Pool.settle at h
  split at h
  · simp only [ex_bind, need_ok, ex_pure, Prod.mk.injEq] at h
    obtain ⟨commits, hc, -, -, -, rfl⟩ := h
    exact ⟨_, _, _, _, _, ‹_›, (Parse.many_shape (Parse.all_ok.1 hc)).1, rfl⟩
  · exact (ex_throw.1 h).elim

theorem opened_ok {t sum} (h : p.opened O msg = .ok (t, sum)) : ∃ commits, p.link = .settling t commits := by
  unfold Pool.opened at h
  split at h
  · simp only [ex_bind, ex_pure, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
    exact ⟨_, ‹_›⟩
  · exact (ex_throw.1 h).elim

theorem retire_ok {b u} (h : p.retire Γ b = .ok (u, p')) : b < p.blocks ∧ p.toss.isSome ∧ p' = (p.put b .used).wipe Γ b := by
  unfold Pool.retire at h
  simp only [ex_bind, need_ok, ex_pure, Prod.mk.injEq] at h
  obtain ⟨-, ⟨h1, h2⟩, -, rfl⟩ := h
  exact ⟨h1, h2, rfl⟩

theorem commit_ok (h : (p.commit O Γ κ msg seed).Gives (r, p')) : ∃ b t drawn i,
    (Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) msg = .ok (p.id, b)) ∧ b < p.blocks ∧ p.state[b]! = .fresh ∧
    p.toss = some t ∧ let f := stream O.H "glaze/commit" [seed, p.id, two κ.id, two b]
    (List.range Γ.perBlock).foldlM (fun (x : List (Latent × Nonce) × ℕ) k =>
      (p.attempt O κ t.seed f (b * Γ.perBlock + k) x.2).map fun y => (x.1 ++ [y.1], y.2)) ([], 32) = some (drawn, i) ∧
    r = padCommit O.H p.id κ.id b (read f 0 32) ++ (List.range Γ.perBlock).flatMap (fun k => pack Γ.bits <|
      List.zipWith (fun c r => (c + r) % 2 ^ Γ.bits) drawn[k]!.2.cells (cellPad O.H p.id κ.id b (read f 0 32) k Γ.cells Γ.bits)) ∧
    p' = p.put b (.committed drawn (read f 0 32) (padCommit O.H p.id κ.id b (read f 0 32))) := by
  unfold Pool.commit at h
  obtain ⟨⟨id, b⟩, h1, h⟩ := run_bind.1 h
  obtain ⟨_, h2, h⟩ := run_bind.1 h
  obtain ⟨rfl, hb⟩ := names_ok.1 (run_except.1 h2)
  split at h
  · obtain ⟨t, h3, h⟩ := run_bind.1 h
    obtain ⟨⟨drawn, i⟩, h4, h⟩ := run_bind.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_pure.1 h)
    exact ⟨b, t, drawn, i, run_except.1 h1, hb, ‹_›, orElse_ok.1 (run_except.1 h3), run_option.1 h4, rfl, rfl⟩
  · exact (run_throw.1 h).elim

theorem reveal_ok {M} (h : p.reveal O Γ msg M = .ok (r, p')) : ∃ b cms sums t drawn cm,
    Parse.all (do
      pure (← Parse.take 32, ← Parse.num 2, ← Parse.string, ← Parse.many 64 p.set.length,
        ← Parse.take (Γ.perBlock * (Γ.cells * Γ.bits / 8)))) msg = .ok (p.id, b, M, cms, sums) ∧
    cms.length = p.set.length ∧ sums.length ≤ msg.length ∧ b < p.blocks ∧ p.toss = some t ∧
    p.state[b]! = .committed drawn r cm ∧ cms[p.place]! = cm ∧
    let mu := read (O.shake (Γ.tr ++ [0, 0] ++ M)) 0 64
    p' = p.put b (.bound drawn ⟨digest O.H "glaze/content" ([p.id, t.seed, two b] ++ p.set.map two ++ [mu] ++ cms ++ [sums]),
      mu, sums, cms, [], []⟩) := by
  unfold Pool.reveal at h
  obtain ⟨⟨id, b, M', cms, sums⟩, h1, g1⟩ := ex_bind.1 h
  obtain ⟨_, h2, g2⟩ := ex_bind.1 g1
  obtain ⟨_, h3, g3⟩ := ex_bind.1 g2
  obtain ⟨t, h4, g4⟩ := ex_bind.1 g3
  clear h g1 g2 g3
  obtain ⟨rfl, hb⟩ := names_ok.1 h2
  obtain rfl := need_ok.1 h3
  split at g4
  · obtain ⟨_, h5, g5⟩ := ex_bind.1 g4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ex_pure.1 g5)
    have hp := Parse.all_ok.1 h1
    simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at hp
    obtain ⟨_, _, a1, _, _, a2, _, _, a3, _, _, a4, _, _, a5, ⟨-, -, -, rfl, rfl⟩, -⟩ := hp
    have b1 := Parse.take_le a1
    have b2 := Parse.num_le a2
    have b3 := Parse.string_le a3
    have b4 := Parse.many_shape a4
    have b5 := Parse.take_le a5
    exact ⟨b, _, _, t, _, _, h1, b4.1, by omega, hb, orElse_ok.1 h4, ‹_›, need_ok.1 h5, rfl⟩
  · exact (ex_throw.1 g4).elim

/-- One turn of the loop of Score. -/
def scoreTurn (O : Outside) (Γ : Setting) (κ : Key) (p : Pool) (b : ℕ) (drawn : List (Latent × Nonce))
    (picks : List (Option Pick)) (f : Flow) (x : List F × ℕ) (k : ℕ) : Run (List F × ℕ) :=
  match picks[k]! with
  | none => pure (x.1 ++ [0], x.2)
  | some pick => do
    let y ← Pool.sentScore O Γ κ pick.c drawn[k]!.1 p.coins[b * Γ.perBlock + k]!.e f x.2
    pure (x.1 ++ [y.1], y.2)

theorem score_ok (h : (p.score O Γ κ msg seed).Gives (r, p')) : ∃ b seeds drawn bd cells scores i,
    Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 p.set.length)) msg = .ok (p.id, b, seeds) ∧
    b < p.blocks ∧ p.state[b]! = .bound drawn bd ∧ bd.picks = [] ∧
    p.opens ((List.range p.set.length).map fun l => padCommit O.H p.id p.set[l]! b seeds[l]!) bd.cms = .ok () ∧
    openSums O.H Γ p.id p.set b bd.sums seeds = some cells ∧
    let picks := cells.map fun x => O.steer bd.mu x p.set.length
    ((List.range Γ.perBlock).foldlM (scoreTurn O Γ κ p b drawn picks (stream O.H "glaze/score" [seed, p.id, two κ.id, two b]))
      ([], 0)).Gives (scores, i) ∧ r = putF scores ∧ p' = p.put b (.bound drawn { bd with picks, scores }) := by
  unfold Pool.score at h
  obtain ⟨⟨id, b, seeds⟩, h1, h⟩ := run_bind.1 h
  obtain ⟨_, h2, h⟩ := run_bind.1 h
  obtain ⟨rfl, hb⟩ := names_ok.1 (run_except.1 h2)
  split at h
  · obtain ⟨_, h3, h⟩ := run_bind.1 h
    obtain ⟨_, h4, h⟩ := run_bind.1 h
    obtain ⟨cells, h5, h⟩ := run_bind.1 h
    obtain ⟨⟨scores, i⟩, h6, h⟩ := run_bind.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_pure.1 h)
    exact ⟨b, seeds, _, _, cells, scores, i, run_except.1 h1, hb, ‹_›, need_ok.1 (run_except.1 h3), run_except.1 h4,
      orElse_ok.1 (run_except.1 h5), h6, rfl, rfl⟩
  · exact (run_throw.1 h).elim

theorem openSums_length {H id set b sums seeds cells} (h : openSums H Γ id set b sums seeds = some cells) :
    cells.length = Γ.perBlock ∧ seeds.length = set.length := by
  unfold openSums at h
  obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h1, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ⟨by simp, by simpa using h1⟩

theorem called_ok {b k sent drawn bd} (h : p.called Γ msg = .ok (b, k, sent, drawn, bd)) :
    Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.num 2, ← Parse.elements p.set.length)) msg =
      .ok (p.id, b, k, sent) ∧ sent.length = p.set.length ∧ b < p.blocks ∧ k < Γ.perBlock ∧ p.state[b]! = .bound drawn bd ∧
    bd.picks ≠ [] := by
  unfold Pool.called at h
  obtain ⟨⟨id, b', k', sent'⟩, h1, g1⟩ := ex_bind.1 h
  obtain ⟨_, h2, g2⟩ := ex_bind.1 g1
  obtain ⟨_, h3, g3⟩ := ex_bind.1 g2
  clear h g1 g2
  obtain ⟨rfl, hb⟩ := names_ok.1 h2
  split at g3
  · obtain ⟨_, h4, g4⟩ := ex_bind.1 g3
    simp only [ex_pure, Prod.mk.injEq] at g4
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := g4
    have hp := Parse.all_ok.1 h1
    simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at hp
    obtain ⟨_, _, -, _, _, -, _, _, -, _, _, a4, ⟨-, -, -, rfl⟩, -⟩ := hp
    exact ⟨h1, Parse.elements_shape a4, hb, need_ok.1 h3, ‹_›, need_ok.1 h4⟩
  · exact (ex_throw.1 g3).elim

theorem openLeaf_ok {b k rho bd sent links} (h : (p.openLeaf O Γ κ b k rho bd sent seed).Gives (r, links)) :
    ∃ pick t, bd.picks[k]! = some pick ∧ sent[p.place]! = bd.scores[k]! ∧ InWindow Γ sent ∧ p.toss = some t ∧
      links = p.coins[b * Γ.perBlock + k]!.link t.lambda := by
  unfold Pool.openLeaf at h
  simp only [run_bind, run_pure, run_except, need_ok, orElse_ok, Prod.mk.injEq] at h
  obtain ⟨pick, h1, -, ⟨h2, h3⟩, t, h4, _, -, _, -, _, -, -, rfl⟩ := h
  exact ⟨pick, t, h1, h2, h3, h4, rfl⟩

/-- Prove refused before it took the block, or took it and refused, or gave a proof. -/
theorem prove_cases {r} (h : p.prove O Γ κ msg seed = some (r, p')) : ((∃ e, r = .error e) ∧ p' = p) ∨
    ∃ b k sent drawn bd, p.called Γ msg = .ok (b, k, sent, drawn, bd) ∧
      (((∃ e, r = .error e) ∧ p' = (p.put b .used).wipe Γ b) ∨ ∃ out links, r = .ok out ∧
        (p.openLeaf O Γ κ b k drawn[k]!.1.rho bd sent seed).Gives (out, links) ∧
        p' = (p.put b (.proved drawn[k]!.2.y links bd k sent)).wipe Γ b) := by
  unfold Pool.prove at h
  split at h
  · cases h; exact .inl ⟨⟨_, rfl⟩, rfl⟩
  · refine .inr ⟨_, _, _, _, _, ‹_›, ?_⟩
    rcases keep_cases h with g | ⟨out, rfl, g⟩
    · exact .inl g
    · obtain ⟨⟨out', links⟩, h1, g1⟩ := run_bind.1 g
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_pure.1 g1)
      exact .inr ⟨_, links, rfl, h1, rfl⟩

/-- Answer refused before it took the block, or took it. -/
theorem answer_cases {r} (h : p.answer O Γ κ msg = some (r, p')) : ((∃ e, r = .error e) ∧ p' = p) ∨
    ∃ y links bd k sent, let b := number ((msg.drop 32).take 2)
      34 ≤ msg.length ∧ msg.take 32 = p.id ∧ b < p.blocks ∧ p.state[b]! = .proved y links bd k sent ∧ p' = p.put b .used ∧
      (p.release O Γ κ b k y links bd sent (msg.drop 34)).run = some r := by
  unfold Pool.answer at h
  split at h
  · cases h; exact .inl ⟨⟨_, rfl⟩, rfl⟩
  · dsimp only at h
    split at h
    · rename_i h1 h2
      split at h
      · obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact .inr ⟨_, _, _, _, _, by omega, h2.1, h2.2, ‹_›, rfl, hx⟩
      · cases h; exact .inl ⟨⟨_, rfl⟩, rfl⟩
    · cases h; exact .inl ⟨⟨_, rfl⟩, rfl⟩

theorem onPool_cases {s s' : Signer} {f : Pool → Step Pool Bytes} {r} (h : s.onPool f = some (r, s')) :
    (r = .error .coordinator ∧ s.pool = none ∧ s' = s) ∨
      ∃ p p', s.pool = some p ∧ f p = some (r, p') ∧ s' = { s with pool := some p' } := by
  unfold Signer.onPool at h
  split at h
  · cases h; exact .inl ⟨rfl, ‹_›, rfl⟩
  · obtain ⟨⟨r', p'⟩, hx, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .inr ⟨_, p', ‹_›, hx, rfl⟩

end Refine.Glaze
