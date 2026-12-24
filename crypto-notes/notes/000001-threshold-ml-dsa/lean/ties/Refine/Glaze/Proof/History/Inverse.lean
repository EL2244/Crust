import Refine.Glaze.Proof.Good
import Refine.Glaze.Statement.Model
/-! # What a step that replied did -/
noncomputable section
namespace Refine.Glaze.History
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

variable {α β σ : Type}

theorem ex_bind {x : Except Abort α} {f : α → Except Abort β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]
theorem run_bind {x : Run α} {f : α → Run β} {b : β} :
    (x >>= f).run = some (.ok b) ↔ ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok b) := by
  rcases x with _ | _ | a <;> simp [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, pure]
theorem run_pure {a b : α} : (pure a : Run α).run = some (.ok b) ↔ a = b := by
  simp [pure, ExceptT.pure, ExceptT.run, ExceptT.mk]
theorem run_throw {e : Abort} {b : α} : ¬ (throw e : Run α).run = some (.ok b) := by
  simp [throw, throwThe, MonadExceptOf.throw, ExceptT.run, ExceptT.mk]
theorem run_except {x : Except Abort α} : (monadLift x : Run α).run = some x := rfl
theorem run_except' {x : Except Abort α} : (liftM x : Run α).run = some x := rfl
theorem run_option {x : Option α} {b : α} : (liftM x : Run α).run = some (.ok b) ↔ x = some b := by
  cases x <;> simp [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk]
theorem need_ok {p : Prop} {e : Abort} {u : Unit} : need p e = .ok u ↔ p := by
  unfold need; split <;> simp [*]
theorem orElse_ok {x : Option α} {e : Abort} {a : α} : orElse x e = .ok a ↔ x = some a := by
  cases x <;> simp [orElse]
theorem run_call {x : Option (Option α)} {e : Abort} {a : α} : (Run.call x e).run = some (.ok a) ↔ x = some (some a) := by
  rcases x with _ | _ | y <;> simp [Run.call, ExceptT.run, ExceptT.mk, orElse]
theorem keep_inv {s : σ} {x : Run (α × σ)} {r s'} (h : Run.keep s x = some (r, s')) :
    (∃ e, r = .error e ∧ s' = s) ∨ ∃ out, r = .ok out ∧ x.run = some (.ok (out, s')) := by
  unfold Run.keep at h
  rcases hx : x.run with _ | e | ⟨o, t⟩ <;> simp [hx] at h
  · exact .inl ⟨e, h.1.symm, h.2.symm⟩
  · exact .inr ⟨o, h.1.symm, by rw [h.2]⟩

theorem take_ok {n s x s'} : (Parse.take n).run s = some (x, s') ↔ n ≤ s.length ∧ x = s.take n ∧ s' = s.drop n := by
  simp only [Parse.take, StateT.run]
  split <;> simp [*, eq_comm]
theorem parse_bind {p : Parse α} {f : α → Parse β} {s y} :
    (p >>= f).run s = some y ↔ ∃ a s', p.run s = some (a, s') ∧ (f a).run s' = some y := by
  simp only [StateT.run, bind, StateT.bind]
  rcases p s with _ | ⟨a, s'⟩ <;> simp
theorem num_ok {n s x s'} : (Parse.num n).run s = some (x, s') ↔ n ≤ s.length ∧ x = number (s.take n) ∧ s' = s.drop n := by
  unfold Parse.num Parse.take
  simp only [StateT.run, Functor.map, StateT.map, bind, pure]
  split <;> simp [*, eq_comm]
theorem all_ok {p : Parse α} {m x} (h : p.all m = .ok x) : p.run m = some (x, []) := by
  unfold Parse.all at h
  split at h
  · cases h; assumption
  · cases h
/-- A request that begins with the pool id and the block names that block. -/
theorem head_ok {f : Bytes → ℕ → Parse α} {m y} (h : (Parse.take 32 >>= fun id => Parse.num 2 >>= fun b => f id b).run m = some y) :
    ∃ s, (f (m.take 32) (blockIn m)).run s = some y := by
  obtain ⟨id, s1, h1, h⟩ := parse_bind.1 h
  obtain ⟨b, s2, h2, h⟩ := parse_bind.1 h
  obtain ⟨-, rfl, rfl⟩ := take_ok.1 h1
  obtain ⟨-, rfl, rfl⟩ := num_ok.1 h2
  exact ⟨_, h⟩

variable {O : Outside} {Γ : Setting} {κ : Key} {p p' : Pool} {msg seed out : Bytes}

theorem echo_inv (h : p.echo msg = .ok (out, p')) : p.link = .started ∧
    ∃ a b c, p' = { p with roots := a, tossCommits := b, checkCommits := c, link := .echoed } := by
  unfold Pool.echo at h
  split at h
  · simp only [ex_bind] at h
    obtain ⟨_, -, _, -, h⟩ := h
    cases h
    exact ⟨‹_›, _, _, _, rfl⟩
  · cases h
theorem tossed_inv (h : (p.tossed O Γ msg).run = some (.ok (out, p'))) : p.link = .echoed ∧
    ∃ t, p' = { p with link := .tossed t } := by
  unfold Pool.tossed at h
  split at h
  · simp only [run_bind, run_pure] at h
    obtain ⟨_, -, _, -, h⟩ := h
    cases h
    exact ⟨‹_›, _, rfl⟩
  · exact (run_throw h).elim
theorem openLinks_inv (h : p.openLinks msg = .ok (out, p')) : (∃ t, p.link = .tossed t) ∧
    ∃ t, p' = { p with link := .opened t } := by
  unfold Pool.openLinks at h
  split at h
  · simp only [ex_bind] at h
    obtain ⟨_, -, h⟩ := h
    cases h
    exact ⟨⟨_, ‹_›⟩, _, rfl⟩
  · cases h
theorem check_inv (h : (p.check O κ msg seed).run = some (.ok (out, p'))) : (∃ t, p.link = .opened t) ∧
    ∃ t a b c, p' = { p with link := .committed t a b c } := by
  unfold Pool.check at h
  split at h
  · simp only [run_bind, run_pure] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    cases h
    exact ⟨⟨_, ‹_›⟩, _, _, _, _, rfl⟩
  · exact (run_throw h).elim
theorem settle_inv (h : p.settle msg = .ok (out, p')) : (∃ t a b c, p.link = .committed t a b c) ∧
    ∃ t a, p' = { p with link := .settling t a } := by
  unfold Pool.settle at h
  split at h
  · simp only [ex_bind] at h
    obtain ⟨_, -, _, -, h⟩ := h
    cases h
    exact ⟨⟨_, _, _, _, ‹_›⟩, _, _, rfl⟩
  · cases h
theorem opened_inv {x} (h : p.opened O msg = .ok x) : ∃ t a, p.link = .settling t a := by
  unfold Pool.opened at h
  split at h
  · exact ⟨_, _, ‹_›⟩
  · cases h
theorem retire_inv {b u} (h : p.retire Γ b = .ok (u, p')) : b < p.blocks ∧ p.toss.isSome ∧ p' = (p.put b .used).wipe Γ b := by
  unfold Pool.retire at h
  simp only [ex_bind, need_ok] at h
  obtain ⟨_, h1, h⟩ := h
  cases h
  exact ⟨h1.1, h1.2, rfl⟩

/-- The fold of Commit. -/
def drawFold (O : Outside) (Γ : Setting) (κ : Key) (p : Pool) (t : Toss) (f : Flow) (b n : ℕ) :
    Option (List (Latent × Nonce) × ℕ) :=
  (List.range n).foldlM (fun (drawn, i) k =>
    (p.attempt O κ t.seed f (b * Γ.perBlock + k) i).map fun (x, i) => (drawn ++ [x], i)) ([], 32)
theorem commit_inv (h : (p.commit O Γ κ msg seed).run = some (.ok (out, p'))) :
    let b := blockIn msg
    let f := stream O.H "glaze/commit" [seed, p.id, two κ.id, two b]
    b < p.blocks ∧ p.state[b]! = .fresh ∧ ∃ t ∈ p.toss, ∃ drawn j cm, drawFold O Γ κ p t f b Γ.perBlock = some (drawn, j) ∧
      cm.length = 64 ∧ out = cm ++ (List.range Γ.perBlock).flatMap (fun k => pack Γ.bits <|
        List.zipWith (fun c r => (c + r) % 2 ^ Γ.bits) drawn[k]!.2.cells
          (cellPad O.H p.id κ.id b (read f 0 32) k Γ.cells Γ.bits)) ∧
      p' = p.put b (.committed drawn (read f 0 32) cm) := by
  unfold Pool.commit at h
  simp only [run_bind, run_except', Option.some.injEq] at h
  obtain ⟨⟨id, b⟩, h1, _, h2, h⟩ := h
  obtain ⟨s, h1⟩ := head_ok (f := fun id b => pure (id, b)) (all_ok h1)
  cases h1
  obtain ⟨e, hb⟩ := need_ok.1 h2
  dsimp only at h e hb
  split at h
  · simp only [run_bind, run_except', Option.some.injEq, run_option, run_pure, orElse_ok] at h
    obtain ⟨t, ht, ⟨drawn, j⟩, hd, h⟩ := h
    cases h
    rw [e] at hd ⊢
    exact ⟨hb, ‹_›, t, ht, drawn, j, _, hd, by simp [padCommit, digest, Mldsa.read], rfl, rfl⟩
  · exact (run_throw h).elim
theorem reveal_inv {M} (h : p.reveal O Γ msg M = .ok (out, p')) :
    let b := blockIn msg
    b < p.blocks ∧ ∃ t ∈ p.toss, ∃ drawn cm cms sums, p.state[b]! = .committed drawn out cm ∧
      let mu := read (O.shake (Γ.tr ++ [0, 0] ++ M)) 0 64
      p' = p.put b (.bound drawn ⟨digest O.H "glaze/content" ([p.id, t.seed, two b] ++ p.set.map two ++ [mu] ++ cms ++ [sums]),
        mu, sums, cms, [], []⟩) := by
  unfold Pool.reveal at h
  simp only [ex_bind, need_ok, orElse_ok] at h
  obtain ⟨⟨id, b, M', cms, sums⟩, h1, _, h2, _, h3, t, ht, h⟩ := h
  obtain ⟨s, h1⟩ := head_ok (f := fun id b => do
    pure (id, b, ← Parse.string, ← Parse.many 64 p.set.length, ← Parse.take (Γ.perBlock * (Γ.cells * Γ.bits / 8)))) (all_ok h1)
  simp only [parse_bind] at h1
  obtain ⟨_, _, -, _, _, -, _, _, -, h1⟩ := h1
  cases h1
  obtain ⟨e, hb⟩ := need_ok.1 h2
  dsimp only at h h3 e hb
  subst h3
  split at h
  · simp only [ex_bind] at h
    obtain ⟨_, -, h⟩ := h
    cases h
    rw [e]
    exact ⟨hb, t, ht, _, _, _, _, ‹_›, rfl⟩
  · cases h
/-- The fold of Score. -/
def scoreFold (O : Outside) (Γ : Setting) (κ : Key) (p : Pool) (picks : List (Option Pick)) (drawn : List (Latent × Nonce))
    (f : Flow) (b n : ℕ) : Run (List F × ℕ) :=
  (List.range n).foldlM (fun (scores, i) k =>
    match picks[k]! with
    | none => pure (scores ++ [0], i)
    | some pick => do
      let (o, i) ← Pool.sentScore O Γ κ pick.c drawn[k]!.1 p.coins[b * Γ.perBlock + k]!.e f i
      pure (scores ++ [o], i)) ([], 0)
theorem score_inv (h : (p.score O Γ κ msg seed).run = some (.ok (out, p'))) :
    let b := blockIn msg
    b < p.blocks ∧ ∃ drawn bd seeds cells scores j, p.state[b]! = .bound drawn bd ∧ bd.picks = [] ∧
      p.opens ((List.range p.set.length).map fun l => padCommit O.H p.id p.set[l]! b seeds[l]!) bd.cms = .ok () ∧
      openSums O.H Γ p.id p.set b bd.sums seeds = some cells ∧
      let picks := cells.map fun x => O.steer bd.mu x p.set.length
      (scoreFold O Γ κ p picks drawn (stream O.H "glaze/score" [seed, p.id, two κ.id, two b]) b Γ.perBlock).run =
        some (.ok (scores, j)) ∧
      p' = p.put b (.bound drawn { bd with picks, scores }) := by
  unfold Pool.score at h
  simp only [run_bind, run_except', Option.some.injEq] at h
  obtain ⟨⟨id, b, seeds⟩, h1, _, h2, h⟩ := h
  obtain ⟨s, h1⟩ := head_ok (f := fun id b => do pure (id, b, ← Parse.many 32 p.set.length)) (all_ok h1)
  simp only [parse_bind] at h1
  obtain ⟨_, _, -, h1⟩ := h1
  cases h1
  obtain ⟨e, hb⟩ := need_ok.1 h2
  dsimp only at h e hb
  split at h
  · simp only [run_bind, run_except', Option.some.injEq, run_pure, orElse_ok, need_ok] at h
    obtain ⟨_, h3, _, h4, cells, h5, ⟨scores, j⟩, h6, h⟩ := h
    cases h
    rw [e] at h4 h5 h6
    exact ⟨hb, _, _, _, cells, scores, j, ‹_›, h3, h4, h5, h6, rfl⟩
  · exact (run_throw h).elim
theorem called_inv {b k sent drawn bd} (h : p.called Γ msg = .ok (b, k, sent, drawn, bd)) :
    b = blockIn msg ∧ b < p.blocks ∧ k < Γ.perBlock ∧ p.state[b]! = .bound drawn bd ∧ bd.picks ≠ [] := by
  unfold Pool.called at h
  simp only [ex_bind, need_ok] at h
  obtain ⟨⟨id, b', k', sent'⟩, h1, _, h2, _, h3, h⟩ := h
  obtain ⟨s, h1⟩ := head_ok (f := fun id b => do pure (id, b, ← Parse.num 2, ← Parse.elements p.set.length)) (all_ok h1)
  simp only [parse_bind] at h1
  obtain ⟨_, _, -, _, _, -, h1⟩ := h1
  cases h1
  obtain ⟨e, hb⟩ := need_ok.1 h2
  dsimp only at h h3 e hb
  split at h
  · simp only [ex_bind, need_ok] at h
    obtain ⟨_, h4, h⟩ := h
    cases h
    exact ⟨rfl, hb, h3, ‹_›, h4⟩
  · cases h
theorem openLeaf_inv {b k rho bd sent links} (h : (p.openLeaf O Γ κ b k rho bd sent seed).run = some (.ok (out, links))) :
    (∃ pick, bd.picks[k]! = some pick) ∧ sent[p.place]! = bd.scores[k]! ∧
      ∃ t ∈ p.toss, links = p.coins[b * Γ.perBlock + k]!.link t.lambda := by
  unfold Pool.openLeaf at h
  simp only [run_bind, run_except', Option.some.injEq, run_pure, orElse_ok, need_ok] at h
  obtain ⟨pick, h1, _, h2, t, ht, _, -, _, -, _, -, h⟩ := h
  cases h
  exact ⟨⟨pick, h1⟩, h2.1, t, ht, rfl⟩
theorem release_inv {b k y links bd sent rest} (h : (p.release O Γ κ b k y links bd sent rest).run = some (.ok out)) :
    ∃ rs t pick, p.replies.all rest = .ok rs ∧ p.toss = some t ∧ bd.picks[k]! = some pick := by
  unfold Pool.release at h
  simp only [run_bind, run_except', Option.some.injEq, orElse_ok] at h
  obtain ⟨rs, h1, t, h2, pick, h3, -⟩ := h
  exact ⟨rs, t, pick, h1, h2, h3⟩
theorem admit_inv {s : Signer} {id set blocks coins} (h : admit O Γ κ s msg = .ok (id, set, blocks, coins)) :
    ∃ c ∈ s.coins, coins = c.shares ∧ id = c.pool ∧ set = c.set ∧ c.party = κ.id ∧ id = msg.take 32 ∧ s.last ≠ some id := by
  unfold admit at h
  simp only [ex_bind, need_ok, orElse_ok] at h
  obtain ⟨⟨_, _, _⟩, h0, _, -, _, -, _, -, _, -, _, -, c, hc, _, h2, _, h1, h⟩ := h
  cases h
  have h0 := all_ok h0
  simp only [parse_bind] at h0
  obtain ⟨_, _, a, _, _, -, _, _, -, _, _, -, _, _, -, h0⟩ := h0
  cases h0
  exact ⟨c, hc, rfl, h1.1.symm, h1.2.1.symm, h2.1, (take_ok.1 a).2.1, h1.2.2.2.2⟩
theorem make_inv {id set place blocks coins} (h : (Pool.make O Γ κ id set place blocks coins seed).run = some (.ok p)) :
    p.id = id ∧ p.set = set ∧ p.blocks = blocks ∧ p.coins = coins ∧ p.link = .started ∧ p.state = .replicate blocks .fresh ∧
      p.place = place ∧ p.toss = none := by
  unfold Pool.make at h
  simp only [run_bind, run_pure] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Refine.Glaze.History
