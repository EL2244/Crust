import Refine.GlazeJoined.Statement.Rules
import Refine.Glaze.Proof.Pack
/-! # What one step of a pool does, read off the text -/
noncomputable section
namespace Refine.GlazeJoined.Rules
open Rust Classical
open Common (Bytes)
open Fips204 (R)
open Glaze (F Four Hash digest two pack four)
open Glaze.Steering (challenge Admits)

/-! ## Runs that end well -/
section
variable {α β σ : Type}
theorem bind_ok {x : Run α} {f : α → Run β} {v} : (x >>= f).run = some (.ok v) ↔ ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok v) := by
  show ExceptT.bind x f = _ ↔ _
  unfold ExceptT.bind ExceptT.mk ExceptT.run ExceptT.bindCont
  rcases x with _ | e | a <;> simp
  exact fun h => nomatch h
theorem sure_ok {x : Except Abort α} {a} : (liftM x : Run α).run = some (.ok a) ↔ x = .ok a := by
  show some x = _ ↔ _; simp
theorem draw_ok {x : Option α} {a} : (liftM x : Run α).run = some (.ok a) ↔ x = some a := by
  show Option.map Except.ok x = _ ↔ _
  cases x <;> simp
theorem pure_ok {a b : α} : (pure a : Run α).run = some (.ok b) ↔ a = b := by
  show some (Except.ok a) = _ ↔ _; simp
theorem throw_ok {e : Abort} {b : α} : (throw e : Run α).run = some (.ok b) ↔ False := by
  show some (Except.error e) = _ ↔ _; simp
theorem map_ok {x : Run α} {f : α → β} {v} : (f <$> x).run = some (.ok v) ↔ ∃ a, x.run = some (.ok a) ∧ f a = v := by
  rw [← bind_pure_comp, bind_ok]; simp only [pure_ok]
theorem need_ok {p : Prop} {e u} : need p e = .ok u ↔ p := by unfold need; split_ifs <;> simp [*]
theorem orElse_ok {x : Option α} {e a} : orElse x e = .ok a ↔ x = some a := by cases x <;> simp [orElse]
theorem test_ok {x : Except Abort α} {f : α → Except Abort β} {v} : x >>= f = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [Bind.bind, Except.bind]
theorem keep_ok {s : σ} {x : Run (Bytes × σ)} {r s'} : keep s x = some (.ok r, s') ↔ x.run = some (.ok (r, s')) := by
  unfold keep; rcases x.run with _ | e | ⟨a, b⟩ <;> simp
theorem keep_error {s : σ} {x : Run (Bytes × σ)} {e s'} (h : keep s x = some (.error e, s')) : s' = s := by
  unfold keep at h; rcases hx : x.run with _ | e | ⟨a, b⟩ <;> rw [hx] at h <;> simp at h; exact h.2.symm
theorem after_cases {s : σ} {x : Except Abort α} {f : α → Step σ} {r s'} (h : after s x f = some (r, s')) :
    (∃ e, x = .error e ∧ r = .error e ∧ s' = s) ∨ ∃ a, x = .ok a ∧ f a = some (r, s') := by
  cases x with
  | ok a => exact .inr ⟨a, rfl, h⟩
  | error e => obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj h); exact .inl ⟨e, rfl, a.symm, b.symm⟩
/-- A fold that adds one value in each turn gives n values, each from some turn. -/
theorem grows {M : Type → Type} [Monad M] [LawfulMonad M] (Ok : ∀ {γ : Type}, M γ → γ → Prop)
    (hb : ∀ {γ δ : Type} (x : M γ) (f : γ → M δ) v, Ok (x >>= f) v → ∃ a, Ok x a ∧ Ok (f a) v) (hp : ∀ {γ : Type} (a b : γ), Ok (pure a) b → a = b)
    (body : List α × ℕ → ℕ → M (List α × ℕ)) (P : α → Prop) (h : ∀ s k t, Ok (body s k) t → ∃ x, P x ∧ t.1 = s.1 ++ [x]) (n i : ℕ) (t : List α × ℕ)
    (e : Ok ((List.range n).foldlM body ([], i)) t) : t.1.length = n ∧ ∀ x ∈ t.1, P x := by
  induction n generalizing t with
  | zero => obtain rfl := hp _ _ e; simp
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append] at e
    obtain ⟨a, e1, e2⟩ := hb _ _ _ e
    rw [List.foldlM_cons] at e2
    obtain ⟨b, e4, e3⟩ := hb (body a n) (fun s => List.foldlM body s []) _ e2
    obtain rfl := hp _ _ e3
    obtain ⟨x, hx, q⟩ := h _ _ _ e4
    obtain ⟨l, all⟩ := ih a e1
    rw [q]
    exact ⟨by simp [l], fun y hy => (List.mem_append.1 hy).elim (all y) fun m => List.mem_singleton.1 m ▸ hx⟩
theorem each_ok {l : List α} {f : α → Run Unit} (h : (l.forM f).run = some (.ok ())) : ∀ x ∈ l, (f x).run = some (.ok ()) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨_, h1, h2⟩ := bind_ok.1 (show (f a >>= fun _ => l.forM f).run = _ from h)
    exact List.forall_mem_cons.2 ⟨h1, ih h2⟩
end

variable {H : Hash} {Γ : Setting} {κ : Key} {p p' : Pool} {m u : Bytes}
theorem block_ok {b} (h : p.block m = .ok b) :
    12 ≤ m.length ∧ b = number ((m.drop 8).take 4) ∧ m.take 8 = p.ready.sid.take 8 ∧ b < p.state.length := by
  simp only [Pool.block, test_ok, need_ok, pure, Except.pure, Except.ok.injEq, exists_const] at h
  obtain ⟨a, ⟨c, d⟩, rfl⟩ := h
  exact ⟨a, rfl, c, d⟩
theorem blockOn_ok {b} (h : p.blockOn m u = .ok b) : p.block m = .ok b := by
  simp only [Pool.blockOn, test_ok] at h
  obtain ⟨_, _, h⟩ := h; exact h

/-- The values of one attempt come from the sampler of nonces. -/
def Sampled (Γ : Setting) (κ : Key) (x : Drawn × List ℕ) : Prop := ∃ z f i, ∃ y ∈ κ.nonce z f i, x.1.y = y.1.y.take Γ.l ∧ x.2 = y.1.cells
def padded (H : Hash) (Γ : Setting) (ctx seed : Bytes) (k : ℕ) (cells : List ℕ) : Bytes :=
  pack 11 (List.zipWith (fun c r => (c + r) % 2 ^ 11) cells (cellPad H ctx seed k Γ.cells))
theorem commit_ok {out} (h : p.commit H Γ κ m u = some (.ok out, p')) : ∃ b, p.block m = .ok b ∧ p.state[b]! = .fresh ∧
    ∃ (x : List (Drawn × List ℕ)) (seed : Bytes), x.length = Γ.per ∧ (∀ y ∈ x, Sampled Γ κ y) ∧ p' = p.put b (.committed (x.map (·.1)) seed) ∧
      out = padCommit H (p.ctx κ.id b) seed ++ x.zipIdx.flatMap fun (y, k) => padded H Γ (p.ctx κ.id b) seed k y.2 := by
  simp only [Pool.commit, keep_ok, bind_ok, sure_ok] at h
  obtain ⟨b, hb, _, _, h⟩ := h
  split at h
  · rename_i e
    simp only [bind_ok, draw_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨turn, -, ⟨x, i⟩, hx, rfl, rfl⟩ := h
    obtain ⟨l, all⟩ := grows (fun x a => x = some a) (fun x f v e => Option.bind_eq_some_iff.1 e) (fun a b e => Option.some.inj e) _ (Sampled Γ κ)
      (fun s k t e => by
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
        obtain ⟨a, -, y, hy, rfl⟩ := e
        exact ⟨_, ⟨_, _, _, y, hy, rfl, rfl⟩, rfl⟩) _ _ _ hx
    exact ⟨b, blockOn_ok hb, e, x, _, l, all, rfl, rfl⟩
  · exact (throw_ok.1 h).elim
theorem reveal_ok {M out} (h : p.reveal H Γ m M = some (.ok out, p')) : ∃ b, p.block m = .ok b ∧ ∃ x, p.state[b]! = .committed x out ∧
    p' = p.put b (.bound x out ⟨m.drop 12, digest H "glaze-joined/content"
      [p.ready.last, p.ready.toss, le 4 b, p.ready.set.flatMap two, Γ.mu M, m.drop 12], Γ.mu M⟩) := by
  simp only [Pool.reveal, keep_ok, bind_ok, sure_ok] at h
  obtain ⟨b, hb, _, _, h⟩ := h
  split at h
  · rename_i x seed e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_ok.1 h)
    exact ⟨b, hb, x, e, rfl⟩
  · exact (throw_ok.1 h).elim
/-- The hashes in a request for Score. -/
def hashes (Γ : Setting) (m : Bytes) : List Bytes := (cut Γ.hb Γ.per (m.drop 12)).map (· ++ zeros (64 - Γ.hb))
theorem score_cases {r} (h : p.score H Γ κ m u = some (r, p')) : (∃ e, r = .error e ∧ e ≠ .nobody ∧ p' = p) ∨
    ∃ b, p.blockOn m u = .ok b ∧ ∃ x seed bd, p.state[b]! = .bound x seed bd ∧ ((∃ e, r = .error e ∧ p' = p.spend Γ b) ∨
      ∃ sc : List F, sc.length = Γ.per ∧ r = .ok (packF sc) ∧ p' = p.put b (.scored (x.map fun y => { y with latent := ⟨0, 0, []⟩ }) seed bd
        ⟨hashes Γ m, (hashes Γ m).map fun ct => decide (Admits Γ.S (challenge Γ.S ct)), sc⟩)) := by
  rcases after_cases h with ⟨e, he, rfl, rfl⟩ | ⟨⟨b, x, seed, bd⟩, ht, h⟩
  · refine .inl ⟨e, rfl, ?_, rfl⟩
    rintro rfl
    simp only [Pool.blockOn, Pool.block, need, Bind.bind, Except.bind, pure, Except.pure] at he
    split_ifs at he <;> simp only [reduceCtorEq, Except.error.injEq] at he
    split at he <;> simp [throw, throwThe, MonadExceptOf.throw] at he
  · simp only [test_ok] at ht
    obtain ⟨b', hb, _, _, ht⟩ := ht
    split at ht
    · rename_i x' seed' bd' e
      obtain ⟨rfl, rfl, rfl, rfl⟩ : b' = b ∧ x' = x ∧ seed' = seed ∧ bd' = bd := by simpa [pure, Except.pure] using ht
      refine .inr ⟨_, hb, _, _, _, e, ?_⟩
      rcases r with e | out
      · exact .inl ⟨e, rfl, keep_error h⟩
      · simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at h
        obtain ⟨⟨sc, i⟩, hx, rfl, rfl⟩ := h
        refine .inr ⟨sc, (grows (fun x a => ExceptT.run x = some (.ok a)) (fun x f v e => bind_ok.1 e) (fun a b e => pure_ok.1 e) _ (fun _ => True)
          (fun s k t e => ?_) _ _ _ hx).1, rfl, rfl⟩
        split_ifs at e
        · obtain ⟨a, -, rfl⟩ := map_ok.1 e; exact ⟨_, trivial, rfl⟩
        · obtain rfl := pure_ok.1 e; exact ⟨_, trivial, rfl⟩
    · cases ht
theorem prove_cases {r} (h : p.prove H Γ κ m u = some (r, p')) :
    (∃ e, r = .error e ∧ p' = p ∧ ¬ ∃ b, p.blockOn m u = .ok b ∧ (∃ c ∈ Pool.readCall Γ m, c.1 < Γ.per) ∧ ∃ x y z w, p.state[b]! = .scored x y z w) ∨
    ∃ b, p.blockOn m u = .ok b ∧ ∃ k sum path seeds scores, Pool.readCall Γ m = some (k, sum, path, seeds, scores) ∧ k < Γ.per ∧
      ∃ x seed bd sc, p.state[b]! = .scored x seed bd sc ∧ ((∃ e, r = .error e ∧ p' = p.spend Γ b) ∨ ∃ out, r = .ok out ∧
        let each := cut Γ.secret p.ready.set.length seeds
        (bound H ((p.ready.set.zip each).map fun (i, s) => padCommit H (p.ctx i b) s) (climb (sumNode H) (sumLeaf H p.ready.sid b k sum) k path) = bd.digest ∧
          each[p.place]! = seed ∧ sc.live[k]! ∧ scores[p.place]! = sc.scores[k]! ∧ InWindow Γ scores) ∧
        (∃ cells ∈ openSum H Γ.cells Γ.secret p.ready.sid p.ready.set b k sum seeds, ∃ y ∈ steer Γ.S Γ.file bd.mu cells Γ.signers, y.ct = sc.cts[k]!) ∧
        p' = (p.spend Γ b).put b (.proved ⟨x[k]!.y, bd.content, k, sc.cts[k]!, scores, seeds⟩)) := by
  rcases after_cases h with ⟨e, he, rfl, rfl⟩ | ⟨⟨b, ⟨k, sum, path, seeds, scores⟩, x, seed, bd, sc⟩, ht, h⟩
  · refine .inl ⟨e, rfl, rfl, ?_⟩
    rintro ⟨b, hb, ⟨c, hc, lt⟩, x, y, z, w, hs⟩
    rw [hb, show Pool.readCall Γ m = some c from hc] at he
    simp [Bind.bind, Except.bind, orElse, need, lt, hs, pure, Except.pure] at he
  · simp only [test_ok, orElse_ok, need_ok] at ht
    obtain ⟨b', hb, c, hc, _, lt, ht⟩ := ht
    split at ht
    · rename_i x' seed' bd' sc' e
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : b' = b ∧ c = (k, sum, path, seeds, scores) ∧ x' = x ∧ seed' = seed ∧ bd' = bd ∧ sc' = sc := by
        simpa [pure, Except.pure] using ht
      refine .inr ⟨_, hb, _, _, _, _, _, hc, lt, _, _, _, _, e, ?_⟩
      rcases r with e | out
      · exact .inl ⟨e, rfl, keep_error h⟩
      · simp only [keep_ok, bind_ok, pure_ok, sure_ok, need_ok, orElse_ok, Prod.mk.injEq] at h
        obtain ⟨_, h1, cells, h2, _, h3, _, -, _, -, _, -, -, rfl⟩ := h
        exact .inr ⟨out, rfl, h1, ⟨cells, h2, h3⟩, rfl⟩
    · cases ht
theorem answer_cases {r} (h : p.answer H Γ κ m = some (r, p')) :
    (∃ e, r = .error e ∧ p' = p ∧ ¬ ∃ b, p.block m = .ok b ∧ ∃ c, p.state[b]! = .proved c) ∨
    ∃ b, p.block m = .ok b ∧ ∃ c, p.state[b]! = .proved c ∧ p' = p.put b .spent ∧ ∀ out, r = .ok out →
      let n := p.ready.set.length; let g := (b * Γ.per + c.attempt) / 4; let sent := (m.drop 12).take (22 * n); let places := verified p.place n Γ.T
      ∃ links ∈ (cut 22 n sent).mapM fun x => (unpackF 4 x).map four, ∃ replies ∈ Pool.framed places.length (m.drop (12 + 22 * n)),
        links[p.place]! = p.ready.own[g]! ∧ links.sum = p.ready.links[g]! ∧
        (∀ x ∈ places.zip replies, (p.holds H Γ b c x.1 links[x.1]! x.2).run = some (.ok ())) ∧
        out = Pool.respond H Γ κ (digest H "glaze-joined/label" [c.content, two c.attempt, packF c.scores, sent]) (challenge Γ.S c.ct) c.y := by
  rcases after_cases h with ⟨e, he, rfl, rfl⟩ | ⟨⟨b, c⟩, ht, h⟩
  · refine .inl ⟨e, rfl, rfl, ?_⟩
    rintro ⟨b, hb, c, hs⟩
    rw [hb] at he
    simp [Bind.bind, Except.bind, hs, pure, Except.pure] at he
  · simp only [test_ok] at ht
    obtain ⟨b', hb, ht⟩ := ht
    split at ht
    · rename_i c' e
      obtain ⟨rfl, rfl⟩ : b' = b ∧ c' = c := by simpa [pure, Except.pure] using ht
      refine .inr ⟨_, hb, _, e, ?_⟩
      rcases r with e | out
      · exact ⟨keep_error h, nofun⟩
      · simp only [keep_ok, bind_ok, pure_ok, sure_ok, need_ok, orElse_ok, Prod.mk.injEq] at h
        obtain ⟨_, -, links, h1, replies, h2, _, h3, _, h4, _, h5, rfl, rfl⟩ := h
        refine ⟨rfl, fun _ e => ?_⟩
        obtain rfl := Except.ok.inj e
        exact ⟨links, h1, replies, h2, h3, h4, fun x hx => each_ok h5 x hx, rfl⟩
    · cases ht

end Refine.GlazeJoined.Rules
