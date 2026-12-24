import Refine.Glaze.Proof.History.Inverse
import Refine.Glaze.Proof.History.Requests
/-! # The kinds of turns, and histories of the specification -/
noncomputable section
namespace Refine.Glaze.History
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

variable {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges}

/-- How far the pool has come. -/
def stage : Link → ℕ
  | .started => 1 | .echoed => 2 | .tossed _ => 3 | .opened _ => 4 | .committed .. => 5 | .settling .. => 6 | .ready => 7

/-- The six steps between Pool1 and a ready pool. -/
inductive Early (O : Outside) (Γ : Setting) (κ : Key) (p : Pool) : Call → Bytes → Pool → Prop
  | echo {m out p'} : p.echo m = .ok (out, p') → Early O Γ κ p (.echo m) out p'
  | toss {m out p'} : (p.tossed O Γ m).run = some (.ok (out, p')) → Early O Γ κ p (.toss m) out p'
  | link {m out p'} : p.openLinks m = .ok (out, p') → Early O Γ κ p (.link m) out p'
  | check {m s out p'} : (p.check O κ m s).run = some (.ok (out, p')) → Early O Γ κ p (.check m s) out p'
  | settle {m out p'} : p.settle m = .ok (out, p') → Early O Γ κ p (.settle m) out p'
  | ready {m t} : p.opened O m = .ok (t, 0) → Early O Γ κ p (.ready m) [] { p with link := .ready, toss := some t }

/-- What one step can do. -/
inductive Turn (O : Outside) (Γ : Setting) (κ : Key) (σ : Signer) : Call → Except Abort Bytes → Signer → Prop
  | same {c e} : ¬ Coined (c, .error e) → Turn O Γ κ σ c (.error e) σ
  | coins {c} : Turn O Γ κ σ (.takeCoins c) (.ok []) { σ with coins := some c }
  | spent {m s e} : Turn O Γ κ σ (.start m s) (.error e) { σ with coins := none }
  | start {m s out c p l} : σ.coins = some c → p.coins = c.shares → p.id = c.pool → p.set = c.set → p.link = .started →
      p.state = .replicate p.blocks .fresh →
      (Pool.make O Γ κ p.id p.set p.place p.blocks c.shares s).run = some (.ok p) →
      out = root p.tree ++ p.tossCommit ++ p.checkCommit → c.party = κ.id → p.id = m.take 32 → σ.last ≠ some p.id →
      l = some p.id → p.toss = none → m = p.id ++ two p.set.length ++ (p.set.map two).flatten ++ two p.blocks →
      p.Seated Γ κ → Turn O Γ κ σ (.start m s) (.ok out) ⟨none, some p, l⟩
  | early {c out p p'} : σ.pool = some p → served (c, .ok out) = some (stage p.link + 1, 0) → ¬ Started (c, .ok out) →
      ¬ Coined (c, .ok out) → stage p.link ≤ 6 → stage p'.link = stage p.link + 1 → p'.blocks = p.blocks → p'.coins = p.coins →
      p'.state = p.state → Early O Γ κ p c out p' → Turn O Γ κ σ c (.ok out) { σ with pool := some p' }
  | ended {m e} : Turn O Γ κ σ (.ready m) (.error e) { σ with pool := none }
  | retire {b p} : σ.pool = some p → b < p.blocks → p.toss.isSome →
      Turn O Γ κ σ (.retire b) (.ok []) { σ with pool := some ((p.put b .used).wipe Γ b) }
  | commit {m s out p p'} : σ.pool = some p → (p.commit O Γ κ m s).run = some (.ok (out, p')) →
      Turn O Γ κ σ (.commit m s) (.ok out) { σ with pool := some p' }
  | reveal {m M out p p'} : σ.pool = some p → p.reveal O Γ m M = .ok (out, p') →
      Turn O Γ κ σ (.reveal m M) (.ok out) { σ with pool := some p' }
  | score {m s out p p'} : σ.pool = some p → (p.score O Γ κ m s).run = some (.ok (out, p')) →
      Turn O Γ κ σ (.score m s) (.ok out) { σ with pool := some p' }
  | prove {m s out p b k sent drawn bd links} : σ.pool = some p → p.called Γ m = .ok (b, k, sent, drawn, bd) →
      (p.openLeaf O Γ κ b k drawn[k]!.1.rho bd sent s).run = some (.ok (out, links)) →
      Turn O Γ κ σ (.prove m s) (.ok out) { σ with pool := some ((p.wipe Γ b).put b (.proved drawn[k]!.2.y links bd k sent)) }
  | unproved {m s e p b} : σ.pool = some p → b < p.blocks → p.state[b]! ≠ .fresh →
      Turn O Γ κ σ (.prove m s) (.error e) { σ with pool := some ((p.put b .used).wipe Γ b) }
  | answer {m r p y links bd k sent} : σ.pool = some p → blockIn m < p.blocks →
      p.state[blockIn m]! = .proved y links bd k sent →
      (p.release O Γ κ (blockIn m) k y links bd sent (m.drop 34)).run = some r →
      Turn O Γ κ σ (.answer m) r { σ with pool := some (p.put (blockIn m) .used) }

theorem onPool_inv {σ σ' : Signer} {f r} (h : σ.onPool f = some (r, σ')) : (∃ e, r = .error e ∧ σ' = σ) ∨
    ∃ p p', σ.pool = some p ∧ f p = some (r, p') ∧ σ' = { σ with pool := some p' } := by
  unfold Signer.onPool at h
  split at h
  · cases h; exact .inl ⟨_, rfl, rfl⟩
  · obtain ⟨⟨r', p'⟩, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact .inr ⟨_, _, ‹_›, e, rfl⟩
theorem same_pool {σ : Signer} {p} (h : σ.pool = some p) : { σ with pool := some p } = σ := by rw [← h]
/-- A step of the pool that keeps the state on a refusal. -/
theorem kept {σ σ' : Signer} {f : Pool → Run (Bytes × Pool)} {r} (h : σ.onPool (fun p => Run.keep p (f p)) = some (r, σ')) :
    (∃ e, r = .error e ∧ σ' = σ) ∨
    ∃ p p' out, σ.pool = some p ∧ (f p).run = some (.ok (out, p')) ∧ r = .ok out ∧ σ' = { σ with pool := some p' } := by
  rcases onPool_inv h with h | ⟨p, p', hp, e, rfl⟩
  · exact .inl h
  · rcases keep_inv e with ⟨a, rfl, rfl⟩ | ⟨out, rfl, z⟩
    · exact .inl ⟨a, rfl, same_pool hp⟩
    · exact .inr ⟨p, p', out, hp, z, rfl, rfl⟩

theorem turn {σ σ' : Signer} {c r} (h : σ.step O Γ κ c = some (r, σ')) : Turn O Γ κ σ c r σ' := by
  cases c with
  | takeCoins c => cases h; exact .coins
  | retire b =>
    rcases kept h with ⟨e, rfl, rfl⟩ | ⟨p, p', out, hp, e, rfl, rfl⟩
    · exact .same id
    · rw [run_except', Option.some.injEq] at e
      rcases hr : p.retire Γ b with _ | ⟨u, p''⟩ <;> rw [hr] at e <;> cases e
      obtain ⟨h1, h2, rfl⟩ := retire_inv hr
      exact .retire hp h1 h2
  | start m s =>
    simp only [Signer.step, Signer.start] at h
    split at h
    · cases h; exact .same id
    · rename_i id set blocks coins ha
      obtain ⟨c, hc, rfl, rfl, rfl, a1, a2, a3⟩ := admit_inv ha
      rcases keep_inv h with ⟨e, rfl, rfl⟩ | ⟨out, rfl, e⟩
      · exact .spent
      · simp only [run_bind, run_pure] at e
        obtain ⟨p, e, e'⟩ := e
        cases e'
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := make_inv e
        exact .start hc h4 h1 h2 h5 (h3 ▸ h6) (by rw [h1, h2, h3, h7]; exact e) rfl a1 (h1.trans a2) (h1 ▸ a3) (by rw [h1]) h8
          (by rw [h1, h2, h3]; exact admit_request ha) (by
            obtain ⟨b1, -, -, -, b2, -, b3, -, b4, -⟩ := admit_ok ha
            have lt := List.idxOf_lt_length_iff.2 b4
            unfold Pool.Seated
            rw [h2, h7]
            exact ⟨b3, b1, b2, lt, by rw [getElem!_pos c.set _ lt, List.getElem_idxOf]⟩)
  | echo m =>
    rcases kept h with ⟨e, rfl, rfl⟩ | ⟨p, p', out, hp, e, rfl, rfl⟩
    · exact .same id
    · rw [run_except', Option.some.injEq] at e
      obtain ⟨h1, _, _, _, rfl⟩ := echo_inv e
      exact .early hp (by rw [h1]; rfl) id id (by simp [h1, stage]) (by simp [h1, stage]) rfl rfl rfl (.echo e)
  | toss m =>
    rcases kept h with ⟨e, rfl, rfl⟩ | ⟨p, p', out, hp, e, rfl, rfl⟩
    · exact .same id
    · obtain ⟨h1, _, rfl⟩ := tossed_inv e
      exact .early hp (by rw [h1]; rfl) id id (by simp [h1, stage]) (by simp [h1, stage]) rfl rfl rfl (.toss e)
  | link m =>
    rcases kept h with ⟨e, rfl, rfl⟩ | ⟨p, p', out, hp, e, rfl, rfl⟩
    · exact .same id
    · rw [run_except', Option.some.injEq] at e
      obtain ⟨⟨_, h1⟩, _, rfl⟩ := openLinks_inv e
      exact .early hp (by rw [h1]; rfl) id id (by simp [h1, stage]) (by simp [h1, stage]) rfl rfl rfl (.link e)
  | check m s =>
    rcases kept h with ⟨e, rfl, rfl⟩ | ⟨p, p', out, hp, e, rfl, rfl⟩
    · exact .same id
    · obtain ⟨⟨_, h1⟩, _, _, _, _, rfl⟩ := check_inv e
      exact .early hp (by rw [h1]; rfl) id id (by simp [h1, stage]) (by simp [h1, stage]) rfl rfl rfl (.check e)
  | settle m =>
    rcases kept h with ⟨e, rfl, rfl⟩ | ⟨p, p', out, hp, e, rfl, rfl⟩
    · exact .same id
    · rw [run_except', Option.some.injEq] at e
      obtain ⟨⟨_, _, _, _, h1⟩, _, _, rfl⟩ := settle_inv e
      exact .early hp (by rw [h1]; rfl) id id (by simp [h1, stage]) (by simp [h1, stage]) rfl rfl rfl (.settle e)
  | ready m =>
    simp only [Signer.step, Signer.ready, Option.some.injEq] at h
    split at h
    · cases h; exact .same id
    · rename_i p hp
      split at h
      · cases h; exact .same id
      · rename_i t sum e
        obtain ⟨_, _, h1⟩ := opened_inv e
        split at h <;> cases h
        · rename_i z
          exact .early hp (by rw [h1]; rfl) id id (by simp [h1, stage]) (by simp [h1, stage]) rfl rfl rfl (.ready (z ▸ e))
        · exact .ended
  | commit m s =>
    rcases kept h with ⟨e, rfl, rfl⟩ | ⟨p, p', out, hp, e, rfl, rfl⟩
    · exact .same id
    · exact .commit hp e
  | reveal m M =>
    rcases kept h with ⟨e, rfl, rfl⟩ | ⟨p, p', out, hp, e, rfl, rfl⟩
    · exact .same id
    · rw [run_except', Option.some.injEq] at e
      exact .reveal hp e
  | score m s =>
    rcases kept h with ⟨e, rfl, rfl⟩ | ⟨p, p', out, hp, e, rfl, rfl⟩
    · exact .same id
    · exact .score hp e
  | prove m s =>
    rcases onPool_inv h with ⟨e, rfl, rfl⟩ | ⟨p, p', hp, e, rfl⟩
    · exact .same id
    · unfold Pool.prove at e
      split at e
      · cases e; rw [same_pool hp]; exact .same id
      · rename_i b k sent drawn bd hc
        rcases keep_inv e with ⟨a, rfl, rfl⟩ | ⟨out, rfl, z⟩
        · exact .unproved hp (called_inv hc).2.1 (by rw [(called_inv hc).2.2.2.1]; nofun)
        · simp only [run_bind, run_pure] at z
          obtain ⟨⟨out', links⟩, z1, z2⟩ := z
          cases z2
          exact .prove hp hc z1
  | answer m =>
    rcases onPool_inv h with ⟨e, rfl, rfl⟩ | ⟨p, p', hp, e, rfl⟩
    · exact .same id
    · unfold Pool.answer at e
      split at e
      · cases e; rw [same_pool hp]; exact .same id
      · dsimp only at e
        split at e
        · rename_i hb
          split at e
          · obtain ⟨r', z1, z2⟩ := Option.map_eq_some_iff.1 e
            cases z2
            exact .answer hp hb.2 ‹_› z1
          · cases e; rw [same_pool hp]; exact .same id
        · cases e; rw [same_pool hp]; exact .same id

/-- The states of the specification after a history. -/
inductive Moves (O : Outside) (Γ : Setting) (κ : Key) (ρ : Ranges) : List Event → Signer → Prop
  | new : Moves O Γ κ ρ [] ⟨none, none, none⟩
  | step {h σ c r σ'} : Moves O Γ κ ρ h σ → Good O Γ κ ρ σ → Turn O Γ κ σ c r σ' → Moves O Γ κ ρ (h ++ [(c, r)]) σ'

theorem Moves.before {h σ} (m : Moves O Γ κ ρ h σ) : ∀ a e b, h = a ++ e :: b →
    ∃ σ₀ σ₁, Moves O Γ κ ρ a σ₀ ∧ Good O Γ κ ρ σ₀ ∧ Turn O Γ κ σ₀ e.1 e.2 σ₁ ∧ (b = [] → σ₁ = σ) := by
  induction m with
  | new => intro a e b h; simp at h
  | @step h σ c r σ' m g t ih =>
    intro a e b eq
    rcases List.eq_nil_or_concat b with rfl | ⟨b', x, rfl⟩
    · obtain ⟨rfl, h2⟩ := List.append_inj' eq rfl
      cases h2
      exact ⟨σ, σ', m, g, t, fun _ => rfl⟩
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl, -⟩ := List.append_inj' eq rfl
      obtain ⟨σ₀, σ₁, h1, h2, h3, -⟩ := ih a e b' rfl
      exact ⟨σ₀, σ₁, h1, h2, h3, by simp⟩

/-! ## Facts on lists of blocks -/

theorem put_same (p : Pool) {b x} (h : b < p.state.length) : (p.put b x).state[b]! = x := by
  simp [Pool.put, h]
theorem put_other (p : Pool) {b b' x} (h : b ≠ b') : (p.put b x).state[b']! = p.state[b']! := by
  simp [Pool.put, List.getElem!_eq_getElem?_getD, h]
/-- A block that is not fresh lies in a pool whose check has passed. -/
theorem ready_of {p : Pool} (g : PoolGood O Γ κ ρ p) (h : p.toss.isSome) : p.link = .ready := by
  have := g.link
  cases hl : p.link <;> simp_all [LinkGood]
theorem toss_of {p : Pool} (g : PoolGood O Γ κ ρ p) {b} (hb : b < p.blocks) (h : p.state[b]! ≠ .fresh) : p.toss.isSome := by
  by_contra c
  have hb' : b < p.state.length := g.each.2.2 ▸ hb
  rw [getElem!_pos p.state b hb'] at h
  exact h (g.early (by simpa using c) _ (List.getElem_mem hb'))
theorem fresh_of {p : Pool} (g : PoolGood O Γ κ ρ p) (h : stage p.link ≤ 6) {b} (hb : b < p.blocks) : p.state[b]! = .fresh := by
  by_contra c
  rw [ready_of g (toss_of g hb c)] at h
  simp [stage] at h

/-- The coins that a signer holds were delivered last, and have started no pool. -/
theorem Moves.coins {h σ} (m : Moves O Γ κ ρ h σ) : ∀ c ∈ σ.coins, ∃ h₀ r h₂, h = h₀ ++ (.takeCoins c, r) :: h₂ ∧
    ∀ x ∈ h₂, ¬ Started x ∧ ¬ Coined x := by
  induction m with
  | new => simp
  | @step h σ c r σ' m g t ih =>
    have more (e : σ'.coins = σ.coins) (h1 : ¬ Started (c, r)) (h2 : ¬ Coined (c, r)) : ∀ x ∈ σ'.coins, ∃ h₀ r' h₂,
        h ++ [(c, r)] = h₀ ++ (.takeCoins x, r') :: h₂ ∧ ∀ x ∈ h₂, ¬ Started x ∧ ¬ Coined x := by
      intro x hx
      obtain ⟨h₀, r', h₂, rfl, hh⟩ := ih x (e ▸ hx)
      refine ⟨h₀, r', h₂ ++ [(c, r)], by simp, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact hh y hy
      · cases List.mem_singleton.1 hy; exact ⟨h1, h2⟩
    cases t with
    | same n => exact more rfl (by cases c <;> exact id) n
    | coins => rintro _ ⟨⟩; exact ⟨h, _, [], rfl, by simp⟩
    | spent => simp
    | start => simp
    | early _ _ h1 h2 => exact more rfl h1 h2
    | _ => exact more rfl id id

/-- The signer remembers the id of the last pool that started. -/
theorem Moves.last {h σ} (m : Moves O Γ κ ρ h σ) : σ.last = (h.filterMap poolIn).getLast? := by
  induction m with
  | new => rfl
  | @step h σ c r σ' m g t ih =>
    have more (e : σ'.last = σ.last) (n : poolIn (c, r) = none) : σ'.last = ((h ++ [(c, r)]).filterMap poolIn).getLast? := by
      simp [n, e, ih]
    cases t with
    | same => exact more rfl (by cases c <;> rfl)
    | start _ _ _ _ _ _ _ _ _ a _ b => simp [poolIn, b, a]
    | early _ _ _ _ _ _ _ _ _ a => exact more rfl (by cases a <;> rfl)
    | _ => exact more rfl rfl

end Refine.Glaze.History
