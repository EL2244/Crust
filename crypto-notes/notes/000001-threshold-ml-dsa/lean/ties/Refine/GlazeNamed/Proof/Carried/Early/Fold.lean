import Refine.GlazeNamed.Proof.Carried.Early.Base
import Refine.GlazeNamed.Proof.Carried.RoundBase
import Refine.GlazeNamed.Proof.Game.EarlyScore
import Refine.GlazeNamed.Proof.Game.Fair
import Glaze.Centred.Game.Proof.Premises.Rows
/-! # Folds of Score -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {s : Hosted Y} {t : Notes Y} {c : Config Y.S} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}

theorem draws_chain {α : Type} [Inhabited α] {d : ℕ → Option (α × ℕ)} {a : ℕ} : ∀ {n x j}, draws d n a = some (x, j) →
    ∃ pos : ℕ → ℕ, pos 0 = a ∧ pos n = j ∧ x.length = n ∧ ∀ m < n, d (pos m) = some (x[m]!, pos (m + 1))
  | 0, x, j, h => by cases h; exact ⟨fun _ => a, rfl, rfl, rfl, nofun⟩
  | n + 1, x, j, h => by
    rw [draws] at h
    obtain ⟨⟨y, k⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨z, l⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨pos, p0, p1, p2, p3⟩ := draws_chain h1
    refine ⟨update pos (n + 1) l, by rw [update_of_ne (by omega), p0], update_self .., by simp [p2], fun m hm => ?_⟩
    rw [update_of_ne (by omega)]
    rcases History.snoc_get (x := z) p2 hm with ⟨lt, e⟩ | ⟨rfl, e⟩ <;> rw [e]
    · rw [update_of_ne (by omega)]; exact p3 m lt
    · rw [update_self, p1]; exact h2
theorem ev₀_count {α : Type} (u : Streams.Supply (Γ := Y.G) Y.N) (os pair sent p k z pk w) : ∀ (n : ℕ) (x : Fin n → Code Y.G α) (v : Fin n → α)
    (cnt : ℕ → ℕ), (∀ j, ev₀ g i u os pair sent pk (x j) (w, cnt j) p k z = .pure ((((v j, w, cnt (j + 1)), p), k), z)) →
    ev₀ g i u os pair sent pk (Common.each n x) (w, cnt 0) p k z = .pure ((((v, w, cnt n), p), k), z)
  | 0, _, _, _, _ => congrArg (fun u => PMF.pure ((((u, w, _), p), k), z)) (Subsingleton.elim _ _)
  | n + 1, x, v, cnt, h => by
    have := ev₀_count u os pair sent p k z pk w n _ (fun j => v j.succ) (fun j => cnt (j + 1)) fun j => h j.succ
    rw [Common.each_succ, ev₀_bind, show ev₀ g i u os pair sent pk (x 0) (w, cnt 0) p k z = _ from h 0, PMF.pure_bind, ev₀_bind]
    refine (congrArg (PMF.bind · _) this).trans ((PMF.pure_bind _ _).trans ?_)
    exact congrArg (fun u => PMF.pure ((((u, w, cnt (n + 1)), p), k), z)) (Fin.cons_self_tail v)
section
variable (u : Streams.Supply (Γ := Y.G) Y.N) (os : Party Y.ρ → Option Opening) (pair : Party Y.ρ → B32)
  (sent : Party Y.ρ → Option Glaze.Game.Four) (p : Glaze.Game.Rounds Y.G) (k : Glaze.Game.Kept × Option Opening)
  (z : Ideal Y.G) (pk : Public) (w : (Vault Y.G × Y.Store) × ℕ)
theorem ev₀_members {α : Type} (S : Finset (Party Y.ρ)) (d : α) (x : Party Y.ρ → Code Y.G α) (v : Party Y.ρ → α)
    (h : ∀ j ∈ S, ev₀ g i u os pair sent pk (x j) w p k z = .pure ((((v j, w), p), k), z)) :
    ev₀ g i u os pair sent pk (forMembers (Γ := Y.G) S d x) w p k z = .pure ((((fun j => if j ∈ S then v j else d, w), p), k), z) :=
  ev₀_each g i u os pair sent p k z pk w _ _ _ fun j => by
    by_cases c : j ∈ S
    · simp only [if_pos c]; exact h j c
    · simp only [if_neg c]; rfl
theorem ev₀_digest (a : Common.PK) (M : Bytes) : ev₀ g i u os pair sent pk (Common.digest (fun x => op (.hash x)) a M) w p k z =
    .pure ((((Common.take 64 (hashed g (Common.take 64 (hashed g a.encode) ++ M)), w), p), k), z) := rfl
theorem ev₀_steer (R : Rules) (a : Public) (mu x) : ev₀ g i u os pair sent pk (steer (Γ := Y.G) R a mu x) w p k z =
    .pure ((((picked g R a mu x, w), p), k), z) := by
  let y (j : Fin 64) : Out := hashed g (mu ++ Common.w1Encode (R.high a x j))
  rw [steer, ev₀_bind, ev₀_each g i u os pair sent p k z pk w 64 _ y fun j => rfl, PMF.pure_bind, ev₀_bind,
    JointTest.challenges, ev₀_each g i u os pair sent p k z pk w 64 _
      (fun j => Common.sampleInBall (hashed g (.ofFn (JointTest.seedOf (y j))))) fun j => rfl, PMF.pure_bind, ev₀_pure]
  simp only [picked, y]
theorem ev₀_score {id S B n c r e d y} (hr : p id = some r) (l1 : w.1.2.listed (id, n) = some (e, d)) (d1 : w.1.2.drawn (id, n) = some y) :
    ev₀ g i u os pair sent pk (op (.score id S B n c)) w p k z = .pure (((((r.coins n).1 +
      (round ((routine Y.Δ Y.shape).units B.row e.κ y.1.2 c (u.dithers w.2)) : ℤ), w.1, w.2 + 1), p), k), z) := by
  obtain ⟨⟨v, t⟩, m⟩ := w
  rw [ev₀_op, Streams.operate, ev₁_bind, ev₁_ask]
  simp only [adapt, Glaze.Game.Ask.pool, hr]
  rw [show feed _ (pure _) 0 = pure _ from rfl, ev₂_pure, PMF.pure_bind]
  dsimp only at l1 d1
  simp only [l1, d1, ev₁_pure]
end
theorem padWith_fin {α : Type} {n : ℕ} (d : α) (f : Fin n → α) (k : Fin n) : padWith d f k = f k := dif_pos k.isLt
theorem picked_fit {R k mu w c} (h : picked g R k mu w = some c) : JointTest.Fit c := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold JointTest.Rules.pick at hj
  dsimp only at hj
  generalize (if R.ten = true then _ else _ : ℕ) = v at hj
  split at hj
  · simpa using (List.mem_filter.1 (List.mem_of_mem_head? hj)).2
  · simpa using (List.mem_filter.1 (List.argmin_mem hj)).2

theorem ofFn_fn₅ {n : ℕ} {l : List ℤ} (h : l.length = n) : List.ofFn (fn l : Fin n → ℤ) = l :=
  List.ext_getElem (List.length_ofFn.trans h.symm) fun j _ h2 => by rw [List.getElem_ofFn, fn, getElem!_pos l j h2]
theorem dither_eq (ρ : Row) (σ : Shape) (κ y) {L : Latent} (h : L.g.length = 257) {f a v j} (e : word f a = some (v, j)) :
    Score.dithered (Score.padded (inverseScale ρ) ρ.b (Mldsa.intProduct (.ofFn (selfAdjoint κ)) (chal y)) L) f a =
      some (roundedUp (Score.inUnits (Spec.padded ρ κ (fn L.g) y) ((series σ).normal v)) 56, j) := by
  have lat : L = latentOf (L.rho, fn L.g) L.shell := by rw [latentOf, ofFn_fn₅ h]
  have := same_padded ρ κ (L.rho, fn L.g) L.shell y
  rw [← lat] at this
  rw [this, Score.dithered, standard_eq σ, e, Option.map_some, Option.map_some]
theorem room_eq (κ y) : ((Mldsa.intProduct (.ofFn (selfAdjoint κ)) (chal y)).toList.map (· ^ 2)).sum =
    ∑ t, JointTest.polyMul (selfAdjoint κ) y t ^ 2 := by
  have kc : Mldsa.intProduct (.ofFn (selfAdjoint κ)) (chal y) = .ofFn (JointTest.polyMul (selfAdjoint κ) y) :=
    Vector.ext fun j hj => by simpa [chal, fn_ofFn] using product_fn (.ofFn (selfAdjoint κ)) (chal y) ⟨j, hj⟩
  rw [kc, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]; rfl

/-- Score refuses, unless the request is well formed and opens the pads of a bound block. -/
theorem score_stays {O : Outside} {Γ : Setting} {κ : Key} {p : Pool} {m seed} (h : ¬ ∃ b seeds drawn bd,
    Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 p.set.length)) m = .ok (p.id, b, seeds) ∧ b < p.blocks ∧
    p.state[b]! = .bound drawn bd ∧ bd.picks = [] ∧
    p.opens ((List.range p.set.length).map fun l => padCommit O.H p.id p.set[l]! b seeds[l]!) bd.cms = .ok ()) :
    ∃ e, (p.score O Γ κ m seed).run = some (.error e) := by
  unfold Pool.score
  rcases e1 : Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 p.set.length)) m with e | ⟨id, b, seeds⟩
  · exact ⟨e, rfl⟩
  by_cases n : id = p.id ∧ b < p.blocks
  swap
  · exact ⟨.coordinator, by simp only [Honest.lift_bind, Pool.names, need, if_neg n]; rfl⟩
  obtain ⟨rfl, hb⟩ := n
  simp only [Honest.lift_bind, Pool.names, Honest.need_true (⟨trivial, hb⟩ : _ ∧ _)]
  cases hs : p.state[b]! <;> try exact ⟨_, rfl⟩
  rename_i drawn bd
  by_cases a : bd.picks = []
  swap
  · exact ⟨.coordinator, by simp only [need, if_neg a]; rfl⟩
  rcases e2 : p.opens ((List.range p.set.length).map fun l => padCommit O.H p.id p.set[l]! b seeds[l]!) bd.cms with e | ⟨⟨⟩⟩
  · exact ⟨e, by simp only [Honest.need_true a, Honest.lift_bind, e2]; rfl⟩
  · exact (h ⟨b, seeds, drawn, bd, e1, hb, hs, a, e2⟩).elim
/-- The fold of Score, where each challenge leaves room for the pad and the dithers come in turn. -/
theorem scoreFold_eq {O : Outside} {Γ : Setting} {κ : Key} {p : Pool} {picks : List (Option Pick)} {drawn f b} (o : ℕ → F) (pos : ℕ → ℕ) (n : ℕ)
    (h0 : pos 0 = 0) (h : ∀ k < n, match picks[k]! with
      | none => o k = 0 ∧ pos (k + 1) = pos k
      | some x => (Pool.sentScore O Γ κ x.c drawn[k]!.1 p.coins[b * Γ.perBlock + k]!.e f (pos k)).run = some (.ok (o k, pos (k + 1)))) :
    (History.scoreFold O Γ κ p picks drawn f b n).run = some (.ok ((List.range n).map o, pos n)) := by
  induction n with
  | zero => rw [h0]; rfl
  | succ n ih =>
    have := h n (by omega)
    unfold History.scoreFold
    rw [List.range_succ, List.foldlM_append, List.map_append]
    refine History.run_bind.2 ⟨_, ih fun k hk => h k (by omega), ?_⟩
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    split at this
    · rename_i e
      simp only [e, this.1, this.2, List.map_cons, List.map_nil]; rfl
    · rename_i e
      simp only [e]
      exact History.run_bind.2 ⟨_, this, rfl⟩

end Refine.Glaze.Play
