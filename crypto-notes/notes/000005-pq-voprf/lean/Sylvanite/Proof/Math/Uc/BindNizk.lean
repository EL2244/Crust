import Sylvanite.Proof.Math.Uc.BindPair
import Sylvanite.Proof.Math.Final.AvoidNizk
/-! Prover and verifier ask the same leaves and nodes under two functions that agree where it matters. -/
namespace Sylvanite.Pair
open Nizk Merkle
open _root_.Sylvanite.Comp hiding pure

theorem Ok.bind_ask {Q : Type} {R : Q → Type} {σ τ α : Type} {X : Pair Q R σ τ} {q}
    {k : R q → Comp Q R α} (h : X.Still q) (e : k (X.H q) = k (X.H' q)) (hk : X.Ok (k (X.H' q))) :
    X.Ok (Comp.ask q >>= k) := fun s t r => by
  simp only [Comp.run_bind, run_ask]
  refine Lift.bind_left fun a ha => Lift.bind_right fun b hb => ?_
  have h1 := (PMF.mem_support_map_iff Prod.fst _ _).2 ⟨a, ha, rfl⟩
  have h2 := (PMF.mem_support_map_iff Prod.fst _ _).2 ⟨b, hb, rfl⟩
  rw [X.fst] at h1; rw [X.fst'] at h2
  simp at h1 h2; rw [h1, h2, e]
  exact hk _ _ (h.quiet s t r a ha b hb)

section Merkle
variable {Q : Type} {R : Q → Type} {σ τ D : Type} {X : Pair Q R σ τ} {f : ℕ → D → D → Comp Q R D}
  {g : ℕ → D → D → Id D} {N : ℕ} (h : ∀ i < N, ∀ a b, X.Ok (f i a b))
include h

theorem ok_parent {i} (hi : i < N) (a c) : X.Ok (parent f i a c) := by
  unfold parent; split <;> exact h (i / 2) (by omega) _ _

theorem ok_rootLevel (cur : List (ℕ × D)) (s) (hc : ∀ x ∈ cur, x.1 < N) : X.Ok (rootLevel f cur s) := by
  fun_induction rootLevel f cur s with
  | case1 => exact .pure _
  | case2 => exact .pure _
  | case3 x c s => exact (ok_parent h (hc x (by simp)) _ _).bind fun _ => .pure _
  | case4 x y r s hx ih =>
    have := hc x (by simp)
    exact (h _ (by omega) _ _).bind fun _ => (ih fun z hz => hc z (by simp [hz])).bind fun _ => .pure _
  | case5 => exact .pure _
  | case6 x y r hx c s ih =>
    exact (ok_parent h (hc x (by simp)) _ _).bind fun _ =>
      (ih fun z hz => hc z (List.mem_cons_of_mem _ hz)).bind fun _ => .pure _

variable (hg : ∀ i a b, (simEval X.H').rel (f i a b) (g i a b))
include hg

theorem ok_climb (k) (cur : List (ℕ × D)) (s) (hc : ∀ x ∈ cur, x.1 < N) : X.Ok (climb f k cur s) := by
  induction k generalizing cur s with
  | zero => exact .pure _
  | succ k ih =>
    refine (ok_rootLevel h cur s hc).bind' fun o ho => ?_
    rw [show (rootLevel f cur s).eval X.H' = _ from (simEval X.H').rootLevel hg cur s] at ho
    rcases o with _ | o
    · exact .pure _
    · exact ih _ _ ((rootLevel_near (f := g) (fun _ _ => rfl) cur s hc).2 o
        ((PMF.mem_support_pure_iff ..).1 ho).symm)

theorem ok_root (logN) (o : List (ℕ × D)) (s) (hc : ∀ x ∈ o, 2 ^ logN + x.1 < N) :
    X.Ok (root f logN o s) := by
  refine (ok_climb h hg _ _ _ (by simp only [List.forall_mem_map]; exact hc)).bind fun o => ?_
  split <;> exact .pure _
end Merkle

variable {St Wit Coins Msg Part Leaf X D σ τ : Type} {P : Iop St Wit Coins Msg Part Leaf X}
  {Y : Pair (Q St Msg Leaf D) (Ans St Msg Leaf D X) σ τ} {enc : ℕ → Msg → Prop}

structure Tree (Y : Pair (Q St Msg Leaf D) (Ans St Msg Leaf D X) σ τ) : Prop where
  leaf : ∀ i < 2 ^ 32, ∀ v, Y.Ok (Comp.ask (.inl (.leaf i v)))
  node : ∀ i < 2 ^ 32, ∀ a b, Y.Ok (Comp.ask (.inl (.node i a b)))
  init : ∀ s, Y.Still (.inl (.init s))
  root : ∀ a b, Y.Still (.inl (.root a b))
  absorb : ∀ i h m, Y.Still (.inl (.absorb i h m))
  xof : ∀ q, Y.Still (.inr q)

theorem rel_fn (H : ∀ q, Ans St Msg Leaf D X q) :
    Oracle.Rel (simEval H) romOracle (⟨fun q => H (.inl q), fun q => H (.inr q)⟩ : Oracle Id ..) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable (t : Tree Y)
include t

theorem Tree.rounds (st w c r h₀ ms xs) : Within Y.Still (P.rounds romOracle st w c r h₀ ms xs) := by
  induction r generalizing h₀ ms xs with
  | zero => exact .pure _
  | succ r ih =>
    refine (Within.ask (t.xof _)).bind fun x => ?_
    dsimp only; split
    · exact (Within.ask (t.absorb ..)).bind fun _ => ih ..
    · exact .pure _

theorem Tree.findNonce (h₀ r s) :
    Within Y.Still (P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h₀ r s) := by
  induction r generalizing s with
  | zero => exact .pure _
  | succ r ih =>
    refine (Within.ask (t.xof _)).bind fun x => ?_
    split
    exacts [.pure _, ih _]

theorem Tree.replay (h₀) (xs : List X) (ms) : Within Y.Still (Iop.replay romOracle h₀ xs ms) := by
  induction ms generalizing h₀ xs with
  | nil => exact .pure _
  | cons m ms ih => exact (Within.ask (t.xof _)).bind fun _ => (Within.ask (t.absorb ..)).bind fun _ => ih ..

variable (n : Near P.grind P.pos enc (⟨fun q => Y.H (.inl q), fun q => Y.H (.inr q)⟩ : Oracle Id ..)
  ⟨fun q => Y.H' (.inl q), fun q => Y.H' (.inr q)⟩) (hf : P.Fit enc)
include n hf

theorem Tree.prove [Inhabited D] (st w c) : Y.Ok (P.prove romOracle st w c) := by
  have hN := hf.logN
  refine (Ok.ask (t.init _).quiet (n.init _)).bind fun h₀ => Ok.bind (Ok.mapM fun i hi =>
    t.leaf _ (by have := List.mem_range.1 hi; omega) _) fun ds => Ok.bind (Ok.foldlM (fun _ i _ =>
    (t.node _ (by have := Nat.one_le_two_pow (n := P.logN); omega) _ _).bind fun _ => .pure _) _)
    fun tr => (Ok.ask (t.root _ _).quiet (n.root ..)).bind fun h₁ => Ok.bind (Ok.still (t.rounds ..) ?_) ?_
  · exact ((rel_fn _).rounds P ..).trans ((congrArg (fun o => PMF.pure (Id.run o))
      (n.rounds hf st w c P.n h₁ [] (by simp))).trans ((rel_fn _).rounds P ..).symm)
  rintro (_ | ⟨h, ms, xs⟩)
  · exact .pure _
  refine Ok.still ((t.findNonce ..).bind fun o => ?_) ?_
  · split
    · exact .pure _
    · split <;> exact .pure _
  have e4 := n.findNonce h P.maxNonce 0 (by simpa using hf.nonce)
  have a := (rel_fn Y.H).findNonce P h P.maxNonce 0
  have b := (rel_fn Y.H').findNonce P h P.maxNonce 0
  unfold SameLaw
  rw [Comp.eval_bind, Comp.eval_bind, show Comp.eval _ _ = _ from a, show Comp.eval _ _ = _ from b,
    PMF.pure_bind, PMF.pure_bind]
  simp only [Id.run]
  generalize P.findNonce (m := Id) ⟨fun q => Y.H (.inl q), _⟩ h _ _ = a at e4 ⊢
  generalize P.findNonce (m := Id) _ h _ _ = a' at e4 ⊢
  rcases a with _ | ⟨n, x⟩ <;> rcases a' with _ | ⟨n', x'⟩ <;> try cases e4
  · rfl
  obtain ⟨rfl, e5⟩ := Prod.mk.inj (Option.some.inj e4)
  dsimp only at e5 ⊢
  rw [e5]; split <;> rfl

theorem Tree.verify [DecidableEq D] (st) {π : Proof Msg Part D} (hl : π.msgs.length = P.n)
    (hm : ∀ i m, π.msgs[i]? = some m → enc i m) (hn : π.nonce < 2 ^ 32) :
    Y.Ok (P.verify romOracle st π) := by
  have hN := hf.logN
  refine (Ok.ask (t.init _).quiet (n.init _)).bind fun h₀ =>
    (Ok.ask (t.root _ _).quiet (n.root ..)).bind fun h₁ => Ok.bind (Ok.still (t.replay ..) ?_) fun hx =>
    Ok.bind_ask (t.xof _) ?_ ?_
  · exact ((rel_fn _).replay ..).trans ((congrArg (fun o => PMF.pure (Id.run o))
      (n.replay h₁ [] _ (by simpa [hl] using hf.n) (by simpa using hm))).trans ((rel_fn _).replay ..).symm)
  · obtain ⟨e1, e2⟩ := n.query hx.1 _ hn
    dsimp only at e1 e2 ⊢
    rw [e1, e2]
  split
  · exact .pure _
  rename_i S hS
  have hp := fun ip (hi : ip ∈ S.zip π.parts) => hf.pos _ S hS _ (List.of_mem_zip hi).1
  refine Ok.bind' (Ok.mapM fun ip hi => (t.leaf _ (by have := hp _ hi; omega) _).bind fun _ => .pure _)
    fun o ho => (ok_root (N := 2 ^ 32) t.node (g := fun i a b => Y.H' (.inl (.node i a b)))
      (fun _ _ _ => rfl) _ _ _ ?_).bind fun _ => .pure _
  have e := sim_mapM (simEval Y.H') (g := fun ip : ℕ × Part => (pure (ip.1, Y.H' (.inl (.leaf
    (2 ^ P.logN + ip.1) (P.derive st π.msgs hx.2 ip.1 ip.2)))) : Id (ℕ × D)))
    (f := fun ip => romOracle.hash (.leaf (2 ^ P.logN + ip.1) (P.derive st π.msgs hx.2 ip.1 ip.2)) >>=
      fun d => pure (ip.1, d)) (fun _ => rfl) (S.zip π.parts)
  rw [show Comp.eval _ _ = _ from e, mapM_id, PMF.mem_support_pure_iff] at ho
  subst ho
  simp only [List.forall_mem_map]
  intro ip hi; have := hp _ hi; change 2 ^ P.logN + ip.1 < _; omega

end Sylvanite.Pair
