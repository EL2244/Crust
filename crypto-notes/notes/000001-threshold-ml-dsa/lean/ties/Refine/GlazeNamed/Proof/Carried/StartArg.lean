import Refine.GlazeNamed.Proof.Carried.Tree
/-! # The commitment to a pool on a table -/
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
variable {Y : Setup} {α β γ : Type}

section
variable {Q : Type} {A : Q → Type}
theorem fixed_still (g : (x : Q) → A x) (p : Prog Q A α) (h : Common.NoDraw p) : ∃ a, fixed g p = .pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw p k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem fixed_each₅ (g : (x : Q) → A x) : ∀ (n : ℕ) (p : Fin n → Prog Q A α) (v : Fin n → α), (∀ j, fixed g (p j) = .pure (v j)) →
    fixed g (Common.each n p) = .pure v
  | 0, _, _, _ => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, p, v, h => by
    rw [Common.each_succ, fix_bind, h 0, PMF.pure_bind, fix_bind, fixed_each₅ g n _ (fun j => v j.succ) fun j => h j.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem feed_each (v : ℕ → γ) : ∀ (n : ℕ) (p : Fin n → PMF γ) (k : Fin n → γ → Prog Q A α) (_ : ∀ j x, Common.NoDraw (k j x))
    (f : (Fin n → α) → Prog Q A β) (c : ℕ), feed v ((Common.each n fun j => sample (p j) >>= k j) >>= f) c =
      (Common.each n fun j => k j (v (c + j))) >>= fun r => feed v (f r) (c + n)
  | 0, _, _, _, _, _ => rfl
  | n + 1, p, k, h, f, c => by
    rw [Common.each_succ, Common.each_succ, bind_assoc, bind_assoc, bind_assoc, feed_draw, feed_after _ _ (h _ _)]
    refine congrArg _ (funext fun a => ?_)
    rw [bind_assoc, bind_assoc, feed_each v n _ _ fun j x => h _ x]
    simp only [Fin.val_succ, pure_bind, Nat.add_assoc, Nat.add_comm 1]
/-- The program draws no value of the type γ. -/
def Spares (γ : Type) : Prog Q A α → Prop
  | .ret _ => True | .draw (β := δ) _ k => γ ≠ δ ∧ ∀ b, Spares γ (k b) | .ask _ k => ∀ r, Spares γ (k r)
theorem feed_spared (v : ℕ → γ) (p : Prog Q A α) (h : Spares γ p) (n : ℕ) : feed v p n = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => rw [feed, dif_neg h.1]; exact congrArg _ (funext fun b => ih b (h.2 b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
theorem spares_still {p : Prog Q A α} (h : Common.NoDraw p) : Spares γ p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem spares_bind {p : Prog Q A α} {f : α → Prog Q A β} (h : Spares γ p) (hf : ∀ a, Spares γ (f a)) : Spares γ (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask x k ih => exact fun r => ih r (h r)
theorem spares_each : ∀ (n : ℕ) (f : Fin n → Prog Q A α), (∀ j, Spares γ (f j)) → Spares γ (Common.each n f)
  | 0, _, _ => trivial
  | n + 1, f, h => spares_bind (h 0) fun _ => spares_bind (spares_each n _ fun j => h j.succ) fun _ => trivial
end
theorem kappa_take (κ : Fin 128 → ℤ) : (Vector.ofFn (selfAdjoint κ) : R).toList.take 128 = List.ofFn κ := by
  rw [Vector.toList_ofFn]
  refine List.ext_getElem (by rw [List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun k h1 h2 => ?_
  have : k < 128 := by rwa [List.length_ofFn] at h2
  rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn, Glaze.Game.selfAdjoint, dif_pos this]
theorem sealed_ne : Sealed ≠ B24 := fun e => by
  let f (x : B24) : B24 := cast e ⟨0, 0, 0, fun _ => x⟩
  have inj : Injective f := fun a b h => congrFun (congrArg Sealed.salt ((cast_inj e).1 h)) 0
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.1 inj (cast e ⟨0, 0, 0, fun p => if p = 0 then 0 else 1⟩)
  have := congrArg Sealed.salt ((cast_inj e).1 hx)
  have := (congrFun this 0).symm.trans (congrFun this 1)
  exact absurd (congrFun this 0) (by decide)
theorem feed_proving (v : ℕ → γ) (p : Code₃ Y.G α) (n : ℕ) : feed v (proving p) n = proving (feed v p n) := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih =>
    show feed v (.draw p fun b => proving (k b)) n = _
    rw [feed, feed]; split
    · exact ih _ _
    · exact congrArg (Prog.draw p) (funext fun b => ih b n)
  | ask x k ih => exact congrArg (Prog.ask _) (funext fun r => ih r n)
theorem ev_proving (g : Y.Tables) (i) (p : Code₃ Y.G α) (z) :
    ev g i (Streams.raised Y.N (proving p)) z = (fixed (argued g) p).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih => exact ih _
theorem raised_map (p : Calls₃ Y.G α) (f : α → β) : Streams.raised Y.N (f <$> p) = f <$> Streams.raised Y.N p := Common.via_map ..
theorem still_ora (z : Ora₃ Y.G) : Common.NoDraw (ora₃ z) := fun _ => trivial
theorem still_pure (a : α) : Common.NoDraw (pure a : Code₃ Y.G α) := trivial
theorem still_map {p : Code₃ Y.G α} (f : α → β) (h : Common.NoDraw p) : Common.NoDraw (f <$> p) := noDraw_bind h fun _ => trivial
theorem spares_salt (k : B24 → Code₃ Y.G α) (h : ∀ x, Common.NoDraw (k x)) : Spares Sealed (sample (Common.unif B24) >>= k) :=
  ⟨sealed_ne, fun x => spares_still (h x)⟩
attribute [local irreducible] Common.NoDraw Spares
theorem still_grow {δ : Type} (node : δ → δ → Code₃ Y.G δ) (h : ∀ l r, Common.NoDraw (node l r)) :
    ∀ d x, Common.NoDraw (HashTree.grow node d x)
  | 0, _ => still_pure _
  | d + 1, _ => noDraw_bind (still_grow node h d _) fun _ => noDraw_bind (still_grow node h d _) fun _ => noDraw_bind (h _ _) fun _ => still_pure _
theorem still_front (b : Name Y.G) (l t) : Common.NoDraw (Glaze.Game.front b l t) :=
  noDraw_bind (still_grow (fun l r => ora₃ (.node l r)) (fun _ _ => still_ora _) 13 _) fun _ =>
    noDraw_bind (still_ora _) fun _ => noDraw_bind (still_ora _) fun _ => still_pure _
attribute [local irreducible] Common.each in
theorem still_commit (x : Sealed) (b : Name Y.G) : Common.NoDraw (x.commit b) := by
  unfold Sealed.commit
  apply noDraw_bind
  · apply noDraw_each; intro p; exact still_ora (.leaf ..)
  · intro _; apply still_front
attribute [local irreducible] Sealed.commit grown Sealed.keyed

/-- What a party keeps of a pool, for the secrets x of its blocks, their fronts f and the salts. -/
def madeOf (g : Y.Tables) (id : B32) (i : Party Y.ρ) (B : Glaze.Game.Shape) (e : ℕ → Leaf) (x : ℕ → Sealed) (f : ℕ → Front) (salts : ℕ → B24) :
    Glaze.Game.Made :=
  let leaf (n : ℕ) : Glaze.Game.Opened := fun c => (e n).entries c - held (x (n / B.K)).col c.1
  ⟨B, e, fun b => if b < B.blocks then some (x b, f b) else none, fun n => if n < B.size then (leaf n, salts n) else 0,
    grown (fun l r => argued g (.tree l r)) (Glaze.Game.depth B) (poolLeaves B.blocks B.size (fun b => (f b).digest) fun n =>
      argued g (.entries (id, i, n / B.K) (n % B.K) (leaf n) (salts n)))⟩
theorem made_ext {a b : Glaze.Game.Made} (h1 : a.B = b.B) (h2 : a.values = b.values) (h3 : ∀ n, a.block n = b.block n)
    (h4 : ∀ n, a.leaf n = b.leaf n) (h5 : a.tree = b.tree) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h5; cases funext h3; cases funext h4; rfl
theorem fixed_pool (g : Y.Tables) (id : B32) (i : Party Y.ρ) (B : Glaze.Game.Shape) (e : ℕ → Leaf) (x : ℕ → Sealed) (f : ℕ → Front) (salts : ℕ → B24)
    (hf : ∀ b, fixed (argued g) ((x b).commit (Γ := Y.G) (id, i, b)) = .pure (f b)) :
    fixed (argued g) (feed salts (feed x (commitPool (Γ := Y.G) id i B e) 0) 0) = .pure (madeOf g id i B e x f salts) := by
  unfold commitPool
  have grow (d y) {k : HashTree Dig → Glaze.Game.Made} : Common.NoDraw (HashTree.grow (fun l r => ora₃ (Γ := Y.G) (.tree l r)) d y >>=
      fun t => pure (k t)) := noDraw_bind (still_grow (fun l r => ora₃ (Γ := Y.G) (.tree l r)) (fun _ _ => still_ora _) d y) fun _ => still_pure _
  rw [feed_each x B.blocks _ (fun b y => (y, ·) <$> y.commit (Γ := Y.G) (id, i, b)) fun _ _ => still_map _ (still_commit _ _),
    feed_after _ _ (noDraw_each _ _ fun _ => still_map _ (still_commit _ _)), fix_bind,
    fixed_each₅ _ _ _ (fun b : Fin B.blocks => (x b, f b)) fun b => by rw [fix_map, Nat.zero_add, hf, PMF.pure_map], PMF.pure_bind]
  dsimp only
  rw [feed_spared x]
  swap; · exact spares_bind (spares_each _ _ fun _ => spares_salt _ fun _ => still_map _ (still_ora (.entries ..))) fun _ => spares_still (grow _ _)
  rw [feed_each salts]
  swap; · exact fun _ _ => still_map _ (still_ora (.entries ..))
  rw [fix_bind, fixed_each₅ _ _ _ _ fun _ => rfl, PMF.pure_bind, feed_still _ _ (grow _ _), fix_bind, fixed_grow, PMF.pure_bind]
  have div (n : Fin B.size) : n.val / B.K < B.blocks := Nat.div_lt_of_lt_mul (Nat.mul_comm B.blocks _ ▸ n.isLt)
  refine congrArg PMF.pure ?_
  unfold madeOf
  refine made_ext rfl rfl (fun b => dite_eq_ite) (fun n => ?_) ?_
  · dsimp only
    split
    · rename_i h; rw [dif_pos (div ⟨n, h⟩), Nat.zero_add]; rfl
    · rfl
  · refine congrArg (grown _ _) (congrArg (poolLeaves B.blocks _ _) (funext fun n => ?_))
    dsimp only
    rw [dif_pos (div n), Nat.zero_add]; rfl
theorem ev_ora₅ (g : Y.Tables) (i) (z) : ∀ (n : ℕ) (x : Fin n → Streams.Ora₅ Y.G) {α} (c : ∀ j, Streams.Ans Y.N (x j) → α),
    ev g i (Common.each n fun j => c j <$> Streams.ora₅ Y.N (x j)) z = .pure (fun j => c j (g (.inl (.inr (x j)))), z)
  | 0, _, _, _ => congrArg (fun u => PMF.pure (u, z)) (Subsingleton.elim _ _)
  | n + 1, x, _, c => by
    rw [Common.each_succ, ev_bind]
    refine (PMF.pure_bind _ _).trans ?_
    rw [ev_bind, ev_ora₅ g i z n (fun j => x j.succ) fun j => c j.succ, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure (u, z)) (Fin.cons_self_tail fun j => c j (g (.inl (.inr (x j)))))
/-- The board's call commit, answered by the argument. -/
theorem ev₂_commit (g : Y.Tables) (i u os) (id : B32) (e : ℕ → Option Leaf) (k : Glaze.Game.Kept × Option Opening) (z) :
    let x (b : ℕ) := sealedAt g (id, i, b) (u.seeds b) ((e 0).elim 0 (·.1.κ))
    ∃ f : ℕ → Front, (∀ b, fixed (argued g) ((x b).commit (Γ := Y.G) (id, i, b)) = .pure (f b)) ∧
      let m := madeOf g id i (k.1.1 id) (fun n => (e n).getD (⟨0, 0, 0, 0⟩, 0)) x f u.salts
      ev₂ g i u os (ask₂ (.commit id e)) k z = .pure ((m.tree.top, (k.1.1, update k.1.2 id (some m)), k.2), z) := by
  intro x
  choose f hf using fun b => fixed_still (argued g) _ (still_commit (x b) (id, i, b))
  refine ⟨f, hf, ?_⟩
  intro m
  rw [ev₂, ask₂, Common.serve_call, Streams.argue, ev_bind]
  have := ev_ora₅ g i z (k.1.1 id).blocks (fun b => .block (u.seeds b) (id, i, b)) fun _ a => a
  simp only [id_map'] at this
  rw [this, PMF.pure_bind]
  dsimp only
  let x' (b : ℕ) : Sealed := if h : b < (k.1.1 id).blocks then x b else ⟨0, 0, 0, 0⟩
  choose f' hf' using fun b => fixed_still (argued g) _ (still_commit (x' b) (id, i, b))
  rw [Glaze.Game.argue, feed_map, feed_map, feed_proving, feed_proving, raised_map, ev_map, ev_proving]
  erw [fixed_pool g id i _ _ x' f' u.salts hf']
  rw [PMF.pure_map, PMF.pure_map]
  have same : madeOf g id i (k.1.1 id) (fun n => (e n).getD (⟨0, 0, 0, 0⟩, 0)) x' f' u.salts = m := by
    have ex (b) (h : b < (k.1.1 id).blocks) : x' b = x b := dif_pos h
    have ef (b) (h : b < (k.1.1 id).blocks) : f' b = f b := by
      have := (hf' b).symm.trans (ex b h ▸ hf b)
      by_contra n
      have := congrArg (· (f b)) this
      simp [PMF.pure_apply, Ne.symm n] at this
    have div (n) (h : n < (k.1.1 id).size) : n / (k.1.1 id).K < (k.1.1 id).blocks := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ h)
    unfold m madeOf
    refine made_ext rfl rfl (fun b => ?_) (fun n => ?_) ?_ <;> dsimp only
    · split
      · rw [ex b ‹_›, ef b ‹_›]
      · rfl
    · split
      · rw [ex _ (div n ‹_›)]
      · rfl
    · rw [show (fun b : Fin (k.1.1 id).blocks => (f' b).digest) = fun b : Fin (k.1.1 id).blocks => (f b).digest from funext fun b => by rw [ef b b.isLt]]
      refine congrArg (grown _ _) (congrArg (poolLeaves _ _ _) (funext fun n => ?_))
      rw [ex _ (div n n.isLt)]
  rw [same]

end Refine.Glaze.Play
