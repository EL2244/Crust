import Sylvanite.Witness.TokDesk.TieDefs
/-! Each nonce is shown at most once, and versions decide a swap. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Tok.Client Function

variable {w w' w'' : St L} {t : Tape} {N N' h : ℕ} {s s' s'' : Seat L}

theorem Unshown.init : Unshown ({} : St L) (fun _ => none) 0 := by
  have e (p) : places ({} : St L) p = [] := by cases p <;> rfl
  exact ⟨fun p => e p ▸ .nil, fun p _ _ x => by simp [e] at x, fun p _ x => by simp [e] at x, fun _ _ => rfl,
    ⟨le_rfl, fun _ _ => le_rfl⟩, fun _ _ _ x => (List.not_mem_nil x).elim, fun _ _ x => by cases x⟩

theorem Unshown.hit (p : Unshown (w.set h s) t N) (x y) (e : s.todo = .swapW x y) (q : erW x = erW ((w.users s.owner).stock s.shelf)) :
    x = (w.users s.owner).stock s.shelf := (p.snap h s (update_self ..) x y e).2 (show (erW x).version = (erW _).version from congrArg Wallet.version q)

theorem Unshown.frame (p : Unshown w t N) (a : ∀ n, (w'.users n).stock = (w.users n).stock) (b : w'.nonces = w.nonces)
    (c : ∀ i, i ≠ h → w'.seats i = w.seats i) (d : ∀ s', w'.seats h = some s' → (own s'.pos = [] ∧ ∀ x y, s'.todo ≠ .swapW x y) ∨
      ∃ s, w.seats h = some s ∧ s'.pos = s.pos ∧ s'.todo = s.todo ∧ s'.owner = s.owner ∧ s'.shelf = s.shelf) (n : N ≤ N') : Unshown w' t N' := by
  have k (q) : places w' q = [] ∨ places w' q = places w q := by
    rcases q with x | i
    · exact .inr (by simp only [places, a])
    by_cases e : i = h
    · subst e
      rcases r : w'.seats i with _ | z
      · exact .inl (by simp [places, r])
      rcases d z r with u | ⟨v, u, x, -⟩
      exacts [.inl (by simp [places, r, u.1]), .inr (by simp [places, r, u, x])]
    · exact .inr (by simp only [places, c i e])
  have m {q j} (x : j ∈ places w' q) : j ∈ places w q := (k q).elim (fun e => by simp [e] at x) (· ▸ x)
  refine ⟨fun q => (k q).elim (· ▸ .nil) (· ▸ p.nodup q), fun _ _ j x y => p.apart _ _ j (m x) (m y), fun q j x => b ▸ p.fresh q j (m x),
    b ▸ p.later, ⟨b ▸ p.bound.1.trans n, fun i j => a i ▸ (p.bound.2 i j).trans n⟩, fun i j => a i ▸ p.wo i j, fun i z r x y e => ?_⟩
  rw [a]
  by_cases q : i = h
  · subst q
    rcases d z r with u | ⟨v, u, -, x₁, x₂, x₃⟩
    exacts [(u.2 _ _ e).elim, x₂ ▸ x₃ ▸ p.snap i v u x y (x₁ ▸ e)]
  · exact p.snap i z (c i q ▸ r) x y e

private theorem shift {P} {f f' : P → List ℕ} {a b : P} {n k ex} (ab : a ≠ b) (same : ∀ p, p ≠ a → p ≠ b → f' p = f p)
    (sub : (f' a ++ f' b ++ ex).Subperm (f a ++ f b ++ List.range' n k)) (nd : ∀ p, (f p).Nodup)
    (ap : ∀ p q j, j ∈ f p → j ∈ f q → p = q) (fr : ∀ p, ∀ j ∈ f p, j < n ∧ t j = none) (la : ∀ j, n ≤ j → t j = none) :
    (∀ p, (f' p).Nodup) ∧ (∀ p q j, j ∈ f' p → j ∈ f' q → p = q) ∧ (∀ p, ∀ j ∈ f' p, j < n + k ∧ t j = none) ∧
      ∀ j ∈ ex, j < n + k ∧ t j = none ∧ ∀ p, j ∉ f' p := by
  have big : (f a ++ f b ++ List.range' n k).Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨nd a, nd b, fun x u y v e => ab (ap _ _ x u (e ▸ v))⟩, List.nodup_range' .., fun x u y v e => ?_⟩
    have := (List.mem_range'_1.1 v).1
    rcases List.mem_append.1 u with u | u <;> have := (fr _ _ u).1 <;> omega
  obtain ⟨l, lp, ls⟩ := id sub
  obtain ⟨n₁, -, n₃⟩ := List.nodup_append.1 (lp.nodup_iff.1 (big.sublist ls))
  obtain ⟨na, nb, nab⟩ := List.nodup_append.1 n₁
  have src {j} (x : j ∈ f' a ++ f' b ++ ex) : (j < n + k ∧ t j = none) ∧ ∀ p, p ≠ a → p ≠ b → j ∉ f p := by
    have := sub.subset x
    simp only [List.mem_append, List.mem_range'_1] at this
    rcases this with (u | u) | u
    · exact ⟨⟨(fr _ _ u).1.trans_le (by omega), (fr _ _ u).2⟩, fun p x _ v => x (ap _ _ _ v u)⟩
    · exact ⟨⟨(fr _ _ u).1.trans_le (by omega), (fr _ _ u).2⟩, fun p _ x v => x (ap _ _ _ v u)⟩
    · exact ⟨⟨u.2, la _ u.1⟩, fun p _ _ v => by have := (fr _ _ v).1; omega⟩
  have ia {j} (x : j ∈ f' a) : j ∈ f' a ++ f' b ++ ex := by simp [x]
  have ib {j} (x : j ∈ f' b) : j ∈ f' a ++ f' b ++ ex := by simp [x]
  have cs (p) : p = a ∨ p = b ∨ p ≠ a ∧ p ≠ b := by tauto
  refine ⟨fun p => ?_, fun p q j x y => ?_, fun p j x => ?_, fun j x => ?_⟩
  · rcases cs p with rfl | rfl | u
    exacts [na, nb, same p u.1 u.2 ▸ nd p]
  · rcases cs p with rfl | rfl | u <;> rcases cs q with rfl | rfl | v
    · rfl
    · exact (nab _ x _ y rfl).elim
    · exact ((src (ia x)).2 q v.1 v.2 (same q v.1 v.2 ▸ y)).elim
    · exact (nab _ y _ x rfl).elim
    · rfl
    · exact ((src (ib x)).2 q v.1 v.2 (same q v.1 v.2 ▸ y)).elim
    · exact ((src (ia y)).2 p u.1 u.2 (same p u.1 u.2 ▸ x)).elim
    · exact ((src (ib y)).2 p u.1 u.2 (same p u.1 u.2 ▸ x)).elim
    · exact ap _ _ j (same p u.1 u.2 ▸ x) (same q v.1 v.2 ▸ y)
  · rcases cs p with rfl | rfl | u
    exacts [(src (ia x)).1, (src (ib x)).1, (fr p j (same p u.1 u.2 ▸ x)).imp_left (·.trans_le (by omega))]
  · have y := src (List.mem_append_right _ x)
    refine ⟨y.1.1, y.1.2, fun p v => ?_⟩
    rcases cs p with rfl | rfl | u
    exacts [n₃ _ (by simp [v]) _ x rfl, n₃ _ (by simp [v]) _ x rfl, y.2 p u.1 u.2 (same p u.1 u.2 ▸ v)]

private theorem swapped {c o p x y} (g : Good c o p (.swapW x y)) (v : x.version < Client.top) : y.version = x.version + 1 ∧ WO y.held ∧
    ((∃ z, p = .takeSwap z ∧ (z.inp.nonce :: nums y.held).Subperm (nums x.held)) ∨
      (∃ q l, p = .addSwap q l ∧ (nums y.held).Sublist (nums x.held ++ nums l)) ∨ p = .forgetSwap ∧ y.held = []) := by
  cases p <;> simp only [Good, reduceCtorEq, and_false, exists_false, Action.swapW.injEq] at g
  · obtain ⟨_, _, ⟨rfl, rfl⟩, a, b, d⟩ := g
    exact ⟨b, fun z u => a z (d.subset (.tail _ u)), .inl ⟨_, rfl, by
      obtain ⟨l, lp, ls⟩ := d; exact ⟨_, lp.map _, ls.map _⟩⟩⟩
  · obtain ⟨a', -, _, _, ⟨rfl, rfl⟩, a, b, d⟩ := g
    exact ⟨b, fun z u => (List.mem_append.1 (d.subset u)).elim (a z) (a' z), .inr (.inl ⟨_, _, rfl, by
      simpa only [nums, List.map_append] using d.map _⟩)⟩
  · obtain ⟨_, _, ⟨rfl, rfl⟩, a, b⟩ := g
    exact ⟨a.trans (min_eq_left v), b ▸ nofun, .inr (.inr ⟨rfl, b⟩)⟩

theorem Unshown.moved {c fault e m} {y : Next L ℕ Unit Purse} (p : Unshown (w.set h s) t N) (n : N < 2 ^ 63) (g : Good c s.opened s.pos s.todo)
    (d : Did w s fault e w' s') (mv : Moves s.pos m e y) (u : w''.users = w'.users ∧ w''.seats = w'.seats ∧ w''.nonces = w'.nonces)
    (z : s''.owner = s.owner ∧ s''.shelf = s.shelf ∧ s''.pos = y.2.1 ∧ s''.todo = y.2.2) :
    Unshown (w''.set h s'') t (N + 16) ∧ ∀ x, y.2.2 = .header x → t x.inp.nonce = none ∧ x.inp.nonce < 2 ^ 64 ∧
      ∀ ν, Unshown (w''.set h s'') (update t x.inp.nonce (some ν)) (N + 16) := by
  obtain ⟨u₁, u₂, u₃⟩ := u
  obtain ⟨z₁, z₂, z₃, z₄⟩ := z
  obtain ⟨r₁, r₂, r₃⟩ := d.nonces
  have pb : ∀ n j, ((w.users n).stock j).version ≤ N := p.bound.2
  have pn : w.nonces ≤ N := p.bound.1
  have pw : ∀ n j, WO ((w.users n).stock j).held := p.wo
  have seat {i} (q : i ≠ h) : (w''.set h s'').seats i = (w.set h s).seats i := by simp [St.set, update_of_ne q, u₂, d.rest.1]
  -- the shelf of the object afterwards
  obtain ⟨y', hs, vs, wo, sub, rd⟩ : ∃ y' : Purse, (w'.users s.owner).stock = update (w.users s.owner).stock s.shelf y' ∧
      (y' = (w.users s.owner).stock s.shelf ∨ y'.version = ((w.users s.owner).stock s.shelf).version + 1) ∧ WO y'.held ∧
      (∀ ex, (ex = [] ∨ ∃ x, y.2.2 = .header x ∧ ex = [x.inp.nonce]) → (own y.2.1 ++ nums y'.held ++ ex).Subperm
        (own s.pos ++ nums ((w.users s.owner).stock s.shelf).held ++ drawnBy e)) ∧ ∀ x v, e = .wallet x v → x = y' := by
    rcases d.stock with ⟨a, b⟩ | ⟨y', a, b⟩
    · refine ⟨_, by rw [a, update_eq_self], .inl rfl, pw _ _, ?_, d.read⟩
      rintro _ (rfl | ⟨x, q, rfl⟩)
      · rw [List.append_nil, List.append_assoc]
        refine (mv.own.subperm.append (.refl _)).trans (List.Perm.subperm ?_)
        rw [List.append_assoc]; exact (List.perm_append_comm).append_left _
      · obtain ⟨q₁, q₂⟩ := mv.header x q
        rw [q₁] at g; obtain ⟨_, _, q₃, -⟩ := g
        exact (b _ _ q₃ q₂).elim
    · have f := d.fits
      rw [a] at f g
      have de : drawnBy e = [] := by cases e <;> first | rfl | exact f.2.elim
      obtain ⟨v₁, v₂, v₃⟩ := swapped g ((pb _ _).trans_lt (n.trans (by decide)))
      refine ⟨y', b, .inr v₁, v₂, fun ex hx => ?_, by rintro _ _ rfl; exact f.2.elim⟩
      have o := mv.own
      rw [de, List.append_nil] at o ⊢
      rcases v₃ with ⟨k, q, v⟩ | ⟨q', l, q, v⟩ | ⟨q, v⟩
      · rw [q] at o ⊢
        rw [List.sublist_nil.1 o]
        rcases hx with rfl | ⟨x, hx, rfl⟩
        · simpa [own] using (List.sublist_cons_self ..).subperm.trans v
        · obtain rfl : k = x := by have := (mv.header x hx).1; rw [q] at this; cases this; rfl
          exact (List.perm_append_comm).subperm.trans v
      · rcases hx with rfl | ⟨x, hx, rfl⟩
        · rw [mv.added _ _ q, q, List.append_nil]; exact v.subperm.trans List.perm_append_comm.subperm
        · have := (mv.header x hx).1; rw [q] at this; cases this
      · rcases hx with rfl | ⟨x, hx, rfl⟩
        · rw [q] at o; rw [List.sublist_nil.1 o, v]; exact List.nil_subperm
        · have := (mv.header x hx).1; rw [q] at this; cases this
  have st (i j) : (w''.users i).stock j = if i = s.owner ∧ j = s.shelf then y' else (w.users i).stock j := by
    rw [u₁]
    by_cases a : i = s.owner
    · subst a; rw [hs]; by_cases b : j = s.shelf <;> simp [b]
    · simp [a, d.others i a]
  have key (ex) (hx : ex = [] ∨ ∃ x, y.2.2 = .header x ∧ ex = [x.inp.nonce]) :=
    shift (t := t) (f := places (w.set h s)) (f' := places (w''.set h s'')) (a := .inr h) (b := .inl (s.owner, s.shelf)) (n := w.nonces)
      (k := (drawnBy e).length) (ex := ex) nofun
      (by
        rintro (⟨i, j⟩ | i) a b
        · exact congrArg (nums ·.held) ((st i j).trans (if_neg fun q => b (by rw [q.1, q.2])))
        · simp only [places, seat fun q => a (congrArg _ q)])
      (by
        have := sub ex hx
        rw [r₁] at this
        simpa [places, St.set, st, z₃] using this) p.nodup p.apart p.fresh p.later
  have nn : (w''.set h s'').nonces = w.nonces + (drawnBy e).length := u₃.trans r₂
  obtain ⟨k₁, k₂, k₃, -⟩ := key [] (.inl rfl)
  have P : Unshown (w''.set h s'') t (N + 16) := by
    refine ⟨k₁, k₂, nn ▸ k₃, fun j a => p.later j (le_of_add_le_left (nn ▸ a)), ⟨by omega, fun i j => ?_⟩, fun i j => ?_, fun i k a x v q => ?_⟩
    · show ((w''.users i).stock j).version ≤ _
      have := pb i j; have := pb s.owner s.shelf
      rw [st]; split
      · rcases vs with rfl | vs <;> omega
      · omega
    · show WO ((w''.users i).stock j).held
      rw [st]; split; exacts [wo, pw i j]
    · show x.version ≤ ((w''.users k.owner).stock k.shelf).version ∧ (x.version = ((w''.users k.owner).stock k.shelf).version → x = (w''.users k.owner).stock k.shelf)
      rw [st]
      by_cases b : i = h
      · obtain rfl : s'' = k := by simpa [St.set, b] using a
        rw [if_pos ⟨z₁, z₂⟩, rd x _ (mv.wallet x v (z₄.symm.trans q))]
        exact ⟨le_rfl, fun _ => rfl⟩
      have o : x.version ≤ ((w.users k.owner).stock k.shelf).version ∧ (_ → x = (w.users k.owner).stock k.shelf) := p.snap i k (seat b ▸ a) x v q
      split
      · rename_i r; rw [r.1, r.2] at o
        rcases vs with rfl | vs
        exacts [o, ⟨by omega, by omega⟩]
      · exact o
  refine ⟨P, fun x q => ?_⟩
  obtain ⟨a, b, v⟩ := (key _ (.inr ⟨x, q, rfl⟩)).2.2.2 _ (.head _)
  refine ⟨b, by omega, fun ν => { P with fresh := fun i j r => ⟨(P.fresh i j r).1, ?_⟩, later := fun j r => ?_ }⟩
  · rw [update_of_ne (by rintro rfl; exact v i r)]; exact (P.fresh i j r).2
  · rw [update_of_ne (by omega)]; exact P.later j r

end Sylvanite.Tok.Desk.Weak
