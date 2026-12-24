import MoulinMajority.Adaptive.Proof.LightDefs
/-! # The light simulator: the laws of the draws -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.LightSimulator (unif_pair unif_hom)
variable {G : Setup} {K : List (SessionId G)} {rows : Rows G} {Λ : PMF (Ghost G)} {α β : Type}

local instance arcGroup : AddCommGroup PairStreams := Pi.addCommGroup
local instance rowGroup {ι : Type} : AddCommGroup (ι → PairStreams) := Pi.addCommGroup
local instance tableGroup {ι : Type} : AddCommGroup (ι → ι → PairStreams) := Pi.addCommGroup
local instance bothGroup {ι : Type} : AddCommGroup (ι → PairStreams × PairStreams) := Pi.addCommGroup

/-- A draw from p is a draw from q, filled up by m from an independent draw from p. -/
def Mix (p q : PMF α) (m : α → α → α) : Prop := p = q.bind fun x => p.map (m x)
def two (p : PMF α) (q : PMF β) : PMF (α × β) := p.bind fun a => q.map (a, ·)
theorem Mix.two {p q : PMF α} {m} {p' q' : PMF β} {m'} (h : Mix p q m) (h' : Mix p' q' m') :
    Mix (two p p') (two q q') fun x y => (m x.1 y.1, m' x.2 y.2) := by
  unfold Mix Light.two
  refine (congrArg₂ (fun (u : PMF α) (v : PMF β) => u.bind fun a => v.map (a, ·)) h h').trans ?_
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact congrArg _ (funext fun x => PMF.bind_comm ..)
theorem Mix.map {p q : PMF α} {m} (h : Mix p q m) (f : α → β) {m' : β → β → β} (e : ∀ x y, f (m x y) = m' (f x) (f y)) :
    Mix (p.map f) (q.map f) m' := by
  unfold Mix
  refine (congrArg (PMF.map f) h).trans ?_
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, e]
theorem mix_left (p : PMF α) : Mix p p fun x _ => x := by
  unfold Mix
  simp only [show ∀ x : α, p.map (fun _ => x) = PMF.pure x from fun x => PMF.map_const p x, PMF.bind_pure]
theorem mix_right (p : PMF α) (z : α) : Mix p (pure z) fun _ y => y := ((PMF.pure_bind z _).trans (PMF.map_id p)).symm
theorem each_succ (n : ℕ) (f : Fin (n + 1) → PMF α) :
    each (n + 1) f = (two (f 0) (each n fun i => f i.succ)).map fun x => Fin.cons x.1 x.2 := by
  simp only [two, PMF.map_bind, PMF.map_comp]; rfl
theorem mix_each (z : α) : ∀ (n : ℕ) (c : Fin n → Prop) [DecidablePred c] (p : Fin n → PMF α),
    Mix (each n p) (each n fun j => if c j then p j else pure z) fun x y j => if c j then x j else y j
  | 0, _, _, _ => by
    show PMF.pure _ = (PMF.pure _).bind fun x => (PMF.pure _).map _
    rw [PMF.pure_bind, PMF.pure_map]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, c, _, p => by
    have a : Mix (p 0) (if c 0 then p 0 else pure z) fun x y => if c 0 then x else y := by
      split_ifs; exacts [mix_left _, mix_right _ _]
    rw [each_succ, each_succ]
    refine (a.two (mix_each z n (fun i => c i.succ) fun i => p i.succ)).map _ fun x y => funext fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ]
theorem mix_eachOf [Zero α] (s : Finset (Party G)) (p : Party G → PMF α) :
    Mix (each G.n p) (eachOf s p) fun x y j => if j ∈ s then x j else y j := mix_each (0 : α) G.n (· ∈ s) p
theorem pick_law (c : Party G → Party G → Prop) :
    Mix (unif (Table G)) (unif (Table G)) fun T U a b => if c a b then T a b else U a b := by
  have := unif_hom (A := Table G × Table G) (B := Table G)
    (fun x a b => if c a b then x.1 a b else x.2 a b) (fun x y => by
      funext i j
      show (if c i j then x.1 i j + y.1 i j else x.2 i j + y.2 i j) = (if c i j then x.1 i j else x.2 i j) + if c i j then y.1 i j else y.2 i j
      split_ifs <;> rfl)
    fun T => ⟨(T, T), by funext i j; exact ite_self _⟩
  rw [unif_pair, PMF.map_bind] at this
  simp only [PMF.map_comp] at this
  exact this.symm
theorem pairs_eq (s : Finset (Party G)) : pairStreams s = (unif (Table G)).map fun T a b => if a ∈ s ∧ b ∈ s then T a b else 0 := by
  have := unif_hom (A := Table G) (B := s → s → PairStreams)
    (fun T i j => T i j) (fun _ _ => rfl)
    fun u => ⟨fun i j => if h : i ∈ s ∧ j ∈ s then u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0, by
      funext i j; exact dif_pos (And.intro i.2 j.2)⟩
  rw [pairStreams, ← this, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun T => funext fun i => funext fun j => ?_)
  by_cases h : i ∈ s ∧ j ∈ s
  · exact (dif_pos h).trans (if_pos h).symm
  · exact (dif_neg h).trans (if_neg h).symm
theorem mix_pairs (s : Finset (Party G)) :
    Mix (unif (Table G)) (pairStreams s) fun T U a b => if a ∈ s ∧ b ∈ s then T a b else U a b := by
  unfold Mix
  rw [pairs_eq, PMF.bind_map]
  refine (pick_law fun a b => a ∈ s ∧ b ∈ s).trans (congrArg _ (funext fun T => congrArg (PMF.map · _) (funext fun U => ?_)))
  funext i j; dsimp only; split_ifs <;> rfl
/-- Six independent draws as the draws of a session. -/
def six (a : PMF (Table G)) (b : PMF (Party G → Fin 64 → Pair)) (c : PMF (Party G → Fin 1301 → ℤ)) (d : PMF (Table G))
    (e : PMF (Fin 2960 → Twin)) (f : PMF (Party G → Fin 32 → Pair)) : PMF (Coins G) :=
  (two a (two b (two c (two d (two e f))))).map fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
theorem six_eq (a b c d e f) : (six a b c d e f : PMF (Coins G)) = (do pure ⟨← a, ← b, ← c, ← d, ← e, ← f⟩) := by
  simp only [six, two, PMF.map_bind, PMF.map_comp]; rfl
/-- The draws of a session are the draws for its parties, and independent draws for the rest. -/
theorem coin_law (s : Finset (Party G)) : coinLaw G = (coinsFor s).bind fun ω => (coinLaw G).map (merge s ω) := by
  show Mix (coinLaw G) (coinsFor s) (merge s)
  rw [coinLaw, coinsFor, ← six_eq, ← six_eq]
  exact ((mix_pairs s).two ((mix_eachOf s _).two ((mix_eachOf s _).two ((mix_pairs s).two ((mix_left _).two (mix_eachOf s _)))))).map _
    fun _ _ => rfl

/-- The table with the row v of party p outside s. -/
def putRow (s : Finset (Party G)) (p : Party G) (v : Row G) (T : Table G) : Table G :=
  fun a b => if a = p ∧ b ∉ s then (v b).1 else if b = p ∧ a ∉ s then (v a).2 else T a b
theorem row_law (s : Finset (Party G)) (p : Party G) :
    unif (Table G) = (unif (Table G)).bind fun T => (outside s).map (putRow s p · T) := by
  have := unif_hom (A := Table G × ({j // j ∉ s} → PairStreams × PairStreams)) (B := Table G)
    (fun x => putRow s p (fun j => if h : j ∉ s then x.2 ⟨j, h⟩ else 0) x.1) (fun x y => by
      funext a b
      simp only [putRow, Pi.add_apply]
      split_ifs <;> rfl)
    fun T => ⟨(T, fun j => (T p j, T j p)), by
      funext a b
      simp only [putRow]
      split_ifs with u _ v <;> first | rfl | exact (u.2 ‹_›).elim | exact (v.2 ‹_›).elim | rw [u.1] | rw [v.1]⟩
  rw [unif_pair, PMF.map_bind] at this
  simp only [PMF.map_comp] at this
  simp only [outside, PMF.map_comp]
  exact this.symm
theorem coin_row (s : Finset (Party G)) (p : Party G) :
    coinLaw G = (coinLaw G).bind fun ω => (outside s).map fun v => { ω with T := putRow s p v ω.T } := by
  rw [coinLaw, ← six_eq, six, two]
  generalize two _ _ = P
  refine (congrArg (fun u : PMF (Table G) => (u.bind fun a => P.map (a, ·)).map _) (row_law s p)).trans ?_
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact congrArg _ (funext fun T => PMF.bind_comm ..)

variable {I J : SessionId G} {i j p : Party G}
theorem setRow_eq (v : Row G) (U : Ghost G) : setRow I p v U = update U I { U I with T := putRow (seats I.1) p v (U I).T } := rfl
theorem setRow_other (v : Row G) (U : Ghost G) (e : J ≠ I) : setRow I p v U J = U J := update_of_ne e ..
theorem setRow_self (v : Row G) (U : Ghost G) : (setRow I p v U I).T = putRow (seats I.1) p v (U I).T := by rw [setRow_eq, update_self]
theorem setRow_update (v : Row G) (U : Ghost G) (ω : Coins G) (e : J ≠ I) : setRow J p v (update U I ω) = update (setRow J p v U) I ω := by
  rw [setRow_eq, setRow_eq, update_of_ne e, update_comm e.symm]
theorem setRow_comm (hi : i ∈ seats I.1) (hj : j ∈ seats J.1) (ne : (I, i) ≠ (J, j)) (v w : Row G) (U : Ghost G) :
    setRow I i v (setRow J j w U) = setRow J j w (setRow I i v U) := by
  by_cases e : I = J
  · subst e
    have ne : i ≠ j := fun e => ne (by rw [e])
    simp only [setRow_eq, update_self, update_idem]
    congr 2
    funext a b
    simp only [putRow]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> first | rfl | (exfalso; grind)
  · rw [setRow_eq v, setRow_eq w (setRow I i v U), setRow_other w U e, setRow_other v U (Ne.symm e), setRow_eq, setRow_eq, update_comm e]
theorem Fair.init (U : Ghost G) : Fair [] [] (pure U) := ⟨fun _ _ h => by simp at h, fun _ _ _ _ _ h => by simp at h, fun _ h => by simp at h⟩
theorem Fair.new (h : Fair K rows Λ) {I : SessionId G} (n : I ∉ K) : Fair (K ++ [I]) rows (grown Λ I) := by
  refine ⟨fun J p e => ⟨List.mem_append_left _ (h.within J p e).1, (h.within J p e).2⟩, fun U m J p v e => ?_, fun J m p hp e => ?_⟩
  · obtain ⟨U', m', x⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 x
    have ne : J ≠ I := fun q => n (q ▸ (h.within J p (by rw [e]; rfl)).1)
    rw [update_of_ne ne]
    exact h.fits U' m' J p v e
  rw [grown, PMF.bind_bind]
  by_cases q : J = I
  · subst q
    refine congrArg _ (funext fun U => ?_)
    refine (congrArg (PMF.map _) (coin_row (seats J.1) p)).trans ?_
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, setRow_eq, update_self, update_idem]
  · have m : J ∈ K := (List.mem_append.1 m).resolve_right fun x => q (List.mem_singleton.1 x)
    refine (congrArg (PMF.bind · _) (h.fresh J m p hp e)).trans ?_
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, setRow_update _ _ _ q]
    exact congrArg _ (funext fun U => PMF.bind_comm ..)
theorem lookup_cons_row (v : Row G) (x : SessionId G × Party G) :
    List.lookup x (((I, j), v) :: rows) = if x = (I, j) then some v else rows.lookup x := by
  rw [List.lookup_cons]
  by_cases e : x = (I, j)
  · subst e; simp
  · rw [show (x == (I, j)) = false from by simpa using e, if_neg e]
theorem Fair.shown (h : Fair K rows Λ) (m : I ∈ K) (hj : j ∈ seats I.1) (v : Row G) :
    Fair K (((I, j), v) :: rows) (Λ.map (setRow I j v)) := by
  refine ⟨fun J p e => ?_, fun U x J p w e i hi => ?_, fun J m' p hp e => ?_⟩
  · rw [lookup_cons_row] at e
    split_ifs at e with q
    · cases q; exact ⟨m, hj⟩
    · exact h.within J p e
  · obtain ⟨U, y, rfl⟩ := (PMF.mem_support_map_iff ..).1 x
    rw [lookup_cons_row] at e
    split_ifs at e with q
    · cases q; cases e
      have ne : i ≠ j := fun q => hi (q ▸ hj)
      simp only [setRow_self, putRow, hi, ne, not_false_eq_true, and_self, if_true, false_and, if_false]
    · by_cases q' : J = I
      · subst q'
        have ne : p ≠ j := fun e => q (by rw [e])
        have ne' : i ≠ j := fun q => hi (q ▸ hj)
        simp only [setRow_self, putRow, ne, ne', false_and, if_false]
        exact h.fits U y J p w e i hi
      · rw [setRow_other _ _ q']; exact h.fits U y J p w e i hi
  · rw [lookup_cons_row] at e
    split_ifs at e with q
    rw [PMF.bind_map]
    refine (congrArg (PMF.map _) (h.fresh J m' p hp e)).trans ?_
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, setRow_comm hj hp (Ne.symm q)]
theorem Fair.draws_keep (j : Party G) (l : List (SessionId G)) (hl : ∀ I ∈ l, I ∈ K ∧ j ∈ seats I.1) : ∀ {rows : Rows G} {Λ}, Fair K rows Λ →
    ∃ (D : PMF (Rows G)) (Λ' : Rows G → PMF (Ghost G)),
      (∀ (σ : Type) (g : (x : IdealSigner.Call) → σ → PMF (x.Reply × σ)) s, lawWith g (l.foldlM (draw j) rows) s = D.map (·, s)) ∧
      Λ = D.bind Λ' ∧ ∀ r ∈ D.support, Fair K r (Λ' r) ∧ (∀ I ∈ l, (r.lookup (I, j)).isSome) ∧
        ∀ x v, rows.lookup x = some v → r.lookup x = some v := by
  induction l with
  | nil =>
    intro rows Λ h
    refine ⟨PMF.pure rows, fun _ => Λ, fun _ _ s => (PMF.pure_map (·, s) rows).symm, (PMF.pure_bind rows fun _ => Λ).symm, fun r m => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨h, nofun, fun _ _ => id⟩
  | cons I l ih =>
    intro rows Λ h
    have ih := @ih fun J m => hl J (.tail _ m)
    obtain ⟨m, hj⟩ := hl I (.head _)
    rw [List.foldlM_cons, draw]
    split_ifs with q
    · obtain ⟨D, Λ', a, b, c⟩ := ih h
      refine ⟨D, Λ', a, b, fun r x => ⟨(c r x).1, fun J y => ?_, (c r x).2.2⟩⟩
      rcases List.mem_cons.1 y with rfl | y
      · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 q
        rw [(c r x).2.2 _ v e]; rfl
      · exact (c r x).2.1 J y
    have q : rows.lookup (I, j) = none := Option.not_isSome_iff_eq_none.1 q
    choose D Λ' a b c using fun v => ih (h.shown m hj v)
    have got (v) (r) (x : r ∈ (D v).support) : r.lookup (I, j) = some v := (c v r x).2.2 _ v (by rw [lookup_cons_row, if_pos rfl])
    refine ⟨(outside (seats I.1)).bind D, fun r => Λ' ((r.lookup (I, j)).getD 0) r, fun σ g s => ?_, ?_, fun r x => ?_⟩
    · rw [PMF.map_bind]
      exact congrArg _ (funext fun v => a v σ g s)
    · refine (h.fresh I m j hj q).trans ((PMF.bind_comm ..).trans ?_)
      rw [PMF.bind_bind]
      exact congrArg _ (funext fun v => (b v).trans (bind_congr_on fun r x => by rw [got v r x]; rfl))
    · obtain ⟨v, -, x'⟩ := (PMF.mem_support_bind_iff ..).1 x
      dsimp only
      rw [got v r x']
      refine ⟨(c v r x').1, fun J y => ?_, fun y w e => (c v r x').2.2 y w ?_⟩
      · rcases List.mem_cons.1 y with rfl | y
        · rw [got v r x']; rfl
        · exact (c v r x').2.1 J y
      · rw [lookup_cons_row, if_neg fun u => by rw [u, q] at e; cases e]; exact e
/-- The draws of rows of party j in the sessions l have a law D, and Λ is the mixture over D of fair laws. -/
theorem Fair.draws (h : Fair K rows Λ) (j : Party G) (l : List (SessionId G)) (hl : ∀ I ∈ l, I ∈ K ∧ j ∈ seats I.1) :
    ∃ (D : PMF (Rows G)) (Λ' : Rows G → PMF (Ghost G)),
      (∀ (σ : Type) (g : (x : IdealSigner.Call) → σ → PMF (x.Reply × σ)) s, lawWith g (l.foldlM (draw j) rows) s = D.map (·, s)) ∧
      Λ = D.bind Λ' ∧ ∀ r ∈ D.support, Fair K r (Λ' r) ∧ ∀ I ∈ l, (r.lookup (I, j)).isSome :=
  let ⟨D, Λ', a, b, c⟩ := Fair.draws_keep j l hl h
  ⟨D, Λ', a, b, fun r x => ⟨(c r x).1, (c r x).2.1⟩⟩
end MoulinMajority.Adaptive.Light
