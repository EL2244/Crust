import Ogive.Proof.Adaptive.ThreeLink
/-! # Three signers: moves that the adaptive game and the static game answer alike -/
noncomputable section
namespace Ogive.Three.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
variable {Γ : Setting} {u : Γ.Party} (g : Table .three (Γ.beside u))

/-- The whole kits Y are those that the static game reads under x. -/
def Whole (pid : Hash) (S : Seats Γ) (Y : Named Γ) (x : Named (Γ.beside u)) : Prop :=
  ∀ n < 4096, ∀ c, eval g (mask pid S x n c) = Y.mask n c ∧ eval g (piece pid S x n c) = Y.piece n c
def Made (pid : Hash) (P : Making Γ) (P' : Making (Γ.beside u)) : Prop := P' = ⟨P.S, P.J, P.J', P'.tossed⟩ ∧ Sized P.S P.J P.J' ∧
  Option.Rel (fun y y' => y'.1 = y.1 ∧ Whole g pid P.S y.2 y'.2) P.tossed P'.tossed
structure Link (σ : State Γ) (τ : Three.State (Γ.beside u)) : Prop where
  fits : ∀ v ∈ σ.bad, v = u
  dealt : τ.dealt = σ.dealt
  key : τ.key = σ.key
  attempts : τ.attempts = σ.attempts
  making : ∀ pid, Option.Rel (Made g pid) (σ.making pid) (τ.making pid)
  keepers : ∀ i, (i = u → σ.bad = some u) → Alike (Γ := Γ.beside i) g (σ.keepers i) (τ.keepers i)
  empty : σ.bad = none → τ.keepers u = .empty
/-- What a move for another party than u, or after the corruption of u, leaves as it was, and the Lists that it adds. -/
structure Stays (σ σ' : State Γ) (τ τ' : Three.State (Γ.beside u)) : Prop where
  bad : σ'.bad = σ.bad
  dealt : σ'.dealt = σ.dealt
  key : σ'.key = σ.key
  keeper : σ.bad = none → σ'.keepers u = σ.keepers u
  log : ∃ l, σ'.log = l ++ σ.log ∧ τ'.log = l.map (Entry.recast u) ++ τ.log

attribute [local irreducible] Common.each
theorem eval_cellKits (pid : Hash) (S : Seats Γ) (x : Named Γ) : eval g (cellKits u u pid S x) = listed fun n =>
    kitOf (Hidden (Γ := Γ.beside u) S) (x.mask n, x.piece n) (g (.inr (.inr (.number pid n))))
      (fun c => g (.inr (.inr (.mask pid n c))), fun c => g (.inr (.inr (.piece pid n c)))) := by
  rw [cellKits, eval_map, eval_each]
  refine congrArg listed (funext fun n => ?_)
  rw [eval_bind, eval_bind, eval_bind, eval_each, eval_each]; rfl
theorem noDraw_cellKits (v pid S) (x : Named Γ) : NoDraw (cellKits u v pid S x) := noDraw_map _ (noDraw_each fun _ => noDraw_bind (noDraw_F _) fun _ =>
  noDraw_bind (noDraw_each fun _ => noDraw_F _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_F _) fun _ => noDraw_pure _)
theorem kitOf_piece (S : Seats Γ) (x : Kit Γ) (E y) {c : Fin 3} (h : c ≠ last (Γ := Γ.beside u) S) :
    (kitOf (Hidden (Γ := Γ.beside u) S) x E y).2 c = if Hidden (Γ := Γ.beside u) S c then y.2 c else x.2 c := by
  unfold kitOf; dsimp only; exact update_of_ne h _ _
theorem whole_cells (pid : Hash) (S : Seats Γ) (x : Named Γ) : Whole g pid S (eval g (cellKits u u pid S x)) (x.recast u) := by
  intro n hn c
  have m (c) : eval g (mask pid S (x.recast u) n c) =
    if Hidden (Γ := Γ.beside u) S c then (g (.inr (.inr (.mask pid n c))) : Γ.ρ.Circle) else x.mask n c := eval_ite ..
  have l (c) : eval g (loose pid S (x.recast u) n c) =
    if Hidden (Γ := Γ.beside u) S c then (g (.inr (.inr (.piece pid n c))) : Γ.ρ.Circle → ZMod 2) else x.piece n c := eval_ite ..
  rw [eval_cellKits]
  simp only [listed, dif_pos hn]
  refine ⟨m c, ?_⟩
  rw [piece]
  split_ifs with h
  · subst h
    rw [eval_bind, eval_bind, eval_bind, eval_bind, eval_each, l, l]
    simp only [m]
    unfold kitOf; dsimp only
    unfold last; rw [update_self]; rfl
  · rw [kitOf_piece _ _ _ _ h, l]
theorem mine_cells (pid : Hash) {S : Seats Γ} (h : Seated .three S) (y : Fin 4096 → Kit Γ) :
    mine u S (eval g (cellKits u u pid S (listed y))) = mine u S (listed y) := by
  rw [eval_cellKits]
  simp only [mine, Named.mk.injEq]
  constructor <;> funext n c <;> split_ifs with m <;> try rfl
  all_goals
    have m' : ¬ Hidden (Γ := Γ.beside u) S c := not_not.2 m
    simp only [listed]; split_ifs with hn; swap; rfl
  · exact (if_neg m').trans (by simp only [dif_pos hn])
  · obtain ⟨p, -, e⟩ := mem_image.1 m
    rw [kitOf_piece _ _ _ _ (last_eq (Γ := Γ.beside u) h e ▸ (own_iff h e c).1 m), if_neg m']

variable {g} {σ : State Γ} {τ : Three.State (Γ.beside u)} (h : Link g σ τ) (a : Rho × Mat) (x : Γ.Party → Option Pair) (x' : Option Pair)
theorem answer_asks {m : Move Γ} (hm : Asks m) {i : Γ.Party} (hi : party m = i) (σ : State Γ) : answer a x (.move m) σ =
    (fun r => (m.back i r.1, { σ with keepers := update σ.keepers i r.2.1, log := r.2.2.map (Entry.recast (Γ := Γ.beside i) Γ.u) ++ σ.log })) <$>
      byParty i (alone (Γ := Γ.beside i) a (σ.key.map (held a.2 i)) (σ.keepers i) (m.recast i)) := by
  subst hi
  cases m <;> first | exact False.elim hm | rfl
theorem noDraw_alone {m : Move Γ} (hm : Asks m) (key k) : NoDraw (alone a key k m) := noDraw_map _ (nd_answer a none hm _)
include h
theorem link_keeper {i : Γ.Party} (hi : i = u → σ.bad = some u) {k k'} (e : Alike (Γ := Γ.beside i) g k k') (l : List (Entry .three Γ)) :
    let σ' := { σ with keepers := update σ.keepers i k, log := l ++ σ.log }
    let τ' := { τ with keepers := update τ.keepers i k', log := l.map (Entry.recast u) ++ τ.log }
    Link g σ' τ' ∧ Stays σ σ' τ τ' := by
  have ne (b : σ.bad = none) : u ≠ i := fun c => by rw [hi c.symm] at b; cases b
  refine ⟨⟨h.fits, h.dealt, h.key, h.attempts, h.making, fun j hj => ?_, fun b => ?_⟩, rfl, rfl, rfl, fun b => update_of_ne (ne b) .., l, rfl, rfl⟩
  · by_cases c : j = i
    · subst c; simpa only [update_self] using e
    · simpa only [update_of_ne c] using h.keepers j hj
  · exact (update_of_ne (ne b) ..).trans (h.empty b)
theorem link_making (pid) {P P'} (e : Option.Rel (Made g pid) P P') (n : ℕ) :
    let σ' := { σ with making := update σ.making pid P, attempts := σ.attempts + n }
    let τ' := { τ with making := update τ.making pid P', attempts := τ.attempts + n }
    Link g σ' τ' ∧ Stays σ σ' τ τ' := by
  refine ⟨?_, ?_⟩ <;> constructor <;> dsimp only
  exacts [h.fits, h.dealt, h.key, by rw [h.attempts], rel_update (R := fun pid => Option.Rel (Made g pid)) h.making pid e, h.keepers, h.empty,
    fun _ => rfl, ⟨[], rfl, rfl⟩]
theorem both_request {m : Move Γ} (hm : Asks m) {i : Γ.Party} (hp : party m = i) (hi : i = u → σ.bad = some u) :
    Both (fun r r' => r.1 = m.back u r'.1 ∧ Link g r.2 r'.2 ∧ Stays σ r.2 τ r'.2 ∧ r.2.making = σ.making)
      (fixed (pull u g) (answer a x (.move m) σ)) (fixed g (Three.answer a x' (m.recast u) τ)) := by
  rw [answer_asks a x hm hp]
  refine Both.evals (noDraw_map _ (noDraw_byParty _ (noDraw_alone a (hm.recast _) _ _))) (nd_answer _ _ (hm.recast u) _) ?_
  obtain ⟨e, k', e', e''⟩ := tw_request g a x' hm hp h.key (h.keepers _ hi)
  rw [eval_map, eval_party, e'']
  have := link_keeper h hi e' ((eval (sight g i) (alone (Γ := Γ.beside i) a (σ.key.map (held a.2 i)) (σ.keepers i) (m.recast i))).2.2.map
    (Entry.recast (Γ := Γ.beside i) Γ.u))
  rw [List.map_map] at this
  exact ⟨e, this.1, this.2, rfl⟩
theorem both_keep {i : Γ.Party} (pid) (hi : i = u → σ.bad = some u) :
    Both (fun r r' => Link g r.2 r'.2 ∧ Stays σ r.2 τ r'.2 ∧ r.2.making = σ.making)
      (fixed (pull u g) (answer a x (.move (.keep i pid)) σ)) (fixed g (Three.answer (Γ := Γ.beside u) a x' (.keep i pid) τ)) := by
  have same : Link g σ τ ∧ Stays σ σ τ τ ∧ σ.making = σ.making := ⟨h, ⟨rfl, rfl, rfl, fun _ => rfl, [], rfl, rfl⟩, rfl⟩
  refine Both.pure ?_
  by_cases c : i = u
  · subst c
    rw [if_pos (show i ∈ σ.bad from hi rfl)]
    split
    · rw [dif_neg fun e => e.1 rfl]; exact same
    · exact same
  have nb : i ∉ σ.bad := fun b => c (h.fits i b)
  have idle : { σ with keepers := update σ.keepers i (σ.keepers i) } = σ := by rw [update_eq_self]
  rw [if_neg nb]
  have := h.making pid
  generalize σ.making pid = P, τ.making pid = P' at this
  rcases this with @⟨⟨S, J, J', y⟩, ⟨_, _, _, y'⟩, ⟨⟩, sz, e⟩ | _
  · rcases e with @⟨⟨_, Y⟩, ⟨toss, y'⟩, rfl, w⟩ | _
    · simp only [keep]
      by_cases m : ∃ p, S p = i
      · rw [dif_pos m, dif_pos ⟨c, m⟩]
        have := link_keeper h hi ((h.keepers i hi).keep (pid := pid) (P := ⟨S, m.choose, toss, J, 0, J', 0, (mine i S Y).recast i⟩)
          (P' := ⟨S, m.choose, toss, J, 0, J', 0, y'⟩) ⟨rfl, m.choose_spec, sz.1, rfl, sz.2.2.2.2.2, fun n hn b own => by
            simp only [Named.recast, mine, if_pos (show i ∈ S.group b from own)]; exact w n hn b⟩) []
        exact ⟨this.1, this.2, trivial⟩
      · rw [dif_neg m, dif_neg fun e => m e.2, idle]; exact ⟨h, same.2.1, trivial⟩
    · simp only [keep, idle]; exact ⟨h, same.2.1, trivial⟩
  · simp only [keep, idle]; exact ⟨h, same.2.1, trivial⟩
theorem both_pool (S J J') :
    Both (fun r r' => r.1 = r'.1 ∧ Link g r.2 r'.2 ∧ Stays σ r.2 τ r'.2 ∧
        r.2.making = r.1.elim σ.making fun pid => update σ.making pid (σ.making pid <|> some ⟨S, J, J', none⟩))
      (fixed (pull u g) (answer a x (.move (.pool S J J')) σ)) (fixed g (Three.answer (Γ := Γ.beside u) a x' (.pool S J J') τ)) := by
  simp only [answer, Three.answer]
  by_cases c : σ.key.isSome ∧ Sized S J J'
  · rw [if_pos c, if_pos (show τ.key.isSome ∧ Sized (Γ := Γ.beside u) S J J' from h.key ▸ c)]
    refine Both.draw _ fun pid => Both.pure ?_
    have := link_making h pid (P := σ.making pid <|> some ⟨S, J, J', none⟩) (P' := τ.making pid <|> some ⟨S, J, J', none⟩) (by
      have := h.making pid
      generalize σ.making pid = P, τ.making pid = P' at this
      cases this with
      | some e => exact .some e
      | none => exact .some ⟨rfl, c.2, .none⟩) 0
    exact ⟨rfl, this.1, this.2, by dsimp only [Option.elim]⟩
  · rw [if_neg c, if_neg (show ¬ (τ.key.isSome ∧ Sized (Γ := Γ.beside u) S J J') from h.key ▸ c)]
    exact Both.pure ⟨rfl, h, ⟨rfl, rfl, rfl, fun _ => rfl, [], rfl, rfl⟩, rfl⟩
/-- The toss, from the values y that are named below. -/
theorem both_toss (pid) (y : Named Γ) :
    Both (fun r r' => r.1 = r'.1 ∧ Link g r.2 r'.2 ∧ Stays σ r.2 τ r'.2 ∧ (r.1 = none ∧ r.2.making = σ.making ∨ ∃ toss P, r.1 = some toss ∧ σ.making pid = some P ∧
        r.2.making = update σ.making pid (some { P with tossed := some (toss, eval g (cellKits u u pid P.S y)) })))
      (fixed g (((σ.making pid).filter fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa).elim (pure (none, σ)) fun P => do
        let Y ← cellKits u u pid P.S y; let toss ← sample (unif Hash)
        pure (some toss, { σ with making := update σ.making pid (some { P with tossed := some (toss, Y) }), attempts := σ.attempts + P.J })))
      (fixed g (Three.answer a x' (.toss pid (y.recast u)) τ)) := by
  simp only [Three.answer]
  have := rel_filter (h.making pid) (P := fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa) (P' := fun P => P.tossed.isNone ∧ τ.attempts + P.J ≤ Γ.Qa)
    (by rintro ⟨S, J, J', y⟩ ⟨_, _, _, y'⟩ ⟨⟨⟩, -, e⟩; rw [h.attempts]; cases e <;> rfl)
  have sub (P) (e : (σ.making pid).filter (fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa) = some P) : σ.making pid = some P :=
    (Option.filter_eq_some_iff.1 e).1
  generalize (σ.making pid).filter _ = P, (τ.making pid).filter _ = P' at this sub
  rcases this with @⟨⟨S, J, J', z⟩, ⟨_, _, _, z'⟩, ⟨⟩, sz, -⟩ | _
  · refine Both.left (noDraw_cellKits _ _ _ _) (Both.draw _ fun toss => Both.pure ?_)
    have := link_making h pid (P := some ⟨S, J, J', some (toss, eval g (cellKits u u pid S y))⟩) (P' := some ⟨S, J, J', some (toss, y.recast u)⟩)
      (.some ⟨rfl, sz, .some ⟨rfl, whole_cells g pid S y⟩⟩) J
    exact ⟨rfl, this.1, this.2, .inr ⟨toss, _, rfl, sub _ rfl, by dsimp only⟩⟩
  · exact Both.pure ⟨rfl, h, ⟨rfl, rfl, rfl, fun _ => rfl, [], rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
end Ogive.Three.Adaptive
