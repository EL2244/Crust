import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesFrame
/-! # Each spot is used once: moves of key generation, new parties and nonces -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

section Still
variable {α β σ : Type} {u : (s : Spot c) → s.V} {τ : Bool}
/-- No spot is used. -/
def Still (t t' : Trace c) : Prop := t'.read = t.read ∧ t'.fresh = t.fresh ∧ t'.twice = t.twice
theorem Still.refl (t : Trace c) : Still t t := ⟨rfl, rfl, rfl⟩
theorem Still.trans {t'' : Trace c} (h : Still t t') (h' : Still t' t'') : Still t t'' := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem still_pure (a : α) : Keeps u τ Still (pure a) := fun _ _ _ g => (go_pure.1 g).2 ▸ .refl _
theorem still_bind {p : Traced c α} {f : α → Traced c β} (h : Keeps u τ Still p) (h' : ∀ a, Keeps u τ Still (f a)) : Keeps u τ Still (p >>= f) :=
  fun _ _ _ g => let ⟨a, _, g1, g2⟩ := go_bind.1 g; (h _ _ _ g1).trans (h' a _ _ _ g2)
theorem still_draw (l : PMF α) : Keeps u τ Still (draw l) := fun _ _ _ g => go_draw.1 g ▸ .refl _
theorem still_each {n : ℕ} {f : Fin n → Traced c α} (h : ∀ i, Keeps u τ Still (f i)) : Keeps u τ Still (each n f) := by
  induction n with
  | zero => exact still_pure _
  | succ n ih => exact still_bind (h 0) fun _ => still_bind (ih fun i => h _) fun _ => still_pure _
theorem still_serve {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} (hh : ∀ x s, Keeps u τ Still (h x s)) (p : Prog Q R α) (s : σ) :
    Keeps u τ Still (serveT h p s) := fun t a t' g =>
  serves_keep (a := a.1) (s' := a.2) (fun _ x => Still t x) (fun x s _ _ _ _ i g => i.trans (hh x s _ _ _ g)) (.refl t) g
theorem still_front {n : ℕ} (h : n ≠ 0) : Keeps u τ Still (frontAt (c := c) n ([], [])) := by
  unfold frontAt
  rw [dif_neg]
  · exact still_draw _
  · rw [show cut ([], []) = 0 by unfold cut; rw [if_neg (by dsimp only; decide), if_neg (by dsimp only; decide)]]; exact h.symm
theorem still_raw (x) : Keeps u τ Still ((Where.none : Where c).raw x) := by
  have pairs {Γ : Type} [Fintype Γ] [Nonempty Γ] (P d) (f : Stream → Γ) : Keeps u τ Still (pairsAt (c := c) none P d f) :=
    still_each fun _ => still_each fun _ => Steady.ite (Steady.map (still_draw _)) (still_draw _)
  rcases x with ⟨y | y, t⟩ | y | _ | d | d | d
  · intro t a t' g; obtain ⟨_, _, g1, g2⟩ := go_bind.1 g; obtain ⟨rfl, rfl⟩ := go_pure.1 g1; exact still_front (by decide) _ _ _ g2
  · exact still_draw _
  · intro t a t' g; obtain ⟨_, _, g1, g2⟩ := go_bind.1 g; obtain ⟨rfl, rfl⟩ := go_pure.1 g1; exact still_front (by decide) _ _ _ g2
  · intro t a t' g; obtain ⟨_, _, g1, g2⟩ := go_bind.1 g; obtain ⟨rfl, rfl⟩ := go_pure.1 g1; exact still_draw _ _ _ _ g2
  all_goals exact still_bind (still_pure _) fun _ => pairs _ _ _
theorem still_cached (x T) : Keeps u τ Still (cached (.none : Where c) x T) := by
  rcases x with y | x
  · exact y.elim
  · simp only [cached]; split; exacts [still_pure _, Steady.map (still_raw _)]
/-- A move other than a join or round 3 uses no spot, if the request names no place. -/
theorem still_back {mv : Move c.p lock} (h1 : isJoin mv = false) (h3 : third mv = false) {v}
    (g : Go u τ (back ω .none mv B) t (v, B') t') : Still t t' := still_serve still_cached _ _ _ _ _ ((go_back h1 h3).1 g).2
end Still

theorem begin_step {u τ key q v} (g : Go u τ (step ω key q (k, B)) t (v, k', B') t') : ∃ t₀ t₁, Go u τ (probes key k q) t () t₀ ∧
    Go u τ (served ω key k q B) t₀ ((v, k'), B') t₁ ∧ ∃ nm bd, t' = { t₁ with named := nm, bad := bd } := by
  obtain ⟨_, t₀, g0, g⟩ := go_bind.1 g
  obtain ⟨⟨⟨v₁, k₁⟩, B₁⟩, t₁, g1, g⟩ := go_bind.1 g
  obtain ⟨_, _, g2, g⟩ := go_bind.1 g
  obtain ⟨_, _, g3, g⟩ := go_bind.1 g
  obtain ⟨e, rfl⟩ := go_pure.1 g
  cases e
  exact ⟨t₀, t₁, g0, g1, _, _, by rw [go_flag.1 g3, go_note.1 g2]⟩
theorem begin_le {u τ w mv v} (S : Solid ω B) (g : Go u τ (back ω w mv B) t (v, B') t') : B.Le B' :=
  ⟨(back_under g).1, (back_under g).2.1, (S.back g).2⟩
theorem Back.Le.refl (B : Back c) : B.Le B := ⟨.refl _, .refl _, .refl _⟩
theorem Upto.still {t₁ t₂} (h : Upto D k' t' B' t₁) (s : Still t₁ t₂) : Upto D k' t' B' t₂ :=
  ⟨s.2.2 ▸ h.clean, s.2.1 ▸ h.fresh, s.1 ▸ h.read, s.1 ▸ h.fronts⟩
theorem Firm.same (e1 : k'.procs = k.procs) (e2 : k'.signers = k.signers) (e3 : k'.echoes = k.echoes) (e4 : k'.asked = k.asked) : Firm k t k' :=
  ⟨fun _ e h s => ⟨e, e1 ▸ h, rfl, s⟩, fun _ e h => ⟨e, e1 ▸ h, rfl⟩, fun _ _ _ _ _ h => e2 ▸ h, e3 ▸ List.Subset.refl _,
    e4 ▸ List.Subset.refl _, fun _ h => .inl (e4 ▸ h)⟩
/-- The end of a request that uses no spot, or reads one nonce. -/
theorem begin_end {q v t₁ nm bd} (st : Stable k k') (o : Once D k t B) (g : Go D.u false (step ω D.zero q (k, B)) t (v, k', B') t')
    (e : t' = { t₁ with named := nm, bad := bd }) (f : Firm k t k') (le : B.Le B') (ea : k'.asked = k.asked) (ee : k'.echoes = k.echoes)
    (way : Upto D k' t' B' t → Upto D k' t' B' t₁) : Once D k' t' B' := by
  have l : Later D.u t t' := steady_later.step _ _ _ _ _ _ _ g
  have := (way (o.upto st f l.toGrows le)).flags nm bd
  rw [← e] at this
  exact this.once o st l le.1 ea (ee ▸ o.echoes)

theorem once_model (mv h) : OnceStep D (.inl ⟨.model mv, h⟩) := by
  intro ω k B t v k' B' t' m _ st o g _
  obtain ⟨t₀, t₁, g0, g1, nm, bd, e⟩ := begin_step g
  obtain ⟨-, rfl⟩ := go_pure.1 g0
  obtain ⟨y, g2, e2⟩ := serves_map.1 g1
  rw [serve_moves] at g2
  obtain ⟨mv, f⟩ := mv
  have one : ∃ a, Go D.u false (back ω .none mv B) t (a, B') t₁ ∧ y.2.2.procs = k.procs ∧ y.2.2.signers = k.signers ∧ y.2.2.echoes = k.echoes := by
    cases mv with
    | receive i r rc =>
      obtain ⟨a, B₁, t₂, g3, g4⟩ := serves_bind.1 g2
      obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 g4
      refine ⟨a, serves_call.1 g3, ?_⟩
      dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    | _ => obtain ⟨a, g3, rfl⟩ := serves_map.1 g2; exact ⟨a, serves_call.1 g3, rfl, rfl, rfl⟩
  obtain ⟨a, g3, e3, e4, e5⟩ := one
  cases e2
  exact begin_end st o g e (.same e3 e4 e5 rfl) (begin_le m.solid g3) rfl e5 fun w =>
    w.still (still_back (by cases mv <;> first | rfl | exact f.elim) (by cases mv <;> first | rfl | exact f.elim) g3)

theorem once_enrol (i r h) : OnceStep D (.inl ⟨.enrol i r, h⟩) := by
  intro ω k B t v k' B' t' m _ st o g _
  obtain ⟨t₀, t₁, g0, g1, nm, bd, e⟩ := begin_step g
  obtain ⟨-, rfl⟩ := go_pure.1 g0
  change Go _ _ (serveT _ (ite _ _ _) B) _ _ _ at g1
  split_ifs at g1
  · obtain ⟨e1, rfl, rfl⟩ := serves_pure.1 g1
    cases e1
    exact begin_end st o g e (.same rfl rfl rfl rfl) (.refl _) rfl rfl id
  obtain ⟨y, g2, e2⟩ := serves_map.1 g1
  rw [serve_moves] at g2
  simp only [Play.shim] at g2
  have fin (P : Prop) [Decidable P] (no : k.signers i r = none)
      (ey : y = if P then (true, .plain, k.toBook.put i r ⟨[], 0, []⟩) else (false, .skip, k.toBook)) : Firm k t k' ∧ k'.echoes = k.echoes := by
    cases e2
    split_ifs at ey <;> subst ey
    · refine ⟨⟨fun _ e h s => ⟨e, h, rfl, s⟩, fun _ e h => ⟨e, h, rfl⟩, fun s i' r' _ _ old z hz => ?_, List.Subset.refl _,
        List.Subset.refl _, fun _ h => .inl h⟩, rfl⟩
      by_cases c : i' = i ∧ r' = r
      · obtain ⟨rfl, rfl⟩ := c
        obtain rfl : z = ⟨[], 0, []⟩ := by simpa [Book.put, eq_comm] using hz
        simp
      · refine old z ?_
        by_cases c1 : i' = i
        · subst c1; simpa [Book.put, update_of_ne fun e : r' = r => c ⟨rfl, e⟩] using hz
        · simpa [Book.put, update_of_ne c1] using hz
    · exact ⟨.same rfl rfl rfl rfl, rfl⟩
  have ask : k'.asked = k.asked := by cases e2; rfl
  split_ifs at g2 with c1 c2 c3
  · obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 g2
    cases e2
    exact begin_end st o g e (.same rfl rfl rfl rfl) (.refl _) rfl rfl id
  all_goals
    have no : k.signers i r = none := Option.not_isSome_iff_eq_none.1 fun x => c1 (.inr x)
    obtain ⟨ready, B₁, t₂, g3, g4⟩ := serves_bind.1 g2
    obtain ⟨ey, rfl, rfl⟩ := serves_pure.1 g4
    obtain ⟨f, ee⟩ := fin _ no ey.symm
  · obtain ⟨a, g5, -⟩ := serves_map.1 g3
    exact begin_end st o g e f (begin_le m.solid (serves_call.1 g5)) ask ee fun w => w.still (still_back rfl rfl (serves_call.1 g5))
  all_goals
    obtain ⟨-, rfl, rfl⟩ := serves_pure.1 g3
    exact begin_end st o g e f (.refl _) ask ee id

theorem once_start (j r τ h) : OnceStep D (.inl ⟨.start j r τ, h⟩) := by
  intro ω k B t v k' B' t' m m' st o g _
  obtain ⟨t₀, t₁, g0, g1, nm, bd, e⟩ := begin_step g
  obtain ⟨-, rfl⟩ := go_pure.1 g0
  change Go _ _ (serveT _ (ite _ _ _) B) _ _ _ at g1
  split_ifs at g1
  · obtain ⟨e1, rfl, rfl⟩ := serves_pure.1 g1
    cases e1
    exact begin_end st o g e (.same rfl rfl rfl rfl) (.refl _) rfl rfl id
  obtain ⟨a, B₁, t₂, g2, g3⟩ := serves_bind.1 g1
  have g2 := serves_play.1 g2
  have le := begin_le m.solid g2
  have sl := still_back rfl rfl g2
  rcases a with _ | n
  · obtain ⟨e1, rfl, rfl⟩ := serves_pure.1 g3
    cases e1
    exact begin_end st o g e (.same rfl rfl rfl rfl) le rfl rfl fun w => w.still sl
  obtain ⟨_, _, _, un⟩ := back_under g2
  have new : j ∉ c.Ch ∧ n = B.s.batches.length := by
    simp only [answerAt, answer, answerWith, under_pure] at un
    split at un
    · split_ifs at un with c1
      · exact ⟨c1.1, (Option.some.inj (congrArg Prod.fst un)).symm⟩
      · cases congrArg Prod.fst un
    · cases congrArg Prod.fst un
  have no : k.procs n = none := Option.eq_none_iff_forall_not_mem.2 fun e he => by
    have := (m.numbered.procs n e he).1; rw [m.counts.1, ← new.2] at this; exact lt_irrefl _ this
  obtain ⟨ν, B₂, t₃, g4, g5⟩ := serves_bind.1 g3
  obtain ⟨rfl, g6⟩ := serves_own.1 g4
  obtain ⟨-, rfl⟩ := go_use.1 g6
  obtain ⟨e1, rfl, rfl⟩ := serves_pure.1 g5
  cases e1
  have keep (n') (e') (he : e' ∈ k.procs n') : e' ∈ update k.procs n (some ⟨j, r, c.size τ, 0, .new _, [], [], n, τ⟩) n' := by
    rwa [update_of_ne fun x => by rw [x, no] at he; cases he]
  refine begin_end st o g e ⟨fun n' e' h s => ⟨e', keep _ _ h, rfl, s⟩, fun n' e' h => ⟨e', keep _ _ h, rfl⟩, fun _ _ _ _ _ h => h,
    List.Subset.refl _, List.Subset.refl _, fun _ h => .inl h⟩ le rfl rfl fun w => ?_
  rw [zero_key (x := .inl j) (y := .inl j) new.1 new.1]
  exact (w.still sl).usedHid m' ⟨(shaped_own (j := ⟨0, by have := c.valid.1; omega⟩)).2 new.1, rfl⟩ (.inl ⟨n, _, update_self .., rfl⟩)

theorem once_nonce (i r h) : OnceStep D (.inl ⟨.nonce i r, h⟩) := by
  intro ω k B t v k' B' t' m m' st o g _
  obtain ⟨t₀, t₁, g0, g1, nm, bd, e⟩ := begin_step g
  obtain ⟨-, rfl⟩ := go_pure.1 g0
  change Go _ _ (serveT _ (toParty k (k.signers i r) _ _ _) B) _ _ _ at g1
  have idle {a} (g1 : Go D.u false (serveT (serve ω .none) (pure (a, k)) B) t ((v, k'), B') t₁) : Once D k' t' B' := by
    obtain ⟨e1, rfl, rfl⟩ := serves_pure.1 g1
    cases e1
    exact begin_end st o g e (.same rfl rfl rfl rfl) (.refl _) rfl rfl id
  unfold toParty at g1
  rcases hz : k.signers i r with _ | z <;> rw [hz] at g1
  · exact idle g1
  dsimp only at g1
  split_ifs at g1
  any_goals exact idle g1
  have hi := ((m.good _ (.refl _)).signers.ok i r z hz).1
  obtain ⟨a, B₁, t₂, g2, g3⟩ := serves_bind.1 g1
  have g2 := serves_play.1 g2
  obtain ⟨ν, B₂, t₃, g4, g5⟩ := serves_bind.1 g3
  obtain ⟨rfl, g6⟩ := serves_own.1 g4
  obtain ⟨-, rfl⟩ := go_use.1 g6
  obtain ⟨e1, rfl, rfl⟩ := serves_pure.1 g5
  cases e1
  refine begin_end st o g e ⟨fun _ e h s => ⟨e, h, rfl, s⟩, fun _ e h => ⟨e, h, rfl⟩, fun s i' r' n old out z' hz' => ?_,
    List.Subset.refl _, List.Subset.refl _, fun _ h => .inl h⟩ (begin_le m.solid g2) rfl rfl fun w => ?_
  · by_cases c0 : i' = i ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := c0
      obtain rfl : z' = { z with live := z.live ++ [ofFn ν], issued := z.issued + 1 } := by simpa [Notes.put, Book.put, eq_comm] using hz'
      intro mem
      rcases List.mem_append.1 mem with x | x
      · exact out z hz x
      · have := num_one m'.numbered (List.mem_append_left _ old) (List.mem_append_right _ List.mem_cons_self) (.inl (List.mem_singleton.1 x))
        have lt := (m.numbered.given _ _ _ _ old).1
        simp only [Prod.mk.injEq] at this
        omega
    · refine out z' ?_
      by_cases c1 : i' = i
      · subst c1; simpa [Notes.put, Book.put, update_of_ne fun e : r' = r => c0 ⟨rfl, e⟩] using hz'
      · simpa [Notes.put, Book.put, update_of_ne c1] using hz'
  · rw [zero_key (x := .inr i) (y := .inr i) hi hi]
    exact (w.still (still_back rfl rfl g2)).usedHid m' ⟨((shaped_own (a := ⟨0, by have := c.valid.2.2.1; omega⟩)).1 hi).2, rfl⟩
      (.inr (.inl ⟨_, i, _, _, List.mem_append_right _ List.mem_cons_self, rfl⟩))
end Refine.GyreHelpedBatch.Play.Hashed
