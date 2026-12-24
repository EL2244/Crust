import Gyre.Keyed.Quantum.Proof.FollowDeal
/-! # Follows: the move disclose -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
  {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The process of the late game in a batch is the twin of the one dealer. -/
theorem Rel.the_member (R : Rel T z ω u v) {ν inl} (S : Sound T z ν inl enc u.1 u.2) (hν : Apart p ν) (hc : ¬ Clash u.2) {k : ℕ} {w b y}
    (hw : u.1.state.procs[k]? = some w) (hb : w.batch = some b) (hy : v.2.procs[k]? = some y) : v.2.member b.sid w.party = some (y, k) := by
  obtain ⟨y', hy', tw⟩ := R.procs k w hw
  cases hy.symm.trans hy'
  unfold Late.State.member
  rcases hf : v.2.procs.zipIdx.find? _ with _ | ⟨y₂, k₂⟩
  · exact absurd (by simp [tw.party, tw.batch, hb]) (List.find?_eq_none.1 hf (y, k) (List.mem_zipIdx_iff_getElem?.2 hy))
  have h₁ : v.2.procs[k₂]? = some y₂ := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hf)
  have h₂ := List.find?_some hf
  simp only [decide_eq_true_eq] at h₂
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, u.1.state.procs[k₂]? = some w₂ :=
    ⟨_, List.getElem?_eq_getElem (R.length ▸ (List.getElem?_eq_some_iff.1 h₁).1)⟩
  obtain ⟨y₃, hy₃, tw₂⟩ := R.procs k₂ w₂ hw₂
  cases h₁.symm.trans hy₃
  have h₃ := h₂.2
  rw [tw₂.batch, Option.map_map] at h₃
  obtain ⟨b₂, hb₂, e⟩ := Option.map_eq_some_iff.1 h₃
  cases S.one hν hc hw₂ hw hb₂ hb e (tw₂.party.symm.trans h₂.1)
  cases hy.symm.trans h₁; rfl
theorem Twins.voted {c} {l l' : Log p π} {s x y sid d} (tw : Twins c l s x y) (sub : l ⊆ l') (hc : ¬ Clash l') (hd : d ∈ x.said)
    (hl : (.statement 7 sid 0 0, d) ∈ l') : Late.Claim.vote ∈ y.said.map (·.1) := by
  have := tw.said
  generalize x.said = A, y.said = B at this hd
  induction this with
  | nil => cases hd
  | @cons a a' _ _ h _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    swap; · exact List.mem_cons_of_mem _ (ih hd)
    obtain ⟨b, -, h⟩ := h
    rcases a' with ⟨V | ⟨V, e⟩ | _, r⟩
    · obtain ⟨k, h, n⟩ := h; exact (n (Node.statement.inj (same hc (sub h) hl)).1).elim
    · obtain ⟨k, w, h, g⟩ := h
      rw [(Node.statement.inj (same hc (sub h) hl)).2.2.2] at g
      exact (nonzero hc (sub g)).elim
    · exact List.mem_cons_self
/-- The proofs after the sieve, and whether the process discloses. -/
def votes (T : Table p π) (m : Mem p π) (x : Proc p π) (b : Batch p π) (τ : Proofs p π) : Proofs p π :=
  if (b.sid, x.party) ∈ m.opened then τ else valid' m.state x b (fun _ => T.hash (.statement 7 b.sid 0 0)) τ
def Opens (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (enc : Use × Digest → Bytes) (m : Mem p π) (x : Proc p π) (b : Batch p π) (τ : Proofs p π) : Prop :=
  T.hash (.statement 7 b.sid 0 0) ∈ x.said ∧
    p.T ≤ #(insert x.party (validV T z ν True enc m m.book x b (fun _ => T.hash (.statement 7 b.sid 0 0)) (votes T m x b τ)))
theorem gives_disclose (ν) {m : Mem p π} {n : ℕ} {c x b} (hc : m.state.record = some c) (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) (τ) :
    Gives T z ν True m m.book (do drive enc mat Γ H E z.public (← sieve Γ H E m (.disclose n τ)) m.state)
      (if Opens T z ν enc m x b τ then { keys := List.ofFn x.out ++ List.ofFn x.coins } else {}, m.state) {.statement 7 b.sid 0 0} := by
  have s : Gives T z ν True m m.book (sieve Γ H E m (.disclose n τ)) (.disclose n (votes T m x b τ)) ∅ := by
    unfold votes
    by_cases ho : (b.sid, x.party) ∈ m.opened
    · simp only [sieve, Move.proc, hx, hb, ho, if_true]; exact .pure _
    · cases hs : live x <;> simp only [sieve, Move.proc, hx, hb, hs, ho, if_false] <;> exact ((Gives.hash _).map _).mono rfl (by simp)
  refine .next s ?_
  simp only [drive, Move.proc, hc, hx, hb, Option.elim_some, step]
  exact .next (.hash _) (.next (gives_valid enc x b _ _) (.done (by unfold Opens; congr) (by simp)))
theorem gives_closed (ν) {m : Mem p π} {n : ℕ} (h : m.state.record = none ∨ ∀ x ∈ m.state.procs[n]?, x.batch = none) (τ) :
    Gives T z ν True m m.book (do drive enc mat Γ H E z.public (← sieve Γ H E m (.disclose n τ)) m.state) ({}, m.state) ∅ := by
  have s : ∃ τ', Gives T z ν True m m.book (sieve Γ H E m (.disclose n τ)) (.disclose n τ') ∅ := by
    rcases hx : m.state.procs[n]? with _ | x
    · exact ⟨τ, by simp only [sieve, Move.proc, hx]; exact .pure _⟩
    rcases hb : x.batch with _ | b
    · exact ⟨τ, by simp only [sieve, Move.proc, hx, hb]; exact .pure _⟩
    by_cases ho : (b.sid, x.party) ∈ m.opened
    · exact ⟨τ, by simp only [sieve, Move.proc, hx, hb, ho, if_true]; exact .pure _⟩
    · exact ⟨_, by cases hs : live x <;> simp only [sieve, Move.proc, hx, hb, hs, ho, if_false] <;> exact ((Gives.hash _).map _).mono rfl (by simp)⟩
  obtain ⟨τ', s⟩ := s
  refine .next s ?_
  rcases hc : m.state.record with _ | c
  · simp only [drive, hc]; exact .done rfl (by simp)
  rcases hx : m.state.procs[n]? with _ | x
  · simp only [drive, Move.proc, hc, hx]; exact .done rfl (by simp)
  · have := (h.resolve_left (by simp [hc])) x hx
    simp only [drive, Move.proc, hc, hx, this]; exact .done rfl (by simp)
theorem moveAt_disclose {m : Mem p π} {n τ a A} (h : Gives T z (nth ω.2) True m m.book
      (do drive enc mat Γ H E z.public (← sieve Γ H E m (.disclose n τ)) m.state) (a, m.state) A) (l) :
    ∃ l', After T l l' A ∧ onT T (moveAt 3 z ω enc mat Γ H E (.disclose n τ) m l) = pure (a, { m with
      opened := if a.keys ≠ [] then ((m.state.procs[n]?).bind fun x => x.batch.map (·.sid, x.party)).toList ++ m.opened else m.opened }, l') := by
  obtain ⟨l', e, s⟩ := h l
  refine ⟨l', s, ?_⟩
  have := onT_inside T z (nth ω.2) True m (do drive enc mat Γ H E z.public (← sieve Γ H E m (.disclose n τ)) m.state) l
  unfold moveAt onT at *
  rw [eq_self (3 : Stage)]
  simp only [via_map, show ¬ (3 : Stage).val < 2 by decide, if_false, this, e, map_pure, true_and, Move.proc]
theorem opens_cut (R : Rel T z ω u v) {x s₀ m₀ p₀} (b τ) :
    Opens (cut T v.2) z 0 enc v.1 { x with s1 := s₀, mine := m₀, points := p₀ } b τ = Opens T z (nth ω.2) enc u.1 x b τ := by
  have e : ∀ y, valid' v.1.state { x with s1 := s₀, mine := m₀, points := p₀ } b y τ = valid' u.1.state x b y τ := fun y => funext fun i => by
    have (P : Proc p π → Prop) (hP : ∀ w a b c, P { w with s1 := a, mine := b, points := c } ↔ P w) :
        (∃ w ∈ v.1.state.procs, P w) ↔ ∃ w ∈ u.1.state.procs, P w := by
      have := R.shadows
      generalize u.1.state.procs = A, v.1.state.procs = B at this
      induction this with
      | nil => rfl
      | cons h _ ih => simp only [List.mem_cons, exists_eq_or_imp, ih]; rw [h, hP]
    unfold valid'
    rcases τ i with _ | t | t
    exacts [rfl, if_congr (or_congr Iff.rfl (this (fun w => w.party = i ∧ w.batch.map (·.sid) = some b.sid ∧ y i ∈ w.said ∧
      (w.keys x.party).isSome) fun _ _ _ _ => Iff.rfl)) rfl rfl, rfl]
  have tg (k sid i l y) : tagV (cut T v.2) z 0 True v.1 k sid i l y = tagV T z (nth ω.2) True u.1 k sid i l y := by
    unfold tagV; rw [rd_cut T z 0 (nth ω.2) True True v.1 u.1 v.2 (.tagKey ..) trivial, rd_cut T z 0 (nth ω.2) True True v.1 u.1 v.2 (.tag ..) trivial]
  have vv (y τ') : validV (cut T v.2) z 0 True enc v.1 u.1.book { x with s1 := s₀, mine := m₀, points := p₀ } b y τ' =
      validV T z (nth ω.2) True enc u.1 u.1.book x b y τ' := by
    unfold validV; simp only [tg]
  unfold Opens votes
  rw [cut_hash, R.opened, R.book, e, vv]
theorem step_disclose : Step.Disclose := by
  intro p π T z ω enc mat Γ G H E hp hT hr he hω n τ u v hc S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ?_
  have rec₀ : v.1.state.record = u.1.state.record := by rw [R.state]
  have len := R.shadows.length_eq
  by_cases live : ∃ c x b, u.1.state.record = some c ∧ u.1.state.procs[n]? = some x ∧ x.batch = some b
  swap
  · have h : u.1.state.record = none ∨ ∀ x ∈ u.1.state.procs[n]?, x.batch = none := by
      rcases hc : u.1.state.record with _ | c
      exacts [.inl rfl, .inr fun x hx => Option.eq_none_iff_forall_ne_some.2 fun b hb => live ⟨c, x, b, hc, hx, hb⟩]
    have h' : v.1.state.record = none ∨ ∀ x ∈ v.1.state.procs[n]?, x.batch = none := h.imp rec₀.trans fun h x hx => by
      obtain ⟨w, hw⟩ : ∃ w, u.1.state.procs[n]? = some w := ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 hx).1)⟩
      obtain ⟨_, _, _, e⟩ := R.shadow hw
      cases e.symm.trans hx; exact h w hw
    obtain ⟨l', a, e⟩ := moveAt_disclose (gives_closed (T := T) (z := z) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) (nth ω.2) h τ) u.2
    have g := fun (β : Type) => sim_gives (β := β) T z ω mat Γ H E (gives_closed (T := cut T v.2) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) 0 h' τ)
    rw [e]
    have : sim T ω mat Γ H E (mimic z enc mat Γ H E (.disclose n τ) v.1) v.2 = pure (({}, v.1), v.2) := by
      unfold mimic
      rcases hx : v.1.state.procs[n]? with _ | x
      · cases v.1.state.record <;> simp only [Move.proc, hx, g] <;> rfl
      · simp only [Move.proc, hx, LawfulMonad.bind_assoc, g, pure_bind]; cases x.batch <;> rfl
    rw [this]
    exact Cp.pure fun _ => ⟨rfl, R.mono_log a.1.subset⟩
  obtain ⟨c, x, b, hrec, hx, hb⟩ := live
  obtain ⟨s₀, m₀, p₀, hx'⟩ := R.shadow hx
  obtain ⟨l', a, e⟩ := moveAt_disclose (gives_disclose (T := T) (z := z) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) (nth ω.2) hrec hx hb τ) u.2
  have g := fun (β : Type) => sim_gives (β := β) T z ω mat Γ H E
    (gives_disclose (T := cut T v.2) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) 0 (rec₀.trans hrec) hx' hb τ)
  simp only [opens_cut R] at g
  rw [e]
  unfold mimic
  simp only [Move.proc, hx', LawfulMonad.bind_assoc, g, pure_bind, hb, hx, Option.bind_some, Option.map_some, Option.toList_some]
  by_cases ok : Opens T z (nth ω.2) enc u.1 x b τ
  swap
  · simp only [if_neg ok, ne_eq, not_true_eq_false, if_false, if_true]
    exact Cp.pure fun _ => ⟨rfl, R.mono_log a.1.subset⟩
  have ne : List.ofFn x.out ++ List.ofFn x.coins ≠ [] := fun h => by
    have := congrArg List.length h
    rw [List.length_append, List.length_ofFn, List.length_nil] at this
    have := x.party.pos; omega
  have R' := Rel.mono_log (m := u.1) a.1.subset R
  clear e g
  rw [if_pos ok]
  generalize List.ofFn x.out ++ List.ofFn x.coins = K at ne
  simp only [ne_eq, ne, not_false_eq_true, if_true, if_false, R.opened]
  by_cases ho : (b.sid, x.party) ∈ u.1.opened
  · rw [if_pos ho]
    have mem (c) : c ∈ (b.sid, x.party) :: u.1.opened ↔ c ∈ u.1.opened := ⟨fun h => (List.mem_cons.1 h).elim (· ▸ ho) id, List.mem_cons_of_mem _⟩
    refine Cp.pure fun _ => ⟨rfl, { R' with
      opened := rfl, shown := fun c l h => R.shown c l (h.imp id (mem c).1), disclosed := fun c h => R.disclosed c ((mem c).1 h)
      pads := fun n x y a b c d e i hi => (R.pads n x y a b c d e i hi).trans (padKey_congr ..)
      filled := fun k w w' h h' c hc g hg => (R.filled k w w' h h' c hc g hg).imp id (.imp id fun f n => f (mt (mem _).2 n)) }⟩
  rw [if_neg ho]
  by_cases cl : Clash l'
  · exact Cp.of_leaves _ (Q := fun y => Clash y.2.2) cl fun _ _ a b => (b a).elim
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have F := S.procs n x hx
  have hν := apart_of hω
  have hl := a.2.1 _ rfl
  have vote {k : ℕ} {w} (hw : u.1.state.procs[k]? = some w) (h : w.batch.map (·.sid) = some b.sid) (s : T.hash (.statement 7 b.sid 0 0) ∈ w.said) :
      ∃ y ∈ v.2.member b.sid w.party, Late.Claim.vote ∈ y.1.said.map (·.1) := by
    obtain ⟨y, hy, tw⟩ := R.procs k w hw
    obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.1 h
    exact ⟨(y, k), e ▸ R.the_member S hν hc hw hb' hy, tw.voted a.1.subset cl s hl⟩
  have cond : Late.Claim.vote ∈ y.said.map (·.1) ∧ p.T ≤ #{i | v.2.valid b.sid b.M .vote i} := by
    refine ⟨tw.voted a.1.subset cl ok.1 hl, ok.2.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩)⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact ⟨by rw [(F.listed b hb).2.1]; rfl, .inr (vote hx (by rw [hb]; rfl) ok.1)⟩
    obtain ⟨h₁, h₂⟩ := (mem_filter.1 hi).2
    refine ⟨h₁, or_iff_not_imp_left.2 fun hi => ?_⟩
    unfold votes valid' at h₂
    rw [if_neg ho] at h₂
    rcases ht : τ i with _ | t | s <;> simp only [ht] at h₂
    · by_contra no
      rw [if_neg fun h => no ?_] at h₂
      · exact h₂
      obtain ⟨w, hw, rfl, h₃, h₄, -⟩ := h.resolve_left hi
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
      exact vote hk h₃ h₄
    · obtain ⟨w, ⟨hw, rfl, h₃⟩, h₄⟩ := S.statement he a cl hi rfl h₂
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
      exact vote hk h₃ h₄
  rw [sim_bind, sim_ideal]
  have yb : y.batch = some (b.sid, b.M) := by rw [tw.batch, hb]; rfl
  simp only [Late.drive, Late.Move.proc, hy, yb, Option.elim_some, Late.step]
  erw [if_pos cond]
  simp only [act_pure, map_pure, pure_bind, face, Alg.getD_flat, tw.party]
  have st := R.streams n x hx b hb
  refine Cp.pure fun _ => ⟨rfl, { R' with
    opened := rfl, shown := fun c l h => ?_, disclosed := fun c h => ?_
    procs := fun n x h => (R'.procs n x h).imp fun _ a => ⟨a.1, a.2.disk rfl fun _ h => h⟩
    pads := fun n x y a b c d e i hi => (R.pads n x y a b c d e i hi).trans (padKey_congr ..)
    filled := fun k w w' h h' c hc g hg => (R.filled k w w' h h' c hc g hg).imp id (.imp id fun f q => ?_) }⟩
  · by_cases e : c = (b.sid, x.party)
    · subst e; simp only [Function.update_self, st, and_self]
    · simp only [Function.update_of_ne e]; exact R.shown c l (h.imp id fun h => (List.mem_cons.1 h).resolve_left e)
  · rcases List.mem_cons.1 h with rfl | h
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ (R.disclosed c h)]
  · have ne : (c.sid, w.party) ≠ (b.sid, x.party) := fun e => q (by rw [e]; exact List.mem_cons_self)
    simp only [Function.update_of_ne ne]
    exact f fun h => q (List.mem_cons_of_mem _ h)
end Gyre.Keyed.Typed.Lifted
