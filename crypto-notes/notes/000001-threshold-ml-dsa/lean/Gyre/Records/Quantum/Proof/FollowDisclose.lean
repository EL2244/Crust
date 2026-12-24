import Gyre.Records.Quantum.Proof.FollowDeal
import Gyre.Records.Quantum.Proof.FollowPass
/-! # Follows: the move disclose -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
  {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem Twins.voted {l l' : Log p π} {s x y sid d} (tw : Twins l s x y) (sub : l ⊆ l') (hc : ¬ Clash l') (hd : d ∈ x.said)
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
  if (b.sid, x.num x.party) ∈ m.opened then τ else valid' m.state x b (fun _ => T.hash (.statement 7 b.sid 0 0)) τ
def Opens (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (enc : Use × Digest → Bytes) (m : Mem p π) (x : Proc p π) (b : Batch p π) (τ : Proofs p π) : Prop :=
  T.hash (.statement 7 b.sid 0 0) ∈ x.said ∧
    x.duty.who.com.T ≤ #(insert x.party (validV T z ν True enc m m.book x b (fun _ => T.hash (.statement 7 b.sid 0 0)) (votes T m x b τ)))
theorem opens_cut (R : Rel T z ω u v) {x s₀ m₀ p₀} (b τ) :
    Opens (cut T v.2) z 0 enc v.1 { x with s1 := s₀, mine := m₀, points := p₀ } b τ = Opens T z (nth ω.2) enc u.1 x b τ := by
  unfold Opens votes
  rw [cut_hash, R.opened, R.book, valid'_shadow R x { x with s1 := s₀, mine := m₀, points := p₀ } rfl,
    validV_cut enc v.2 u.1 v.1 R.dealt 0 (nth ω.2) u.1.book x]
  rfl
section
variable [Inhabited π.kem.EK]
theorem gives_disclose (ν) {m : Mem p π} {n : ℕ} {x b} (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) (τ) :
    Gives T z ν True m m.book (do drive enc mat Γ H E z.public (← sieve Γ H E m (.disclose n τ)) m.state)
      (if Opens T z ν enc m x b τ then { keys := List.ofFn x.out ++ List.ofFn x.coins } else {}, m.state) {.statement 7 b.sid 0 0} := by
  have s : Gives T z ν True m m.book (sieve Γ H E m (.disclose n τ)) (.disclose n (votes T m x b τ)) ∅ := by
    unfold votes
    by_cases ho : (b.sid, x.num x.party) ∈ m.opened
    · simp only [sieve, Move.proc, hx, hb, ho, if_true]; exact .pure _
    · cases hs : live x <;> simp only [sieve, Move.proc, hx, hb, hs, ho, if_false] <;> exact ((Gives.hash _).map _).mono rfl (by simp)
  refine .next s ?_
  simp only [drive, Move.proc, hx, hb, Option.elim_some, step]
  exact .next (.hash _) (.next (gives_valid enc x b _ _) (.done (by unfold Opens; congr) (by simp)))
theorem gives_closed (ν) {m : Mem p π} {n : ℕ} (h : ∀ x ∈ m.state.procs[n]?, x.batch = none) (τ) :
    Gives T z ν True m m.book (do drive enc mat Γ H E z.public (← sieve Γ H E m (.disclose n τ)) m.state) ({}, m.state) ∅ := by
  rcases hx : m.state.procs[n]? with _ | x
  · simp only [sieve, Move.proc, hx, pure_bind, drive]; exact .pure _
  · simp only [sieve, Move.proc, hx, h x hx, pure_bind, drive]; exact .pure _
theorem moveAt_disclose {m : Mem p π} {n τ a A} (h : Gives T z (nth ω.2) True m m.book
      (do drive enc mat Γ H E z.public (← sieve Γ H E m (.disclose n τ)) m.state) (a, m.state) A) (l) :
    ∃ l', After T l l' A ∧ onT T (moveAt 3 z ω enc mat Γ H E (.disclose n τ) m l) = pure (a, { m with
      opened := if a.keys ≠ [] then ((m.state.procs[n]?).bind fun x => x.batch.map (·.sid, x.num x.party)).toList ++ m.opened else m.opened }, l') := by
  obtain ⟨l', e, s⟩ := h l
  refine ⟨l', s, ?_⟩
  have := onT_inside T z (nth ω.2) True m (do drive enc mat Γ H E z.public (← sieve Γ H E m (.disclose n τ)) m.state) l
  unfold moveAt onT at *
  rw [eq_self (3 : Stage)]
  simp only [noted, via_map, show ¬ (3 : Stage).val < 2 by decide, if_false, this, e, map_pure, true_and, Move.proc]
end
theorem step_disclose : Step.Disclose := by
  intro p π _ T z ω enc mat Γ G H E ⟨_, _, _, he⟩ _ hω n τ u v hc ht S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ht ?_
  have len := R.shadows.length_eq
  by_cases live : ∃ x b, u.1.state.procs[n]? = some x ∧ x.batch = some b
  swap
  · have h : ∀ x ∈ u.1.state.procs[n]?, x.batch = none := fun x hx => Option.eq_none_iff_forall_ne_some.2 fun b hb => live ⟨x, b, hx, hb⟩
    have h' : ∀ x ∈ v.1.state.procs[n]?, x.batch = none := fun x hx => by
      obtain ⟨w, hw⟩ : ∃ w, u.1.state.procs[n]? = some w := ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 hx).1)⟩
      obtain ⟨_, _, _, e⟩ := R.shadow hw
      cases e.symm.trans hx; exact h w hw
    obtain ⟨l', a, e⟩ := moveAt_disclose (gives_closed (T := T) (z := z) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) (nth ω.2) h τ) u.2
    have g := fun (β : Type) => sim_gives (β := β) T z ω mat Γ H E (gives_closed (T := cut T v.2) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) 0 h' τ)
    rw [e]
    have : sim T z ω mat Γ H E (mimic z enc mat Γ H E (.disclose n τ) v.1) v.2 = pure (({}, v.1), v.2) := by
      unfold mimic
      rcases hx : v.1.state.procs[n]? with _ | x
      · simp only [Move.proc, hx, g]; rfl
      · simp only [Move.proc, hx, LawfulMonad.bind_assoc, g, pure_bind]; cases x.batch <;> rfl
    rw [this]
    exact Cp.pure fun _ => ⟨rfl, R.mono_log a.1.subset⟩
  obtain ⟨x, b, hx, hb⟩ := live
  obtain ⟨s₀, m₀, p₀, hx'⟩ := R.shadow hx
  obtain ⟨l', a, e⟩ := moveAt_disclose (gives_disclose (T := T) (z := z) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) (nth ω.2) hx hb τ) u.2
  have g := fun (β : Type) => sim_gives (β := β) T z ω mat Γ H E
    (gives_disclose (T := cut T v.2) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) 0 hx' hb τ)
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
  by_cases ho : (b.sid, x.num x.party) ∈ u.1.opened
  · erw [if_pos ho]
    have mem (c) : c ∈ (b.sid, x.num x.party) :: u.1.opened ↔ c ∈ u.1.opened :=
      ⟨fun h => (List.mem_cons.1 h).elim (· ▸ ho) id, List.mem_cons_of_mem _⟩
    refine Cp.pure fun _ => ⟨rfl, { R' with
      opened := rfl, shown := fun c l ⟨w, hw, e, h⟩ => R.shown c l ⟨w, hw, e, h.imp id (mem _).1⟩
      disclosed := fun c h => R.disclosed c ((mem c).1 h)
      pads := fun n x y a b c d V e i hi hC => (R.pads n x y a b c d V e i hi hC).trans (padKey_congr ..)
      filled := fun k w w' h h' c hc g hg => (R.filled k w w' h h' c hc g hg).imp id (.imp id fun f n => f (mt (mem _).2 n)) }⟩
  erw [if_neg ho]
  by_cases cl : Clash l'
  · exact Cp.of_leaves _ (Q := fun y => Clash y.2.2) cl fun _ _ a b => (b a).elim
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have F := S.procs n x hx
  have hl := a.2.1 _ rfl
  have vote {k : ℕ} {w} (hw : u.1.state.procs[k]? = some w) (h : w.batch.map (·.sid) = some b.sid) (s : T.hash (.statement 7 b.sid 0 0) ∈ w.said) :
      ∃ y ∈ v.2.member b.sid w.party, Late.Claim.vote ∈ y.1.said.map (·.1) := by
    obtain ⟨y, hy, tw⟩ := R.procs k w hw
    obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.1 h
    exact ⟨(y, k), e ▸ R.member S hω hc hw hy hb', tw.voted a.1.subset cl s hl⟩
  have cond : Late.Claim.vote ∈ y.said.map (·.1) ∧ y.job.com.T ≤ #{i | v.2.valid b.sid b.M .vote i} := by
    rw [tw.com]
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
  simp only [act_pure, map_pure, pure_bind, face, Alg.getD_flat, tw.party, tw.num]
  have st := R.streams n x hx b hb
  refine Cp.pure fun _ => ⟨rfl, { R' with
    opened := rfl, shown := fun c l h => ?_, disclosed := fun c h => ?_
    procs := fun n x h => (R'.procs n x h).imp fun _ a => ⟨a.1, a.2.disk rfl rfl fun _ h => h⟩
    pads := fun n x y a b c d V e i hi hC => (R.pads n x y a b c d V e i hi hC).trans (padKey_congr ..)
    filled := fun k w w' h h' c hc g hg => (R.filled k w w' h h' c hc g hg).imp id (.imp id fun f q => ?_) }⟩
  · by_cases e : c = (b.sid, x.num x.party)
    · subst e
      dsimp only
      erw [Function.update_self, st]
      exact ⟨rfl, rfl⟩
    · dsimp only
      erw [Function.update_of_ne e]
      obtain ⟨w, hw, e', h⟩ := h
      exact R.shown c l ⟨w, hw, e', h.imp id fun h => (List.mem_cons.1 h).resolve_left e⟩
  · rcases List.mem_cons.1 h with rfl | h
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ (R.disclosed c h)]
  · have ne : (c.sid, w.num w.party) ≠ (b.sid, x.num x.party) := fun e => q (by rw [e]; exact List.mem_cons_self)
    dsimp only
    erw [Function.update_of_ne ne]
    exact f fun h => q (List.mem_cons_of_mem _ h)
end Gyre.Records.Typed.Lifted
