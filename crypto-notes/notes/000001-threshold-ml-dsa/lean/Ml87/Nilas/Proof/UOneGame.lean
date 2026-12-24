import Ml87.Nilas.Proof.UPre
-- A copy of `Nilas.Proof.UOneGame` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step B, first part: the games in which Offer `u` makes a run of their group are one game -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {u start s : ℕ} {g : ℕ × ℕ}
  {γ : (z : All P I) → All.Ans P I z}

/-- Run `u` is a run of `g`. -/
abbrev Owns (u : ℕ) (g : ℕ × ℕ) (d : Desk P I U) : Prop := who d.s.2 u = some g
theorem avg_zero {α : Type} {p : PMF α} {F : α → ℝ≥0∞} (h : ∀ a ∈ p.support, F a = 0) : avg p F = 0 :=
  le_antisymm ((avg_le_avg fun a ha => (h a ha).le).trans (avg_const _ 0).le) zero_le
theorem startAt_regroup (n G) : startAt P I U W n G s = (fun y => (y.1, regroup G y.2.1, y.2.2)) <$> startAt P I U W n none s := by
  have e (a) : first P I U n G a = (fun y => (y.1, regroup G y.2)) <$> first P I U n none a := by
    simp only [first, _root_.map_bind, map_pure]
  simp only [startAt, below, e, Common.serve_map, _root_.map_bind, Functor.map_map]
theorem startAt_pre (n) : ∀ y ∈ (fixed γ (startAt P I U W n none s)).support, y.2.1.grp = none ∧ Pre u y.2.1 :=
  leaves_fixed γ (leaves_seq _ fun _ => Leaves.map _ (leaves_out
    (E := fun y : ((Rho × Mat) × List I.PK) × Desk P I U => y.2.grp = none ∧ Pre u y.2) (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure ⟨rfl, Nat.zero_le _, fun _ _ => rfl⟩) _ _))
/-- Past Offer `u`, a move keeps the group and the owner of run `u`. -/
theorem post_out (J pick) (x : Move P I) (d : Desk P I U) : Leaves (fun y => (d.flag ≠ .fair → y.2.flag = d.flag) ∧
    (∀ g, d.grp = some g → y.2.grp = some g) ∧ (u < d.s.2.next → u < y.2.s.2.next ∧ who y.2.s.2 u = who d.s.2 u))
    (host P I J pick start x d) := by
  by_cases hx : Move.isOffer' x
  swap
  · exact (calm_host _ _ _ x hx d).mono fun y k => ⟨k.2.2, fun _ e => k.2.1.trans e, fun l => ⟨k.1.2 ▸ l, k.1.1.who u⟩⟩
  cases x with
  | offer p L i =>
    refine (made_host _ _ _ p L i d).mono fun y k => ⟨k.1, ?_⟩
    obtain ⟨-, k⟩ := k
    by_cases c : y.1.isOk
    · rw [if_pos c] at k
      exact ⟨fun g e => by rw [k.2, e, if_neg nofun], fun l => ⟨by rw [k.1.next]; omega, by rw [k.1.who, if_neg l.ne]⟩⟩
    · rw [if_neg c] at k
      exact ⟨fun g e => k.2.2.trans e, fun l => ⟨l.trans_le k.1.next, k.1.who u⟩⟩
  | _ => exact hx.elim
theorem last_regroup_zero {d : Desk P I U} (h : Pre u d) : ¬ Owns u g (regroup (some g) d) := fun e => by
  rw [Owns, h.2 u h.1] at e; cases e
/-- The plain code of an Offer, on either side of the comparison. -/
theorem offer_either (p L i) (d : Desk P I U) (t) (J J') (f f' : Except Abort (Dig × Vec 8 Fq) × Desk P I U → Desk P I U)
    (F F' : Except Abort (Dig × Vec 8 Fq) × Desk P I U × Signers P → ℝ≥0∞)
    (ok : ∀ y ∈ (ran U W γ s (plain P I J (.offer p L i) d) t).support, y.1.1.isOk → F (y.1.1, f y.1, y.2) = 0)
    (no : ∀ y ∈ (ran U W γ s (plain P I J (.offer p L i) d) t).support, ¬ y.1.1.isOk →
      F (y.1.1, f y.1, y.2) ≤ F' (y.1.1, f' y.1, y.2)) :
    avg (ran U W γ s (plain P I J (.offer p L i) d) t) (fun y => F (y.1.1, f y.1, y.2)) ≤
      avg (ran U W γ s (plain P I J' (.offer p L i) d) t) fun y => F' (y.1.1, f' y.1, y.2) := by
  rcases offer_cases (W := W) (γ := γ) (s := s) p L i d.s d.b t with ⟨r, -, e⟩ | e
  · have same : ran U W γ s (plain P I J' (.offer p L i) d) t = ran U W γ s (plain P I J (.offer p L i) d) t := by
      rw [plain, plain, ran_map, ran_map, e, e]
    rw [same]
    refine avg_le_avg fun y hy => ?_
    by_cases c : y.1.1.isOk
    · exact (ok y hy c).trans_le zero_le
    · exact no y hy c
  · refine (avg_zero fun y hy => ok y hy ?_).trans_le zero_le
    rw [plain, ran_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact e J z hz
theorem offer_out (J p L i) (d : Desk P I U) : Leaves (fun y => (if y.1.isOk then Made p L i d.s.2 y.2.s.2 else
    Still d.s.2 y.2.s.2 ∧ (y.2.s.2.next = d.s.2.next ∨ y.2.s.2.next = d.s.2.next + 1)) ∧ Holds d y.2) (plain P I J (.offer p L i) d) :=
  leaves_plain (x := .offer p L i) (X := fun r g => if r.isOk then Made p L i d.s.2 g else
    Still d.s.2 g ∧ (g.next = d.s.2.next ∨ g.next = d.s.2.next + 1)) J (made_boxHost p L i d.s)

/-- The part of group `g`'s game in which run `u` is its own is at most that part of the one game. -/
theorem part_le_one_game (l : u ≤ start) (n pick) (𝒜 : Adversary P I) :
    part U W n (some g) pick start s (Owns u g) 𝒜 ≤ part U W n none u start s (·.grp = some g) 𝒜 := by
  refine on_le_until _ (fun e => e.1.flag = .lost ∨ (u < e.1.s.2.next ∧ ¬ Owns u g e.1))
    (fun _ e e' => e.2 = e'.2 ∧ ((e'.1 = e.1 ∧ e.1.grp = some g) ∨ (e'.1.grp = none ∧ Pre u e'.1 ∧ e.1 = regroup (some g) e'.1)))
    (fun γ F F' H => ?_) (fun γ x e b y hy => ?_) (fun γ o e b => endIf_zero n o (b.imp id And.right))
    (fun γ x e e' F F' R nb z H => ?_) (fun γ o e e' R nb => ?_) 𝒜
  · rw [startAt_regroup, fixed_map, avg_map]
    exact avg_le_avg fun y hy => H _ _ _ ⟨rfl, .inr ⟨(startAt_pre (u := u) n y hy).1, (startAt_pre n y hy).2, rfl⟩⟩
  · obtain ⟨k1, -, k3⟩ := step_leaves (post_out (u := u) _ _ x e.1) y hy
    exact b.imp (fun b => (k1 (by rw [b]; nofun)).trans b) fun b => ⟨(k3 b.1).1, fun c => b.2 ((k3 b.1).2.symm.trans c)⟩
  · obtain ⟨d, t⟩ := e
    obtain ⟨d', t'⟩ := e'
    dsimp only at R
    obtain ⟨rfl, ⟨rfl, e⟩ | ⟨e, pre, rfl⟩⟩ := R
    · rw [avg_step, avg_step, host_pick _ pick u _ _ e]
      exact avg_le_avg fun y hy => H _ _ _ ⟨rfl, .inl ⟨rfl, (ran_leaves (post_out (u := u) _ _ x _) _ y hy).2.1 g e⟩⟩
    have out (y) (hy : y ∈ (ran U W γ s (host P I ∅ u start x d') t).support)
        (ho : ∀ p L i, x = .offer p L i → d'.s.2.next = u → (p, rank L i) = g) :
        F (y.1.1, regroup (some g) y.1.2, y.2) ≤ F' (y.1.1, y.1.2, y.2) := by
      rcases ran_leaves (pre_out pre e x) _ y hy with ⟨a, b⟩ | ⟨a, b, c⟩
      · exact H _ _ _ ⟨rfl, .inr ⟨a, b, rfl⟩⟩
      · cases k : y.1.2.grp with
        | none => exact (z _ _ (.inr ⟨a, fun o => by rw [Owns, ← b, k] at o; cases o⟩)).trans_le zero_le
        | some g' =>
          obtain ⟨p, L, i, c1, c3, c2⟩ := c g' k
          obtain rfl : g' = g := c3.trans (ho _ _ _ c1 c2)
          exact H _ _ _ ⟨rfl, .inl ⟨by rw [← k], rfl⟩⟩
    rw [avg_step, avg_step]
    by_cases hc : x = .corrupt g.1
    · subst hc
      rw [host_pre_corrupt (u := u) e, ran_map, avg_map]
      refine avg_le_avg fun y hy => ?_
      by_cases c : y.1.2.flag = .fair
      · exact (z _ _ (.inl (by simp only [Desk.raise, c, and_self, if_true]))).trans_le zero_le
      · have := out y hy nofun
        simpa only [Function.comp, Desk.raise, c, false_and, if_false] using this
    by_cases ho : ∀ p L i, x = .offer p L i → d'.s.2.next = u → (p, rank L i) = g
    · rw [host_pre pre l e pick x hc ho, ran_map, avg_map]
      exact avg_le_avg fun y hy => out y hy ho
    push Not at ho
    obtain ⟨p, L, i, rfl, nx, ne⟩ := ho
    simp only [host, e, reduceCtorEq, false_and, if_false, plain_regroup, ran_map, avg_map, Functor.map_map, Function.comp_def]
    refine offer_either p L i d' t _ _ (fun y => if y.1.isOk then regroup (some g) y.2 else regroup (some g) y.2)
      (fun y => if y.1.isOk then regroup _ y.2 else y.2) F F' (fun y hy c => ?_) fun y hy c => ?_
    · have k := (ran_leaves (offer_out _ p L i d') _ y hy).1
      rw [if_pos c] at k ⊢
      refine z _ _ (.inr ⟨by show u < y.1.2.s.2.next; rw [k.next]; omega, fun o => ne ?_⟩)
      rw [Owns, show (regroup (some g) y.1.2).s = y.1.2.s from rfl, k.who, if_pos nx.symm] at o; exact Option.some.inj o
    · obtain ⟨k, k'⟩ := ran_leaves (offer_out _ p L i d') _ y hy
      rw [if_neg c] at k ⊢; rw [if_neg c]
      rcases k.2 with m | m
      · exact H _ _ _ ⟨rfl, .inr ⟨k'.1.trans e, ⟨m ▸ pre.1, fun ℓ l => (k.1.who ℓ).trans (pre.2 ℓ (m ▸ l))⟩, rfl⟩⟩
      · refine (z _ _ (.inr ⟨by show u < y.1.2.s.2.next; omega, fun o => ?_⟩)).trans_le zero_le
        rw [Owns, show (regroup (some g) y.1.2).s = y.1.2.s from rfl, k.1.who, pre.2 u pre.1] at o; cases o
  · obtain ⟨d, t⟩ := e
    obtain ⟨d', t'⟩ := e'
    dsimp only at R
    obtain ⟨rfl, ⟨rfl, e⟩ | ⟨e, pre, rfl⟩⟩ := R
    · rw [endIf_true, endIf_true]
      exact avg_le_avg fun y _ => ind_mono fun c => ⟨c.1, e⟩
    · exact (endIf_zero n o (.inr (last_regroup_zero pre))).trans_le zero_le

/-- And that part of the one game is at most the part of group `g`'s game. -/
theorem one_game_le_part (l : u ≤ start) (n pick) (𝒜 : Adversary P I) :
    part U W n none u start s (·.grp = some g) 𝒜 ≤ part U W n (some g) pick start s (Owns u g) 𝒜 := by
  refine on_le_until _ (fun e => (∃ g' ≠ g, e.1.grp = some g') ∨ (e.1.grp = none ∧
      (u < e.1.s.2.next ∨ g.1 ∈ e.1.s.2.corrupt ∨ e.1.s.2.keys[g.1]? = none)))
    (fun _ e e' => e.2 = e'.2 ∧ ((e'.1 = e.1 ∧ e.1.grp = some g ∧ u < e.1.s.2.next ∧ Owns u g e.1) ∨
      (e.1.grp = none ∧ Pre u e.1 ∧ e'.1 = regroup (some g) e.1)))
    (fun γ F F' H => ?_) (fun γ x e b y hy => ?_) (fun γ o e b => endIf_zero n o (.inr fun c => ?_))
    (fun γ x e e' F F' R nb z H => ?_) (fun γ o e e' R nb => ?_) 𝒜
  · rw [startAt_regroup n (some g), fixed_map, avg_map]
    exact avg_le_avg fun y hy => H _ _ _ ⟨rfl, .inr ⟨(startAt_pre (u := u) n y hy).1, (startAt_pre n y hy).2, rfl⟩⟩
  · rcases b with ⟨g', ne, b⟩ | ⟨b, b'⟩
    · exact .inl ⟨g', ne, (step_leaves (post_out (u := u) _ _ x e.1) y hy).2.1 g' b⟩
    have still {G : State P I} (k : Still e.1.s.2 G) : u < G.next ∨ g.1 ∈ G.corrupt ∨ G.keys[g.1]? = none :=
      b'.imp (·.trans_le k.next) (.imp (k.corrupt _) fun c => k.keys ▸ c)
    by_cases hx : Move.isOffer' x
    swap
    · have k := step_leaves (calm_host _ _ _ x hx e.1) y hy
      exact .inr ⟨k.2.1.trans b, still k.1.1⟩
    cases x with
    | offer p L i =>
      obtain ⟨-, k⟩ := step_leaves (made_host _ _ _ p L i e.1) y hy
      split_ifs at k with c c'
      · refine .inl ⟨(p, rank L i), fun q => ?_, k.2⟩
        subst q
        rcases b' with b' | b' | b'
        · omega
        · exact k.1.sound b'
        · have := k.1.key; rw [b'] at this; cases this
      · exact .inr ⟨k.2.trans b, b'.imp (fun c => by rw [k.1.next]; omega) (.imp (fun c => k.1.corrupt ▸ c) fun c => k.1.keys ▸ c)⟩
      · exact .inr ⟨k.2.2.trans b, still k.1⟩
    | _ => exact hx.elim
  · rcases b with ⟨g', ne, b⟩ | ⟨b, -⟩
    · exact ne (Option.some.inj (b.symm.trans c))
    · rw [b] at c; cases c
  · obtain ⟨d, t⟩ := e
    obtain ⟨d', t'⟩ := e'
    dsimp only at R
    obtain ⟨rfl, ⟨rfl, e, lt, own⟩ | ⟨e, pre, rfl⟩⟩ := R
    · rw [avg_step, avg_step, host_pick _ pick u _ _ e]
      refine avg_le_avg fun y hy => ?_
      obtain ⟨-, k2, k3⟩ := ran_leaves (post_out (u := u) _ _ x _) _ y hy
      exact H _ _ _ ⟨rfl, .inl ⟨rfl, k2 g e, (k3 lt).1, (k3 lt).2.trans own⟩⟩
    rw [avg_step, avg_step]
    by_cases hc : x = .corrupt g.1
    · subst hc
      refine (avg_zero fun y hy => z _ _ (.inr ⟨?_, .inr (ran_leaves (corrupt_out _ _ _ d) _ y hy)⟩)).trans_le zero_le
      exact (ran_leaves (calm_host _ _ _ (.corrupt g.1) id d) _ y hy).2.1.trans e
    by_cases ho : ∀ p L i, x = .offer p L i → d.s.2.next = u → (p, rank L i) = g
    · rw [host_pre pre l e pick x hc ho, ran_map, avg_map]
      refine avg_le_avg fun y hy => ?_
      rcases ran_leaves (pre_out pre e x) _ y hy with ⟨a, b⟩ | ⟨a, b, c⟩
      · exact H _ _ _ ⟨rfl, .inr ⟨a, b, rfl⟩⟩
      · cases k : y.1.2.grp with
        | none => exact (z _ _ (.inr ⟨k, .inl a⟩)).trans_le zero_le
        | some g' =>
          obtain ⟨p, L, i, c1, c3, c2⟩ := c g' k
          obtain rfl : g' = g := c3.trans (ho _ _ _ c1 c2)
          exact H _ _ _ ⟨rfl, .inl ⟨by show regroup _ _ = _; rw [← k], k, a, b.symm.trans k⟩⟩
    push Not at ho
    obtain ⟨p, L, i, rfl, nx, ne⟩ := ho
    simp only [host, e, nx, reduceCtorEq, false_and, true_and, if_true, if_false, plain_regroup, ran_map, avg_map,
      Functor.map_map, Function.comp_def]
    refine offer_either p L i d t _ _ (fun y => if y.1.isOk then regroup _ y.2 else y.2)
      (fun y => if y.1.isOk then regroup (some g) y.2 else regroup (some g) y.2) F F' (fun y hy c => ?_) fun y hy c => ?_
    · rw [if_pos c]; exact z _ _ (.inl ⟨_, ne, rfl⟩)
    · obtain ⟨k, k'⟩ := ran_leaves (offer_out _ p L i d) _ y hy
      rw [if_neg c] at k ⊢; rw [if_neg c]
      rcases k.2 with m | m
      · exact H _ _ _ ⟨rfl, .inr ⟨k'.1.trans e, ⟨m ▸ pre.1, fun ℓ l => (k.1.who ℓ).trans (pre.2 ℓ (m ▸ l))⟩, rfl⟩⟩
      · exact (z _ _ (.inr ⟨k'.1.trans e, .inl (by show u < y.1.2.s.2.next; omega)⟩)).trans_le zero_le
  · obtain ⟨d, t⟩ := e
    obtain ⟨d', t'⟩ := e'
    dsimp only at R
    obtain ⟨rfl, ⟨rfl, e, lt, own⟩ | ⟨e, pre, rfl⟩⟩ := R
    · rw [endIf_true, endIf_true]
      exact avg_le_avg fun y _ => ind_mono fun c => ⟨c.1, own⟩
    · exact (endIf_zero n o (.inr fun c => by rw [e] at c; cases c)).trans_le zero_le
end Nilas.U
