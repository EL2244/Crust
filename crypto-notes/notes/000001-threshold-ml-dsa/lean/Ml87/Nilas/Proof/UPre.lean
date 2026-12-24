import Ml87.Nilas.Proof.UParts
-- A copy of `Nilas.Proof.UPre` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Before Offer `u`: the host does not read the group -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths}

abbrev regroup (G : Option (ℕ × ℕ)) (d : Desk P I U) : Desk P I U := { d with grp := G }
theorem raise_regroup (G) (d : Desk P I U) (c f) : (regroup G d).raise c f = regroup G (d.raise c f) := by
  unfold Desk.raise; split_ifs <;> rfl
theorem raise_not {d : Desk P I U} {c : Prop} (h : ¬ c) (f) : d.raise c f = d := if_neg fun e => h e.2
theorem plain_regroup (G J) (x : Move P I) (d : Desk P I U) :
    plain P I J x (regroup G d) = (fun r => (r.1, regroup G r.2)) <$> plain P I J x d := by
  simp only [plain, Functor.map_map]
  exact congrArg (· <$> _) (funext fun r => congrArg (r.1.1, ·) (raise_regroup G { d with s := r.1.2, b := r.2 } _ _))
theorem record_regroup (G) (d : Desk P I U) {c c' : Prop} (h : ¬ c) (h' : ¬ c') (ℓ n k) :
    (regroup G d).record c ℓ n k = regroup G (d.record c' ℓ n k) := by
  unfold Desk.record
  rw [raise_not fun e => h e.1, raise_not fun e => h' e.1]
theorem inGroup_iff {d : Desk P I U} {g} (e : d.grp = some g) (ℓ) : d.InGroup ℓ ↔ who d.s.2 ℓ = some g := by
  unfold Desk.InGroup who
  cases d.s.2.runs ℓ <;> simp [e, eq_comm]
/-- Offer `u` has not passed. -/
def Pre (u : ℕ) (d : Desk P I U) : Prop := d.s.2.next ≤ u ∧ ∀ ℓ, d.s.2.next ≤ ℓ → who d.s.2 ℓ = none
theorem Pre.no {u start ℓ} {d : Desk P I U} (h : Pre u d) (l : u ≤ start) (G) : ¬ (start ≤ ℓ ∧ (regroup G d).InGroup ℓ) :=
  fun ⟨a, r, e, _⟩ => by
    have := h.2 ℓ (by have := h.1; omega)
    rw [who, show d.s.2.runs ℓ = some r from e] at this; cases this
/-- With a group set, the number of the Offer that would set it is not read. -/
theorem host_pick (J pick pick' start) (x : Move P I) {d : Desk P I U} {g} (e : d.grp = some g) :
    host P I J pick start x d = host P I J pick' start x d := by
  cases x <;> simp only [host, e, reduceCtorEq, false_and, if_false]
variable {u start : ℕ} {d : Desk P I U} {g : ℕ × ℕ}
/-- Before Offer `u`, the host with the group `g` plays as the host with none, but for a corruption of the group's party and
for Offer `u` to another group. -/
theorem host_pre (h : Pre u d) (l : u ≤ start) (e : d.grp = none) (pick) (x : Move P I) (hc : x ≠ .corrupt g.1)
    (ho : ∀ p L i, x = .offer p L i → d.s.2.next = u → (p, rank L i) = g) :
    host P I ∅ pick start x (regroup (some g) d) = (fun r => (r.1, regroup (some g) r.2)) <$> host P I ∅ u start x d := by
  have no (ℓ) := h.no (ℓ := ℓ) l (some g)
  have no' (ℓ) : ¬ (start ≤ ℓ ∧ d.InGroup ℓ) := h.no l d.grp
  cases x with
  | point x => simp only [host, Functor.map_map]
  | offer p L i =>
    have J : (start ≤ d.s.2.next ∧ some g = some (p, rank L i)) ↔
        (start ≤ d.s.2.next ∧ (if d.s.2.next = u then some (p, rank L i) else none) = some (p, rank L i)) := by
      by_cases c : d.s.2.next = u
      · simp [c, ho p L i rfl c]
      · have := h.1; simp only [if_neg c, reduceCtorEq, and_false, iff_false]; omega
    simp only [host, e, reduceCtorEq, false_and, if_false, true_and, J, Functor.map_map]
    rw [plain_regroup, Functor.map_map]
    refine congrArg (· <$> _) (funext fun r => ?_)
    split_ifs <;> rfl
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    · rw [if_neg fun c => no ℓ ⟨c.1, c.2.1⟩, if_neg fun c => no' ℓ ⟨c.1, c.2.1⟩]; exact plain_regroup ..
    · exact plain_regroup ..
  | commit ℓ => simp only [host, if_neg (no ℓ), if_neg (no' ℓ)]; exact plain_regroup ..
  | finish ℓ ops =>
    simp only [host, plain_regroup, Functor.map_map]
    refine congrArg (· <$> _) (funext fun r => ?_)
    rw [raise_not fun c => no ℓ ⟨c.1, c.2.1⟩, raise_not fun c => no' ℓ ⟨c.1, c.2.1⟩]
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    · rw [if_neg fun c => no ℓ ⟨c.1, c.2.1⟩, if_neg fun c => no' ℓ ⟨c.1, c.2.1⟩, plain_regroup]
      simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun r => ?_)
      split_ifs
      · rw [record_regroup _ _ (no ℓ) (no' ℓ)]
      · rfl
    · exact plain_regroup ..
  | answer ℓ n ops =>
    simp only [host, plain_regroup, _root_.map_bind, bind_map_left]
    refine congrArg _ (funext fun y => ?_)
    rw [if_neg fun c => no ℓ ⟨c.1, c.2.1⟩, if_neg fun c => no' ℓ ⟨c.1, c.2.1⟩, map_pure]
  | corrupt p =>
    simp only [host, plain_regroup, Functor.map_map, e]
    refine congrArg (· <$> _) (funext fun r => ?_)
    rw [raise_not fun c => hc (by rw [← Option.some.inj c]), raise_not nofun]
  | other p ctx M => exact plain_regroup ..
theorem host_pre_corrupt (e : d.grp = none) (pick) : host P I ∅ pick start (.corrupt g.1) (regroup (some g) d) =
    (fun r => (r.1, (regroup (some g) r.2).raise True .lost)) <$> host P I ∅ u start (.corrupt g.1) d := by
  simp only [host, plain_regroup, Functor.map_map, e, Option.map_some, Option.map_none, reduceCtorEq]
  exact congrArg (· <$> _) (funext fun r => by rw [raise_not not_false])
theorem corrupt_out (J pick) (p) (d : Desk P I U) : Leaves (fun y => p ∈ y.2.s.2.corrupt ∨ y.2.s.2.keys[p]? = none)
    (host P I J pick start (.corrupt p) d) := by
  refine Leaves.map _ ((leaves_plain (x := .corrupt p) (X := fun _ t => p ∈ t.corrupt ∨ t.keys[p]? = none) J
    ((calm_boxHost (.corrupt p) nofun d.s).mono fun y h => ?_)).mono fun y h => by rw [raise_s]; exact h.1)
  cases k : d.s.2.keys[p]? with
  | none => exact .inr (h.1.1.keys ▸ k)
  | some _ => exact .inl (h.2 p rfl (by rw [k]; rfl))
/-- What a move leaves before Offer `u`, with no group set. -/
theorem pre_out (h : Pre u d) (e : d.grp = none) (x : Move P I) : Leaves (fun y => (y.2.grp = none ∧ Pre u y.2) ∨
    (u < y.2.s.2.next ∧ y.2.grp = who y.2.s.2 u ∧ ∀ g', y.2.grp = some g' → ∃ p L i, x = .offer p L i ∧ g' = (p, rank L i) ∧ d.s.2.next = u))
    (host P I ∅ u start x d) := by
  by_cases hx : Move.isOffer' x
  swap
  · exact (calm_host _ _ _ x hx d).mono fun y k => .inl ⟨k.2.1.trans e, k.1.2 ▸ h.1, fun ℓ l => (k.1.1.who ℓ).trans (h.2 ℓ (k.1.2 ▸ l))⟩
  cases x with
  | offer p L i =>
    refine (made_host _ _ _ p L i d).mono fun y k => ?_
    have := h.1
    obtain ⟨-, k⟩ := k
    split_ifs at k with c c'
    · obtain ⟨m, k⟩ := k
      refine .inr ⟨by rw [m.next]; omega, by rw [k, m.who, if_pos c'.2.symm], fun g' e' => ⟨p, L, i, rfl, ?_, c'.2⟩⟩
      rw [k] at e'; cases e'; rfl
    · obtain ⟨m, k⟩ := k
      have ne : d.s.2.next ≠ u := fun c => c' ⟨e, c⟩
      refine .inl ⟨k.trans e, by rw [m.next]; omega, fun ℓ l => ?_⟩
      rw [m.next] at l; rw [m.who, if_neg (by omega)]; exact h.2 ℓ (by omega)
    · obtain ⟨m, n, k⟩ := k
      by_cases l : y.2.s.2.next ≤ u
      · exact .inl ⟨k.trans e, l, fun ℓ l' => (m.who ℓ).trans (h.2 ℓ (m.next.trans l'))⟩
      · refine .inr ⟨not_le.1 l, by rw [k, e, m.who, h.2 u h.1], fun g' e' => ?_⟩
        rw [k, e] at e'; cases e'
  | _ => exact hx.elim

/-! ## An Offer is refused whatever is deferred, or it passes -/
variable {γ : (z : All P I) → All.Ans P I z} {s : ℕ}
theorem boxed_bind {α β : Type} (J) (p : Steps.Boxed P I U α) (f : α → Steps.Boxed P I U β) (b) :
    boxed P I U J (p >>= f) b = boxed P I U J p b >>= fun y => boxed P I U J (f y.1) y.2 := Law.serve_bind ..
theorem offer_cases (p L i) (st : Held P I) (b : Box P U) (t) :
    (∃ r : (Except Abort (Dig × Vec 8 Fq) × Held P I) × Box P U, ¬ r.1.1.isOk ∧
      ∀ J, ran U W γ s (boxed P I U J (boxHost P I U (.offer p L i) st) b) t = .pure (r, t)) ∨
    ∀ J, ∀ y ∈ (ran U W γ s (boxed P I U J (boxHost P I U (.offer p L i) st) b) t).support, y.1.1.1.isOk := by
  simp only [boxHost]
  split
  swap
  · exact .inl ⟨((.error .malformed, st), b), nofun, fun _ => rfl⟩
  split_ifs
  swap
  · exact .inl ⟨((.error .malformed, st), b), nofun, fun _ => rfl⟩
  have first (J) : ran U W γ s (boxed P I U J (routeOwn P I U (.list L)) b) t = .pure ((γ (.inl (.inl (.list L))), b), t) := rfl
  simp only [boxed_bind, ran_bind, first, PMF.pure_bind, commitAt]
  split
  swap
  · exact .inl ⟨((.error .state, st.1, { st.2 with next := st.2.next + 1 }), b), nofun, fun _ => by
      show (PMF.pure _).bind _ = _
      rw [PMF.pure_bind]; rfl⟩
  next h _ =>
  by_cases c : h ∈ b.used
  · refine .inl ⟨((.error .state, st.1, { st.2 with next := st.2.next + 1 }), b), nofun, fun J => ?_⟩
    have : boxed P I U J (toBoxCall P I U (.commit h (.share (γ (.inl (.inl (.list L)))) i) P.share (image st.1.1.2))) b =
        pure (none, b) := by
      simp only [boxed, toBoxCall, call, Prog.serve, Veiled.lateHost, if_pos c]; rfl
    rw [this, ran_pure, PMF.pure_bind]; rfl
  · refine .inr fun J y hy => ?_
    obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    have k : Leaves (fun z => z.1.isSome) (boxed P I U J (toBoxCall P I U
        (.commit h (.share (γ (.inl (.inl (.list L)))) i) P.share (image st.1.1.2))) b) := by
      refine Leaves.bind (P := fun z => z.1.isSome) (leaves_via ?_ _) fun _ e => e
      simp only [Veiled.lateHost, if_neg c]
      exact leaves_ite (fun _ => leaves_seq _ fun _ => rfl) fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => rfl
    have := ran_leaves k _ z hz
    obtain ⟨⟨_ | v, b'⟩, t'⟩ := z
    · cases this
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; rfl
end Nilas.U
