import Ml87.Glaze.Joined.Proof.Pool.SimFrameRead
import Ml87.Glaze.Joined.Proof.Pool.Tossed
import Ml87.Glaze.Centred.Game.Proof.Pool.SimListRight
-- A copy of `Glaze.Joined.Proof.Pool.SimListLeft` at the constants of ML-DSA-87.
/-! # Toss in the last hybrid -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Hybrid (lawWith_each_walk)
variable {Γ : Setting} {ν : PMF (Option Trial)} (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public)

theorem lawWith_members_walk {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {S : Finset (Party Γ.ρ)} {d : α}
    {f : Party Γ.ρ → Prog Q R α} (F : Finset (Party Γ.ρ) → σ)
    (step : ∀ l ∈ S, ∀ A, l ∉ A → ∃ a, lawWith h (f l) (F A) = .pure (a, F (insert l A))) :
    ∃ v, lawWith h (forMembers S d f) (F ∅) = .pure (v, F S) := by
  obtain ⟨v, e⟩ := lawWith_each_walk (h := h) (f := fun l => if l ∈ S then f l else pure d) (fun j => F (S.filter (·.1 < j))) fun j => by
    split_ifs with m
    · rw [show S.filter (·.1 < j.1 + 1) = insert j (S.filter (·.1 < j.1)) by
        ext l; simp only [mem_filter, mem_insert, Fin.ext_iff]
        exact ⟨fun a => by by_cases l.1 = j.1 <;> simp_all; omega, fun a => a.elim (fun e => ⟨Fin.ext e ▸ m, by omega⟩) fun a => ⟨a.1, by omega⟩⟩]
      exact step j m _ (by simp)
    · rw [show S.filter (·.1 < j.1 + 1) = S.filter (·.1 < j.1) from filter_congr fun l a =>
        have : l.1 ≠ j.1 := fun e => m (Fin.ext e ▸ a); by omega]
      exact ⟨d, rfl⟩
  rw [filter_true_of_mem (s := S) (p := (·.1 < Γ.ρ.N)) fun l _ => l.2, filter_false_of_mem fun l _ => Nat.not_lt_zero _] at e
  exact ⟨v, e⟩
theorem top_look' (i id) (s : Below Γ) : lawWith (topHost ν C Qa) (mid (.look i id)) s =
    .pure ((s.2.1.seats i id).map fun p => (p.own, p.trial), s) := by
  rw [mid, lawWith_call]; simp only [topHost, flat, under, upper, lawWith_pure, PMF.pure_map]
theorem top_hash' (x) (s : Below Γ) : lawWith (topHost ν C Qa) (hash x) s =
    (ro (V := fun _ => Out) (fun _ => Common.unif Out) x s.1).map fun r => (r.1, r.2, s.2) := lawWith_call ..
theorem top_pool' {i id} (hi : i ∉ C) (tr x) (s : Below Γ) {p} (hp : s.2.1.seats i id = some p) (h : s.2.1.tr.getD tr = tr) :
    lawWith (topHost ν C Qa) (mid (.pool i tr id x)) s =
    (lawWith (lowL C) (pooling C i tr id p { s.2.1 with tr := some tr } x) s.2.2).map fun r => (r.1.1, s.1, r.1.2, r.2) := by
  rw [mid, lawWith_call]; simp only [topHost, flat, under, upper, if_pos hi, hp, h, Option.elim_some, PMF.map_comp]; rfl
theorem left_list {i run id L} (s : Left Γ ν) (g : Runs C Qa Qs s.log i run (.inr (.toss id L))) {p : Seat Γ}
    (hp : s.up.seats i id = some p) (tr : ∀ x ∈ s.up.tr, ∃ o ∈ s.hash k.pk.encode, x = take 64 o) :
    left ν C Qa Qs k (.step i run (.inr (.toss id L))) s =
    (ro (V := fun _ => Out) (fun _ => Common.unif Out) k.pk.encode s.hash).bind fun o =>
      (lawWith (lowL C) (pooling C i (take 64 o.1) id p { s.up with tr := some (take 64 o.1) } (.toss id L)) s.2.2.2).map
        fun r => (some (r.1.1.getD (.inner .refused), []),
          (s.log.add (.step i run (.inr (.toss id L)) (r.1.1.getD (.inner .refused)) []), s.1.2), o.2, r.1.2, r.2) := by
  simp only [left, under, calling]
  rw [if_pos g]
  simp only [stepping, lawWith_map, lawWith_seq]
  erw [top_look']
  simp only [PMF.pure_bind, hp, Option.map_some, reduceCtorEq, if_false, lawWith_seq, lawWith_map, top_hash', PMF.bind_map, PMF.map_bind,
    PMF.map_comp]
  refine bind_congr_support _ fun o ho => ?_
  simp only [Function.comp_apply]
  erw [top_pool' C Qa g.1 _ _ (o.2, s.2.2) hp]
  · simp only [PMF.map_comp, comp_def, update_eq_self]
  · rcases e : s.up.tr with _ | x
    · rfl
    · obtain ⟨o', h, rfl⟩ := tr x e
      rw [(mem_ro _ ho).2 o' h]; rfl
theorem left_list_none {i run id L} (s : Left Γ ν) (g : Runs C Qa Qs s.log i run (.inr (.toss id L)))
    (hp : s.up.seats i id = none) : left ν C Qa Qs k (.step i run (.inr (.toss id L))) s =
    .pure (some (.inner .refused, []), (s.log.add (.step i run (.inr (.toss id L)) (.inner .refused) []), s.1.2), s.2) := by
  simp only [left, under, calling]
  rw [if_pos g]
  simp only [stepping, lawWith_map, lawWith_seq]
  erw [top_look']
  simp only [PMF.pure_bind, hp, Option.map_none, if_true, lawWith_pure, PMF.pure_map, update_eq_self]
/-- The session once `i` has sealed its list. -/
def sealedBy (c : Late Γ) (i : Party Γ.ρ) (L : Party Γ.ρ → Option Listed) : Late Γ :=
  { c with sealed := insert i c.sealed, lines := update c.lines i ((c.lines i).or (some L)) }
/-- The secrets once the commitments of the members of `S` are accepted. -/
def SecSt.taking (z : SecSt Γ) (id : Sid) (S : Finset (Party Γ.ρ)) (L : Party Γ.ρ → Listed) : SecSt Γ :=
  { z with accepted := z.accepted ∪ {y | ∃ l ∈ S, y = ((id, l), (L l).commit)} }
/-- The upper layer after Toss. -/
def Up.listed (u : Up Γ) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) (L : Party Γ.ρ → Listed) : Up Γ :=
  { u.sit i id { p with step := 2, lines := L } with board := accepting u.board id p.set L }
theorem late_seal {bad i id L c} {z : Sid → Option (Late Γ)} (hc : z id = some c) (hi : i ∈ c.taken) :
    (late Γ).own bad i (.seal id L) z = .pure ((), update z id (some (sealedBy c i L))) := by
  simp only [hc, Option.map_some, if_pos hi]; rfl
theorem pooling_list {i tr id L x m c} {p : Seat Γ} (u : Up Γ) (s : LowSt Γ)
    (h : p.step = 1 ∧ L i = p.own ∧ ∀ l ∈ p.set, (L l).nodes.length = p.order.blocks) (hc : s.1.coins id = some c) (hi : i ∈ c.taken)
    (hx : s.2.2.1.names (id, i) = some x) (hm : s.2.2.1.made (id, i) = some m) :
    lawWith (lowL C) (pooling C i tr id p u (.toss id L)) s =
    (lawWith (lowL C) (completing C tr id { p with step := 2, lines := L } (u.listed i id p L))
      ({ s.1 with coins := update s.1.coins id (some (sealedBy c i (onSet p.set L))) }, s.2.1,
        { s.2.2.1.taking id p.set L with seen := update s.2.2.1.seen ((id, i), x) (some m) }, s.2.2.2)).map fun r => ((some (.secret x), r.1), r.2) := by
  obtain ⟨v, e⟩ := lawWith_members_walk (h := lowL C) (S := p.set) (d := ()) (f := fun l => sec (.accept (id, l) (L l).commit))
    (fun A => (s.1, s.2.1, s.2.2.1.taking id A L, s.2.2.2)) fun j _ A _ => ⟨(), (lowL_sec ..).trans <| (PMF.pure_map ..).trans <| by
      simp only [SecSt.taking]; congr 6; ext y; simp [or_left_comm]⟩
  rw [show s.2.2.1.taking id ∅ L = s.2.2.1 by simp [SecSt.taking]] at e
  simp only [pooling, if_pos h, lawWith_seq]
  erw [e, PMF.pure_bind, lowL_own, show owning C i s.1 (.seal id (onSet p.set L)) = _ from (congrArg (PMF.map _) (late_seal hc hi)).trans (PMF.pure_map ..),
    PMF.pure_map, PMF.pure_bind, lowL_sec]
  simp only [secHost]
  erw [ro_some _ hx]
  simp only [PMF.pure_map, PMF.pure_bind, SecSt.taking, hm, Option.elim_some, lawWith_map]
  rfl
theorem pooling_list_not {i tr id L} {p : Seat Γ} (u : Up Γ) (s : LowSt Γ)
    (h : ¬ (p.step = 1 ∧ L i = p.own ∧ ∀ l ∈ p.set, (L l).nodes.length = p.order.blocks)) :
    lawWith (lowL C) (pooling C i tr id p u (.toss id L)) s = (lawWith (lowL C) (completing C tr id p u) s).map fun r => ((none, r.1), r.2) := by
  simp only [pooling, if_neg h, lawWith_map]
theorem completing_eq (tr id) (p : Seat Γ) (u : Up Γ) (s : LowSt Γ) (ht : u.lists id = none → s.2.2.2.tags id = none) :
    lawWith (lowL C) (completing C tr id p u) s =
    if h : u.lists id = none ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ u.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, s.2.2.1.seen ((id, l), sd l) = some (p.lines l).commit then
      (Common.unif (Dig × Columns)).map fun x => ({ u with lists := update u.lists id (some p.lines) }, s.1, s.2.1, s.2.2.1,
        s.2.2.2.fixed id tr p.order (onSet p.set p.lines) (onSet p.set h.2.2.choose)
          (fun l b => if l ∈ p.set ∩ C then gapAt u.board id p.lines l b else none) x)
    else .pure (u, s) := by
  simp only [completing, lawWith_seq]
  erw [lowL_sec]
  simp only [secHost, PMF.pure_map, PMF.pure_bind]
  split
  next h =>
    simp only [lawWith_seq]
    erw [lowL_toss, toss_fix, if_pos (ht h.1)]
    simp only [PMF.map_comp, PMF.bind_map, lawWith_pure]
    rfl
  next => rfl

end Glaze.Game.Joined.Hybrid
