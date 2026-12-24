import EarnedProperties.Proof.Ledger
import RimeCapped.Proof.Counts.Game
/-! # The ledger in the games under two counts -/
set_option maxRecDepth 8000
noncomputable section
namespace EarnedProperties
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts

namespace Leak
variable {ρ : Row}
theorem ball_energy {c : Challenge} (hc : c ∈ Ball) : (49 : ℝ) ≤ ∑ k, (c k : ℝ) ^ 2 := by
  obtain ⟨t, n⟩ := mem_filter.1 hc
  have e (k : Fin 256) : (c k : ℝ) ^ 2 = if c k ≠ 0 then 1 else 0 := by
    have := Fintype.mem_piFinset.1 t k
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h <;> simp [h]
  simp only [e]
  rw [sum_boole, n]; norm_num
/-- The ledger holds, and each response left a challenge of weight 49 in it. -/
def Kept (b : Books ρ) : Prop := b.Holds 0 ∧ b.charged.length = b.res ∧ ∀ y ∈ b.charged, y.2 ∈ Ball
def Passing (ρ : Row) (c : Challenge) : Prop := c ∈ Ball ∧ Peak ρ.P c
variable (L : ρ.Ledgered) {b : Books ρ}
include L
theorem Kept.empty : Kept (.empty : Books ρ) := ⟨Books.empty_holds L, rfl, fun _ h => nomatch h⟩
theorem Kept.closed (h : Kept b) (s : Finset ℕ) : Kept (b.closed s) := ⟨h.1.close L s, h.2⟩
theorem Kept.opened (h : Kept b) (r : b.Holds ρ.ns) : Kept ((b.opened ρ.ns).drawn ρ.K) := ⟨(Books.Holds.open L (k := ρ.ns) (n := 0) r).drawn _, h.2⟩
theorem Kept.answered (h : Kept b) {ℓ I c} (m : b.MayAnswer ℓ) (p : Passing ρ c) : Kept (b.answered ℓ I c) :=
  ⟨h.1.answer L m.2 I p.2, congrArg (· + 1) h.2.1, List.forall_mem_cons.2 ⟨p.1, h.2.2⟩⟩
theorem Kept.slight (h : Kept b) {g Q : ℕ} {σ1 σ2 : ℝ} (g1 : 1 ≤ g) (Q1 : 1 ≤ Q) (s1 : 0 < σ1) (s2 : 0 < σ2) (hQ : Q ≤ b.res) :
    Slight ρ.υ1 σ1 ρ.pool1 ρ.V1 g Q 49 ∧ Slight ρ.υ2 σ2 ρ.pool2 ρ.VA g Q 49 :=
  notWorth ρ L b g Q 49 _ _ σ1 σ2 h.1 (h.2.1 ▸ hQ) (fun y hy => ball_energy (h.2.2 y hy)) le_rfl le_rfl (by norm_num) g1 Q1 s1 s2
omit L

/-! ## One signer set -/
section
variable {D : Draws ρ}
def Marked : Session ρ → Prop | .flagged _ ready => ∀ j, ∀ r ∈ ready j, Passing ρ r.c | _ => True
def Inv (s : State ρ) : Prop := Kept s.books ∧ ∀ u ∈ s.sessions, Marked u
theorem marked_set {l : List (Session ρ)} (h : ∀ u ∈ l, Marked u) (k : ℕ) {v : Session ρ} (hv : Marked v) : ∀ u ∈ l.set k v, Marked u :=
  fun u hu => (List.mem_or_eq_of_mem_set hu).elim (h u) fun e => e ▸ hv
theorem inv_take (L : ρ.Ledgered) {β : Type} {s : State ρ} (hs : Inv s) (h : ℕ) {step : Session ρ → RimeCapped.Step D (β × State ρ)}
    (ok : ∀ u, Marked u → Yields (fun r => Inv r.2) (step u)) : Leaves (fun r => Inv r.2) (s.take D h step) := by
  have m : Marked (s.sessions.getD h .gone) := by
    rw [List.getD_eq_getElem?_getD]
    cases e : s.sessions[h]? with
    | none => trivial
    | some u => exact hs.2 u (List.mem_of_getElem? e)
  exact leaves_map (leaves_mono (ok _ m) fun
    | none, _ => ⟨hs.1.closed L _, marked_set hs.2 h trivial⟩
    | some r, a => a r rfl)
theorem sign_marked (ad : ∀ I c, ρ.admits I c → Passing ρ c) (A : Mat) (gid : Dig) (x : Pair) (s : Revealed ρ) (sds : Fin ρ.T → Seed) :
    Yields (fun v => ∀ j, ∀ r ∈ v j, Passing ρ r.c) (sign D A gid x s sds) := by
  refine yields_any _ fun _ => yields_lift (leaves_each (P := fun _ o => ∀ r : Ready ρ, r ∈ o → Passing ρ r.c) fun j => ?_)
  refine yields_any (P := fun r : Ready ρ => Passing ρ r.c) _ fun _ => ?_
  refine yields_any _ fun _ => ?_
  refine yields_any _ fun ⟨_, c⟩ => ?_
  refine yields_any _ fun _ => ?_
  exact yields_bind (yields_test fun t => yields_pure (ad _ _ t.1))
theorem inv_answer (L : ρ.Ledgered) (ad : ∀ I c, ρ.admits I c → Passing ρ c) (i : Fin ρ.T) (a : Rho × Mat) (x : Pair) (m : Move ρ) (s : State ρ)
    (hs : Inv s) : Leaves (fun r => Inv r.2) (answer D i a x m s) := by
  cases m with
  | hash y => exact leaves_map (leaves_all (fun _ => hs) _)
  | ask c => exact leaves_map (leaves_all (fun _ => hs) _)
  | deal rest => show Inv (Prod.snd (ite _ _ _)); split_ifs <;> exact hs
  | name gid => show Inv (ite _ _ _); split_ifs <;> exact hs
  | commit =>
    show Leaves _ (s.gid.elim _ _)
    cases s.gid with
    | none => exact hs
    | some gid =>
      refine leaves_map (leaves_all (fun r => ⟨hs.1, fun u hu => (List.mem_append.1 hu).elim (hs.2 u) fun hu => ?_⟩) _)
      cases r with
      | none => exact nomatch hu
      | some r => exact List.mem_singleton.1 hu ▸ trivial
  | «open» h list S =>
    rw [answer]
    refine inv_take (D := D) L hs h fun u _ => ?_
    cases u with
    | committed u =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun _ => s.books.Holds ρ.ns) ?_ fun v t =>
        yields_pure ⟨hs.1.opened L t, marked_set hs.2 h trivial⟩)
      exact yields_bind (yields_test fun t => yields_all (fun _ => t.2.2) _)
    | _ => exact yields_failure
  | refine h sds es =>
    rw [answer]
    refine inv_take (D := D) L hs h fun u _ => ?_
    cases u with
    | opened u => exact yields_any _ fun _ => yields_any _ fun _ => yields_pure ⟨hs.1, marked_set hs.2 h trivial⟩
    | _ => exact yields_failure
  | reveal h msg live =>
    rw [answer]
    refine inv_take (D := D) L hs h fun u _ => ?_
    cases u with
    | refined u => exact yields_any _ fun _ => yields_any _ fun _ => yields_pure ⟨hs.1, marked_set hs.2 h trivial⟩
    | _ => exact yields_failure
  | sign h sds =>
    rw [answer]
    refine inv_take (D := D) L hs h fun u _ => ?_
    cases u with
    | revealed u =>
      exact yields_any _ fun gid => yields_bind (yields_mono (sign_marked ad _ gid x u sds) fun r hr => yields_pure ⟨hs.1, marked_set hs.2 h hr⟩)
    | _ => exact yields_failure
  | respond h j =>
    rw [answer]
    refine inv_take (D := D) L hs h fun u hu => ?_
    cases u with
    | flagged first ready =>
      exact yields_bind (yields_need fun r hr => yields_bind (yields_test fun t => yields_pure ⟨hs.1.answered L t (hu j r hr), hs.2⟩))
    | _ => exact yields_failure
  | expire h => exact leaves_map (inv_take L hs h fun _ _ => yields_failure)
end

/-! ## Any signer set -/
section
variable {G : Sharing} {D : Any.Draws G}
def MarkedAny : Any.Session G → Prop | .flagged _ ready => ∀ j, ∀ r ∈ ready j, Passing G.ρ r.1.c | _ => True
def InvAny (s : Any.State G) : Prop := (∀ i, Kept (s.books i)) ∧ ∀ u ∈ s.sessions, MarkedAny u.2
theorem InvAny.put {s : Any.State G} (hs : InvAny s) (h : ℕ) {i u b} (hu : MarkedAny u) (hb : Kept b) : InvAny (s.put h i u b) := by
  refine ⟨fun l => ?_, fun x hx => (List.mem_or_eq_of_mem_set hx).elim (hs.2 x) fun e => e ▸ hu⟩
  show Kept (update s.books i b l)
  by_cases c : l = i
  · rwa [c, update_self]
  · rw [update_of_ne c]; exact hs.1 l
theorem invAny_take (L : G.ρ.Ledgered) {β : Type} {s : Any.State G} (hs : InvAny s) (h : ℕ)
    {step : Any.Party G → Any.Session G → Any.Step D (β × Any.State G)}
    (ok : ∀ i u, MarkedAny u → Yields (fun r => InvAny r.2) (step i u)) : Leaves (fun r => InvAny r.2) (s.take D h step) := by
  unfold Any.State.take
  cases e : s.sessions[h]? with
  | none => exact hs
  | some x =>
    exact leaves_map (leaves_mono (ok x.1 x.2 (hs.2 x (List.mem_of_getElem? e))) fun
      | none, _ => hs.put h trivial ((hs.1 _).closed L _)
      | some r, a => a r rfl)
theorem signAny_marked (ad : ∀ I c, G.ρ.admits I c → Passing G.ρ c) (i A gid key) (s : Any.Revealed G) (sds tags) :
    Yields (fun v => ∀ j, ∀ r ∈ v j, Passing G.ρ r.1.c) (Any.sign D i A gid key s sds tags) := by
  refine yields_any _ fun _ => yields_any _ fun _ =>
    yields_lift (leaves_each (P := fun _ o => ∀ r : Ready G.ρ × Bytes, r ∈ o → Passing G.ρ r.1.c) fun j => ?_)
  refine yields_any (P := fun r : Ready G.ρ × Bytes => Passing G.ρ r.1.c) _ fun _ => ?_
  refine yields_any _ fun _ => ?_
  refine yields_any _ fun ⟨_, c⟩ => ?_
  refine yields_any _ fun _ => ?_
  exact yields_bind (yields_test fun t => yields_pure (ad _ _ t.1))
theorem invAny_answer (L : G.ρ.Ledgered) (ad : ∀ I c, G.ρ.admits I c → Passing G.ρ c) (a : Rho × Mat) (key : Any.Key G) (m : Any.Move G)
    (s : Any.State G) (hs : InvAny s) : Leaves (fun r => InvAny r.2) (Any.answer D a key m s) := by
  cases m with
  | hash y => exact leaves_map (leaves_all (fun _ => hs) _)
  | ask c => exact leaves_map (leaves_all (fun _ => hs) _)
  | deal rest => show InvAny (Prod.snd (ite _ _ _)); split_ifs <;> exact hs
  | name gid => show InvAny (ite _ _ _); split_ifs <;> exact hs
  | commit i =>
    show Leaves _ ((s.gid.filter _).elim _ _)
    cases s.gid.filter fun _ => i ∉ G.C.1 with
    | none => exact hs
    | some gid =>
      refine leaves_map (leaves_all (fun r => ⟨hs.1, fun u hu => (List.mem_append.1 hu).elim (hs.2 u) fun hu => ?_⟩) _)
      cases r with
      | none => exact nomatch hu
      | some r => exact List.mem_singleton.1 hu ▸ trivial
  | «open» h S list sums =>
    rw [Any.answer]
    refine invAny_take (D := D) L hs h fun i u _ => ?_
    cases u with
    | committed u =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun _ => (s.books i).Holds G.ρ.ns) ?_ fun v t =>
        yields_pure (hs.put h trivial ((hs.1 i).opened L t)))
      exact yields_bind (yields_test fun t => yields_all (fun _ => t.2.2) _)
    | _ => exact yields_failure
  | refine h sds es =>
    rw [Any.answer]
    refine invAny_take (D := D) L hs h fun i u _ => ?_
    cases u with
    | opened u => exact yields_any _ fun _ => yields_any _ fun _ => yields_pure (hs.put h trivial (hs.1 i))
    | _ => exact yields_failure
  | reveal h msg live =>
    rw [Any.answer]
    refine invAny_take (D := D) L hs h fun i u _ => ?_
    cases u with
    | refined u => exact yields_any _ fun _ => yields_any _ fun r => yields_pure (hs.put h (u := .revealed r.2) trivial (hs.1 i))
    | _ => exact yields_failure
  | sign h sds tags =>
    rw [Any.answer]
    refine invAny_take (D := D) L hs h fun i u _ => ?_
    cases u with
    | revealed u =>
      exact yields_any _ fun gid => yields_bind (yields_mono (signAny_marked ad i _ gid key u sds tags) fun r hr =>
        yields_pure (hs.put h (u := .flagged u.toOpened r) hr (hs.1 i)))
    | _ => exact yields_failure
  | respond h j =>
    rw [Any.answer]
    refine invAny_take (D := D) L hs h fun i u hu => ?_
    cases u with
    | flagged u ready =>
      exact yields_bind (yields_need fun r hr => yields_bind (yields_test fun t => yields_any _ fun _ =>
        yields_pure (hs.put h hu ((hs.1 i).answered L t (hu j r hr)))))
    | _ => exact yields_failure
  | expire h => exact leaves_map (invAny_take L hs h fun _ _ _ => yields_failure)
end
end Leak
open Leak

theorem inRuns : InRuns := by
  refine ⟨fun ρ κ F D i a x p Q Q1 => ?_, fun G κ ℓ F D a key p Q Q1 => ?_⟩
  · have L := F.ledgered
    exact leaves_mono (leaves_serve (inv_answer L (fun I c h => F.passes c (F.admits I c h).1) i a x) p ⟨.empty L, fun _ h => nomatch h⟩)
      fun r h hQ => h.1.slight L le_rfl Q1 F.pieces.1 F.pieces.2.1 hQ
  · have F' := F.row.1; have L := F'.ledgered
    exact leaves_mono (leaves_serve (invAny_answer L (fun I c h => F'.passes c (F'.admits I c h).1) a key) p ⟨fun _ => .empty L, fun _ h => nomatch h⟩)
      fun r h i hQ => (h.1 i).slight L (Nat.le_add_left 1 _) Q1 F.widths.1 F.widths.2.1 hQ
end EarnedProperties
