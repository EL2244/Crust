import KeyMoves.Proof.LeadSetup
import KeyMoves.Proof.LeadTalk

/-! # Names in a set-up, and the record that comes -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {X : Type} {ok : Pos T → Val T → Prop} {z z' : X × State T × (ℕ → T.V)} {A : Cheats T X}
  {K : Com T} {kind : Kind} {G I : Finset ℕ} {s s' : State T}

theorem Goes.lead (hH : Injective D.H) {res} (e : Goes ok (lead D C A K kind G I) z res z') (h : Reached D C z.2) (ready : Ready D z.2.1 K kind G I)
    (steady : A.Steady) : Result D C A K kind G I z.2.1 res z' := e.lead_of hH ready (ready.crew h) steady fun _ _ e =>
  (e.talk hH h (fun _ => ready.crew h) fun _ => steady).imp_right (.imp_left (·.calm trivial))
theorem Ready.seated (a : Ready D s K kind G I) (c : Calm (.setup K kind I) (fun j => j.index ∈ G) (fun _ => none) s s') : Seated s' K G := fun j hj =>
  have k := c.kept (old j) (mem_roles_left.2 ⟨rfl, a.2.2.1 hj⟩) (decide_eq_true hj)
  ⟨k.seat _ _ (a.2.1 j hj).1, k.stays.trans (a.2.1 j hj).2⟩
theorem Fair.timely {l out} (f : Fair A (fun j => j.index ∈ G) l out) (t : A.Timely) : ∀ y ∈ out, y.1.index ∉ G := fun y hy g =>
  let ⟨_, x, j, e⟩ := (f y hy).2 (decide_eq_true g); nomatch (t x j).symm.trans e

theorem namesInSetup : NamesInSetup := fun _ D C hH => always_of_trace fun st tr h X A x K kind G I ready steady => (leaves_iff ..).2 fun ⟨⟨out, record⟩, z'⟩ e => by
  obtain ⟨-, c, f, w⟩ := Goes.lead (z := (x, st, _)) hH e.leads ⟨tr, h⟩ ready steady
  exact ⟨fun y hy => ⟨(f y hy).1, fun a g => nomatch a.symm.trans ((f y hy).2 (decide_eq_true g)).1⟩, ready.seated c, w, f.timely⟩
theorem Goes.leadOn (hH : Injective D.H) (steady : A.Steady) (t : A.Timely) {m res} (e : Goes ok (leadOn D C A K kind G m I) z res z') (h : Reached D C z.2)
    (ready : Ready D z.2.1 K kind G I) (fits : ∀ L, G ⊆ L → L ⊆ I → (D.forest K kind L).Fits D L K kind) (few : #(I \ G) < m) :
    Seated z'.2.1 K G ∧ ∃ w ∈ res, Recorded z'.2.1 K kind G w := by
  induction m generalizing I z with
  | zero => omega
  | succ m ih =>
    replace e := Goes.bind e
    obtain ⟨⟨out, record⟩, z₁, e₁, e⟩ := e
    obtain ⟨h₁, c, f, w⟩ := e₁.lead hH h ready steady
    have clear := f.timely t
    rcases record with _ | record
    · have sub : G ⊆ I \ (out.map (·.1.index)).toFinset := fun j hj => mem_sdiff.2 ⟨ready.2.2.1 hj, fun o => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 o); exact clear y hy hj⟩
      refine ih e h₁ ⟨ready.1, ready.seated c, sub, fun j hj => ready.2.2.2.1 j (mem_sdiff.1 hj).1, fits _ sub sdiff_subset⟩
        (fun L a b => fits L a (b.trans sdiff_subset)) (lt_of_lt_of_le (card_lt_card ⟨sdiff_subset_sdiff sdiff_subset Subset.rfl, fun o => ?_⟩) (by omega))
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ w
      exact (mem_sdiff.1 (mem_sdiff.1 (o (mem_sdiff.2 ⟨(mem_roles_left.1 (f y hy).1).2, clear y hy⟩))).1).2 (List.mem_toFinset.2 (List.mem_map_of_mem hy))
    · obtain ⟨rfl, rfl⟩ := e.pure
      refine ⟨ready.seated c, record, rfl, ?_⟩
      rwa [filter_true_of_mem fun j hj o => by obtain ⟨y, hy, e⟩ := List.mem_map.1 o; exact clear y hy (e ▸ hj)] at w
theorem recordComes : RecordComes := fun _ _ _ hH => always_of_trace fun st tr h _ _ x _ _ _ _ ready steady t fits => (leaves_iff ..).2 fun _ e =>
  Goes.leadOn (z := (x, st, _)) hH steady t e.leads ⟨tr, h⟩ ready fits (Nat.lt_succ_self _)

end KeyMoves
