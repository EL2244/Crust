import Coordinator.JWalkA
import Coordinator.JSheet
/-! The stage follows the specification. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {R : Coordinator} {ask : Lang.Proc} {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {O : Oracle} {o : Ops}
  {c : Docket} {w : World Store} {G : Nat → Option SP} {s : Sheet} {k : Key}

theorem fits_of (hs : c.Has (sheetOf c k)) : Called c (sheetOf c k) := by
  obtain ⟨a, b, -, -, -, -, -, d, e, -⟩ := has_facts hs
  have l : c.S.length = (sheetOf c k).S.length := by rw [a, List.length_map]
  exact ⟨by omega, d, fun n x => (e n x).1, rfl, rfl⟩
theorem walk (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hO : Tied O o) (hs : c.Has (sheetOf c k))
    (hG : ∀ n, Sat (Rep W (setup W hW) o) o (setup W hW) (G n) (c.partySlots w n)) (hf : w.flag = false) (B : Player PartySlots) :
    let s := sheetOf c k; let U := setup W hW
    Always O (fun r => ∃ l : List Move, r.2.good.Nodup ∧ (∀ n ∈ r.2.good, n < s.S.length ∧ Honest W (c.who n)) ∧ Link (Rep W U o) (Rep' o) o U s r.2
      (l.foldl (Pit.move o U s (c.hon W) (r.2.good.map s.at)) (.start s (atPlace s G)))) (c.play code R W w B) := by
  have F := fits_of hs
  generalize sheetOf c k = s at F hs
  intro s' U
  unfold Docket.play Docket.stage Docket.opening
  simp only [F.len]
  obtain ⟨z, u, v⟩ := run_gives (s := (⟨(.replicate (2 ^ 20) 0, .replicate (2 ^ 25) 0), c.partySlots w,
    fun k => if k < s.S.length then [7 :: c.req.nat] else [], (List.range s.S.length).filter (Honest W <| c.who ·), w.flag, [], 0, 0⟩ : Stage PartySlots))
    ((hS.open O o hO _ _ _ _ (st_isBytes_nat _) (st_isBytes_nat _) (st_isBytes_nat _) (encQ_lt _)).1 s hs)
  refine Always.bind (Always.of_gives v (Always.mono (Always.via (I := fun st => st.good.Sublist ((List.range s.S.length).filter (Honest W <| c.who ·)) ∧
    ∃ l : List Move, ∀ X, X ⊆ st.good.map s.at → Link (Rep W U o) (Rep' o) o U s st (l.foldl (Pit.move o U s (c.hon W) X) (.start s (atPlace s G))))
    (fun st m ⟨a, l, b⟩ => ?_) B _ ⟨.refl _, [], fun X _ => ⟨u, ⟨rfl, Nat.le_refl _, rfl, rfl, hf⟩, ⟨fun n => ?_, fun i => ?_⟩, fun n l => ?_⟩⟩)
    fun r ⟨a, l, b⟩ => ⟨l, (List.nodup_range.filter _).sublist a, fun n x => ?_, b _ fun _ y => y⟩))
  · obtain ⟨r, g1, g2, -⟩ := one_move hR hL hS hO F [] (b [] nofun) m
    refine Always.of_gives g1 ⟨g2.trans a, l ++ [m], fun X sub => ?_⟩
    obtain ⟨r', k1, -, k3⟩ := one_move hR hL hS hO F X (b X fun _ y => (g2.map _).subset (sub y)) m
    rw [← g1.unique k1] at k3
    rw [List.foldl_append]
    exact k3 sub
  · show (if n < s.S.length then [7 :: c.req.nat] else []) = if s.at n ∈ s.S then [7 :: (s.ms ++ s.I.flatMap (le 2))] else []
    split
    · next y => rw [if_pos (F.pos n y).2.1, ← hs.req.2.1]
    · next y => rw [if_neg (F.out n (by omega))]
  · refine ⟨fun y => if_neg y, fun a (y : a ∈ if i ∈ s.S then [7 :: (s.ms ++ s.I.flatMap (le 2))] else []) => ?_⟩
    split at y
    · rw [List.mem_singleton.1 y, ← hs.req.2.1]
      exact ⟨fun x m => (List.mem_cons.1 m).elim (fun e => by omega) (st_isBytes_nat _ x), .inl rfl⟩
    · cases y
  · show Sat _ o U (G (s.S.idxOf (s.at n))) (c.partySlots w n)
    rw [(F.pos n l).2.2]
    exact hG n
  · have := List.mem_filter.1 (a.subset x)
    exact ⟨List.mem_range.1 this.1, of_decide_eq_true this.2⟩
end Threshold.Moulin.Out
