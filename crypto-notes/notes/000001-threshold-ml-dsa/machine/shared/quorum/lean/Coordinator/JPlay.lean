import Coordinator.JCast
import Coordinator.JWalk
import Coordinator.JIdle
/-! What holds at the end of the stage of a phase. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {R : Coordinator} {ask : Lang.Proc}
  {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {o : Ops} {c : Docket} {w : World Store}
  {G : Nat → Option SP} {s : Sheet} {k : Key}
variable {Ω : Pt → Big} {E : Env} {pad : Orc.Pad} {σ : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim}

/-- The bytes hold no sheet: the coordinator is silent, and if it has the values of the stores, no request is answered. -/
def Silent (R : Option SP → Store → Prop) (R' : Option (Sheet × PhaseCoord) → Store → Prop) (o : Ops) (U : Setup) (W : Num → Com) (c : Docket)
    (w : World Store) (G : Nat → Option SP) (st : Stage PartySlots) : Prop :=
  st.flag = false ∧ (st.told = [] ∧ st.lates = 0 ∨ st.told = [0, 0, 1]) ∧ R' none st.phaseCoord ∧
    (c.Agreed W w → (∀ n ∈ st.good, 7 :: c.req.nat ∈ st.queue n) ∧ ∀ n Q, G n = some Q → Sat R o U (some Q) (st.side n))
/-- The stage has followed the specification, whose premises hold if ok does. -/
def Led (R : Option SP → Store → Prop) (R' : Option (Sheet × PhaseCoord) → Store → Prop) (o : Ops) (U : Setup) (W : Num → Com) (c : Docket)
    (w : World Store) (G : Nat → Option SP) (tie : Key → (Nat → Int) → Sec → Prop) (ok : Prop) (st : Stage PartySlots) : Prop := ∃ k, ∃ l : List Move,
  let s := sheetOf c k; let y := l.foldl (Pit.move o U s (c.hon W) (st.good.map s.at)) (.start s (atPlace s G))
  c.Has s ∧ st.good.Nodup ∧ (∀ n ∈ st.good, n < s.S.length ∧ Honest W (c.who n)) ∧ Link R R' o U s st y ∧
    (c.Agreed W w → ok → Calm o U s (c.hon W) (atPlace s G) y.D ∧ 
      ∃ x, Base o U s (c.hon W) (atPlace s G) x ∧ (Plenty W c G → tie k x.x x.ka))
theorem played (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w σ t b gs fs u) (c : Docket) (tie) :
    let U := setup W hW; let o := opsOf Ω E
    ∃ G, Cast c (Rep W U o) o U w G ∧ (∀ n Q, G n = some Q → From W U E Ω (Rep W U o) c w σ t b n Q) ∧ ∀ B, Always (oracleOf Ω E pad) (fun r =>
      Silent (Rep W U o) (Rep' o) o U W c w G r.2 ∨ Led (Rep W U o) (Rep' o) o U W c w G tie
        (¬ Coll b.1.ro ∧ RWith U tie t ∧ ¬ Clash Ω (asks Ω (ghost Rep' c w r.2.phaseCoord))) r.2) (c.play code R W w B) := by
  obtain ⟨G, g1, g2⟩ := cast_of hL h c
  refine ⟨G, g1, g2, fun B => ?_⟩
  by_cases hs : ∃ s, c.Has s
  · obtain ⟨s, hs⟩ := hs
    obtain ⟨k, k1, k2⟩ := key_of hL g1 hs
    refine (walk hR hL hS (tied Ω hE hp) k1 g1.sat h.flag B).mono fun r ⟨l, a1, a2, a3⟩ => .inr ⟨k, l, k1, a1, a2, a3, fun ag ok => ?_⟩
    exact ⟨calm_from hL hS k1 g1 ag ok.2.2 a3.phaseCoord _, base_of hL k1 g1 g2 k2 ag ok.1 ok.2.1 ok.2.2⟩
  · refine (idle hR hL hS (tied Ω hE hp) hs g1.sat h.flag B).mono fun r ⟨a1, a2, a3, a4, a5⟩ => .inl ⟨a1, a2, a3, fun ag =>
      ⟨fun n m => Classical.byContradiction fun z => ?_, fun n Q g => ?_⟩⟩
    · obtain ⟨Q, e, g, he, a⟩ := a4 n m z
      exact hs (has_of_answer hL g1 ag g he a)
    · exact (a5 n Q g).resolve_right fun ⟨e, he, a⟩ => hs (has_of_answer hL g1 ag g he a)
/-- The marks of items at a store that was ready, and at the end. -/
theorem spare_of {U : Setup} (hL : Laid code Rep) (h : Cast c (Rep W U o) o U w G) {st : Stage PartySlots} {n x m : Nat}
    (k : ∀ Q, G n = some Q → ∃ Q', Sat (Rep W U o) o U (some Q') (st.side n) ∧ Q'.dead = false ∧ (∀ v ∈ Q.unused, v ∉ c.I → v ∈ Q'.unused) ∧
      (m ≠ 1 → m = 0 ∧ (x ∉ c.I → x ∉ Q.phases.flatMap (·.I) → x ∈ Q'.unused))) : c.Spare w st n x m := by
  intro a e ⟨u1, u2⟩
  obtain ⟨Q, g⟩ := h.all n a e u1 u2
  have s := h.sat n
  rw [g] at s
  obtain ⟨-, z, e', r, -⟩ := s
  cases e.symm.trans e'
  obtain ⟨_, _, _, l⟩ := hL.lay _ _ _ _ _ r u1 (h.up n Q g).1
  obtain ⟨Q', ⟨-, z', e1, r', h4⟩, d, k1, k2⟩ := k Q g
  obtain ⟨_, _, _, l'⟩ := hL.lay _ _ _ _ _ r' (h4 d) d
  refine ⟨z', e1, ⟨h4 d, l'.alive⟩, fun x1 x2 u3 => ?_⟩
  rw [l'.codes.1 x x1, if_pos]
  rw [l.codes.1 x x1] at u3
  by_cases c1 : x ∈ Q.unused
  · exact k1 x c1 x2
  rw [if_neg c1] at u3
  obtain ⟨rfl, q⟩ := k2 fun f => by subst f; split at u3 <;> cases u3
  exact q x2 fun f => by rw [if_pos f] at u3; cases u3
end Threshold.Moulin.Out
