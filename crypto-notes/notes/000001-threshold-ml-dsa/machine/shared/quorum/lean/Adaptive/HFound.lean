import Adaptive.USure
import Moulin.HTop
/-! From refinement to the secrecy of shares, under adaptive corruption. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {Z : Size} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big}

theorem found_two {w x h0 z b gs fs u v l} (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) (i : Noted code Ω x.W0 w l x.s z.s) (o : Guess) :
    (under Ω (onto (askE E pad) (.ret (decide (found (codeMachine code) x.W (State.left (x.W, w, l), l) o)) : Orc Bool))).E ind ≤
      (under Ω (endA Z E BorneA AS.rfoundA (.ret (guessOf o)) z b)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine Rat.le_trans (le_of_eq' (under_ret ..)) (end_bit (by unfold AS.rfoundA; rfl) fun c n => ?_)
  obtain ⟨nb, a, v1, ⟨g, hu, who, pk, rp⟩, v2⟩ := c.resolve_left (by show ¬ w.flag = true; rw [h.rel.flag]; nofun)
  have m := List.mem_filter.1 (List.mem_of_getElem? v1)
  have st : Honest x.W o.1 := (of_decide_eq_true m.2 : a.1 = o.1) ▸ of_decide_eq_true (List.mem_filter.1 m.1).2
  have hon := h.kept.sub _ st
  have e : (State.left (x.W, w, l)).files.filter (·.1 = o.1) = w.files.filter (·.1 = o.1) := by
    show (w.files.filter _).filter _ = _
    rw [List.filter_filter]
    exact List.filter_congr fun y _ => by by_cases q : y.1 = o.1 <;> simp [q, st]
  dsimp only at v1
  rw [e, h.rel.files.1, List.filter_map, List.getElem?_map] at v1
  obtain ⟨y, y1, rfl⟩ := Option.map_eq_some_iff.1 v1
  have m := List.mem_filter.1 (List.mem_of_getElem? y1)
  obtain ⟨k1, k2⟩ := h.rel.disk o.1 hon
  have y1 : (fs.filter (·.1 = o.1))[o.2.1]? = some y := y1
  have n2 := List.getElem?_eq_getElem (k1 ▸ st_lt_of_get y1 : o.2.1 < (z.s.disk (party o.1)).length)
  have r := k2 (_, y) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨n2, y1⟩))
  obtain ⟨_, nm, _, e1, _, mk, _⟩ := i.1.reports g hu _ pk rp
  have e2 : y.2.name = nm := bytesOf_inj ((name_filePub ..).symm.trans e1)
  refine ⟨borneA (h.borne n nb), fun q => st.2 ?_, _, n2, r.same.2.2 ▸ hit_of (h.rel.files.2 y m.1).2 v2, (party g.P.who).2, ?_⟩
  · have := (h.partySlots.cor o.1.1 (party o.1).2).symm.trans q
    rwa [st_party_val h0 hon.1, decide_eq_true_iff] at this
  · rw [r.same.1, e2, show (guessOf o).1.1.1 = (party g.P.who).1 by simp only [guessOf, party, who]]; exact mk
theorem arH {t p a c y s : Rat} (h1 : t ≤ p + a) (h2 : a ≤ y) (h3 : p - c ≤ s) : t - (c + y) ≤ s := by grind
theorem hiddenA_of {simS simG} (H : AG.HopsU K) (hF : AS.StmtFound K simS) (hS : AS.StmtNoGood K) (hG : AS.StmtGuess simG)
    (hR : Refines code room Rep) (hB : Blind Rep) : HiddenA code (Adaptive.reduceH code room simS simG) := fun W A z ν _ h => by
  have J := joined_noted hR hB H.count h guessOf (fin' := AS.rfoundA) (fun _ _ _ _ => trivial)
    (fin := fun o s => .ret (decide (found (codeMachine code) s.1 (s.left, s.2.2) o))) (fun _ _ _ => trivial)
    fun _ _ _ o _ _ _ _ _ _ _ _ _ _ _ _ r i => found_two r i o
  have hn := h.2.2.2.1
  obtain ⟨f1, f2⟩ := hF codec (setupOf W) z.cap z.n z.k z.r ν (by omega) (setsOf h.1) (Adaptive.advH code room W A)
  obtain ⟨p1, ε, p2, p3⟩ := hG _ ν z.cap _ _ _ (sets_wide (setsOf h.1) z.cap) (f2 _ _ _ _ J.2)
  have s := noGood_num hS h.1 h.2.2.1 hn (B := fun E => (Adaptive.advH code room W A E).map fun _ => ()) fun E =>
    ⟨budget_map (J.2 E).1 _, budget_map (J.2 E).2.1 _, budget_map (J.2 E).2.2.1 _, budget_map (J.2 E).2.2.2 _⟩
  rw [checks_eq] at p2
  exact bounds_gen h.2.2.1 hn ⟨p1, ε, arH f1 s p2, p3⟩ (by unfold Size.all; omega) Rat.le_refl fun _ k =>
    below_of (fin := AS.rfoundA) (AG.storeA H) h.2.1 hn (fun _ _ _ _ => trivial) J k
end Threshold.Moulin
