import Sylvanite.Proof.Math.Passwords.ArgonBlindInv
import Sylvanite.Proof.Math.Passwords.ArgonBase
/-! With ideal envelopes, one argument of Argon2id rarely has two ties. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon.Watching
open Harden Final Final.Uc Final.Model Sylvanite.Comp
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard' : Stretch → Bytes → Bytes → Bytes} {Leak α β : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {L : Loss} {a c qH q : ℕ} {b : Bool}

variable (ef blank) in
/-- One call of the game, as calls on cells. -/
noncomputable def flat (q : MQ ef blank) : CA ef blank IR (MR ef blank q) :=
  via (always ef blank) (cells ef blank (envIdeal ef blank) q)

theorem flagged_eq (c : MA ef blank β) : flagged ef ob blank (envIdeal ef blank) c =
    (logC ef blank c).subst (flat ef blank) >>= fun o => (fun φ => (o.1, Clash ob φ o.2)) <$> readF ef blank o.2 := by
  simp only [flagged, via, subst_subst]; rfl

theorem flat_along (q w) : Along (TrC ob) (TrW ef ob blank q w) (flat ef blank q) w := by
  rcases q with (e | b | p) | q | e
  · exact fun _ _ e => e
  · exact fun _ _ e => e
  · change Along _ (fun y w' => TrP ob p w y w') _ _
    simp only [flat, cells, TrP]
    rcases dec (O := O) p with _ | t | ⟨a, _, m⟩ | p <;> exact fun _ _ e => e
  · exact fun _ _ e => e
  · exact fun _ _ e => e

theorem readF_along (l l' : List (Entry O)) {w} (k : Ok ob l' w) :
    Along (TrC ob) (fun φ w' => Ok ob l' w' ∧ (∀ t y, w.F t = some y → w'.F t = some y) ∧
      ∀ u, .inr u ∈ l → w'.F u.1 = some (φ u.1)) (readF (RP := IR) ef blank l) w := by
  induction l generalizing w with
  | nil => exact ⟨k, fun _ _ => id, nofun⟩
  | cons e l ih =>
    rcases e with e | u
    · exact (ih k).mono fun _ _ h => ⟨h.1, h.2.1, fun u x => h.2.2 u (by simpa using x)⟩
    · intro y w₁ e
      refine (ih (k.read e)).map fun φ w' h => ⟨h.1, fun t z c => h.2.1 _ _ (e.keeps.2.1 _ _ c), fun u' x => ?_⟩
      by_cases c : u'.1 = u.1
      · rw [c, Function.update_self]; exact h.2.1 _ _ e.keeps.1
      · rw [Function.update_of_ne c]
        exact h.2.2 u' ((List.mem_cons.1 x).resolve_left fun d => c (by cases d; rfl))

theorem readF_cost (l : List (Entry O)) : SCost wC (readF (RP := IR) ef blank l) (l.countP (·.isRight)) := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    rcases e with e | u
    · exact ih
    · exact ⟨by simp [wC], fun _ _ => ih.map (fun _ _ => trivial) (Nat.le_sub_of_add_le (List.countP_cons_of_pos rfl).ge)⟩

theorem flagged_cost {c : MA ef blank β} {n} (h : SCost (wt ef blank 1 1) c n) :
    SCost wC (flagged ef ob blank (envIdeal ef blank) c) n := by
  rw [flagged_eq, logC]
  suffices ∀ l, SCost wC ((c.sim (fun q l => (·, noteC ef blank q l) <$> Comp.ask q) l).subst (flat ef blank) >>=
      fun o => (fun φ => (o.1, Clash ob φ o.2)) <$> readF (RP := IR) ef blank o.2) (n + l.countP (·.isRight)) by
    simpa using this []
  induction c generalizing n with
  | pure a => exact fun l => (readF_cost l).map (fun _ _ => trivial) (by omega)
  | sample p k ih => exact fun l b e => ih b (h b e) l
  | query q k ih =>
    intro l
    have h1 := h.1
    have : SCost wC (flat ef blank q) (wt ef blank 1 1 q + l.countP (·.isRight) - (noteC ef blank q l).countP (·.isRight)) ∧
        (noteC ef blank q l).countP (·.isRight) ≤ wt ef blank 1 1 q + l.countP (·.isRight) := by
      rcases q with (e | b | p) | q | e
      · exact ⟨⟨Nat.zero_le _, fun _ _ => trivial⟩, by simp [noteC]⟩
      · exact ⟨⟨Nat.zero_le _, fun _ _ => trivial⟩, by simp [noteC]⟩
      · simp only [flat, cells, noteC]
        rcases dec (O := O) p with _ | t | ⟨a, _, m⟩ | p <;>
          exact ⟨⟨by simp [wC, wt], fun _ _ => trivial⟩, by simp⟩
      · exact ⟨⟨Nat.zero_le _, fun _ _ => trivial⟩, le_of_eq ((List.countP_cons_of_pos rfl).trans (Nat.add_comm _ 1))⟩
      · exact ⟨⟨Nat.zero_le _, fun _ _ => trivial⟩, by simp [noteC]⟩
    simp only [sim_query, bind_map_left, subst_bind, subst_ask, bind_assoc]
    exact this.1.bind (fun r _ => (ih r (h.2 r trivial) _).mono (fun _ => id) (by have := this.2; omega)) (by omega)

theorem clash_of (reg : ∀ k, Pr (PMF.uniformOfFintype O) (ob · = k) ≤ 1 / 2 ^ num(digestBits))
    (hx : XCost (codedSim ef ob blank X) a c (wA M)) {A : Adv (argM M) Leak Op Op.Ans α}
    (hA : Bounded A qH q (wA M)) :
    Pr (runI ef ob blank (top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π true b A)) (·.2) ≤
      (rtotal a c qH q : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits) := by
  refine (hit_le ob reg (n := rtotal a c qH q) (flagged_cost ((top_cost hard' S ver shape rates π hx hA true b 1 1).mono
    (fun _ => id) (by unfold rtotal; nlinarith))) ?_).trans_eq (by rw [sq, mul_one_div, mul_div_assoc])
  rw [flagged_eq]
  refine (Along.subst_tr flat_along (Along.sim (Tr := TrM ef ob blank) (Tr' := TrW ef ob blank)
    (h := fun q l => (·, noteC ef blank q l) <$> Comp.ask q) (fun q l w _ _ e => ⟨rfl, e⟩) (top_ok A))).bind
    fun o w k => (readF_along o.2 o.2 k).map fun φ w' h => h.1.clash h.2.2

theorem _root_.Sylvanite.Pw.Raid.Argon.clash_le {A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α}
    (h : Setting ef ob blank S X L a c) (hA : ABounded A qH q) :
    Pr (runI ef ob blank (top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π true b (lift A))) (·.2) ≤
      (rtotal (2 * a + 2) (2 * c) qH q : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits) :=
  clash_of h.reg (coded_cost h.cost) (lift_bounded hA)

end Sylvanite.Pw.Raid.Argon.Watching
