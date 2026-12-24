import Graupel.Keygen.Links.Proof.Own.Store
import Graupel.Keygen.Links.Proof.Own.Known
/-! # A call of the later rounds and the last echo, computed -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {J : Joint G} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) {Z : Type} {V : Z → Type}

theorem lines_base (x : F.Q) (w : Whole Γ) : linesP Φ ρ L s (.inl (.base x)) w =
    if F.outer x then .ask (.inl (.base x)) fun r => .ret (some r, w) else pure (none, w) := by
  have : parties ρ s (.base x) w.2.2.1 = if F.outer x then .ask (.base x) fun r => .ret (some r, w.2.2.1) else pure (none, w.2.2.1) := by
    rw [parties, answer]; split_ifs <;> rfl
  show _ <$> (Prog.bind (_ <$> (Prog.bind (Prog.via _ (_ <$> Prog.via _ (ofCoins (parties ρ s (.base x) w.2.2.1)))) _)) _) = _
  rw [this]; split_ifs <;> rfl
/-- The tests of the last echo at party i. -/
def lastTests (k : Named Γ) (i : Party G) (d : Digest G) (tags : Party G → Γ.Tag) (l : List (Party G)) : Probes Γ (List Prop) :=
  l.mapM fun j => test k i j (.inl (lastIn j i d)) (tags j)
theorem lines_pass {c : ℕ} {w : Whole Γ} {a} (e : w.2.2.1.runs[c]? = some a) (n : #(a.dg.1.old ∪ a.dg.1.new) ≤ 256)
    (h : a.Leads ∧ a.kept.isSome ∧ c ∉ w.2.2.1.passed) {o} (ho : World.entry ρ s ⟨w.2.2.1.runs, [], [], []⟩ a = some o) (x tags) :
    linesP (F := F) Φ ρ L s (.inl (.pass c x tags)) w =
      (lastTests w.2.2.2.1.1 a.party a.dg tags (((a.dg.1.old ∪ a.dg.1.new).erase a.party).sort (· ≤ ·))).via (fun y => .ask (.inr y) .ret) >>=
        fun t => if ∀ ok ∈ t, ok then .ask (.inl (.enter x o)) fun r => .ret (r, if r.isSome then repass (c :: w.2.2.1.passed) w else w)
          else pure (none, w) := by
  let code (x : Op F ⊕ Prim Γ) (z : Held Γ) := groundP ρ s (.inl x) z
  have a₁ : (fun (x : Op F ⊕ Prim Γ) z => (Prog.ask (Sum.inl x) .ret : Prog _ (Asked F Γ) _).serve (groundP ρ s) z) = code :=
    funext₂ fun _ _ => serve_call ..
  have a₂ (x : Op F) (z : Held Γ) : (op x : Code F Γ _).serve code z =
      (fun r => (r.1, r.2, z.2)) <$> (ofCoins (parties ρ s x z.1)).via fun y => .ask (.inl y) .ret := by
    refine (serve_call ..).trans ?_
    simp only [code, groundP, Named.ground, via_map, via_via]; rfl
  have a₃ (l : List (Party G)) : (l.mapM fun j => prim (.test .final j a.party a.dg [] (tags j)) : Code F Γ _).serve code w.2.2 =
      (·, w.2.2) <$> (lastTests w.2.2.2.1.1 a.party a.dg tags l).via fun y => .ask (.inr y) .ret := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [lastTests, List.mapM_cons, List.mapM_cons, serve_seq, via_bind, _root_.map_bind, prim, ← call, serve_call]
      simp only [code, groundP, bind_map_left, serve_seq, via_bind, _root_.map_bind] at ih ⊢
      simp only [ih, bind_map_left]; rfl
  rw [linesP, Named.padding, serve_map, Named.pass, ← call, serve_call, carriedP, wiring, serve_via, a₁, wire, serve_seq, a₂]
  simp only [parties, show ∀ x : List (Party G × Digest G × Option Echo) × Parties G, ofCoins (pure x : Mid F _) = pure x from fun _ => rfl,
    via_pure, map_pure, pure_bind, List.getElem?_map, e, Option.map_some, if_pos n, serve_seq, tested, Echo.senders, a₃,
    bind_map_left, _root_.map_bind, Functor.map_map]
  refine congrArg _ (funext fun t => ?_)
  split_ifs
  swap; · rfl
  simp only [serve_map, a₂, Functor.map_map, parties, e, if_pos h, Moulin.Engine.real, ho]
  exact congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
def Finds (k : Named J.engine) (v : Store J) (i : Party G) (d : Digest G) (tags : Party G → Key) (j : Party G) : Prop :=
  if j ∈ G.C then (k.read i j (.inl (lastIn j i d))).1 = tags j else tagAt v i (lastIn j i d) = some (tags j)
theorem tests_probe (k : Named J.engine) (i d tags l) (v : Store J) : ∃ M, (lastTests k i d tags l).serve probe v =
    (pure (l.map (Finds k v i d tags), M, v.2) : Prog Z V _) ∧ Grow v (M, v.2) ∧
      ∀ t, M.read t → v.1.read t ∨ ∃ j ∈ l, j ∉ G.C ∧ t = sideOf i (lastIn j i d) := by
  induction l generalizing v with
  | nil => exact ⟨v.1, rfl, .refl _, fun _ => .inl⟩
  | cons j l ih =>
    rw [lastTests, List.mapM_cons, serve_seq, test]
    split_ifs with c
    · obtain ⟨M, e, q, r⟩ := ih v
      refine ⟨M, ?_, q, fun t m => (r t m).imp_right fun ⟨j, x, y⟩ => ⟨j, .tail _ x, y⟩⟩
      rw [serve_pure, pure_bind, serve_seq, ← lastTests, e, List.map_cons, Finds, if_pos c]; rfl
    · obtain ⟨M, e, q, r⟩ := ih (mark v.1 (byParty i (lastIn j i d)), v.2)
      refine ⟨M, ?_, (Grow.mark ..).trans q, fun t m => (r t m).elim (Or.imp_right ?_) fun ⟨j, x, y⟩ => .inr ⟨j, .tail _ x, y⟩⟩
      · rw [← call, serve_call, probe, pure_bind, serve_seq, ← lastTests]
        erw [e]
        rw [List.map_cons, Finds, if_neg c]; rfl
      · rintro ⟨_, ⟨⟩, rfl⟩; exact ⟨j, .head _, c, rfl⟩
end MoulinUnaided.EngineWire.Probed
