import ExactSeeds.SlotBatch.Proof.Joined.WrittenRule
/-! # From offers on shares to batches over the ideal engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Lined
open Classical Finset Function Common
open SlotRuns (Engine)
open SlotRuns.Engine (front simulator closes speaks shows)

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} (c : ρ.Z → Made → PMF ρ.Coins)
/-- The offer is for a named batch, and both coins agree on its values. -/
def Offered (l : List (BatchReq Γ.N)) (y : G.Offer ρ) : Prop := ∃ r, l[y.b]? = some r ∧ Agree c r y.z
/-- The requests named so far, and the test of offers. -/
def offers (Q₀ : Type) (G : Engine Γ) : Watch (Q₀ ⊕ G.Ask ρ) (List (BatchReq Γ.N)) where
  ok | .inr (.offer y), l => Offered c l y | _, _ => True
  next | .inr (.plain (.name r)), l => l ++ [r] | _, l => l
/-- The watch on batches, beside calls of another family. -/
def beside {Q μ : Type} (w : Watch Q μ) (Z : Type) : Watch (Q ⊕ Z) μ where
  ok | .inl x, l => w.ok x l | .inr _, _ => True
  next | .inl x, l => w.next x l | .inr _, l => l
theorem holds_aside {Q Z μ α : Type} {R : Q → Type} {V : Z → Type} {w : Watch Q μ} (ν : (z : Z) → PMF (V z))
    {p : Prog (Q ⊕ Z) (Two R V) α} {post l} (h : (beside w Z).Holds post p l) : w.Holds (fun _ _ => True) (aside ν p) l := by
  refine Watch.Holds.map ((h.serve (I := fun _ l l' => l' = l) (fun x T l l' ok e => ?_) rfl).mono fun _ _ _ => trivial)
  subst e
  rcases x with x | z
  · exact ⟨ok, fun _ => rfl⟩
  · rw [keeps]
    split
    · exact rfl
    · exact fun _ _ => rfl

variable {W : World} (C : Finset G.H) (pk : Online.Key)
abbrev Low (W : World) (G : Engine Γ) (ρ : Rule) := (W.Q ⊕ Protocol.Ask Γ.N ρ) ⊕ G.Hash
abbrev Low.Ans : Low W G ρ → Type := Two (Two W.R fun _ => Protocol.Answer ρ) Engine.Hash.Ans
/-- The call names no batch and lets none go on. -/
def Quiet : Low W G ρ → Prop
  | .inl (.inr (.name _)) | .inl (.inr (.go ..)) => False
  | _ => True
abbrev down (y : Low W G ρ) := call (R := Low.Ans) y
abbrev side := simulator (G := G) C pk.1.2 pk.2 fun y => down (W := W) (G := G) (ρ := ρ) (.inl (.inr y))
abbrev lower := front (G := G) (fun y => down (W := W) (ρ := ρ) (.inl (.inl y))) (fun z => down (.inr z))
  (fun y => (W.hash y).via fun y => down (.inl (.inl y))) pk (side C pk)
variable {c C pk}
theorem quiet_rules {x : Protocol.Ask Γ.N ρ} (q : Quiet (W := W) (G := G) (.inl (.inr x))) (s) :
    Safe Quiet (fun _ => True) ((side (W := W) C pk).rules x s) := ⟨q, fun _ => trivial⟩
theorem quiet_each {α : Type} {n : ℕ} {p : Fin n → Prog (Low W G ρ) Low.Ans α} (h : ∀ i, Safe Quiet (fun _ => True) (p i)) :
    Safe Quiet (fun _ => True) (each n p) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).seq fun _ => (ih fun i => h i.succ).seq fun _ => trivial
theorem quiet_fold {α β : Type} {f : β → α → Prog (Low W G ρ) Low.Ans β} (h : ∀ b a, Safe Quiet (fun _ => True) (f b a)) (l : List α)
    (b : β) : Safe Quiet (fun _ => True) (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => rw [List.foldlM_cons]; exact (h _ _).seq ih
theorem quiet_speaks {m : G.Mem ρ} {O} (e : m.offers = O) (i n u last x) :
    Safe Quiet (fun y => y.2.1.offers = O) (speaks pk (side (W := W) C pk) m i n u last x) := by
  refine Safe.map (Safe.seq (quiet_each fun a => ?_) fun _ _ _ _ _ _ _ _ _ => e)
  unfold shows
  dsimp only
  split <;> first | exact Safe.ite (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial | trivial
theorem quiet_closes {m : G.Mem ρ} {O} (e : m.offers = O) (i n x) :
    Safe Quiet (fun y => y.2.1.offers = O) (closes (side (W := W) C pk) m i n x) := ⟨trivial, fun _ => e⟩
theorem quiet_challenges (r v) : Safe Quiet (fun _ => True) (Protocol.challenges Γ
    (fun y => (W.hash y).via fun y => down (W := W) (G := G) (ρ := ρ) (.inl (.inl y))) pk r v) := by
  have hash (y) : Safe Quiet (fun _ => True) ((W.hash y).via fun y => down (W := W) (G := G) (ρ := ρ) (.inl (.inl y))) :=
    (Safe.trivial _).via fun _ _ => ⟨trivial, fun _ => trivial⟩
  unfold Protocol.challenges
  split
  · exact ((hash _).seq fun _ => (hash _).seq fun _ => Safe.pure trivial).seq fun _ =>
      Safe.map (quiet_each fun _ => (hash _).seq fun _ => (hash _).seq fun _ => trivial)
  · trivial

theorem lower_holds (x : (W.Q ⊕ G.Hash) ⊕ G.Ask ρ) (s : G.Mem ρ × G.Log) (l : List (BatchReq Γ.N)) (ok : (offers c _ G).ok x l)
    (hs : ∀ g y, s.1.offers g = some y → Offered c l y) :
    (beside (goes c W.Q Γ.N) G.Hash).Holds (fun r l' => l' = (offers c _ G).next x l ∧ ∀ g y, r.2.1.offers g = some y → Offered c l' y)
      (lower C pk x s) l := by
  obtain ⟨m, t⟩ := s
  have calm {x : (W.Q ⊕ G.Hash) ⊕ G.Ask ρ} {p : Prog (Low W G ρ) Low.Ans (Two (Two W.R Engine.Hash.Ans) (fun _ => G.Answer ρ) x × G.Mem ρ × G.Log)}
      (e : (offers c _ G).next x l = l) (h : Safe Quiet (fun y => y.2.1.offers = m.offers) p) :
      (beside (goes c W.Q Γ.N) G.Hash).Holds (fun r l' => l' = (offers c _ G).next x l ∧
        ∀ g y, r.2.1.offers g = some y → Offered c l' y) p l := by
    refine (Watch.Holds.of_safe (h.mono (fun y q => ?_) fun _ => id)).mono fun r l' q => ⟨q.2.trans e.symm, q.2 ▸ q.1 ▸ hs⟩
    rcases y with (y | y) | y
    · exact ⟨trivial, rfl⟩
    · cases y <;> first | exact ⟨trivial, rfl⟩ | exact q.elim
    · exact ⟨trivial, rfl⟩
  rcases x with (y | z) | x
  · exact calm rfl ⟨trivial, fun _ => rfl⟩
  · exact calm rfl ⟨trivial, fun _ => rfl⟩
  cases x with
  | fix known key => exact calm rfl (Safe.ite (fun _ => rfl) fun _ => rfl)
  | plain a =>
    cases a with
    | name r =>
      refine ⟨trivial, fun _ => ⟨rfl, fun g y e => ?_⟩⟩
      obtain ⟨q, a, b⟩ := hs g y e
      exact ⟨q, by rw [show (beside _ _).next _ l = l ++ [r] from rfl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a], b⟩
    | join i b => exact ⟨trivial, fun _ => ⟨rfl, fun g y e => hs g y (Option.filter_eq_some_iff.1 e).1⟩⟩
    | approve | spoil | closeAttempt | drop | closeRun | restart => exact calm rfl ⟨trivial, fun _ => rfl⟩
    | _ => exact calm rfl rfl
  | offer y =>
    simp only [lower, front]
    split
    · exact ⟨rfl, hs⟩
    · refine fun g _ => ⟨rfl, fun g' y' e => ?_⟩
      by_cases a : g' = g
      · subst a; cases (update_self g' _ m.offers).symm.trans e; exact ok
      · exact hs g' y' ((update_of_ne a _ m.offers).symm.trans e)
  | go g =>
    simp only [lower, front]
    split
    · rename_i y e
      obtain ⟨q, a, b⟩ := hs g y e
      refine ⟨fun r hr => (Option.some.inj (a.symm.trans hr)) ▸ b, fun r => ?_⟩
      cases r <;> exact ⟨rfl, hs⟩
    · exact ⟨rfl, hs⟩
  | verdict i b pass points =>
    refine calm rfl ⟨trivial, fun r => ?_⟩
    cases r <;> first | exact rfl | (refine Safe.pure ?_; dsimp only; split <;> rfl)
  | start i r l' =>
    refine calm rfl (Safe.ite (fun _ => ⟨trivial, fun a => ?_⟩) fun _ => rfl)
    cases a <;> try exact rfl
    exact ⟨trivial, fun _ => Safe.ite (fun _ _ _ => rfl) fun _ => quiet_speaks (by rfl) ..⟩
  | approved i n y =>
    refine calm rfl ?_
    simp only [lower, front]
    split
    · exact Safe.ite (fun _ => ⟨trivial, fun _ => quiet_speaks rfl ..⟩) fun _ => quiet_closes rfl ..
    · exact rfl
  | reply i n e y =>
    refine calm rfl ?_
    simp only [lower, front]
    split
    · have rest (ok : Prop) (x : G.Log) (u : G.Sight) : Safe (Quiet (W := W)) (fun y : G.Answer ρ × G.Mem ρ × G.Log => y.2.1.offers = m.offers)
          (if ¬ ok then closes (side C pk) m i n x else do
            let e := u.keep pk.2 e
            let y : G.Dg × G.Coins ← down (.inr (.chain (u.round + 1) u.g e))
            if u.Stops pk.2 y.2 then closes (side C pk) m i n x else do
              let ch ← Protocol.challenges Γ (fun y => (W.hash y).via fun y => down (.inl (.inl y))) pk u.req (u.view ++ [u.said pk.2 e])
              let (last, x) ← (u.replies pk.2 e ch).foldlM (fun s z => (side C pk).rules (.reply i n z) s.2) (.done, x)
              let v := u.next pk.2 e ch y
              if v.step pk.2 = .stop then pure (.stopped, m.put i n none, x) else speaks pk (side C pk) m i n v last x) :=
        Safe.ite (fun _ => quiet_closes rfl ..) fun _ => ⟨trivial, fun _ => Safe.ite (fun _ => quiet_closes rfl ..) fun _ =>
          (quiet_challenges ..).seq fun _ => (quiet_fold (fun _ z => quiet_rules (x := .reply i n z) trivial _) ..).seq fun _ =>
            Safe.ite (fun _ => rfl) fun _ => quiet_speaks rfl ..⟩
      refine Safe.ite (fun _ => rest ..) fun _ => ?_
      cases y <;> exact rest ..
    · exact rfl
theorem holds_simulated {α : Type} {B : G.Caller ρ W α} {post} (h : (offers c _ G).Holds post B []) :
    (goes c W.Q Γ.N).Holds (fun _ _ => True) (G.simulated ρ W C pk B) [] :=
  holds_aside _ (Watch.Holds.map (post := fun _ _ => True) ((h.serve (w' := beside (goes c W.Q Γ.N) G.Hash)
    (I := fun (s : G.Mem ρ × G.Log) l l' => l' = l ∧ ∀ g y, s.1.offers g = some y → Offered c l' y)
    (fun x s l l' ok ⟨e, f⟩ => e ▸ lower_holds x s l ok (e ▸ f)) ⟨rfl, fun _ _ e => by cases e⟩).mono fun _ _ _ => trivial))
end ExactSeeds.SlotBatch.Joined.Proof.Lined
