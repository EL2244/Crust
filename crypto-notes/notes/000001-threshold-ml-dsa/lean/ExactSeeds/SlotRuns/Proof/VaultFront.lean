import ExactSeeds.SlotRuns.Proof.Base
/-! Two programs that run alike under two hosts, and the order of acts over two such sides. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine

variable {Q Q' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type}
/-- Under their hosts the two programs give one result, and last states that the map `abs` ties. -/
def Mirrors (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → σ' → PMF (R' x × σ')) (abs : σ → σ') (p : Prog Q R α)
    (p' : Prog Q' R' α) : Prop := ∀ s, (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p' (abs s)

namespace Mirrors
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → σ' → PMF (R' x × σ')} {abs : σ → σ'}
theorem ret (a : α) : Mirrors h h' abs (pure a) (pure a) := fun _ => PMF.pure_map _ _
theorem seq {p : Prog Q R α} {p' : Prog Q' R' α} {f : α → Prog Q R β} {f' : α → Prog Q' R' β} (a : Mirrors h h' abs p p')
    (b : ∀ x, Mirrors h h' abs (f x) (f' x)) : Mirrors h h' abs (p >>= f) (p' >>= f') := fun s => by
  rw [lawWith_seq, lawWith_seq, ← a s, PMF.map_bind, PMF.bind_map]
  exact congrArg _ (funext fun r => b r.1 r.2)
theorem maps {p : Prog Q R α} {p' : Prog Q' R' α} (f : α → β) (a : Mirrors h h' abs p p') : Mirrors h h' abs (f <$> p) (f <$> p') :=
  seq a fun _ => ret _
theorem draw (l : PMF α) : Mirrors h h' abs (sample l) (sample l) := fun s => by
  rw [lawWith_sample, lawWith_sample, PMF.map_comp]; rfl
theorem cases {c : Prop} [Decidable c] {p q : Prog Q R α} {p' q' : Prog Q' R' α} (a : Mirrors h h' abs p p') (b : Mirrors h h' abs q q') :
    Mirrors h h' abs (if c then p else q) (if c then p' else q') := by split_ifs <;> assumption
theorem all (n : ℕ) {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α} (a : ∀ i, Mirrors h h' abs (f i) (f' i)) :
    Mirrors h h' abs (each n f) (each n f') := by
  induction n with
  | zero => exact ret _
  | succ n ih => exact seq (a 0) fun _ => seq (ih fun i => a i.succ) fun _ => ret _
theorem fold {f : β → α → Prog Q R β} {f' : β → α → Prog Q' R' β} (a : ∀ b x, Mirrors h h' abs (f b x) (f' b x)) (l : List α) (b : β) :
    Mirrors h h' abs (l.foldlM f b) (l.foldlM f' b) := by
  induction l generalizing b with
  | nil => exact ret _
  | cons x l ih => exact seq (a b x) ih
theorem served {Q₀ τ : Type} {R₀ : Q₀ → Type} {k : (x : Q₀) → τ → Prog Q R (R₀ x × τ)} {k' : (x : Q₀) → τ → Prog Q' R' (R₀ x × τ)}
    (a : ∀ x t, Mirrors h h' abs (k x t) (k' x t)) (p : Prog Q₀ R₀ α) (t : τ) : Mirrors h h' abs (p.serve k t) (p.serve k' t) := by
  induction p generalizing t with
  | ret b => exact ret _
  | draw l f ih => exact seq (draw l) fun b => ih b t
  | ask x f ih => exact seq (a x t) fun r => ih r.1 r.2

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {τ Q₀ : Type} {R₀ : Q₀ → Type}
/-- Two sides that run alike. -/
structure Sides (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → σ' → PMF (R' x × σ')) (abs : σ → σ') (d : G.Side ρ Q R τ)
    (d' : G.Side ρ Q' R' τ) : Prop where
  rules : ∀ y x, Mirrors h h' abs (d.rules y x) (d'.rules y x)
  macs : ∀ m i u x, Mirrors h h' abs (d.macs m i u x) (d'.macs m i u x)
  admits : ∀ m i u y x, Mirrors h h' abs (d.admits m i u y x) (d'.admits m i u y x)
  passes : ∀ m i u y x, Mirrors h h' abs (d.passes m i u y x) (d'.passes m i u y x)
  sends : ∀ m i u y x, Mirrors h h' abs (d.sends m i u y x) (d'.sends m i u y x)

theorem front {d : G.Side ρ Q R τ} {d' : G.Side ρ Q' R' τ} (e : Sides h h' abs d d') {up : (y : Q₀) → Prog Q R (R₀ y)}
    {up' : (y : Q₀) → Prog Q' R' (R₀ y)} (eu : ∀ y, Mirrors h h' abs (up y) (up' y)) {o : (z : G.Hash) → Prog Q R z.Ans}
    {o' : (z : G.Hash) → Prog Q' R' z.Ans} (eo : ∀ z, Mirrors h h' abs (o z) (o' z)) (H : Bytes → Out) (pk : Online.Key) (x s) :
    Mirrors h h' abs (Engine.front up o (fun y => pure (H y)) pk d x s) (Engine.front up' o' (fun y => pure (H y)) pk d' x s) := by
  have cl (m i n x) : Mirrors h h' abs (closes d m i n x) (closes d' m i n x) := maps _ (e.rules _ _)
  have sp (m i n u l x) : Mirrors h h' abs (speaks pk d m i n u l x) (speaks pk d' m i n u l x) := maps _ (e.sends _ _ _ _ _)
  have ch (r v) := ExactSeeds.Proof.challenges_eq Γ (hash := fun y => (pure (H y) : Prog Q R Out)) (pk := pk) (fun _ => rfl) r v
  have ch' (r v) := ExactSeeds.Proof.challenges_eq Γ (hash := fun y => (pure (H y) : Prog Q' R' Out)) (pk := pk) (fun _ => rfl) r v
  obtain ⟨m, t⟩ := s
  rcases x with (y | z) | x
  · exact maps _ (eu y)
  · exact maps _ (eo z)
  rcases x with ⟨k, key⟩ | y | y | g | ⟨i, b, pass, pts⟩ | ⟨i, r, l⟩ | ⟨i, n, y⟩ | ⟨i, n, q, y⟩
  · exact cases (ret _) (ret _)
  · cases y <;> first | exact ret _ | exact maps _ (e.rules _ _)
  · exact cases (ret _) (maps _ (draw _))
  · simp only [Engine.front]
    cases m.offers g with
    | none => exact ret _
    | some y => exact seq (e.rules _ _) fun ⟨a, x⟩ => by cases a <;> exact ret _
  · exact seq (e.rules _ _) fun ⟨a, x⟩ => by cases a <;> exact ret _
  · refine cases (seq (e.rules _ _) fun ⟨a, x⟩ => ?_) (ret _)
    cases a <;> first | exact ret _ | exact seq (eo _) fun _ => cases (maps _ (e.macs _ _ _ _)) (sp _ _ _ _ _ _)
  · simp only [Engine.front]
    rcases (m.runs i)[n]? with _ | _ | ⟨_ | _, u⟩ <;> try exact ret _
    exact seq (e.admits _ _ _ _ _) fun ⟨ok, x⟩ => cases (seq (e.rules _ _) fun _ => sp _ _ _ _ _ _) (cl _ _ _ _)
  · simp only [Engine.front, ch, ch']
    rcases (m.runs i)[n]? with _ | _ | ⟨_ | _, u⟩ <;> try exact ret _
    have rest (ok : Prop) (x : τ) := cases (c := ¬ ok) (cl m i n x) (seq (eo (.chain (u.round + 1) u.g (u.keep pk.2 q))) fun y =>
      cases (c := u.Stops pk.2 y.2) (cl m i n x) (seq (ret (ExactSeeds.Proof.chalOf Γ H pk u.req (u.view ++ [u.said pk.2 (u.keep pk.2 q)]).head?))
        fun c => seq (fold (fun s z => e.rules (.reply i n z) s.2) (u.replies pk.2 (u.keep pk.2 q) c) (.done, x)) fun s =>
          cases (c := (u.next pk.2 (u.keep pk.2 q) c y).step pk.2 = .stop) (ret (.stopped, m.put i n none, s.2))
            (sp m i n (u.next pk.2 (u.keep pk.2 q) c y) s.1 s.2)))
    refine cases (seq (ret _) fun s => rest s.1 s.2) (seq ?_ fun s => rest s.1 s.2)
    cases y
    · exact ret _
    · exact e.passes _ _ _ _ _
end Mirrors
end ExactSeeds.SlotRuns.Proof
