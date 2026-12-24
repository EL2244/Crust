import HelpersCores.Wire.Proof.Grows
/-! # Code whose calls are safe and fit -/
noncomputable section
namespace HelpersCores.Wire
open Classical Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Name Request)
open NunatakCores.Plain (Widths Ask Seen Safe truly)
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {K : ℕ} {α β σ τ : Type}

variable (C K) in
abbrev Public' := Shape.Shown Γ.Party C.U (Fin K × Row C) (Fin K × Label C)
variable (C K) in
abbrev Lay := Public' C K × Shape.Inputs Γ.Party C.U (Fin K × Row C) (Fin K × Label C) (Keys Γ L K)
/-- Two hosts side by side. -/
def both (h : (y : Need p Γ L) → σ → PMF (y.Reply × σ)) (h' : (y : Step C K) → τ → PMF (y.Reply × τ)) :
    (x : Need p Γ L ⊕ Step C K) → σ × τ → PMF (Two Need.Reply Op.Reply x × σ × τ)
  | .inl y, u => (h y u.1).map fun r => (r.1, r.2, u.2)
  | .inr y, u => (h' y u.2).map fun r => (r.1, u.1, r.2)
variable (ε : ℝ)
abbrev lateHost := (shape C K).late (K := Keys Γ L K) (unif _) ε
variable (ω : Widths) (Q : ℕ) (g : Bytes → Out) (key : Key)
def Walks (Φ : α → Below p Γ L → Lay C K → Prop) : Wired C K α → Below p Γ L → Lay C K → Prop
  | .ret a, u, t => Φ a u t
  | .draw _ f, u, t => ∀ b, Walks Φ (f b) u t
  | .ask (.inl y) f, u, t => Goes ω Q g key (fun o c s V => Walks Φ (f o) (c, s, V) t) (need y) u.1 u.2.1 u.2.2
  | .ask (.inr y) f, u, t => (shape C K).Fits (unif _) ε t.1 t.2 y ∧ ∀ r ∈ (lateHost ε y t).support, Walks Φ (f r.1) u r.2
variable {ε ω Q g key}
namespace Walks
variable {Φ : α → Below p Γ L → Lay C K → Prop}
theorem mono {Φ' : α → Below p Γ L → Lay C K → Prop} (h' : ∀ a u t, Φ a u t → Φ' a u t) {x : Wired C K α} {u t} (h : Walks ε ω Q g key Φ x u t) :
    Walks ε ω Q g key Φ' x u t := by
  induction x generalizing u t with
  | ret a => exact h' _ _ _ h
  | draw l f ih => exact fun b => ih b (h b)
  | ask y f ih => cases y with
    | inl y => exact Goes.mono (fun o _ _ _ e => ih o e) h
    | inr y => exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
theorem seq {Ψ : β → Below p Γ L → Lay C K → Prop} {x : Wired C K α} {f : α → Wired C K β} {u t}
    (h : Walks ε ω Q g key (fun a u t => Walks ε ω Q g key Ψ (f a) u t) x u t) : Walks ε ω Q g key Ψ (x >>= f) u t := by
  induction x generalizing u t with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask y k ih => cases y with
    | inl y => exact Goes.mono (fun o _ _ _ e => ih o e) h
    | inr y => exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
theorem map {Ψ : β → Below p Γ L → Lay C K → Prop} {x : Wired C K α} {f : α → β} {u t} (h : Walks ε ω Q g key (fun a u t => Ψ (f a) u t) x u t) :
    Walks ε ω Q g key Ψ (f <$> x) u t := seq h
theorem ite {P : Prop} {_ : Decidable P} {a b : Wired C K α} {u t} (ha : P → Walks ε ω Q g key Φ a u t) (hb : ¬ P → Walks ε ω Q g key Φ b u t) :
    Walks ε ω Q g key Φ (if P then a else b) u t := by split_ifs with h; exacts [ha h, hb h]
theorem of_goes {x : Code p Γ L α} {c s V t} (h : Goes ω Q g key (fun a c s V => Φ a (c, s, V) t) x c s V) : Walks ε ω Q g key Φ (onBatch x) (c, s, V) t := by
  induction x generalizing c s V with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask y f ih => cases y with
    | old x => exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
    | stored π κ => exact ⟨h.1, ih _ h.2⟩
    | lock y => exact fun r hr => ih _ (h r hr)
theorem same {x : Wired C K α} {u t} (h : Walks ε ω Q g key Φ x u t) (fit : ¬ t.2.unfit) :
    lawWith (both (freeLaw ω g key) (lateHost ε)) x (u, t) = lawWith (both (keptLaw ω Q g key) (lateHost ε)) x (u, t) ∧
    ∀ r ∈ (lawWith (both (freeLaw ω g key) (lateHost ε)) x (u, t)).support, Φ r.1 r.2.1 r.2.2 ∧ ¬ r.2.2.2.unfit := by
  induction x generalizing u t with
  | ret a => exact ⟨rfl, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨h, fit⟩⟩
  | draw l k ih =>
    refine ⟨congrArg l.bind (funext fun b => (ih b (h b) fit).1), fun r hr => ?_⟩
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih b (h b) fit).2 r hb
  | ask y k ih =>
    have : both (freeLaw ω g key) (lateHost ε) y (u, t) = both (keptLaw ω Q g key) (lateHost ε) y (u, t) ∧
        ∀ r ∈ (both (freeLaw ω g key) (lateHost ε) y (u, t)).support, Walks ε ω Q g key Φ (k r.1) r.2.1 r.2.2 ∧ ¬ r.2.2.2.unfit := by
      cases y with
      | inl y =>
        have e := Goes.same h
        simp only [need, lawWith_call] at e
        refine ⟨congrArg (PMF.map _) e.1, fun r hr => ?_⟩
        obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact ⟨e.2 o ho, fit⟩
      | inr y =>
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        refine ⟨h.2 o ho, ?_⟩
        obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        exact fun e => e.elim fit (· h.1)
    simp only [lawWith, ← this.1]
    refine ⟨bind_congr_support _ fun r hr => (ih _ (this.2 r hr).1 (this.2 r hr).2).1, fun r hr => ?_⟩
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih _ (this.2 b hb).1 (this.2 b hb).2).2 r hr
end Walks

/-! ## The host with no key reads no secret -/
variable (h : (y : Need p Γ L) → σ → PMF (y.Reply × σ))
theorem law_drop (x : Wired C K α) (u : σ) (t : Lay C K) :
    (lawWith (both h (lateHost ε)) x (u, t)).map (fun r => (r.1, r.2.1, r.2.2.1)) = lawWith (both h (shape C K).sim) x (u, t.1) :=
  lawWith_abs (fun s : σ × Lay C K => (s.1, s.2.1)) (fun y s => by cases y <;> simp only [both, Shape.late, PMF.map_comp, comp_def]) x (u, t)
def Twin (x x' : Wired C K α) : Prop := ∀ u, lawWith (both h (shape C K).sim) x u = lawWith (both h (shape C K).sim) x' u
variable {h}
theorem Twin.seq {x x' : Wired C K α} {f f' : α → Wired C K β} (a : Twin h x x') (b : ∀ o, Twin h (f o) (f' o)) : Twin h (x >>= f) (x' >>= f') := fun u => by
  rw [lawWith_seq, lawWith_seq, a u]; exact congrArg _ (funext fun r => b r.1 r.2)
theorem Twin.map {x x' : Wired C K α} (f : α → β) (a : Twin h x x') : Twin h (f <$> x) (f <$> x') := a.seq fun _ _ => rfl
theorem Twin.ite {P : Prop} {_ : Decidable P} {a a' b b' : Wired C K α} (x : Twin h a a') (y : Twin h b b') : Twin h (if P then a else b) (if P then a' else b') := by
  split_ifs; exacts [x, y]
theorem twin_run (w : Widths) (pub : Public) (z z' : Secrets p) (B : Book p Γ) (D : Desk C) (k : Fin K) (l : List (Act C)) :
    Twin h (runAll w pub z B D k l) (runAll w pub z' B D k l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons y l ih => exact Twin.seq (fun u => by cases y <;> simp only [Act.run, onLayer, lawWith_call, both, Shape.sim]) fun _ => ih.seq fun _ _ => rfl
theorem twin_step (w : Widths) (H : Bytes → Out) (pub : Public) (z z' : Secrets p) (k : Fin K) (x : Move C) (W : Book p Γ × Desk C) :
    Twin h (step w H Q pub z k x W) (step w H Q pub z' k x W) := by
  obtain ⟨B, D⟩ := W
  cases x with
  | name | ask => exact fun _ => rfl
  | call x =>
    refine .ite (fun _ => rfl) ?_
    cases x with
    | move n y => exact Twin.seq (fun _ => rfl) fun _ => .ite (fun _ => rfl) (Twin.seq (fun _ => rfl) fun _ => .map _ (twin_run _ _ _ _ _ _ _ _))
    | _ => exact fun _ => rfl
  | sees => exact .map _ (twin_run _ _ _ _ _ _ _ _)
  | hand n a ν =>
    simp only [step]
    cases B.requests[n]? with
    | none => exact fun _ => rfl
    | some r => exact .ite (.map _ (twin_run _ _ _ _ _ _ _ _)) fun _ => rfl
  | look t =>
    refine .ite (fun _ => rfl) ?_
    cases B.requests[t.name.1]? with
    | none => exact fun _ => rfl
    | some r => cases t <;> exact Twin.seq (fun _ => rfl) fun _ => .map _ (twin_run _ _ _ _ _ _ _ _)
end HelpersCores.Wire
