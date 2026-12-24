import Sylvanite.Proof.Math.Passwords.RaidForgeDefs
import Sylvanite.Proof.Math.Passwords.HardenStrayLogic
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
/-! Which tag cells a call reads. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Sylvanite.Comp hiding pure
open Harden (Par Nm U₂ Z)
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {b : Bool}
variable (F : ∀ p, RC p)

def TrT : ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ (Test RC ⊕ PC), List PC →
    SumR (SumR (ef.model blank).RE (RX O)) (SumR (fun _ => Bool) RC) q → List PC → Prop
  | .inl _, l, _, l' => l' = l
  | .inr (.inl q), l, r, l' => l' = l ∧ (r = true → q.1 ∈ l ∧ q.2 (F q.1))
  | .inr (.inr p), l, r, l' => l' = p :: l ∧ r = F p

def TrM : ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ EnvQ, List PC →
    SumR (SumR (ef.model blank).RE (RX O)) EnvR q → List PC → Prop
  | .inl _, l, _, l' => l' = l
  | .inr (.inl q), l, r, l' => l' = .inl q.2 :: l ∧ r = F (.inl q.2)
  | .inr (.inr k), l, _, l' => l' = .inr k :: l

abbrev Tags := (ℕ × Nm) × List Bytes → Prop
def tags (l : List PC) : Tags := fun x => .inl (x.1, true, x.2) ∈ l

def Tr : ∀ q : Pw.Call ℕ St' ℕ, Tags → q.Ans → Tags → Prop
  | .rand n, s, r, t => r.length = n ∧ t = s
  | .oprf (.blind ..), s, r, t => (∀ o ∈ r, o.2.isLeft) ∧ t = s
  | .oprf (.finalize (.inr (.cell nm (true, fs))) _), s, r, t => (r = none ∧ t = s) ∨
      ∃ i, r = some (first 136 (F (.inl ((i, nm), true, fs)))) ∧ ∀ x, t x → x = ((i, nm), fs) ∨ s x
  | _, s, _, t => t = s

variable {F}

theorem along_up {β Φ} {c : MA ef blank β} {l} (h : Along (TrM F) Φ c l) : Along (TrT F) Φ (via up c) l := by
  induction c generalizing l with
  | pure a => exact h
  | sample p k ih => exact fun x e => ih x (h x e)
  | query q k ih =>
    rcases q with q | q | q
    · exact fun r t e => ih r (h r t e)
    · exact fun r t e => ih r (h r t e)
    · exact fun r t e => ih r (h r t e.1)

theorem readOwn_along (t f a l) : Along (TrM F) (fun _ l' => l' = l) (readOwn ef blank π true t f a) l := by
  unfold readOwn
  dsimp only
  split_ifs
  exacts [rfl, fun _ _ e => e]

theorem simA_along (q t s l) : Along (TrM F) (fun _ l' => l' = l) (simA ef ob blank X π true q t s) l := by
  refine Along.map (Along.sim (Tr := fun _ s _ t => t.2 = s.2) (Φ := fun _ s => s.2 = l) ?_
    (Along.inv (fun s : (Uc.Fn × Aux) × List PC => s.2 = l) (fun _ _ _ _ e h => Eq.trans e h) _ rfl)) fun _ _ e => e
  rintro ((e | x | p) | t) s l
  · exact fun _ _ e => e
  · exact fun _ _ e => e
  · unfold acc
    dsimp only
    split_ifs
    · rfl
    · rcases p with ⟨i | _, t⟩
      exacts [readOwn_along .., fun _ _ e => e]
  · unfold acc
    dsimp only
    split
    exacts [(readOwn_along ..).map fun _ _ e => e, rfl]

theorem tags_cons {p : PC} {l} (h : ∀ x : (ℕ × Nm) × List Bytes, p ≠ .inl (x.1, true, x.2)) : tags (p :: l) = tags l := by
  funext x; simp [tags, (h x).symm]

theorem tcall_along (q) (s : TS ef ob blank X) (l) : Along (TrM F) (fun o l' => Tr F q (tags l) o.1 (tags l'))
    (tcall ef ob blank hard S X ver π true q s) l := by
  obtain ⟨l₀, t, f, a⟩ := s
  rcases q with b | n | _ | _ | i | ⟨i, tag, req⟩ | ⟨pk, kref⟩ | ⟨k, tag, x⟩ |
    ⟨j | ⟨nm, _ | _, fs⟩ | y | ⟨i, x, y⟩ | ⟨i, kref⟩, resp⟩
  · exact fun _ _ e => congrArg tags e
  · unfold tcall
    dsimp only
    split_ifs with c
    · exact fun _ _ e => ⟨first_length c.2 _, e ▸ tags_cons (by simp)⟩
    · exact fun _ e => ⟨mem_bytes.1 e, rfl⟩
  · rfl
  · exact (simA_along ..).bind fun ⟨_, _, _, _⟩ _ e => congrArg tags e
  · unfold tcall
    dsimp only
    split_ifs
    exacts [rfl, (simA_along ..).map fun _ _ e => congrArg tags e]
  · unfold tcall
    dsimp only
    split_ifs
    · rfl
    · refine (simA_along ..).bind fun ⟨⟨_, ok⟩, _, g, _⟩ _ e => ?_
      dsimp only
      split_ifs
      exacts [congrArg tags e, (simA_along ..).bind fun ⟨_, _, _, _⟩ _ e' => congrArg tags (e'.trans e)]
  · exact (simA_along ..).bind fun ⟨_, _, _, _⟩ _ e => congrArg tags e
  · unfold tcall
    dsimp only
    split
    · exact ⟨by simp, rfl⟩
    · refine (simA_along ..).bind fun ⟨_, _, _, _⟩ _ e => ⟨fun o ho => ?_, congrArg tags e⟩
      obtain ⟨_, -, rfl⟩ := Option.mem_map.1 ho
      rfl
  · unfold tcall
    dsimp only
    split
    · rfl
    · refine (simA_along ..).bind fun ⟨⟨_, v⟩, _, g, a⟩ r e => ?_
      dsimp only
      split <;> exact congrArg tags e
  · unfold tcall
    dsimp only
    split
    · split_ifs
      exacts [rfl, fun _ _ e => e.1 ▸ tags_cons (by simp)]
    · rfl
  · unfold tcall
    dsimp only
    split
    · rename_i i _
      split_ifs
      · exact .inl ⟨rfl, rfl⟩
      · rintro r _ ⟨rfl, rfl⟩
        refine .inr ⟨i, rfl, fun x hx => (List.mem_cons.1 hx).imp_left fun e => ?_⟩
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at e
        exact Prod.ext e.1 e.2
    · exact .inl ⟨rfl, rfl⟩
  · rfl
  · rfl
  · unfold tcall
    dsimp only
    split
    · split_ifs
      exacts [fun _ _ e => e ▸ tags_cons (by simp), rfl]
    · rfl

theorem hrun_along {β Φ} {c : Hon ℕ St' ℕ β} {l} (h : Along (Tr F) Φ c (tags l)) (t : TS ef ob blank X) :
    Along (TrT F) (fun o l' => Φ o.1 (tags l')) (hrun hard S ver π c t) l := by
  refine along_up ?_
  induction c generalizing t l with
  | pure a => exact h
  | sample p k ih => exact fun x e => ih x (h x e) t
  | query q k ih => exact (tcall_along q t l).bind fun o l' e => ih _ (h _ _ e) _

/-- A program without finalizations reads no tag cell. -/
theorem along_of_sp {β P} {c : Hon ℕ St' ℕ β} (h : Sp { fin := 1 } P c 0) (s) :
    Along (Tr F) (fun a t => P a ∧ t = s) c s := by
  induction c with
  | pure a => exact ⟨h, rfl⟩
  | sample p k ih => exact fun x e => ih x (h x e)
  | query q k ih =>
    intro r t e
    have h1 := h.1
    have : t = s ∧ q.fit r := by
      rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
      case oprf.finalize => simp [Price.of] at h1
      case rand => exact ⟨e.2, e.1⟩
      case oprf.blind => exact ⟨e.2, trivial⟩
      all_goals exact ⟨e, trivial⟩
    rw [this.1]
    exact ih r ((h.2 r this.2).mono (fun _ => id) (by omega))

end Sylvanite.Pw.Raid
