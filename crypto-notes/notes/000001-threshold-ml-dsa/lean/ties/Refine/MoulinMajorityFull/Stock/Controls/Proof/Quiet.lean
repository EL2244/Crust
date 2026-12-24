import Refine.MoulinMajorityFull.Stock.Witness.Idle
/-! # The solvers over an attacker that starts no run

The attacker calls H and the hash, registers committees, starts processes, withdraws vouches and approves with an empty key file. Each layer under it makes only
calls of H and of the hash, so no call reaches a challenge and no key is published. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Controls
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} (k : Kit G) (N : ℕ)
def okM : Move G → Prop
  | .ora (.h _) | .fn (.hash _) | .committee .. | .spawn .. | .ask _ .withdrawVouches .. => True
  | .ask _ (.approve d _ _) .. => d = [] | _ => False
def okC : Approvals.Call G → Prop
  | .inl (.withdraw ..) | .inl (.restart _) | .inr (.ora (.h _)) | .inr (.committee ..) | .inr (.fn (.hash _)) => True | _ => False
def okB : ByteMove G → Prop | .ora (.h _) | .committee .. | .fn (.hash _) => True | _ => False
def okS : SecretCall G → Prop | .hash _ | .ask (.hash _) => True | _ => False
def okV : Vault G → Prop | .ora (.h _) => True | .sec x _ => okS x | _ => False
def okL : StepCall G ⊕ SecretCall G → Prop | .inl (.move (.online (.ora (.h _)))) => True | .inr x => okS x | _ => False
def okI : MoulinMajority.Move G → Prop | .online (.ora (.h _)) => True | _ => False
def okK : IdealSigner.Call → Prop | .ora (.h _) => True | _ => False
def okH : Reduction.Ask → Prop | .hashCall _ => True | _ => False
variable {A : Attacker G (Forgery G)} (hA : ∀ i, Only okM (fun _ => True) (A i))
theorem wire_ok (x : ByteMove G) (s : Wires G) (hx : okB x) (hs : s.stored = []) :
    Only okV (fun r => r.2.stored = []) (Wires.answer k x s) := by
  rcases x with (_ | _ | _) | (_ | _ | _) | ⟨ρ, data⟩ | _ | _ | _ | _ | _ | _ | _ <;> try exact hx.elim
  · exact ⟨trivial, fun _ => hs⟩
  · exact ⟨trivial, fun _ => hs⟩
  · have key (p : Prop) (s' : Wires G) (h' : s'.stored = []) : Only okV (fun r : Option Bytes × Wires G => r.2.stored = [])
        ((need' p >>= fun _ => (set s' : W G PUnit) >>= fun _ => pure [] : W G Bytes) s) := by
      unfold need'
      by_cases hp : p
      · rw [if_pos hp]; exact h'
      · rw [if_neg hp]; exact hs
    exact ⟨trivial, fun y => key _ _ hs⟩
theorem no_parts : fileParts [] = none := by
  unfold fileParts decodeParts
  rw [dif_pos ⟨[], rfl⟩]
  have h := (⟨[], rfl⟩ : ∃ l, encode l = []).choose_spec
  generalize (⟨[], rfl⟩ : ∃ l, encode l = []).choose = l at h
  cases l with
  | nil => rfl
  | cons a l => simp [encode_form] at h
include hA in
theorem front_two (i : Party G → Bytes) :
    Only okB (fun t => ∃ no m σ, t.2.1.2 = .forged no m σ) (OnBytes.front k 0 (adversary k N (reading A)) i) := by
  refine Only.run (Approvals.approvalLayer k fun o : OnBytes.End G => OnBytes.tested o.1) (ok := okC)
    (PA := fun e => ∃ no m σ, e.1 = .inl (.forged no m σ)) (fun _ => True) (fun pk => ?_) i trivial (fun x s h _ => ?_) ?_
  · rw [met_adversary]
    refine Only.bind (P := fun e : OnBytes.Aim => ∃ no m σ, e = .inl (.forged no m σ)) (fun _ h => ?_) ?_
    · exact h
    refine Only.run (relay k N finCombined) (ok := okM) (PA := fun o => ∃ f : Forgery G, o = f.read) (fun _ => True)
      (fun i => ?_) pk trivial (fun x s h _ => ?_) ?_
    · refine Only.bind (fun a _ => ?_) (hA i)
      exact ⟨a, rfl⟩
    · rcases x with (_ | _ | _) | (_ | _ | _) | ⟨ρ, data⟩ | ⟨h', c, hedge, n, f⟩ | ⟨h', x, f, c⟩ <;> try exact h.elim
      · exact ⟨trivial, fun _ => trivial⟩
      · exact ⟨trivial, fun _ => trivial⟩
      · refine ⟨trivial, fun y => ?_⟩
        rcases y with _ | y
        · trivial
        · exact ⟨trivial, fun _ => trivial⟩
      · show Only _ _ (St.host k N (.spawn h' c hedge n f) s)
        simp only [St.host]
        split_ifs
        · exact ⟨trivial, fun _ => trivial⟩
        · trivial
      · cases x <;> try exact h.elim
        · rename_i d c' m'
          obtain rfl : d = [] := h
          show Only _ _ (s.ask k N h' (.approve [] c' m') f c)
          unfold St.ask
          split
          · trivial
          · simp only [if_false, Proc.word, certRead, Proc.approve, fileIn, no_parts]
            split_ifs <;> trivial
        · show Only _ _ (s.ask k N h' .withdrawVouches f c)
          unfold St.ask
          split
          · trivial
          · simp only [if_false]
            split_ifs
            · exact ⟨trivial, fun _ => trivial⟩
            · trivial
    · rintro _ s ⟨f, rfl⟩ -
      exact ⟨_, _, _, rfl⟩
  · refine Only.via (ok := okB) (fun x hx => ?_) ?_
    · exact ⟨hx, fun _ => trivial⟩
    rcases x with (_ | _ | _ | _ | _ | _) | ((_ | _ | _) | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _) <;> try exact h.elim
    · trivial
    · trivial
    · exact ⟨trivial, fun _ => trivial⟩
    · exact ⟨trivial, fun _ => trivial⟩
    · refine ⟨trivial, fun y => ?_⟩
      rcases y with _ | y
      · trivial
      · exact ⟨trivial, fun _ => trivial⟩
  · rintro ⟨_, e⟩ s ⟨no, m, σ, rfl⟩ -
    exact ⟨no, m, σ, rfl⟩
theorem vault_ok (b : Bool) (I α : Type) (x : Vault G) (s : Unit) (hx : okV x ∨ x = .look) :
    Only (Sum.elim (fun y : StepCall G ⊕ SecretCall G => okL y ∨ (x = .look ∧ ∃ z, y = .inl z)) fun _ => True) (fun _ => True)
      ((vault b I α).host x s) := by
  rcases hx with hx | rfl
  · rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact hx.elim
    · exact ⟨.inl trivial, fun _ => trivial⟩
    · exact ⟨.inl hx, fun _ => trivial⟩
  · exact ⟨.inr ⟨rfl, _, rfl⟩, fun _ => trivial⟩
section
variable {B : ByteAdversary G (Approvals.LayerOutput G (OnBytes.End G))} (hB : ∀ i, Only okB (fun t => ∃ no m σ, t.2.1.2 = .forged no m σ) (B i))
include hB
theorem probed_two (i : Party G → Bytes) : Only okS (fun _ => True) ((OnBytes.probed k 0).run B i) := by
  refine Only.comp (Only.comp ?_)
  refine Only.run _ (ok := fun x => okL x ∨ ∃ y, x = .inl y) (PA := fun _ => True) (fun _ => True) (fun i => ?_) i ?_ ?_ ?_
  · refine Only.run _ (ok := fun x => okV x ∨ x = .look) (PA := fun _ => True) (fun _ => True) (fun i => ?_) i ?_ ?_ ?_
    · refine Only.run _ (fun s : Wires G => s.stored = []) hB i ?_ (fun x s h hs => ?_) fun a s _ hs => ?_
      · exact rfl
      · refine Only.via (ok := okV) (fun x hx => ?_) (wire_ok k x s h hs)
        exact ⟨.inl hx, fun _ => trivial⟩
      refine ⟨.inr rfl, fun y => Only.bind (fun _ _ => ?_) (probe_quiet s hs _)⟩
      trivial
    · trivial
    · intro x s hx _
      refine Only.mono ?_ (fun _ h => h) (vault_ok false _ _ x s hx)
      rintro (y | y) h
      · exact h.imp_right (·.2)
      · trivial
    · exact fun _ _ _ _ => trivial
  · trivial
  · rintro (x | x) s hx -
    · refine Only.via (fun _ _ => ?_) (Only.any _)
      exact ⟨trivial, fun _ => trivial⟩
    · rcases hx with hx | ⟨_, hx⟩
      · exact ⟨hx, fun _ => trivial⟩
      · cases hx
  · intro a s _ _
    refine Only.via (fun _ _ => ?_) (Only.any _)
    exact ⟨trivial, fun _ => trivial⟩
theorem kem_two : ManyKeys.advantage k ((safe k false).run ((OnBytes.probed k 0).run B)) = 0 := by
  have h1 := probed_two k hB
  generalize (OnBytes.probed k 0).run B = D at h1
  have h2 (i) : Only none' (fun _ => True) ((safe k false).run D i) := by
    refine Only.run _ (fun _ => True) h1 i trivial (fun x s h _ => ?_) fun _ _ _ _ => trivial
    cases x <;> try exact h.elim
    · exact ⟨trivial, fun _ => trivial⟩
    · exact ⟨trivial, fun _ => trivial⟩
  generalize (safe k false).run D = D' at h2
  unfold ManyKeys.advantage
  refine cca_quiet k.K k.m fun i => ?_
  exact Only.run (ManyKeys.toMany k) (fun _ => True) h2 i (fun _ => trivial) (fun _ _ h => h.elim) fun _ _ _ _ => trivial
theorem reduced_two (i : Unit) : Only okI (fun w => ∃ no m σ, w = .forged no m σ) (MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B i) i) := by
  let W : Win → Prop := fun w => ∃ no m σ, w = .forged no m σ
  have h0 (i) : Only okB W ((·.2.1.2) <$> B i) := Only.bind (fun _ h => h) (hB i)
  refine Only.comp (Only.comp ?_)
  have a (i) := Only.run (wire k Win) (ok' := okV) (P := W) (fun s : Wires G => s.stored = []) h0 i rfl
    (fun x s h hs => by
      refine Only.via (ok := okV) (fun x hx => ?_) (wire_ok k x s h hs)
      exact ⟨hx, fun _ => trivial⟩)
    fun _ _ h _ => h
  have b (i) := Only.run (vault true _ Win) (ok' := okL) (P := W) (fun _ => True) a i trivial (fun x s h _ => by
      rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact h.elim
      · exact ⟨trivial, fun _ => trivial⟩
      · exact ⟨h, fun _ => trivial⟩) fun _ _ h _ => h
  refine Only.run (MoulinMajority.relay k Win) (fun _ => True) b i (fun _ => trivial) ?_ fun _ _ h _ => h
  rintro (x | x) s h -
  · rcases x with (_ | _ | _ | _ | x) | _ | _ <;> try exact h.elim
    cases x <;> try exact h.elim
    rename_i z
    cases z <;> try exact h.elim
    exact ⟨trivial, fun _ => trivial⟩
  · refine Only.via (fun _ _ => ?_) (Only.any _)
    exact ⟨trivial, fun _ => trivial⟩
theorem core_two (κ : ℕ) (i : Mat) : Only okH (fun _ => True) ((Reduction.keyFree G.caps).run ((Reduction.oneKey G.caps κ).run
    ((simulator G).run (MoulinMajority.reduced (k := k) fun i => (·.2.1.2) <$> B i))) i) := by
  have h1 := reduced_two k hB
  generalize MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B i) = D at h1
  have h2 (i) : Only okK (fun _ => True) ((simulator G).run D i) := by
    refine Only.run _ (fun _ => True) h1 i trivial (fun x _ h _ => ?_) (by rintro _ s ⟨no, m, σ, rfl⟩ -; trivial)
    rcases x with _ | _ | _ | _ | x <;> try exact h.elim
    cases x <;> try exact h.elim
    rename_i z
    cases z <;> try exact h.elim
    exact ⟨trivial, fun _ => trivial⟩
  have h3 (i) : Only okK (fun _ => True) ((Reduction.oneKey G.caps κ).run ((simulator G).run D) i) := by
    refine Only.run _ (fun _ => True) h2 i trivial (fun x _ h _ => ?_) fun _ _ _ _ => trivial
    cases x <;> try exact h.elim
    exact ⟨h, fun _ => trivial⟩
  refine Only.run _ (fun _ => True) h3 i (fun _ => trivial) (fun x _ h _ => ?_) fun _ _ _ _ => trivial
  rcases x with (_ | _ | _) | _ | _ <;> try exact h.elim
  exact ⟨trivial, fun _ => trivial⟩
end
/-- A call of H leaves the state of the solvers as it is. -/
theorem reply_hash (C : Box.Caps) (x : Reduction.Ask) (hx : okH x) (s : Chain.State) (hs : s.named = none) :
    Only (fun _ => True) (fun r => r.2.named = none) (Reduction.reply (Reduction.simulate C) x s) := by
  cases x <;> try exact hx.elim
  refine Only.bind (fun _ _ => ?_) (Only.any _)
  exact hs
theorem key_hash (C : Box.Caps) {D : Reduction.Inner} (h : ∀ i, Only okH (fun _ => True) (D i)) :
    Chain.mlwe ((Reduction.toMLWE C).run D) = 0 := by
  have h5 (i) : Only none' (· = false) ((Reduction.toMLWE C).run D i) := by
    refine Only.run (Reduction.toMLWE C) (fun s : Chain.State => s.named = none) h i ?_ (fun x s hx hs => ?_) fun a s _ hs => ?_
    · exact rfl
    · refine Only.via (fun _ _ => ?_) (reply_hash C x hx s hs)
      exact ⟨trivial, fun _ => trivial⟩
    show Only _ _ (Hop.lower (Chain.ending a s))
    unfold Chain.ending
    rw [show Chain.State.named s = none from hs]
    exact rfl
  generalize (Reduction.toMLWE C).run D = E at h5
  unfold Chain.mlwe Common.odds
  rw [odds_false, odds_false]
  · simp
  · exact fun _ => h5 _
  · exact fun _ _ => h5 _
theorem sis_hash (C : Box.Caps) {D : Reduction.Inner} (h : ∀ i, Only okH (fun _ => True) (D i)) :
    Shared.Gauss.selfTarget ((Reduction.toSelfTarget C).run D) = 0 := by
  have h6 (i) : Only (fun _ => True) (fun x => x.1 = []) ((Reduction.toSelfTarget C).run D i) := by
    refine Only.run (Reduction.toSelfTarget C) (fun s : Chain.State => s.named = none) h i ?_ (fun x s hx hs => ?_) ?_
    · exact rfl
    · refine Only.via (fun _ _ => ?_) (reply_hash C x hx s hs)
      exact ⟨trivial, fun _ => trivial⟩
    rintro a ⟨_, _, _, _, _⟩ - rfl
    exact rfl
  generalize (Reduction.toSelfTarget C).run D = E at h6
  unfold Shared.Gauss.selfTarget Pr
  rw [law_false]
  · rfl
  · rintro ⟨A, t⟩
    show Only _ _ (Common.Prog.bind (E (A, t)) _)
    refine Only.bind ?_ (h6 (A, t))
    rintro ⟨mu, w1, z⟩ (rfl : mu = [])
    exact ⟨trivial, fun _ => ⟨trivial, fun _ e => absurd e.1 (by decide)⟩⟩
include hA in
/-- Such an attacker meets Solved with Y = Z = 0. -/
theorem solved_two : Solved k N (reading A) 0 0 := by
  have hB := front_two k N hA
  unfold Solved
  generalize OnBytes.front k 0 (adversary k N (reading A)) = B at hB
  refine ⟨(kem_two k hB).le, fun κ _ => ?_⟩
  have h := @core_two G k B hB κ
  generalize (Reduction.keyFree G.caps).run _ = D at h
  exact ((congrArg₂ (· + ·) (key_hash G.caps (D := D) h) (sis_hash G.caps (D := D) h)).trans (add_zero 0)).le
end Refine.MoulinMajorityFull.Stock.Controls
