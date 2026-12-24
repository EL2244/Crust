import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRelay
open Moulin.Proof Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β : Type}

def _root_.MoulinMajority.Approvals.Trace.Stores (τ : Trace G) : Prop := τ.joins ∧ τ.n = if τ.makes then 26 else 5

def RespondPost (k : Kit G) (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (c : ℕ) (cm pr : Bytes)
    (d : Hosts G) (b : Lower k last) (l : List Point) (y : Option Bytes) (d' : Hosts G) (b' : Lower k last)
    (l' : List Point) : Prop :=
  d'.pk = d.pk ∧ d'.committees = d.committees ∧ d'.grants = d.grants ∧ d'.approved = d.approved ∧ d'.spent = d.spent ∧
  d'.opened = d.opened ∧ d'.vouched = d.vouched ∧
  match d.traces[c]? with
  | none => y = none ∧ d'.traces = d.traces ∧ d'.disk = d.disk ∧ b' = b ∧ l' = l
  | some τ =>
    if ¬ τ.live then y = none ∧ d'.traces = d.traces ∧ d'.disk = d.disk ∧ b' = b ∧ l' = l
    else if τ.Stores ∧ d.read k (k.host τ.party) τ.new ≠ none then
      y = none ∧ d'.traces = d.traces.set c { τ with live := false } ∧ d'.disk = d.disk ∧ b' = b ∧ l' = l
    else
      let dd := if τ.n = 0 then hashAtX X "rid" (τ.parts ++ pieces (.replicate (cm.length / 64) 64) cm) else τ.digest
      let dg := hashAtX X "view" [dd, cm]
      let x := τ.fitted cm pr
      let wf := G.f (G.committee τ.party) + 1
      let r := if τ.makes ∧ τ.n = 24 then { τ.r with rho := rhoOf fun l => (x 0 l).1 }
        else if τ.makes ∧ τ.n = 26 then { τ.r with t := Moulin.Proof.reduced fun c => (x (c % wf) (c / wf)).1 } else τ.r
      d'.traces = d.traces.set c { τ with r := r, n := τ.n + 1, digest := dg } ∧
      ∃ q y0 l2, LowerAct k last X (.reply c cm pr) (b, l ++ q) y0 (b', l2) ∧
        match y0 with
        | none => y = none ∧ d'.disk = d.disk ∧ l' = l2
        | some m => y = some m ∧ (∃ q', l' = l2 ++ q') ∧
            d'.disk = if τ.Stores ∧ 1 < m.length then (τ.party, ⟨τ.new, dg, r.rho, r.t, r.name⟩) :: d.disk else d.disk

section
variable (k : Kit G) (last : LayerOutput G β → State G → Box.X Bool) (X : Tables)
def WpL {γ : Type} (p : D G γ) (d : Hosts G) (z : Lower k last × List Point)
    (P : Option γ → Hosts G → Lower k last × List Point → Prop) : Prop :=
  ∀ r d' z', Approvals.Path (LowerAct k last X) (p d) z (r, d') z' → P r d' z'
variable {k last X} {γ : Type} {d : Hosts G} {z : Lower k last × List Point}
  {P : Option γ → Hosts G → Lower k last × List Point → Prop}
theorem wpL_ret {r : Option γ} {d' : Hosts G} {p : D G γ} (e : p d = .ret (r, d')) : WpL k last X p d z P ↔ P r d' z :=
  ⟨fun u => u r d' z (e ▸ ⟨rfl, rfl⟩), fun u r₁ d₁ z₁ v => by rw [e] at v; obtain ⟨e₁, e₂⟩ := v; cases e₁; cases e₂; exact u⟩
theorem wpL_pure (a : γ) : WpL k last X (pure a) d z P ↔ P (some a) d z := wpL_ret rfl
theorem wpL_failure : WpL k last X (failure : D G γ) d z P ↔ P none d z := wpL_ret rfl
theorem wpL_get {P : Option (Hosts G) → Hosts G → Lower k last × List Point → Prop} :
    WpL k last X get d z P ↔ P (some d) d z := wpL_ret rfl
theorem wpL_set {P : Option PUnit → Hosts G → Lower k last × List Point → Prop} (d₁ : Hosts G) :
    WpL k last X (set d₁) d z P ↔ P (some ⟨⟩) d₁ z := wpL_ret rfl
theorem wpL_modify {P : Option PUnit → Hosts G → Lower k last × List Point → Prop} (f : Hosts G → Hosts G) :
    WpL k last X (modify f) d z P ↔ P (some ⟨⟩) (f d) z := wpL_ret rfl
theorem wpL_need {P : Option Unit → Hosts G → Lower k last × List Point → Prop} (c : Prop) :
    WpL k last X (Approvals.need c) d z P ↔ (c → P (some ()) d z) ∧ (¬ c → P none d z) := by
  unfold Approvals.need; split_ifs with u <;> simp [wpL_pure, wpL_failure, u]
theorem wpL_bind {α : Type} (p : D G α) (f : α → D G γ) : WpL k last X (p >>= f) d z P ↔
    WpL k last X p d z fun r d₁ z₁ => match r with | some a => WpL k last X (f a) d₁ z₁ P | none => P none d₁ z₁ := by
  have e : (p >>= f) d = p d >>= fun r => match r.1 with | some a => f a r.2 | none => .ret (none, r.2) := by
    show (p d >>= fun r => _) = _
    congr 1; funext ⟨r, s⟩; cases r <;> rfl
  unfold WpL; rw [e]; simp only [path_bind]
  constructor
  · intro u r d₁ z₁ v; cases r
    · exact u _ _ _ ⟨_, _, v, rfl, rfl⟩
    · exact fun r' d' z' w => u _ _ _ ⟨_, _, v, w⟩
  · rintro u r d' z' ⟨⟨r₁, d₁⟩, z₁, v, w⟩; have := u _ _ _ v; cases r₁
    · obtain ⟨e₁, e₂⟩ := w; cases e₁; cases e₂; exact this
    · exact this _ _ _ w
theorem wpL_ite {c : Prop} [Decidable c] (p q : D G γ) : WpL k last X (if c then p else q) d z P ↔
    (c → WpL k last X p d z P) ∧ (¬ c → WpL k last X q d z P) := by split_ifs with u <;> simp [u]
theorem wpL_pass (x : ByteMove G) (f : x.Reply → Option γ) :
    WpL k last X (Approvals.pass x f) d z P ↔ ∀ y z', LowerAct k last X x z y z' → P (f y) d z' :=
  ⟨fun u y z' v => u _ _ _ ⟨y, z', v, rfl, rfl⟩, fun u r d' z' ⟨y, z₁, v, e, e'⟩ => by cases e; subst e'; exact u y _ v⟩
theorem wpL_hashed {P : Option Bytes → Hosts G → Lower k last × List Point → Prop} (w : String) (parts : List Bytes)
    (u : ∀ q, P (some (hashAtX X w parts)) (d.saw [encode (label w :: parts)]) (z.1, z.2 ++ q)) :
    WpL k last X (hashed w parts) d z P := by
  rintro r d' z' ⟨y, z₁, v, e, e'⟩
  obtain ⟨b, l⟩ := z
  obtain ⟨b₁, l₁⟩ := z₁
  obtain ⟨ey, eb, q, eq⟩ := lowerAct_fn v
  cases e; cases e'; subst ey; subst eb; subst eq
  exact u q
theorem wpL_ora {o : Ora} {P : Option o.Ans → Hosts G → Lower k last × List Point → Prop}
    (u : P (some (X.ora o)) d (z.1, z.2 ++ [Sum.inl o])) : WpL k last X (ora o) d z P := by
  rintro r d' z' ⟨y, z₁, v, e, e'⟩
  obtain ⟨b, l⟩ := z
  obtain ⟨b₁, l₁⟩ := z₁
  obtain ⟨ey, eb, eq⟩ := lowerAct_ora v
  cases e; cases e'; subst ey; subst eb; subst eq
  exact u
theorem WpL.mono {p : D G γ} {P'} (u : WpL k last X p d z P) (v : ∀ r d' z', P r d' z' → P' r d' z') : WpL k last X p d z P' :=
  fun _ _ _ w => v _ _ _ (u _ _ _ w)
end

theorem respond_post (k : Kit G) (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (c : ℕ) (cm pr : Bytes)
    (d : Hosts G) (b : Lower k last) (l : List Point) (y : Option Bytes) (d' : Hosts G) (b' : Lower k last)
    (l' : List Point) (h : Approvals.Path (LowerAct k last X) (respond k c cm pr d) (b, l) (y, d') (b', l')) :
    RespondPost k last X c cm pr d b l y d' b' l' := by
  suffices hw : WpL k last X (respond k c cm pr) d (b, l)
      (fun y d' z' => RespondPost k last X c cm pr d b l y d' z'.1 z'.2) from hw y d' (b', l') h
  unfold respond
  rw [wpL_bind, wpL_get]
  cases hτ : d.traces[c]? with
  | none =>
    simp only [hτ]
    rw [wpL_failure]
    unfold RespondPost; rw [hτ]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some τ =>
    simp only [hτ]
    rw [wpL_bind, wpL_need]
    refine ⟨fun hlive => ?_, fun hlive => ?_⟩
    · simp only
      rw [wpL_ite]
      refine ⟨fun hst => ?_, fun hst => ?_⟩
      · rw [wpL_bind, wpL_set]
        simp only
        rw [wpL_bind, wpL_failure]
        simp only
        unfold RespondPost
        rw [hτ]
        have hst' : τ.Stores ∧ d.read k (k.host τ.party) τ.new ≠ none := hst
        simp only [hlive, not_true_eq_false, if_false, if_pos hst']
        simp
      · have hst' : ¬ (τ.Stores ∧ d.read k (k.host τ.party) τ.new ≠ none) := hst
        rw [wpL_ite]
        refine ⟨fun hn0 => ?_, fun hn0 => ?_⟩
        · rw [wpL_bind]
          refine wpL_hashed _ _ fun q0 => ?_
          simp only
          rw [wpL_bind]
          refine wpL_hashed _ _ fun q1 => ?_
          simp only
          rw [wpL_bind, wpL_modify]
          simp only
          rw [wpL_bind, wpL_pass]
          intro y0 z' hact
          cases y0 with
          | none =>
            simp only [id]
            unfold RespondPost
            rw [hτ]
            simp only [hlive, not_true_eq_false, if_false, if_neg hst', if_pos hn0, Hosts.saw]
            refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, q0 ++ q1, none, z'.2, ?_, ?_⟩
            · rw [← List.append_assoc]; exact hact
            · simp
          | some m =>
            simp only [id]
            rw [wpL_ite]
            refine ⟨fun hs2 => ?_, fun hs2 => ?_⟩
            · rw [wpL_bind]
              unfold Report.keyHash
              rw [wpL_bind]
              refine wpL_ora ?_
              simp only
              rw [wpL_bind]
              refine wpL_hashed _ _ fun q2 => ?_
              simp only
              refine wpL_hashed _ _ fun q3 => ?_
              simp only
              rw [wpL_bind, wpL_modify]
              simp only
              rw [wpL_pure]
              unfold RespondPost
              rw [hτ]
              have hs2' : τ.Stores ∧ 1 < m.length := hs2
              simp only [hlive, not_true_eq_false, if_false, if_neg hst', if_pos hn0, if_pos hs2', Hosts.saw]
              refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, q0 ++ q1, some m, z'.2, ?_, ?_⟩
              · rw [← List.append_assoc]; exact hact
              · refine ⟨?_, ⟨_, by simp only [List.append_assoc]; exact rfl⟩, ?_⟩
                · first | trivial | rfl
                · first | trivial | rfl | exact (if_pos hs2').symm | simp [hs2']
            · rw [wpL_pure]
              unfold RespondPost
              rw [hτ]
              have hs2' : ¬ (τ.Stores ∧ 1 < m.length) := hs2
              simp only [hlive, not_true_eq_false, if_false, if_neg hst', if_pos hn0, if_neg hs2', Hosts.saw]
              refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, q0 ++ q1, some m, z'.2, ?_, ?_⟩
              · rw [← List.append_assoc]; exact hact
              · exact ⟨rfl, ⟨[], by simp⟩, (if_neg hs2').symm⟩
        · rw [wpL_bind, wpL_pure]
          simp only
          rw [wpL_bind]
          refine wpL_hashed _ _ fun q1 => ?_
          simp only
          rw [wpL_bind, wpL_modify]
          simp only
          rw [wpL_bind, wpL_pass]
          intro y0 z' hact
          cases y0 with
          | none =>
            simp only [id]
            unfold RespondPost
            rw [hτ]
            simp only [hlive, not_true_eq_false, if_false, if_neg hst', if_neg hn0, Hosts.saw]
            refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, q1, none, z'.2, ?_, ?_⟩
            · exact hact
            · simp
          | some m =>
            simp only [id]
            rw [wpL_ite]
            refine ⟨fun hs2 => ?_, fun hs2 => ?_⟩
            · rw [wpL_bind]
              unfold Report.keyHash
              rw [wpL_bind]
              refine wpL_ora ?_
              simp only
              rw [wpL_bind]
              refine wpL_hashed _ _ fun q2 => ?_
              simp only
              refine wpL_hashed _ _ fun q3 => ?_
              simp only
              rw [wpL_bind, wpL_modify]
              simp only
              rw [wpL_pure]
              unfold RespondPost
              rw [hτ]
              have hs2' : τ.Stores ∧ 1 < m.length := hs2
              simp only [hlive, not_true_eq_false, if_false, if_neg hst', if_neg hn0, if_pos hs2', Hosts.saw]
              refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, q1, some m, z'.2, ?_, ?_⟩
              · exact hact
              · refine ⟨?_, ⟨_, by simp only [List.append_assoc]; exact rfl⟩, ?_⟩
                · first | trivial | rfl
                · first | trivial | rfl | exact (if_pos hs2').symm | simp [hs2']
            · rw [wpL_pure]
              unfold RespondPost
              rw [hτ]
              have hs2' : ¬ (τ.Stores ∧ 1 < m.length) := hs2
              simp only [hlive, not_true_eq_false, if_false, if_neg hst', if_neg hn0, if_neg hs2', Hosts.saw]
              refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, q1, some m, z'.2, ?_, ?_⟩
              · exact hact
              · exact ⟨rfl, ⟨[], by simp⟩, (if_neg hs2').symm⟩

    · unfold RespondPost
      rw [hτ]
      simp only [hlive, Bool.false_eq_true, not_false_eq_true, if_true]
      simp
end Refine.MoulinMajorityFull
