import ExactSeeds.Statement.Approvals
import ExactSeeds.Proof.Rules
import ExactSeeds.Proof.KeysReduce
/-! # A forgery on a message with too few approvals wins the ordinary game -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Function Common Protocol Keys
namespace Votes

variable {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap : ℕ}
variable (C) in
/-- The facts that need no bound on the corrupt set and no premise on the values. -/
def Kept {τ : Type} (st : State Γ.N τ) : Prop := Batches C st ∧ (∀ j, Items st j) ∧ (∀ j, Runs st j) ∧ Settles C st
theorem kept_start {τ : Type} (V : Γ.Valid) (x : τ) : Kept C (State.start x : State Γ.N τ) :=
  have r : Reach Γ C 0 (fun _ _ => 0) (fun _ _ => 0) (State.start x) := .start _
  ⟨r.batches, r.items, r.runs, r.settles V⟩
theorem kept_host {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {up : (y : Q₀) → Prog Q R (R₀ y)} {H : Bytes → Out}
    {pk : Online.Key} {val : Values Q R Γ.N ρ τ} (V : Γ.Valid) (x) (st : State Γ.N τ) (i : Kept C st) :
    Leaves (fun y => Kept C y.2) (host Γ ρ C cap up (fun x => pure (H x)) pk val x st) := by
  refine leaves_mono (host_next Γ C cap _ (H := H) _ _ (fun _ => rfl) x st) ?_
  rintro y (e | n)
  · rwa [e]
  · have R j := (i.2.2.1 j).step i.1 (i.2.1 j) n
    exact ⟨i.1.step n, fun j => (i.2.1 j).step n, R, i.2.2.2.step V i.2.2.1 R n⟩
theorem kept_own {H expandA} (V : Γ.Valid) (x) (ks : List (KeyRec Γ ρ)) (i : ∀ y ∈ ks, Kept C y.st) :
    Leaves (fun r => ∀ y ∈ r.2, Kept C y.st) (own (.plain H expandA) Γ ρ C cap x ks) := by
  have set {k a s f f' st st'} (_ : ks[k]? = some ⟨a, s, f, st⟩) (h : Kept C st') : ∀ y ∈ ks.set k ⟨a, s, f', st'⟩, Kept C y.st :=
    fun y hy => (List.mem_or_eq_of_mem_set hy).elim (i y) fun e => e ▸ h
  rcases x with y | (_ | k | k | ⟨k, x⟩)
  · exact y.elim
  · exact fun _ _ y hy => (List.mem_append.1 hy).elim (i y) fun e => List.mem_singleton.1 e ▸ kept_start V _
  all_goals unfold own; dsimp only; split
  · exact set ‹_› (i _ (List.mem_of_getElem? ‹_›))
  · exact i
  · exact set ‹_› (i _ (List.mem_of_getElem? ‹_›))
  · exact i
  · exact leaves_bind (kept_host V _ _ (i _ (List.mem_of_getElem? ‹_›))) fun y hy => set ‹_› hy
  · exact i
theorem unsigned {st : State Γ.N (Held ρ)} (i : Kept C st) {k m} (hk : k + #C ≤ Γ.approvers)
    (h : Approvals.votes Γ ρ C st m < k) : m ∉ st.signed := fun e => by
  obtain ⟨S, c, a⟩ := i.2.2.2.signed e
  have : #(S \ C) ≤ Approvals.votes Γ ρ C st m := card_le_card fun j hj =>
    mem_filter.2 ⟨mem_univ _, (mem_sdiff.1 hj).2, a j (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2⟩
  have := le_card_sdiff C S
  omega
/-- Two tests at the end of one run, of which the first gives the second. -/
theorem pr_le {Q α : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R α} {A B : α → Prop} (h : Leaves (fun a => A a → B a) p) :
    E.Pr (p >>= fun a => pure (A a)) ≤ E.Pr (p >>= fun a => pure (B a)) := by
  simp only [bind_pure_comp, Env.Pr, Env.law_true, mean_lawWith_map]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _))
    (mean_mono _ fun s _ => mean_mono _ fun r hr => ind_mono (lawWith_leaves h s r hr))
/-- The verdict of the verifier under a fixed hash. -/
theorem accepts_plain (H expandA) (pk : PK) (m : Bytes) (σ : Sig) :
    ∃ P : Prop, accepts (World.plain H expandA).hash 55 pk m σ = pure P := ⟨_, rfl⟩
end Votes
open Votes

theorem oneKey : Approvals.OneKey := by
  intro H e Γ ρ C cap k B V hk W
  choose ok eq using accepts_plain H e
  let run : W.Prog ((Rho × Mat) × Pair × (Bytes × Sig) × State Γ.N (Held ρ)) := W.matrix >>= fun a => sample Stock.key >>= fun s =>
    (B (a, image a.2 s)).serve (ManyKeys.hostOf W ρ C cap a s) (State.start (Held.empty ρ)) >>= fun r => pure (a, s, r)
  have := pr_le W.env (p := run)
    (A := fun x => ok (.of x.1 (image x.1.2 x.2.1)) x.2.2.1.1 x.2.2.1.2 ∧ Approvals.votes Γ ρ C x.2.2.2 x.2.2.1.1 < k)
    (B := fun x => ok (.of x.1 (image x.1.2 x.2.1)) x.2.2.1.1 x.2.2.1.2 ∧ x.2.2.1.1 ∉ x.2.2.2.signed)
    (leaves_then fun a => leaves_then fun s => leaves_bind (leaves_serve (I := Kept C) (kept_host V) _ (kept_start V _))
      fun r i h => ⟨h.1, unsigned i hk h.2⟩)
  simpa only [run, World.Pr, Approvals.oneKey, Protocol.game, W, eq, bind_assoc, pure_bind, Bool.false_eq_true, if_false] using this
theorem manyKeys : Approvals.ManyKeys := by
  intro H e Γ ρ C cap k B V hk W
  choose ok eq using accepts_plain H e
  let test (t : State Γ.N (Held ρ) → Bytes → Prop) (r : (ℕ × Bytes × Sig) × List (KeyRec Γ ρ)) : Prop :=
    match r.2[r.1.1]? with
    | some ⟨a, s, some true, st⟩ => ok (.of a (image a.2 s)) r.1.2.1 r.1.2.2 ∧ t st r.1.2.1
    | _ => False
  have := pr_le W.env (p := B.serve (own W Γ ρ C cap) []) (A := test fun st m => Approvals.votes Γ ρ C st m < k)
    (B := test fun st m => m ∉ st.signed)
    (leaves_mono (leaves_serve (I := fun ks => ∀ y ∈ ks, Kept C y.st) (kept_own V) B (by simp)) fun r i h => by
      simp only [test] at h ⊢
      split at h
      · exact ⟨h.1, unsigned (i _ (List.mem_of_getElem? ‹_›)) hk h.2⟩
      · exact h)
  convert this using 1 <;> unfold World.Pr <;> congr 1
  · unfold Approvals.manyKeys
    congr 1; funext ⟨⟨j, m, σ⟩, ks⟩
    simp only [test, W, eq]
    generalize ks[j]? = o
    rcases o with _ | ⟨a, s, _ | _ | _, st⟩ <;> rfl
  · unfold Keys.game
    congr 1; funext ⟨⟨j, m, σ⟩, ks⟩
    simp only [test, W, eq]
    generalize ks[j]? = o
    rcases o with _ | ⟨a, s, _ | _ | _, st⟩ <;> rfl
theorem approvalsUnforgeable_of (h : Keys.Unforgeable) : Approvals.Unforgeable := fun H e Γ ρ C Q n L B V hC small runs =>
  (manyKeys H e Γ ρ C Q _ B V (by have := V.approvers; omega)).trans (h H e Γ ρ C Q n L B V hC small runs).1
theorem keysApproved : Approvals.Approved := fun _ _ _ _ C _ _ B V hC =>
  leaves_mono (leaves_serve (I := fun ks => ∀ y ∈ ks, Kept C y.st) (kept_own V) B (by simp)) fun _ i y hy _ hm =>
    let ⟨S, c, k⟩ := (i y hy).2.2.2.signed hm
    ⟨S, c, k, exists_honest hC (by have := V.approvers; omega)⟩
end ExactSeeds.Proof
