import Rime.Mldsa87.Proof.Costs.Plan
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Costs
open Classical Function Shared.Games Common
variable {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {G : Setting} {T : Signer G}
theorem spends_via {c : Q → Bool} {c' : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Law.Calls c' (r x) (c x).toNat)
    {p : Prog Q R β} {n n' : ℕ} {P : β → ℕ → Prop} (h : Law.Spends c p n P) (l : n ≤ n') :
    Law.Spends c' (p.via r) n' fun y m => ∃ j, P y j ∧ j ≤ m := by
  induction p generalizing n n' with
  | ret a => exact ⟨n, h, l⟩
  | draw q f ih => exact fun y hy => ih y (h y hy) l
  | ask x f ih =>
    exact Law.spends_bind.2 (Law.spends_of_calls (hr x) (h.1.trans l) fun y m e => ih y (h.2 y) (by omega))
theorem Settles.via {c : Q → Bool} {c' : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Law.Calls c' (r x) (c x).toNat)
    {room b w k} {p : Prog Q R β} {rank} {notes : β → List (Note G)} (h : Settles c room b w k p rank notes) :
    Settles c' room b w k (p.via r) rank notes :=
  fun m => (spends_via hr (h m) le_rfl).imp fun _ _ ⟨_, u, l⟩ => ⟨u.1, u.2.1, u.2.2.trans l⟩
theorem dealt_funded (C' : PieceSet G) {b w : ℕ} {rank : T.Link → ℕ}
    (h : ∀ g a room x l, Settles (fun _ => true) room b w (rank l) (T.step g a room x l) (rank ·.2.1) (·.2.2))
    (x : Dealt.Call T) (s : Dealt.State T) (m : ℕ) (hx : ¬ x.isOra) (i : Few rank s.links) :
    Law.Spends (fun _ => true) (Dealt.answer C' x s) (purse b w rank s.log s.links + m) fun y r =>
      Few rank y.2.links ∧ purse b w rank y.2.log y.2.links + m ≤ r := by
  cases x with
  | s x => exact absurd rfl hx
  | f y => exact absurd rfl hx
  | tries =>
    rw [Dealt.answer]; split_ifs
    · exact Law.spends_map.2 fun _ _ => ⟨i, le_rfl⟩
    · exact ⟨i, le_rfl⟩
  | deal img => rw [Dealt.answer]; show _ ∧ _; split <;> exact ⟨i, le_rfl⟩
  | load j E k =>
    rw [Dealt.answer]; show _ ∧ _; split
    · dsimp only; split_ifs <;> exact ⟨i, le_rfl⟩
    · exact ⟨i, le_rfl⟩
  | name gid vs =>
    rw [Dealt.answer]; show _ ∧ _; dsimp only; split
    · split_ifs <;> exact ⟨i, le_rfl⟩
    · exact ⟨i, le_rfl⟩
  | request j l free y =>
    rw [Dealt.answer]; split
    · rename_i g E k _ _
      refine Law.spends_map.2 ((settle (c := fun _ => true) (link := fun z : Option (T.Rep y) × T.Link × List (Note G) => z.2.1) (notes := (·.2.2))
        (log := s.log) (gid := g.gid) (free := free) (k := (j, l)) (i := j) i m
        (Settles.via (r := Dealt.serves j k) (fun z => ?_) (h g ⟨j, s.ks j, E⟩ _ y _))).imp fun _ _ u => by convert u)
      cases z <;> simp only [Dealt.serves]
      case pair => split_ifs; exacts [calls_one _, trivial]
      all_goals exact calls_one _
    · exact ⟨i, le_rfl⟩
theorem msisFree : MsisFree := fun G T C' b w rank e h => by
  refine ⟨fun s : Dealt.State T => Few rank s.links, fun s : Dealt.State T => purse b w rank s.log s.links,
    fun i _ _ _ _ => ⟨(few_start e).1, (purse_start e).le⟩, fun x s m hx i => ?_, fun _ _ _ => trivial⟩
  refine (spends_via (fun z => ?_) (dealt_funded C' h x s m hx i) le_rfl).imp fun _ _ ⟨_, u, l⟩ => ⟨u.1, u.2.trans l⟩
  cases z <;> exact calls_one _
end Rime.Mldsa87.Costs
