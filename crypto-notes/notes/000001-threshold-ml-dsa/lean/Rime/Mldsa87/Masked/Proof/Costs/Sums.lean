import Rime.Mldsa87.Masked.Proof.Costs.Plan
import Rime.Mldsa87.Masked.Proof.Sessions.CountWorks
import Rime.Mldsa87.Proof.Costs.StepBase
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Costs
open Classical Function Shared.Games Common Rime.Mldsa87.Costs Rime.Mldsa87.MaskedForm.Share
variable {ρ : Row} {W : World ρ.n}
theorem leaves_elim {Q α β : Type} {R : Q → Type} {P : β → Prop} {o : Option α} {p : Prog Q R β} {f : α → Prog Q R β}
    (h : Leaves P p) (h' : ∀ a, Leaves P (f a)) : Leaves P (o.elim p f) := by cases o; exacts [h, h' _]
theorem box_free (x : Sums.Call ρ W) (h : ¬ x.isOra) : Law.Calls (every Sums.Call.isOra) (Share.box x) 0 :=
  calls_call _ (by simpa using h)
theorem request_settles (g i k s room x) (l : Share.Link ρ W) : Settles (every Sums.Call.isOra) room 1 (work ρ) (rankOf l.other)
    (request g i k s room x l) (rankOf ·.1.2.1.other) (·.1.2.2) := by
  have u := calls_request (c := every Sums.Call.isOra) (a := 1) (b := 0) (fun _ => calls_one _) (fun _ => calls_one _) box_free g i k s room x l
  rw [Nat.one_mul, Nat.mul_zero, Nat.add_zero] at u
  obtain ⟨o, other⟩ := l
  cases x with
  | offer =>
    simp only [request] at u ⊢
    split_ifs with e
    · exact settles_offer e (calls_le (n := 0) (calls_sample _) (fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial) le_rfl) (leaves_then fun _ => leaves_then fun _ => ⟨rfl, rfl⟩)
    · exact settles_idle rfl rfl
  | commit u₀ salt =>
    simp only [request] at u ⊢
    split_ifs at u ⊢ with e
    · exact settles_busy u (leaves_then fun v => leaves_elim (paid_token e.2.1 e.2.2 (Nat.le_add_right ..)).2 fun _ =>
        leaves_then fun _ => leaves_then fun _ => (paid_token e.2.1 e.2.2 (Nat.le_add_left ..)).1) (.inr e.2.2)
    · exact settles_idle rfl rfl
  | reveal u₀ S cms sealed ctx M =>
    rcases other with _ | ⟨a, _ | c'⟩
    · exact settles_idle rfl rfl
    · have gone : Paid (G := Gs ρ W) room 2 0 [] := paid_drop rfl rfl one_le_two
      simp only [request] at u ⊢
      split_ifs at u ⊢ with e e'
      · refine settles_busy u (leaves_then fun mu => leaves_then fun ct => ?_) (.inl one_le_two)
        split_ifs
        · exact leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_elim gone fun _ => leaves_then fun _ =>
            paid_drop rfl rfl le_rfl
        · exact leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_elim gone fun _ =>
            leaves_then fun _ => paid_drop rfl rfl le_rfl
        · exact gone
      · exact settles_busy u gone (.inl one_le_two)
      · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
  | sign u₀ sd =>
    rcases other with _ | ⟨a, _ | c'⟩
    · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
    · have gone : Paid (G := Gs ρ W) room 1 0 [] := paid_drop rfl rfl le_rfl
      simp only [request] at u ⊢
      split_ifs at u ⊢ with e
      · refine settles_busy u (leaves_then fun o => ?_) (.inl le_rfl)
        split_ifs
        · refine leaves_then fun p => ?_
          split_ifs
          · exact leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_elim gone fun _ => leaves_then fun _ =>
              paid_drop rfl rfl le_rfl
          · exact gone
        · exact gone
      · exact settles_idle rfl rfl
theorem sumsFree : SumsFree := fun ρ W C' => by
  let rank (l : Share.Link ρ W) := rankOf l.other
  refine ⟨fun s : Above ρ W => Few rank s.links, fun s : Above ρ W => purse (G := Gs ρ W) 1 (work ρ) rank s.log s.links,
    fun i => Law.spends_map.2 fun _ _ => ⟨(few_start rfl).1, (purse_start (G := Gs ρ W) (rank := rank) (v := ⟨none, none⟩) rfl).le.trans (by rw [Nat.one_mul])⟩,
    fun x (s : Above ρ W) m hx i => ?_, fun _ _ _ => trivial⟩
  have free {β : Type} (y : Sums.Call ρ W) (h : ¬ y.isOra) (f : y.Reply → β × Above ρ W)
      (e : ∀ r, (f r).2.links = s.links ∧ (f r).2.log = s.log) :
      Law.Spends (every Sums.Call.isOra) (f <$> Share.box y) (purse (G := Gs ρ W) 1 (work ρ) rank s.log s.links + m) fun y r =>
        Few rank y.2.links ∧ purse (G := Gs ρ W) 1 (work ρ) rank y.2.log y.2.links + m ≤ r :=
    Law.spends_map.2 (Law.spends_of_calls (box_free y h) (Nat.zero_le _) fun r j l => by rw [(e r).1, (e r).2]; exact ⟨i, l⟩)
  show Law.Spends _ (host C' x s) _ _
  cases x with
  | s x => exact absurd rfl hx
  | f y => exact absurd rfl hx
  | tries => exact free .tries (by simp [Sums.Call.isOra]) _ fun _ => ⟨rfl, rfl⟩
  | deal img => exact free (.deal img) (by simp [Sums.Call.isOra]) _ fun r => by cases r <;> exact ⟨rfl, rfl⟩
  | load j E k => exact free (.load j E) (by simp [Sums.Call.isOra]) _ fun r => by cases r <;> exact ⟨rfl, rfl⟩
  | name gid vs =>
    rw [host]; show _ ∧ _; dsimp only; split
    · split_ifs <;> exact ⟨i, le_rfl⟩
    · exact ⟨i, le_rfl⟩
  | request j l fr y =>
    rw [host]; split
    · rename_i g k _ _
      exact Law.spends_map.2 ((settle (G := Gs ρ W) (rank := rank) (log := s.log) (gid := g.gid) (free := fr) (k := (j, l)) (i := j)
        (link := fun z : (Option y.Rep × Share.Link ρ W × List (Note (Gs ρ W))) × Above ρ W => z.1.2.1) (notes := (·.1.2.2)) i m
        (request_settles g j k s _ y _)).imp fun _ _ u => by convert u)
    · exact ⟨i, le_rfl⟩
end Rime.Mldsa87.MaskedForm.Costs
