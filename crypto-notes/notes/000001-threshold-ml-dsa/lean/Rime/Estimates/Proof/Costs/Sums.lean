import Rime.Estimates.Proof.Costs.Plan
import Rime.Estimates.Proof.Costs.StepBase
import Rime.Estimates.Proof.Sessions.CountWorks
open Common.Hop
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common Rime.Estimates.Rest.Share
variable {ρ : Row} {W : World ρ.n}
theorem leaves_elim {Q α β : Type} {R : Q → Type} {P : β → Prop} {o : Option α} {p : Prog Q R β} {f : α → Prog Q R β}
    (h : Leaves P p) (h' : ∀ a, Leaves P (f a)) : Leaves P (o.elim p f) := by cases o; exacts [h, h' _]
theorem box_free (x : Rest.Sums.Call ρ W) (h : ¬ x.isOra) : Law.Calls (every Rest.Sums.Call.isOra) (Rest.Share.box x) 0 :=
  calls_call _ (by simpa using h)
def rankOf {X Y : Type} (w : ℕ) : Option (X × Option Y) → ℕ | none => 0 | some (_, none) => 2 * w + 16 | some (_, some _) => w + 16
def gain : (x : Rest.Masked.Req ρ W) → Option x.Rep → ℕ | .sign .., some _ => 16 | _, _ => 0
theorem request_settles (g i k s room x) (l : Rest.Share.Link ρ W) : Settles (every Rest.Sums.Call.isOra) room 1 (3 * work ρ + 16)
    (rankOf (work ρ) l.other) (request g i k s room x l) (fun z => rankOf (work ρ) z.1.2.1.other + gain x z.1.1) (·.1.2.2) := by
  have u := calls_request (c := every Rest.Sums.Call.isOra) (a := 1) (b := 0) (fun _ => calls_one _) (fun _ => calls_one _) box_free g i k s room x l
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
    · exact settles_busy u (leaves_then fun v => leaves_elim (paid_token e.2.1 e.2.2 (by simp only [gain]; omega)).2 fun _ =>
        leaves_then fun _ => leaves_then fun _ => (paid_token e.2.1 e.2.2 (by simp only [gain, rankOf]; omega)).1) (.inr ⟨e.2.2, by omega⟩)
    · exact settles_idle rfl rfl
  | reveal u₀ S cms sealed ctx M =>
    rcases other with _ | ⟨a, _ | c'⟩
    · exact settles_idle rfl rfl
    · have two : work ρ ≤ 2 * work ρ + 16 := by omega
      have gone : Paid (G := Gs ρ W) room (3 * work ρ + 16) (work ρ) (2 * work ρ + 16) 0 [] := paid_drop rfl rfl (by omega)
      have next : work ρ + 16 + 0 + work ρ ≤ 2 * work ρ + 16 := by omega
      simp only [request] at u ⊢
      split_ifs at u ⊢ with e e'
      · refine settles_busy u (leaves_then fun mu => leaves_then fun ct => ?_) (.inl two)
        split_ifs
        · exact leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_elim gone fun _ => leaves_then fun _ =>
            paid_drop rfl rfl next
        · exact leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_elim gone fun _ =>
            leaves_then fun _ => paid_drop rfl rfl next
        · exact gone
      · exact settles_busy u gone (.inl two)
      · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
  | sign u₀ sd =>
    rcases other with _ | ⟨a, _ | c'⟩
    · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
    · have gone : Paid (G := Gs ρ W) room (3 * work ρ + 16) (work ρ) (work ρ + 16) 0 [] := paid_drop rfl rfl (by omega)
      have next : 0 + 16 + work ρ ≤ work ρ + 16 := by omega
      simp only [request] at u ⊢
      split_ifs at u ⊢ with e
      · refine settles_busy u (leaves_then fun o => ?_) (.inl (Nat.le_add_right ..))
        split_ifs
        · refine leaves_then fun p => ?_
          split_ifs
          · exact leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_elim gone fun _ => leaves_then fun _ =>
              paid_drop rfl rfl next
          · exact gone
        · exact gone
      · exact settles_idle rfl rfl
theorem sumsRich : SumsRich := fun ρ W C' => by
  let rank (l : Rest.Share.Link ρ W) := rankOf (work ρ) l.other
  let Φ (s : Above ρ W) := purse (G := Gs ρ W) 1 (3 * work ρ + 16) rank s.log s.links
  have h (x : Rest.Dealt.Call (Sg ρ W)) (s : Above ρ W) m (hx : ¬ x.isOra) (i : Few rank s.links) :
      Law.Spends (every Rest.Sums.Call.isOra) (host C' x s) (Φ s + m) fun y r => Few rank y.2.links ∧ Φ y.2 + 2 * signed x y.1 + m ≤ r := by
    have free {β : Type} (y : Rest.Sums.Call ρ W) (h : ¬ y.isOra) (f : y.Reply → β × Above ρ W)
        (e : ∀ r, (f r).2.links = s.links ∧ (f r).2.log = s.log) :
        Law.Spends (every Rest.Sums.Call.isOra) (f <$> Rest.Share.box y) (Φ s + m) fun y r => Few rank y.2.links ∧ Φ y.2 + 2 * 0 + m ≤ r :=
      Law.spends_map.2 (Law.spends_of_calls (box_free y h) (Nat.zero_le _) fun r j l => by
        simp only [Φ]; rw [(e r).1, (e r).2]; exact ⟨i, l⟩)
    cases x with
    | s x => exact absurd rfl hx
    | f y => exact absurd rfl hx
    | tries => exact free .tries (by simp [Rest.Sums.Call.isOra]) _ fun _ => ⟨rfl, rfl⟩
    | deal img => exact free (.deal img) (by simp [Rest.Sums.Call.isOra]) _ fun r => by cases r <;> exact ⟨rfl, rfl⟩
    | load j E k => exact free (.load j E) (by simp [Rest.Sums.Call.isOra]) _ fun r => by cases r <;> exact ⟨rfl, rfl⟩
    | name gid vs =>
      rw [host]; show _ ∧ _; dsimp only; split
      · split_ifs <;> exact ⟨i, le_rfl⟩
      · exact ⟨i, le_rfl⟩
    | request j l fr y =>
      have e (r : Option y.Rep) n : 2 * signed (.request j l fr y) (r, n) = gain y r := by cases y <;> cases r <;> rfl
      rw [host]; split
      · rename_i g k _ _
        exact Law.spends_map.2 ((settle (G := Gs ρ W) (rank := rank) (log := s.log) (gid := g.gid) (free := fr) (k := (j, l)) (i := j)
          (link := fun z : (Option y.Rep × Rest.Share.Link ρ W × List (Note (Gs ρ W))) × Above ρ W => z.1.2.1) (notes := (·.1.2.2))
          (fun z => gain y z.1.1) i m (request_settles g j k s _ y _)).imp fun _ _ u => by rw [e]; convert u)
      · refine ⟨i, ?_⟩
        rw [e, show gain y none = 0 by cases y <;> rfl]; exact le_rfl
  exact ⟨fun s : Above ρ W => Few rank s.links, Φ,
    ⟨fun i => Law.spends_map.2 fun _ _ => ⟨(few_start rfl).1, (purse_start (G := Gs ρ W) (rank := rank) (v := ⟨none, none⟩) rfl).le.trans (by rw [Nat.one_mul])⟩,
      fun x s m hx i => (h x s m hx i).imp fun _ _ e => ⟨e.1, by have := e.2; omega⟩, fun _ _ _ => trivial⟩, h⟩
end Rime.Estimates.Costs
