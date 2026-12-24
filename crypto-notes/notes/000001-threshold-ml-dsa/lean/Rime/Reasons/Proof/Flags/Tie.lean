import Rime.Reasons.Proof.Flags.Base
import Rime.Reasons.Proof.Flags.Pass
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Reasons.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Reasons.Aside
open Rime.Model.Flags (Kept Agree masked avg_same)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type} (x : Tests) {Φ : Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z}

theorem still_why (y : Move ρ W) (s : State ρ W) : NoDraw (why y s).run := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩
  rotate_right
  · exact (Sure.test _).bind fun _ => .pure _
  all_goals exact sure_why ..
variable (g) in
def part (y : Move ρ W) (s : State ρ W) (r : y.Reply) : Option Why := if refuses y r then said g (why y s) else none
theorem said_respond (m hd want) (s : State ρ W) : said g (why (.request m (.respond hd want)) s) =
    if s.base.processes[m]?.isSome ∧ (s.flagged m hd).isSome then some .refused else none := by
  by_cases c : s.base.processes[m]?.isSome ∧ (s.flagged m hd).isSome
  · rw [why, test, if_pos c, if_pos c]; rfl
  · rw [why, test, if_neg c, if_neg c]; rfl
theorem served_eq (st : Φ.Steady) (y : Move ρ W) {s : State ρ W} {l : Kept ρ} (h : Agree g s l)
    (F' : Told y × Kept ρ → Model.State ρ W → ℝ≥0∞) :
    Hop.val (told x g) F' (served Φ.Rep α (.inr y) l) s.base = Hop.val (masked x g) (fun r t => F' ((r.1, part g y s r.1), r.2) t)
      (Model.Flags.served Φ.Rep α (.inr y) l) s.base := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | ⟨hd, S, cms, sum, ctx, msg⟩ | ⟨hd, sd⟩ | ⟨hd, want⟩⟩
  · exact val_pass x g st (.name p) (·, l) _ _ (fun _ => rfl) F'
  · exact val_pass x g st (.start j) (·, l) _ _ (fun _ => rfl) F'
  · exact val_pass x g st (.deliver m r) (·, l) _ _ (fun _ => rfl) F'
  · exact val_pass x g st (.recover j r) (·, l) _ _ (fun _ => rfl) F'
  · exact val_pass x g st (.ack j gid) (·, l) _ _ (fun _ => rfl) F'
  · exact val_pass x g st (.request m .offer) (·, l) _ _ (fun _ => rfl) F'
  · exact val_pass x g st (.request m (.commit hd salt)) (·, l) _ _ (fun _ => rfl) F'
  · exact val_pass x g st (.request m (.reveal hd S cms sum ctx msg)) (·, l) _ _ (fun _ => rfl) F'
  · exact val_pass x g st (.request m (.sign hd sd)) (fun r : Option (Fin ρ.K → Option (Vec 5 Fq)) =>
      (r.map fun z k => (z k).isSome, r.elim l fun z => update l (m, hd) (some z))) s.base
      (part g (.request m (.sign hd sd)) s) (fun r => by cases r <;> rfl) F'
  · refine (val_ret ..).trans (Eq.trans ?_ (val_ret ..).symm)
    refine congrArg (fun w => F' ((_, w), _) s.base) ?_
    have b : (l (m, hd)).isSome ↔ s.base.processes[m]?.isSome ∧ (s.flagged m hd).isSome := by
      rw [(h m hd).2]; cases s.base.processes[m]? <;> simp
    rw [part, said_respond, ← if_congr b rfl rfl]
    rcases l (m, hd) with _ | z
    · simp
    · by_cases c : #{k | want k} ≤ 4
      · simp [refuses, c, not_lt.2 c]
      · simp [refuses, c, not_le.1 c]
theorem step (st : Φ.Steady) (y) {s : State ρ W} {l : Kept ρ} (h : Agree g s l) {F F'}
    (k : ∀ r s' l', Agree g s' l' → F (r, s') = F' (r, l') s'.base) :
    avg (fixed g (host x Φ y s)) F = Hop.val (told x g) F' (served Φ.Rep α y l) s.base := by
  rcases y with o | y
  · refine Eq.trans ?_ (val_ask (told x g) F' (.inl o) (fun r => .ret (r, l)) s.base).symm
    simp only [val_ret, host, told, Reasons.host, fixed_map, avg_map]
    exact avg_same fun r _ => k _ _ _ h
  · refine (congrArg (avg · F) (fixed_tell g (still_text st) (Model.Flags.answer x y s) (refuses y) (still_why y s) none)).trans ?_
    rw [avg_map, served_eq x st y h]
    exact Model.Flags.step x st (.inr y) h fun r s' l' h' => k _ _ _ h'
theorem val_tie (st : Φ.Steady) (fin : α → Model.State ρ W → ℝ≥0∞) (p : Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α) :
    ∀ s l, Agree g s l → Hop.val (fun y s => fixed g (host x Φ y s)) (fun a s => fin a s.base) p s =
      Hop.val (told x g) fin (p.serve (served Φ.Rep α) l >>= fun r => .ret r.1) s.base := by
  induction p with
  | ret a => exact fun s l _ => (val_ret ..).trans (val_ret (told x g) fin a s.base).symm
  | draw q k ih =>
    exact fun s l h => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s l h)).trans
      (val_draw (told x g) fin q (fun b => (k b).serve (served Φ.Rep α) l >>= fun r => .ret r.1) s.base).symm)
  | ask y k ih =>
    intro s l h
    rw [val_ask, show (Prog.ask y k).serve (served Φ.Rep α) l =
      served Φ.Rep α y l >>= fun r => (k r.1).serve (served Φ.Rep α) r.2 from rfl, LawfulMonad.bind_assoc,
      Keygen.Couple.val_bind]
    exact step x st y h fun r s' l' h' => ih r s' l' h'
theorem tie : Tie := by
  intro ρ W Φ x α last A st
  have := st.1
  rw [chance_on, chance_on, lazy_same Φ.ν fun g => ?_]
  rw [play, play, Hop.fixed_bind, Hop.fixed_bind, bind_true, bind_true, Flags.opening, Hop.via_map, fixed_map, avg_map]
  refine avg_same fun y _ => ?_
  simp only [comp_apply, fixed_run, lifted, run_lift]
  exact (fixed_run g (host x Φ) (fun a s => last a s.base) (A y.1) _).trans (val_tie x st (fun a s => fixed g (last a s) true)
    (A y.1) ⟨y.2, fun _ _ => none⟩ (fun _ => none) fun m hd => ⟨fun _ => rfl, by simp⟩)

theorem forget_eq (A : Model.Flags.Player Φ α) : forget A = fun vk => (A vk).via (dropping (Option Why)) :=
  funext fun vk => congrArg (A vk).via (funext fun | .inl _ | .inr _ => rfl)
theorem forget_game (st : Φ.Steady) (k least weak) (A : Model.Flags.Player Φ (Output ρ W × ℕ)) :
    (game x Φ k least weak).chance (fun vk => (A vk).via (dropping (Option Why))) = (Model.Flags.game x Φ k least weak).chance A := by
  have := st.1
  refine Aside.forget_eq Φ.ν _ (h := Model.Flags.host x Φ) (h' := host x Φ) ?_ _ A
  rintro g (o | y) s
  · exact congrArg _ (Functor.map_map ..)
  · exact fixed_drop g (still_text st) (Model.Flags.answer x y s) (refuses y) (still_why y s) none
theorem forgets : Forgets := fun ρ W Φ x k least weak A st => by
  rw [forget_eq]
  exact ⟨(congrArg _ (funext fun vk => (Hop.via_map ..).symm)).trans (forget_game x st k least weak _),
    (congrArg _ (funext fun vk => tally_dropping (A vk) 0)).trans (forget_game x st k least weak _)⟩
end Rime.Reasons.Flags
