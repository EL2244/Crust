import SeedEngine.Statement.Pages
import Common.Tools.Calls
/-! Each step of either world expands at most one first coin. -/
noncomputable section
namespace SeedEngine.Proof.Pages
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen]

abbrev first : G.Hash → Bool := Hash.expands
abbrev active : G.Call → Bool := Call.active

section Steps
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)}
  (ha : ∀ z, (ask z).Calls o (first z).toNat)
include ha

theorem grow_calls (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls o 0) :
    ∀ n, (grow ask g j part n).Calls o 0
  | 0 => trivial
  | n + 1 => .bind (a := 0) (b := 0) (grow_calls g j hp n) fun _ => .bind (a := 0) (b := 0) (hp _ _) fun _ =>
      .bind (a := 0) (b := 0) (ha _) fun _ => trivial

theorem trees_calls (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l, (trees ask P g m l).Calls o 0
  | [] => trivial
  | _ :: l => .bind (a := 0) (b := 0) (grow_calls ha _ _ (fun _ _ => .pure _ _) _) fun _ =>
      .bind (a := 0) (b := 0) (trees_calls P g m l) fun _ => trivial

theorem advance_calls (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance ask X P j v sent e).Calls o 1 := by
  unfold advance
  dsimp only
  split
  · trivial
  refine .ite trivial (.bind (a := 0) (b := 1) (ha _) fun a => ?_)
  have t {β : Type} (f : (G.H → ℕ → G.K.Λ) → β) (g m l) : (trees ask P g m l >>= fun z => pure (f z)).Calls o 0 :=
    .bind (a := 0) (b := 0) (trees_calls ha ..) fun _ => trivial
  exact .ite (.bind (a := 1) (b := 0) (.map (ha _)) fun _ => .ite (t ..) trivial)
    (.ite (.bind_le (a := 0) (b := 0) (.map (ha _)) (fun _ => .ite (t ..) trivial) zero_le_one) (.ite ((t ..).mono zero_le_one) trivial))
end Steps

theorem send_calls (X : G.Profile) (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) : (L.send X t j y).Calls first 0 := by
  unfold Live.send
  dsimp only
  exact .ite (.ite (.bind (a := 0) (b := 0) (.map (grow_calls (fun _ => .call _) _ _ (fun _ _ => .pure _ _) _)) fun _ => trivial) trivial)
    trivial

theorem engine_calls (X : G.Profile) (c : G.Call) (s : G.Real) : (engine X c s).Calls first (active c).toNat := by
  cases c with
  | hash z => exact .map (.call_one _)
  | draw i => exact .ite (.map (.sample _ _)) trivial
  | start i x priv =>
    simp only [engine]
    split
    exacts [trivial, .ite (.bind (b := 0) (.call_one _) fun _ => trivial) trivial]
  | join i k y entry =>
    simp only [engine]
    split
    exacts [.ite (.bind_le (b := 0) (send_calls ..) (fun _ => trivial) zero_le_one) trivial, trivial]
  | reply i k e entry =>
    simp only [engine]
    split
    · refine .ite (.bind (b := 0) (advance_calls (fun _ => .call _) ..) fun a => ?_) trivial
      cases a
      exacts [trivial, .bind (b := 0) (send_calls ..) fun _ => trivial]
    · trivial
  | aside i k p y => simp only [engine]; split <;> trivial
  | verdict i k y =>
    simp only [engine]
    split
    exacts [.ite trivial trivial, trivial]
  | _ => trivial

/-- The same mark on the side of the adversary. -/
def firstAdv : G.Adv → Bool
  | .hash z => first z
  | _ => false

theorem hash_calls (z : G.Hash) : (call (Adv.hash z) : G.Acts _).Calls firstAdv (first z).toNat := .call (Adv.hash z)

theorem fails_calls (s : G.Sim) (i : G.H) (n m : ℕ) : (fails s i n).Calls firstAdv m := .map (.call_zero rfl m)

theorem follows_calls (P : G.Program) (v : G.View) (T : G.Track) : (follows P v T).Calls firstAdv 0 := by
  unfold follows
  dsimp only
  split_ifs
  all_goals first
    | exact And.intro le_rfl fun _ _ => And.intro le_rfl fun _ => trivial
    | exact And.intro le_rfl fun _ _ => trivial
    | exact And.intro le_rfl fun _ => trivial
    | trivial

theorem spoils_calls (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (spoils M P t rid T).Calls firstAdv 0 := by
  unfold spoils
  refine .ite (.bind (b := 0) (.call_zero rfl 0) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [.map (.sample _ _), trivial]

theorem sends_calls (X : G.Profile) (M : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    (sends X M s j n L T).Calls firstAdv 0 := by
  unfold sends
  dsimp only
  refine .ite (.ite (.bind (a := 0) (b := 0) ?_ fun _ => trivial) trivial)
    (And.intro le_rfl fun _ => And.intro le_rfl fun _ _ => trivial)
  unfold sendsRound
  have free {α β : Type} {p : G.Acts α} {f : α → G.Acts β} (h : p.Calls firstAdv 0) (k : ∀ a, (f a).Calls firstAdv 0) :
      (p >>= f).Calls firstAdv 0 := h.bind k
  refine free (.call_zero rfl 0) fun las => free (.call_zero rfl 0) fun a => free (.sample _ _) fun u => free (.sample _ _) fun u' =>
    free (.call_zero rfl 0) fun b => ?_
  exact free (grow_calls hash_calls _ _ (fun _ _ => .ite (.pure _ _) (.sample _ _)) _) fun _ => trivial

theorem simulator_calls (X : G.Profile) (M : G.Program → G.Matching) (c : G.Bare) (s : G.Sim) :
    (simulator X M c s).Calls firstAdv (match c with | .reply .. => 1 | _ => 0) := by
  cases c with
  | fix k => exact .map (.call_zero rfl 0)
  | started i n x rid =>
    simp only [simulator]
    split
    exacts [trivial, fun _ => trivial]
  | join i n y =>
    simp only [simulator]
    split
    · split
      exacts [.ite (.bind (b := 0) (.call_zero rfl 0) fun _ => sends_calls ..) (.map (fails_calls ..)), trivial]
    · trivial
  | reply i n e =>
    simp only [simulator]
    split
    · split
      · refine .ite (.bind (b := 0) (advance_calls hash_calls ..) fun a => ?_) (.map (fails_calls ..))
        cases a
        · exact .map (fails_calls ..)
        · exact .ite (.bind (a := 0) (b := 0) (.bind (b := 0) (follows_calls ..) fun _ => spoils_calls ..) fun _ => sends_calls ..)
            (sends_calls ..)
      · trivial
    · trivial
  | aside i n p y =>
    simp only [simulator]
    split
    exacts [.ite trivial (.map (fails_calls ..)), trivial]
  | verdict i n y =>
    simp only [simulator]
    split
    · split
      exacts [.bind (b := 0) (.call_zero rfl 0) fun _ =>
        .ite (.bind (b := 0) (.call_zero rfl 0) fun _ => trivial) (.map (fails_calls ..)), trivial]
    · trivial

theorem joint_calls (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim × G.Func) :
    (joint X M c s).Calls first (active c).toNat := by
  let o : G.Both → Bool := Sum.elim (fun _ => false) firstAdv
  have side {α : Type} {p : G.Acts α} {n : ℕ} (h : p.Calls firstAdv n) : (acts p).Calls o n :=
    (Prog.Calls.via (o' := o) (k := 1) (fun c => by rw [one_mul]; exact .call (Sum.inr c)) h).mono (one_mul _).le
  have fr : (front X M c s.1).Calls o (active c).toNat := by
    cases c with
    | hash z => exact .map (.call_one _)
    | fix k => exact side (simulator_calls X M (.fix k) _)
    | start i x priv =>
      refine .bind_le (a := 0) (b := 0) (.call_zero rfl 0) (fun a => ?_) zero_le_one
      rcases a with _ | ⟨rid, k⟩
      exacts [trivial, .map (side (simulator_calls X M (.started ..) _))]
    | join i k y entry =>
      exact .bind_le (a := 0) (b := 0) (.call_zero rfl 0) (fun _ => side (simulator_calls X M (.join ..) _)) zero_le_one
    | reply i k e entry => exact .bind (a := 0) (b := 1) (.call_zero rfl 0) fun _ => side (simulator_calls X M (.reply ..) _)
    | aside i k p y => exact side (simulator_calls X M (.aside ..) _)
    | verdict i k y => exact side (simulator_calls X M (.verdict ..) _)
    | _ => exact .map (.call_zero rfl 0)
  refine .map ((Prog.Calls.serve (k := 1) (fun x F => ?_) fr _).mono (one_mul _).le)
  rcases x with c | c
  · cases c with
    | draw i => exact .ite (.map (.sample _ _)) trivial
    | start i x priv =>
      simp only [user]
      split
      exacts [trivial, .ite (.bind (b := 0) (.call_zero rfl 0) fun _ => trivial) trivial]
    | _ => trivial
  · cases c with
    | hash z => rw [one_mul]; exact .map (.call z)
    | enter i n e offset =>
      simp only [adversary]
      repeat' split
      all_goals first | trivial | exact .map (.sample _ _)
    | _ => trivial

theorem filling_calls (X : G.Profile) (fill : G.Fill) (c : G.Call) (s : G.Real) :
    (filling X fill c s).Calls first (active c).toNat := by
  have base := engine_calls X c s
  cases c with
  | reply i n e entry =>
    simp only [filling]
    split <;> exact engine_calls X (.reply ..) s
  | _ => exact base

theorem jointFilled_calls (X : G.Profile) (M : G.Program → G.Matching) (fill : G.Fill) (c : G.Call) (s : G.Desk × G.Sim × G.Func) :
    (jointFilled X M fill c s).Calls first (active c).toNat := by
  refine .map ((Prog.Calls.serve (o := active) (k := 1) (fun x F => (joint_calls X M x F).mono (one_mul _).ge) ?_ _).mono (one_mul _).le)
  cases c <;> exact .map (.call _)

theorem sparingCode : SparingCode := fun _ _ X M =>
  ⟨⟨fun _ _ => rfl, engine_calls X⟩, ⟨fun _ _ => rfl, joint_calls X M⟩,
    fun fill => ⟨⟨fun _ _ => rfl, filling_calls X fill⟩, ⟨fun _ _ => rfl, jointFilled_calls X M fill⟩⟩⟩

end SeedEngine.Proof.Pages
