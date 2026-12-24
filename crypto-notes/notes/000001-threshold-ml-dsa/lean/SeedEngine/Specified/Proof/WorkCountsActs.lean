import SeedEngine.Specified.Proof.WorkCountsReads
import SeedEngine.Proof.HonestStraight
/-! The calls of the functionality and the draws in a step of the simulator. -/
noncomputable section
namespace SeedEngine.Specified.Proof
set_option linter.unusedSectionVars false
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen]

section Steps
variable {Q : Type} {R : Q → Type} {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)}

theorem free_seq {α β : Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : p.Calls o 0)
    (k : ∀ a, (f a).Calls o n) : (p >>= f).Calls o n := h.bind_le k (zero_add n).le

section
variable {o : Q → Bool} (ha : ∀ z, (∀ x, z ≠ .name x) → (ask z).Calls o 0)
include ha

theorem grow_free (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls o 0) :
    ∀ n, (grow ask g j part n).Calls o 0
  | 0 => trivial
  | n + 1 => free_seq (grow_free g j hp n) fun _ => free_seq (hp _ _) fun _ => free_seq (ha _ nofun) fun _ => trivial

theorem trees_free (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l, (trees ask P g m l).Calls o 0
  | [] => trivial
  | _ :: l => free_seq (grow_free ha _ _ (fun _ _ => .pure _ _) _) fun _ => free_seq (trees_free P g m l) fun _ => trivial

theorem advance_free (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance ask X P j v sent e).Calls o 0 := by
  unfold advance
  dsimp only
  split
  · trivial
  refine .ite trivial (free_seq (ha _ nofun) fun a => ?_)
  have t {β : Type} (f : (G.H → ℕ → G.K.Λ) → β) (g m l) : (trees ask P g m l >>= fun z => pure (f z)).Calls o 0 :=
    free_seq (trees_free ha ..) fun _ => trivial
  exact .ite (free_seq (.map (ha _ nofun)) fun _ => .ite (t ..) trivial)
    (.ite (free_seq (.map (ha _ nofun)) fun _ => .ite (t ..) trivial) (.ite (t ..) trivial))
end

variable (ha : ∀ z, Draws (ask z) 0)
include ha

theorem grow_draws (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)} {k : ℕ}
    (hp : ∀ i z, Draws (part i z) k) : ∀ n, Draws (grow ask g j part n) (n * k)
  | 0 => trivial
  | n + 1 => by
    rw [Nat.succ_mul]
    exact draws_bind (grow_draws g j hp n) fun _ => draws_bind (n := 0) (hp _ _) fun _ => draws_seq (ha _) fun _ => trivial

theorem trees_draws (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l, Draws (trees ask P g m l) 0
  | [] => trivial
  | _ :: l => draws_seq (grow_draws ha _ _ (k := 0) (fun _ _ => draws_pure _) _) fun _ => draws_seq (trees_draws P g m l) fun _ => trivial

theorem advance_draws (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    Draws (advance ask X P j v sent e) 0 := by
  unfold advance
  dsimp only
  split
  · trivial
  refine draws_ite (fun _ => trivial) fun _ => draws_seq (ha _) fun a => ?_
  have t {β : Type} (f : (G.H → ℕ → G.K.Λ) → β) (g m l) : Draws (trees ask P g m l >>= fun z => pure (f z)) 0 :=
    draws_seq (trees_draws ha ..) fun _ => trivial
  exact draws_ite (fun _ => draws_seq (draws_map (ha _) _) fun _ => draws_ite (fun _ => t ..) fun _ => trivial) fun _ =>
    draws_ite (fun _ => draws_seq (draws_map (ha _) _) fun _ => draws_ite (fun _ => t ..) fun _ => trivial) fun _ =>
      draws_ite (fun _ => t ..) fun _ => trivial
end Steps

/-! ## Calls

The mark o counts no call of the chain, of a coin or of the link, and k bounds what it counts of each other call beside names. -/
/-- The number of calls beside calls of the hash in a step of the simulator. -/
def bareActs : G.Bare → ℕ
  | .aside .. => 1
  | _ => 6

/-- The same with the call on the side of honest parties. -/
def callActs : G.Call → ℕ
  | .aside .. => 1
  | _ => 7

section Calls
variable {o : G.Adv → Bool} {k : ℕ} (h₀ : ∀ z, (∀ x, z ≠ .name x) → o (.hash z) = false)
  (h₁ : ∀ c, (∀ z, c ≠ .hash z) → (o c).toNat ≤ k)

include h₁ in
theorem act_calls {c : G.Adv} (hc : ∀ z, c ≠ .hash z) : (call c : G.Acts _).Calls o k := (Prog.Calls.call c).mono (h₁ c hc)

include h₀ in
theorem hash_free (z : G.Hash) (hz : ∀ x, z ≠ .name x) : (call (Adv.hash z) : G.Acts _).Calls o 0 := .call_zero (h₀ z hz) 0

include h₁

theorem fails_acts (s : G.Sim) (i : G.H) (n : ℕ) : (fails s i n).Calls o k := .map (act_calls h₁ nofun)

theorem follows_acts (P : G.Program) (v : G.View) (T : G.Track) : (follows P v T).Calls o (2 * k) := by
  unfold follows
  dsimp only
  simp only [pure_bind]
  have last {c : Prop} [Decidable c] {f : Unit → G.Track} {T : G.Track} {e : G.Replies} :
      (if c then call (Adv.name v.rid e) >>= fun x => pure (f x) else pure T : G.Acts _).Calls o k :=
    .ite (.bind (b := 0) (act_calls h₁ nofun) fun _ => trivial) trivial
  refine .ite (.bind_le (b := k) (act_calls h₁ nofun) (fun _ => free_seq (.sample _ _) fun _ => last) (by omega)) (last.mono (b := 2 * k) (by omega))

theorem spoils_acts (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (spoils M P t rid T).Calls o k := by
  unfold spoils
  refine .ite (.bind (b := 0) (act_calls h₁ nofun) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [.map (.sample _ _), trivial]

include h₀

theorem sends_acts (X : G.Profile) (M : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    (sends X M s j n L T).Calls o (3 * k) := by
  unfold sends
  dsimp only
  refine .ite (.ite (.bind (a := 3 * k) (b := 0) ?_ fun _ => trivial) trivial)
    (.bind_le (b := k) (act_calls h₁ nofun) (fun _ => .bind (b := 0) (act_calls h₁ nofun) fun _ _ => trivial) (by omega))
  unfold sendsRound
  refine .bind_le (b := k + k) (act_calls h₁ nofun) (fun las => .bind (act_calls h₁ nofun) fun a => free_seq (.sample _ _) fun u =>
    free_seq (.sample _ _) fun u' => .bind (b := 0) (act_calls h₁ nofun) fun b => ?_) (by omega)
  exact free_seq (grow_free (hash_free h₀) _ _ (fun _ _ => .ite (.pure _ _) (.sample _ _)) _) fun _ => trivial

theorem simulator_acts (X : G.Profile) (M : G.Program → G.Matching) (c : G.Bare) (s : G.Sim) :
    (Setting.simulator X M c s).Calls o (bareActs c * k) := by
  cases c with
  | fix t => exact .map ((act_calls h₁ (c := .fix _) nofun).mono (by dsimp only [bareActs]; omega))
  | started i n x rid =>
    simp only [Setting.simulator, bareActs]
    split
    exacts [trivial, fun _ => trivial]
  | join i n y =>
    simp only [Setting.simulator, bareActs]
    split
    · split
      exacts [.ite (.bind_le (act_calls h₁ nofun) (fun _ => sends_acts h₀ h₁ ..) (by omega))
        (.map ((fails_acts h₁ ..).mono (by omega))), trivial]
    · trivial
  | reply i n e =>
    simp only [Setting.simulator, bareActs]
    split
    · split
      · refine .ite (free_seq (advance_free (hash_free h₀) ..) fun a => ?_) (.map ((fails_acts h₁ ..).mono (by omega)))
        cases a
        · exact .map ((fails_acts h₁ ..).mono (by omega))
        · exact .ite (.bind_le ((follows_acts h₁ ..).bind fun _ => spoils_acts h₁ ..) (fun _ => sends_acts h₀ h₁ ..) (by omega))
            ((sends_acts h₀ h₁ ..).mono (by omega))
      · trivial
    · trivial
  | aside i n p y =>
    simp only [Setting.simulator, bareActs]
    split
    exacts [.ite trivial (.map ((fails_acts h₁ ..).mono (by omega))), trivial]
  | verdict i n y =>
    simp only [Setting.simulator, bareActs]
    split
    · split
      exacts [.bind_le (b := k) (act_calls h₁ nofun) (fun _ =>
        .ite (.bind (b := 0) (act_calls h₁ nofun) fun _ => trivial) (.map (fails_acts h₁ ..))) (by omega), trivial]
    · trivial
end Calls

/-- The same for the answer of the ideal world to a call other than a call of the hash. -/
theorem front_acts {o : G.Both → Bool} {k : ℕ} (h₀ : ∀ z, (∀ x, z ≠ .name x) → o (.inr (.hash z)) = false)
    (h₁ : ∀ c, (∀ z, c ≠ .inr (.hash z)) → (o c).toNat ≤ k) (X : G.Profile) (M : G.Program → G.Matching) {c : G.Call}
    (hc : ∀ z, c ≠ .hash z) (s : G.Sim) : (front X M c s).Calls o (callActs c * k) := by
  have side (b : G.Bare) : (acts (Setting.simulator X M b s)).Calls o (bareActs b * k) :=
    (Prog.Calls.via (o := fun c => o (.inr c)) (k := 1) (fun c => by rw [one_mul]; exact .call (Sum.inr c))
      (simulator_acts h₀ (fun c e => h₁ _ fun z a => e z (Sum.inr.inj a)) X M b s)).mono (one_mul _).le
  have one (u : G.User) : (call (Sum.inl u) : Prog G.Both (Both.Ans G) _).Calls o k := (Prog.Calls.call _).mono (h₁ _ nofun)
  cases c with
  | hash z => exact absurd rfl (hc z)
  | fix t => exact (side (.fix t)).mono (by dsimp only [callActs, bareActs]; omega)
  | start i x priv =>
    refine .bind_le (b := 6 * k) (one _) (fun a => ?_) (by dsimp only [callActs, bareActs]; omega)
    rcases a with _ | ⟨rid, n⟩
    exacts [trivial, .map (side (.started ..))]
  | join i n y entry => exact .bind_le (one _) (fun _ => side (.join ..)) (by dsimp only [callActs, bareActs]; omega)
  | reply i n e entry => exact .bind_le (one _) (fun _ => side (.reply ..)) (by dsimp only [callActs, bareActs]; omega)
  | aside i n p y => exact side (.aside ..)
  | verdict i n y => exact (side (.verdict ..)).mono (by dsimp only [callActs, bareActs]; omega)
  | _ => exact .map ((one _).mono (by dsimp only [callActs, bareActs]; omega))

/-! ## Draws -/

theorem fails_draws (s : G.Sim) (i : G.H) (n m : ℕ) : Draws (fails s i n) m := draws_map (draws_call _) _

theorem follows_draws (P : G.Program) (v : G.View) (T : G.Track) : Draws (follows P v T) 1 := by
  unfold follows
  dsimp only
  simp only [pure_bind]
  have last {c : Prop} [Decidable c] {f : Unit → G.Track} {T : G.Track} {e : G.Replies} {n : ℕ} :
      Draws (if c then call (Adv.name v.rid e) >>= fun x => pure (f x) else pure T : G.Acts _) n :=
    draws_ite (fun _ => draws_seq (draws_call _) fun _ => trivial) fun _ => trivial
  exact draws_ite (fun _ => draws_seq (draws_call _) fun _ => draws_bind (n := 0) (draws_sample _) fun _ => last) fun _ => last

theorem spoils_draws (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : Draws (spoils M P t rid T) 1 := by
  unfold spoils
  refine draws_ite (fun _ => draws_seq (draws_call _) fun a => ?_) fun _ => trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [draws_map (draws_sample _) _, trivial]

theorem sends_draws (X : G.Profile) (M : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) {d : ℕ}
    (h : j ∈ L.req.prog.dealers → parts (L.req.prog.layers j) ≤ d) : Draws (sends X M s j n L T) (2 + d) := by
  unfold sends
  dsimp only
  refine draws_ite (fun _ => draws_ite (fun _ => draws_bind (m := 2 + d) (n := 0) ?_ fun _ => trivial) fun _ => trivial) fun _ =>
    draws_seq (draws_call _) fun _ => draws_seq (draws_call _) fun _ =>
      draws_mono (draws_bind (n := 0) (draws_sample _) fun _ => trivial) (by omega)
  unfold sendsRound
  refine draws_seq (draws_call _) fun las => draws_seq (draws_call _) fun a =>
    draws_mono (draws_bind (n := 1 + d) (draws_sample _) fun u => draws_bind (draws_sample _) fun u' =>
      draws_seq (draws_call _) fun b => ?_) (by omega)
  refine draws_bind (n := 0) (draws_mono (grow_draws (fun z => draws_call (Adv.hash z)) _ _ (k := 1)
    (fun _ _ => draws_ite (fun _ => draws_pure _) fun _ => draws_sample _) _) ?_) fun _ => trivial
  split_ifs with e
  exacts [(mul_one _).trans_le (h e.2), by omega]

theorem fewActs : FewActs := fun G _ X M c s => by
  refine ⟨?_, fun deep => ?_⟩
  · by_cases hc : ∃ z, c = .hash z
    · obtain ⟨z, rfl⟩ := hc
      exact .map (.call_zero rfl _)
    refine (front_acts (k := 1) (fun _ _ => rfl) (fun _ _ => Bool.toNat_le _) X M (fun z e => hc ⟨z, e⟩) s).mono ?_
    unfold callActs
    split <;> omega
  have side {α : Type} {p : G.Acts α} {n : ℕ} (h : Draws p n) : Draws (acts p) n := draws_via h fun _ => draws_call _
  cases c with
  | fix t => exact side (draws_map (draws_call _) _)
  | start i x priv =>
    refine draws_seq (draws_call _) fun a => ?_
    rcases a with _ | ⟨rid, n⟩
    · trivial
    refine draws_map (side ?_) _
    simp only [Setting.simulator]
    split
    exacts [trivial, draws_mono (draws_bind (n := 0) (draws_sample _) fun _ => trivial) (by omega)]
  | join i n y entry =>
    refine draws_seq (draws_call _) fun _ => side ?_
    simp only [Setting.simulator]
    split
    · next L e =>
      split
      · exact draws_ite (fun _ => draws_seq (draws_call _) fun _ => draws_mono
          (sends_draws X _ s i n L _ fun a => Proof.parts_mono (deep i n L (.inl e) i a)) (by omega)) fun _ => draws_map (fails_draws _ _ _ _) _
      · trivial
    · trivial
  | reply i n e entry =>
    refine draws_seq (draws_call _) fun _ => side ?_
    simp only [Setting.simulator]
    split
    · next L e' =>
      split
      · refine draws_ite (fun _ => draws_seq (advance_draws (fun z => draws_call (Adv.hash z)) ..) fun a => ?_) fun _ => draws_map (fails_draws _ _ _ _) _
        have snd (v T) := sends_draws X (M L.req.prog) s i n { L with view := v } T
          fun a => Proof.parts_mono (deep i n L (.inr e') i a)
        cases a
        · exact draws_map (fails_draws _ _ _ _) _
        · exact draws_ite (fun _ => draws_mono (draws_bind (draws_bind (follows_draws ..) fun _ => spoils_draws ..) fun _ => snd ..)
            (by omega)) fun _ => draws_mono (snd ..) (by omega)
      · trivial
    · trivial
  | aside i n p y =>
    refine side ?_
    simp only [Setting.simulator]
    split
    exacts [draws_ite (fun _ => trivial) fun _ => draws_map (fails_draws _ _ _ _) _, trivial]
  | verdict i n y =>
    refine side ?_
    simp only [Setting.simulator]
    split
    · split
      exacts [draws_seq (draws_call _) fun _ =>
        draws_ite (fun _ => draws_seq (draws_call _) fun _ => trivial) fun _ => draws_map (fails_draws _ _ _ _) _, trivial]
    · trivial
  | _ => exact draws_map (draws_call _) _

end SeedEngine.Specified.Proof
