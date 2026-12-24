import SeedEngine.Statement.Agree
import SeedEngine.Proof.Game.ToIdealParsed
/-! Steps of the simulator that name no streams and no pass, and the views of its copies beside the strings of the trace. -/
noncomputable section
namespace SeedEngine.Proof.Agreed
open Common Finset Function Classical Setting Proof.Game
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {α : Type}

/-! ## Quiet steps -/

/-- Calls that name streams or a pass. -/
def fixes : G.Adv → Bool
  | .fix _ | .judge _ _ (some _) => true
  | _ => false

section
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)} (ha : ∀ z, (ask z).Calls o 0)
include ha

theorem grow_free (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls o 0) :
    ∀ n, (grow ask g j part n).Calls o 0
  | 0 => trivial
  | n + 1 => .bind (b := 0) (grow_free g j hp n) fun _ => .bind (b := 0) (hp _ _) fun _ => .bind (b := 0) (ha _) fun _ => trivial

theorem trees_free (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l : List G.H, (trees ask P g m l).Calls o 0
  | [] => trivial
  | j :: l => .bind (b := 0) (grow_free ha g j (fun _ _ => .pure _ _) _) fun _ => .bind (b := 0) (trees_free P g m l) fun _ => trivial

theorem advance_free (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) : (advance ask X P j v sent e).Calls o 0 := by
  unfold advance
  dsimp only
  split
  · trivial
  · refine .ite trivial (.bind (b := 0) (ha _) fun a => ?_)
    refine .ite (.bind (b := 0) (.map (ha _)) fun _ => ?_)
      (.ite (.bind (b := 0) (.map (ha _)) fun _ => ?_) (.bind (b := 0) (.pure _ 0) fun _ => ?_))
    all_goals exact .ite (.bind (b := 0) (trees_free ha ..) fun _ => trivial) trivial
end

theorem hash_free (z : G.Hash) : (call (Adv.hash z) : G.Acts _).Calls fixes 0 := .call_zero rfl 0

theorem free_seq {β : Type} {p : G.Acts α} {f : α → G.Acts β} (hp : p.Calls fixes 0) (hf : ∀ a, (f a).Calls fixes 0) :
    (p >>= f).Calls fixes 0 := hp.bind hf

theorem fails_free (s : G.Sim) (i : G.H) (n : ℕ) : (fails s i n).Calls fixes 0 := .map (.call_zero rfl 0)

theorem follows_free (P : G.Program) (v : G.View) (T : G.Track) : (follows P v T).Calls fixes 0 := by
  unfold follows
  dsimp only
  split_ifs
  all_goals first
    | exact And.intro le_rfl fun _ _ => And.intro le_rfl fun _ => trivial
    | exact And.intro le_rfl fun _ _ => trivial
    | exact And.intro le_rfl fun _ => trivial
    | trivial

theorem spoils_free (N : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : (spoils N P t rid T).Calls fixes 0 := by
  unfold spoils
  refine .ite (.bind (b := 0) (.call_zero rfl 0) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [.map (.sample _ _), trivial]

theorem sends_free (N : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) : (sends X N s j n L T).Calls fixes 0 := by
  unfold sends
  dsimp only
  refine .ite (.ite (.bind (b := 0) ?_ fun _ => trivial) trivial) (And.intro le_rfl fun _ => And.intro le_rfl fun _ _ => trivial)
  unfold sendsRound
  refine free_seq (.call_zero rfl 0) fun las => free_seq (.call_zero rfl 0) fun a => free_seq (.sample _ _) fun u =>
    free_seq (.sample _ _) fun u' => free_seq (.call_zero rfl 0) fun b => ?_
  exact free_seq (grow_free hash_free _ _ (fun _ _ => .ite (.pure _ _) (.sample _ _)) _) fun _ => trivial

theorem simulator_free (c : G.Bare) (hc : ∀ k, c ≠ .fix k) (hv : ∀ i n y, c ≠ .verdict i n y) (s : G.Sim) : (simulator X M c s).Calls fixes 0 := by
  cases c with
  | fix k => exact absurd rfl (hc k)
  | started i n x rid =>
    simp only [simulator]
    split
    exacts [trivial, fun _ => trivial]
  | join i n y =>
    simp only [simulator]
    split
    · split
      exacts [.ite (.bind (b := 0) (.call_zero rfl 0) fun _ => sends_free ..) (.map (fails_free ..)), trivial]
    · trivial
  | reply i n e =>
    simp only [simulator]
    split
    · split
      · refine .ite (.bind (b := 0) (advance_free hash_free ..) fun a => ?_) (.map (fails_free ..))
        cases a with
        | none => exact .map (fails_free ..)
        | some v =>
          exact .ite (.bind (b := 0) (.bind (b := 0) (follows_free ..) fun _ => spoils_free ..) fun _ => sends_free ..)
            (.bind (b := 0) (.pure _ 0) fun _ => sends_free ..)
      · trivial
    · trivial
  | aside i n p y =>
    simp only [simulator]
    split
    exacts [.ite trivial (.map (fails_free ..)), trivial]
  | verdict i n y => exact absurd rfl (hv i n y)

/-- These calls, and calls of honest parties other than an entry. -/
def loud : Ext G → Bool
  | .inl (.inr c) => fixes c
  | .inl (.inl (.give ..)) => false
  | .inl (.inl _) => true
  | .inr _ => false

theorem plain_quiet {p : G.Acts α} (h : p.Calls fixes 0) : (plain p).Calls loud 0 :=
  Prog.Calls.via (k := 1) (g := adv) (fun c => by rw [one_mul]; exact .call _) h

theorem quiet_seq {β : Type} {p : Plays G α} {f : α → Plays G β} (hp : p.Calls loud 0) (hf : ∀ a, (f a).Calls loud 0) :
    (p >>= f).Calls loud 0 := hp.bind hf

theorem hash_quiet (z : G.Hash) : (adv (.hash z)).Calls loud 0 := .call_zero rfl 0

theorem follows_quiet (P : G.Program) (v : G.View) (T : G.Track) : (follows₀ P v T).Calls loud 0 := by
  unfold follows₀
  dsimp only
  split_ifs
  all_goals first
    | exact And.intro le_rfl fun _ => And.intro le_rfl fun _ => And.intro le_rfl fun _ => trivial
    | exact And.intro le_rfl fun _ => And.intro le_rfl fun _ => trivial
    | exact And.intro le_rfl fun _ => trivial
    | trivial

theorem spoils_quiet (N : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (spoils₀ N P t rid T).Calls loud 0 := by
  unfold spoils₀
  refine .ite (quiet_seq (.call_zero rfl 0) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [.map (.call_zero rfl 0), trivial]

theorem sends_quiet (N : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    (sends₀ X N s j n L T).Calls loud 0 := by
  unfold sends₀
  refine .ite (quiet_seq ?_ fun _ => trivial) (plain_quiet (sends_free ..))
  unfold sendsRound₀
  refine quiet_seq (.call_zero rfl 0) fun las => quiet_seq (.call_zero rfl 0) fun a => quiet_seq (.call_zero rfl 0) fun u =>
    quiet_seq (.sample _ _) fun u' => quiet_seq (.call_zero rfl 0) fun b => ?_
  exact quiet_seq (grow_free hash_quiet _ _ (fun _ _ => .ite (.pure _ _) (.map (.call_zero rfl 0))) _) fun _ => trivial

theorem join_quiet (i n y f) (s : G.Sim) : (front₀ X M (.join i n y f) s).Calls loud 0 := by
  refine quiet_seq (.call_zero rfl 0) fun _ => ?_
  simp only [simulator₀]
  split
  · split
    exacts [.ite (quiet_seq (.call_zero rfl 0) fun _ => sends_quiet ..) (.map (plain_quiet (fails_free ..))), trivial]
  · trivial

theorem reply_quiet (i n e y) (s : G.Sim) : (front₀ X M (.reply i n e y) s).Calls loud 0 := by
  refine quiet_seq (.call_zero rfl 0) fun _ => ?_
  simp only [simulator₀]
  split
  · split
    · refine .ite (quiet_seq (advance_free hash_quiet ..) fun a => ?_) (.map (plain_quiet (fails_free ..)))
      cases a with
      | none => exact .map (plain_quiet (fails_free ..))
      | some v =>
        exact .ite (quiet_seq (quiet_seq (follows_quiet ..) fun _ => spoils_quiet ..) fun _ => sends_quiet ..)
          (quiet_seq (.pure _ 0) fun _ => sends_quiet ..)
    · trivial
  · trivial

/-! ## Views and strings -/

theorem _root_.SeedEngine.Proof.Game.Ends.mono {Q : Type} {R : Q → Type} {P P' : α → Prop} {c : Prog Q R α}
    (h : Common.Leaves P c) (k : ∀ a, P a → P' a) : Common.Leaves P' c := by
  induction c with
  | ret a => exact k a h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun r => ih r (h r)

/-- The view holds the replies in the strings `w`. -/
def Wrote (X : G.Profile) (P : G.Program) (v : G.View) (w : List G.Str) : Prop :=
  w.length = v.len ∧ ∀ r, 1 ≤ r → r ≤ v.len → ∃ e m, w[r - 1]? = some e ∧ X.read P r e = some m ∧ (v.seen.step r).e = P.keep r m

theorem Wrote.replies {P : G.Program} {v : G.View} {w : List G.Str} (h : Wrote X P v w)
    (fit : ∀ p, P.Fitted p ∧ P.round p ≤ v.len) : P.replies v.seen = P.written X w := by
  funext p
  unfold Program.replies Program.reply Program.written
  by_cases z : P.round p = 0
  · have : P.when (.prog p) = 0 := by simp only [Program.when]; split <;> simp [z]
    rw [this, z]
    cases w[0 - 1]?.bind (X.read P 0) with
    | none => rfl
    | some m => exact (if_neg fun c => c.2.1 rfl).symm
  · have : P.when (.prog p) = P.round p := by
      have := (fit p).1
      simp only [Program.when]
      split
      · next e => exact absurd (by simpa only [Program.Fitted, e] using this) z
      · rfl
    obtain ⟨e, m, a, b, c⟩ := h.2 _ (Nat.one_le_iff_ne_zero.2 z) (fit p).2
    rw [this, c, a, Option.bind_some, b]
    rfl

theorem advance_wrote {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) {P : G.Program} (j : G.H)
    {v : G.View} {w : List G.Str} (h : Wrote X P v w) (sent : G.Msg) (e : G.Str) :
    Common.Leaves (fun r => ∀ v', r = some v' → Wrote X P v' (w ++ [e])) (advance ask X P j v sent e) := by
  have key : ∀ m, X.read P (v.len + 1) e = some m → ∀ a o z g,
      Wrote X P ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, a, o, z⟩, g)]⟩ (w ++ [e]) := fun m rd a o z g => by
    have len : w.length = v.steps.length := h.1
    refine ⟨by simp [View.len, len], fun r r1 r2 => ?_⟩
    replace r2 : r ≤ v.len + 1 := by simpa [View.len] using r2
    rcases r2.eq_or_lt with rfl | lt
    · exact ⟨e, m, by simp [View.len, ← len], rd, by simp [Seen.step, View.seen, View.len]⟩
    · obtain ⟨e', m', a1, a2, a3⟩ := h.2 r r1 (by omega)
      have lt' : r - 1 < v.steps.length := by unfold View.len at lt; omega
      refine ⟨e', m', by rwa [List.getElem?_append_left (len ▸ lt')], a2, Eq.trans ?_ a3⟩
      simp only [Seen.step, View.seen, List.map_append]
      rw [List.getElem?_append_left (by simpa using lt')]
  unfold advance
  dsimp only
  split
  · exact nofun
  · next m rd =>
    split_ifs
    · exact nofun
    all_goals
      refine Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ v' k => ?_
      split_ifs at k
      cases k
      exact key m rd ..

/-- The copy of a run beside the strings that the run took. -/
def Copies (X : G.Profile) (w : List G.Str) : G.Mirror → Prop
  | .unused => w = []
  | .joining L | .live L => Wrote X L.req.prog L.view w
  | .over => True

/-- All copies. -/
def Views (X : G.Profile) (s : G.Sim) (took : G.H → ℕ → List G.Str) : Prop := ∀ i n, Copies X (took i n) (s.runs i n)

variable {s s' : G.Sim} {took took' : G.H → ℕ → List G.Str}

theorem Views.put (h : Views X s took) {i n b} (e : s'.runs = put s.runs i n b) (hb : Copies X (took' i n) b)
    (off : ∀ j m, ¬ (j = i ∧ m = n) → took' j m = took j m) : Views X s' took' := fun j m => by
  rw [e]
  by_cases c : j = i ∧ m = n
  · obtain ⟨rfl, rfl⟩ := c
    simpa [Setting.put] using hb
  · have : Setting.put s.runs i n b j m = s.runs j m := by
      unfold Setting.put
      by_cases d : j = i
      · subst d; rw [update_self, update_of_ne fun k => c ⟨rfl, k⟩]
      · rw [update_of_ne d]
    rw [this, off j m c]
    exact h j m

/-- After a send the run is live on the same view. -/
theorem sends_live (N : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) : Common.Leaves
    (fun r => r.1 ≠ .stop ∧ ∃ u, r.2.runs = put s.runs j n (.live { L with sent := u })) (sends₀ X N s j n L T) := by
  unfold sends₀
  split
  · exact Ends.seq _ fun _ => Ends.pure ⟨nofun, _, rfl⟩
  · refine Ends.via ?_ _
    unfold sends
    dsimp only
    split
    · split
      · exact Ends.seq _ fun _ => Ends.pure ⟨nofun, _, rfl⟩
      · exact Ends.pure ⟨nofun, _, rfl⟩
    · exact Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.pure ⟨nofun, L.sent, rfl⟩

theorem fails_views (h : Views X s took) (i n) : Common.Leaves (fun r => Views X r took) (fails s i n) :=
  Ends.map _ fun _ => h.put rfl trivial fun _ _ _ => rfl

theorem join_views (h : Views X s took) (i n y f) : Common.Leaves (fun r => Views X r.2 took) (front₀ X M (.join i n y f) s) := by
  refine Ends.seq _ fun _ => ?_
  rw [simulator₀]
  split
  · next L hL =>
    split
    · split
      · refine Ends.seq _ fun _ => Ends.mono (sends_live ..) fun r ⟨_, u, e⟩ => h.put e ?_ fun _ _ _ => rfl
        have := h i n
        rwa [hL] at this
      · exact Ends.map' (Ends.via (fails_views h i n) _) fun _ k => k
    · exact h
  · exact h

theorem reply_views {t : G.Trace} (h : Views X s t.taken) (i n e y) : Common.Leaves
    (fun r => Views X r.2 (Trace.taken (⟨.reply i n e y, r.1⟩ :: t)) ∧ (r.1 ≠ .stop → ∃ L, s.runs i n = .live L))
    (front₀ X M (.reply i n e y) s) := by
  have stop : Trace.taken (⟨.reply i n e y, .stop⟩ :: t) = t.taken := by funext j m; simp [Trace.taken]
  have fail : Common.Leaves (fun r : G.Sent × G.Sim => Views X r.2 (Trace.taken (⟨.reply i n e y, r.1⟩ :: t)) ∧
      (r.1 ≠ .stop → ∃ L, s.runs i n = .live L)) ((Sent.stop, ·) <$> plain (fails s i n)) :=
    Ends.map' (Ends.via (fails_views h i n) _) fun _ k => ⟨stop ▸ k, fun c => absurd rfl c⟩
  refine Ends.seq _ fun _ => ?_
  rw [simulator₀]
  split
  · next L hL =>
    have w : Wrote X L.req.prog L.view (t.taken i n) := by have := h i n; rwa [hL] at this
    split
    · split
      · refine Ends.bind (advance_wrote _ i w ..) fun o ho => ?_
        cases o with
        | none => exact fail
        | some v =>
          have key (T : G.Track) := Ends.mono (sends_live (X := X) (M L.req.prog) s i n { L with view := v } T)
            (P' := fun r => Views X r.2 (Trace.taken (⟨.reply i n e y, r.1⟩ :: t)) ∧ (r.1 ≠ .stop → ∃ L, s.runs i n = .live L))
            fun r ⟨ne, u, k⟩ => ⟨h.put k (by simpa [Trace.taken, ne, Copies] using ho v rfl)
              fun j m c => by simp [Trace.taken, show ¬ (i = j ∧ n = m ∧ r.1 ≠ .stop) from fun d => c ⟨d.1.symm, d.2.1.symm⟩],
              fun _ => ⟨L, hL⟩⟩
          dsimp only
          split <;> exact Ends.seq _ key
      · exact fail
    · exact ⟨stop ▸ h, fun c => absurd rfl c⟩
  · exact ⟨stop ▸ h, fun c => absurd rfl c⟩

theorem aside_views (h : Views X s took) (i n p y) :
    Common.Leaves (fun r => Views X r.2 took) (simulator X M (.aside i n p y) s) := by
  rw [simulator]
  split
  · next L hL =>
    split
    · refine Ends.pure (h.put rfl ?_ fun _ _ _ => rfl)
      have := h i n
      rwa [hL] at this
    · exact Ends.map' (fails_views h i n) fun _ k => k
  · exact h

theorem started_views (h : Views X s took) {i n} (e : s.runs i n = .unused) (x rid) :
    Common.Leaves (fun r => Views X r.2 took) (simulator X M (.started i n x rid) s) := by
  rw [simulator]
  split
  · exact h
  · refine Ends.seq _ fun _ => Ends.pure (h.put rfl ?_ fun _ _ _ => rfl)
    have := h i n
    rw [e] at this
    rw [show took i n = [] from this]
    exact ⟨rfl, fun r a b => absurd (a.trans b) (by simp [View.len])⟩

end SeedEngine.Proof.Agreed
