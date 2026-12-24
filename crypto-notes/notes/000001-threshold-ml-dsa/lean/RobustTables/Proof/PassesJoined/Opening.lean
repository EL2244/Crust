import RobustTables.Proof.PassesJoined.OpeningSteps

/-! # From the offer to the reveal only cheaters fall silent or are named -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
namespace Unrolling
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {Z : J.Cheats C} {u u' : Sim J C}
  {n : Name} {x : Bytes} {D : Set Name} {N : J.Net Z.σ} {K : Finset Name} {v : J.R.Sight} {said : List (J.R.Sight × (p.Party → J.R.Msg))}

/-- The messages of one sender. -/
abbrev mine (said : List (J.R.Sight × (p.Party → J.R.Msg))) (j : p.Party) : List (J.R.Sight × J.R.Msg) := said.map fun y => (y.1, y.2 j)
variable (n K) in
/-- The clerk has formed each reply so far from the messages on the view before it. -/
structure Shaped (v : J.R.Sight) (said : List (J.R.Sight × (p.Party → J.R.Msg))) : Prop where
  length : said.length = v.said.length
  replies : ∀ i (h : i < said.length) (h' : i < v.said.length), said[i].1.name = v.name ∧ said[i].1.said = v.said.take i ∧ v.said[i].1 = replyTo n K said[i].1 said[i].2
  lengths : said.map (·.1.said.length) = List.range said.length
  first : v.said ≠ [] → v.first.2 = K
theorem Shaped.next (h : Shaped n K v said) (c : Links J C) (m) : Shaped n K (after c v (replyTo n K v m)) (said ++ [(v, m)]) := by
  have len := h.length
  refine ⟨by simp [after, len], fun i a b => ?_, by simp [List.range_succ, h.lengths, len], fun _ => ?_⟩
  · by_cases lt : i < said.length
    · obtain ⟨r₁, r₂, r₃⟩ := h.replies i lt (len ▸ lt)
      simp only [after, List.getElem_append_left lt, List.getElem_append_left (len ▸ lt : i < v.said.length), List.take_append_of_le_length (len ▸ lt.le : i ≤ v.said.length)]
      exact ⟨r₁, r₂, r₃⟩
    · obtain rfl : i = said.length := by simp at a; omega
      simp only [after, List.getElem_concat_length rfl, List.getElem_concat_length len]
      exact ⟨trivial, by rw [len, List.take_left], trivial⟩
  · by_cases e : v.said = []
    · simp [after, Course.Sight.first, e, replyTo]
    · rw [← h.first e]
      obtain ⟨a, l, q⟩ := List.exists_cons_of_ne_nil e
      simp [after, Course.Sight.first, q]
variable (g n K D) in
/-- The end of this part of the run. -/
def Ended (r : (Event p ⊕ J.Dossier C) × J.Net Z.σ) (u' : Sim J C) : Prop :=
  u'.Bad ∨ Fresh (insert n D) u' ∧ r.1.elim (fun e => e.all.Nonempty ∧ e.all ⊆ X.crew n ∩ C) fun y => AtList (mid g).links n K y u'
theorem ended_of {r : (Event p ⊕ J.Dossier C) × J.Net Z.σ} {P : Prop} (h : u'.Bad ∨ (Fresh (insert n D) u' ∧ ∃ y, r.1 = .inl y ∧ y.all.Nonempty ∧ y.all ⊆ X.crew n ∩ C) ∨ P)
    (k : P → Ended g n D K r u') : Ended g n D K r u' := by
  rcases h with bad | ⟨f, y, e, q⟩ | h
  exacts [.inl bad, .inr ⟨f, by rw [e]; exact q⟩, k h]
/-- Root and reveal. -/
theorem reveals_end (k : Kit J C U ε) (b : Base U w key g n x D N u) (sh : Shaped n K v said) (full : v.said.length = Course.Sight.rounds J.R n) {h : p.Party → J.R.Dg}
    (held : ∀ j ∈ X.crew n \ C, Holds n j v .committed (mine said j) none u ∧
      ∃ E, Seated n j v none E u ∧ h j = (mid g).links (.inr (.commit v.last j E.1 E.2))) {r} (e : Acts U w Q key g (reveals Z n v said h N) u r u') : Ended g n D K r u' := by
  obtain ⟨ρ, u₁, h₁, e⟩ := path_bind.1 e
  rcases b.chain k (z := .inr _) nofun h₁ with bad | ⟨hρ, b₁, s₁⟩
  · exact .inl (k.stays e bad)
  refine ended_of (round k (W := fun a => .reveal n ρ a) (t := fun _ r => r) (fun _ => (id_map _).symm)
    (pre := fun j u => Holds n j v .committed (mine said j) none u ∧ ∃ E, Seated n j v none E u ∧ h j = (mid g).links (.inr (.commit v.last j E.1 E.2)))
    (post := fun j E u => Holds n j v .committed (mine said j) (some (E.1 ())) u ∧ Seated n j v (some ρ) E u ∧
      h j = (mid g).links (.inr (.commit v.last j E.1 E.2)))
    (fun l _ _ s => ⟨fun ⟨a, E, c, d⟩ => ⟨a.same s, E, c.same s, d⟩, fun _ ⟨a, c, d⟩ => ⟨a.same s, c.same s, d⟩⟩)
    (fun j hj _ _ _ b ⟨a, E, c, d⟩ q => (b.root k hj a c q).imp_right fun ⟨b', ⟨e₁, e₂, e₃⟩, s⟩ => ⟨b', ⟨E, e₁, e₂, e₃, d⟩, s⟩) b₁
    (fun j hj => let ⟨a, E, c, d⟩ := held j hj; ⟨a.same (s₁ j), E, c.same (s₁ j), d⟩) e) ?_
  rintro ⟨E, N₂, u₂, b₂, post, e⟩
  obtain ⟨d, u₃, h₃, rfl, rfl⟩ := path_bind.1 e
  rcases b₂.chains k (f := fun l => .commit v.last l (E l).1 (E l).2) h₃ with bad | ⟨hd, b₃, s₃⟩
  · exact .inl bad
  refine .inr ⟨b₃.fresh, ?_⟩
  dsimp only
  split_ifs with c
  · obtain ⟨l, hl, c⟩ := c
    refine ⟨⟨l, by simpa [Event.all, hl] using c⟩, fun j hj => ?_⟩
    simp only [Event.all, union_empty, mem_filter] at hj
    by_contra q
    exact hj.2 ((hd j).trans (post j (mem_sdiff.2 ⟨hj.1, fun t => q (mem_inter.2 ⟨hj.1, t⟩)⟩)).2.2.symm)
  · have pos : v.said ≠ [] := fun q => by
      rw [q] at full
      unfold Course.Sight.rounds at full
      cases t : J.R.blocks n <;> simp [t] at full
    refine ⟨⟨⟨full, sh.length⟩, sh.replies⟩, by rw [sh.lengths, sh.length, full], sh.first pos, fun j hj => ?_⟩
    obtain ⟨a, s, -⟩ := post j hj
    obtain ⟨y, y₁, y₂, y₃⟩ := s.same (s₃ j)
    refine ⟨(a.same (s₃ j)).1, (a.same (s₃ j)).2, y, y₁, y₂.trans (congrArg some (hρ.trans ?_)), y₃⟩
    congr 3
    funext l
    split_ifs with t
    · exact congrArg some ((not_not.1 fun q => c ⟨l, t, q⟩).symm.trans (hd l))
    · rfl
/-- The replies. -/
theorem talks_end (k : Kit J C U ε) (hK : K ⊆ (X.attempts n).toFinset) (i : ℕ) {m : p.Party → J.R.Msg} (b : Base U w key g n x D N u) (sh : Shaped n K v said)
    (left : v.said.length + i + 1 = Course.Sight.rounds J.R n) (held : ∀ j ∈ X.crew n \ C, Holds n j v .talking (mine (said ++ [(v, m)]) j) none u) {r}
    (e : Acts U w Q key g (talks Z n K i v said m N) u r u') : Ended g n D K r u' := by
  induction i generalizing v said m N u with
  | zero =>
    rw [Acts, talks] at e
    obtain ⟨a, u₁, h₁, e⟩ := path_bind.1 e
    rcases b.chain k (z := .inl (.step ..)) nofun h₁ with bad | ⟨rfl, b₁, s₁⟩
    · exact .inl (k.stays e bad)
    have due := takes_reply hK (v := v) (by omega) m
    have sh' := sh.next (mid g).links m
    have full : (after (mid g).links v (replyTo n K v m)).said.length = Course.Sight.rounds J.R n := by simp [after]; omega
    refine ended_of (round k (W := fun a => .commit n _ a) (t := fun _ r => r) (fun _ => (id_map _).symm)
      (pre := fun j u => Holds n j v .talking (mine (said ++ [(v, m)]) j) none u)
      (post := fun j d u => Holds n j (after (mid g).links v (replyTo n K v m)) .committed (mine (said ++ [(v, m)]) j) none u ∧
        ∃ E, Seated n j (after (mid g).links v (replyTo n K v m)) none E u ∧ d = (mid g).links (.inr (.commit (after (mid g).links v (replyTo n K v m)).last j E.1 E.2)))
      (fun l _ _ s => ⟨(·.same s), fun _ ⟨a, E, c, d⟩ => ⟨a.same s, E, c.same s, d⟩⟩) (fun j hj u₂ a u₃ b₂ pre q => ?_) b₁ (fun j hj => (held j hj).same (s₁ j)) e) ?_
    · obtain ⟨y, q', rfl⟩ := path_map.1 q
      refine (b₂.reply k hj pre due q').imp_right ?_
      rintro ⟨b₃, s, ⟨lt, -⟩ | ⟨-, E, rfl, c, d⟩⟩
      · omega
      · exact ⟨b₃, ⟨_, rfl, c, E, d, rfl⟩, s⟩
    · rintro ⟨h, N₂, u₂, b₂, post, e⟩
      exact reveals_end k b₂ sh' full post e
  | succ i ih =>
    rw [Acts, talks] at e
    obtain ⟨a, u₁, h₁, e⟩ := path_bind.1 e
    rcases b.chain k (z := .inl (.step ..)) nofun h₁ with bad | ⟨rfl, b₁, s₁⟩
    · exact .inl (k.stays e bad)
    have due := takes_reply hK (v := v) (by omega) m
    have sh' := sh.next (mid g).links m
    have len : (after (mid g).links v (replyTo n K v m)).said.length = v.said.length + 1 := by simp [after]
    refine ended_of (round k (W := fun a => .say n _ a) (t := fun _ r => r) (fun _ => (id_map _).symm)
      (pre := fun j u => Holds n j v .talking (mine (said ++ [(v, m)]) j) none u)
      (post := fun j d u => Holds n j (after (mid g).links v (replyTo n K v m)) .talking
        ((mine (said ++ [(v, m)]) j) ++ [(after (mid g).links v (replyTo n K v m), d)]) none u)
      (fun l _ _ s => ⟨(·.same s), fun _ => (·.same s)⟩) (fun j hj u₂ a u₃ b₂ pre q => ?_) b₁ (fun j hj => (held j hj).same (s₁ j)) e) ?_
    · obtain ⟨y, q', rfl⟩ := path_map.1 q
      refine (b₂.reply k hj pre due q').imp_right ?_
      rintro ⟨b₃, s, ⟨-, d, rfl, c⟩ | ⟨ge, -⟩⟩
      · exact ⟨b₃, ⟨_, rfl, c⟩, s⟩
      · omega
    · rintro ⟨m', N₂, u₂, b₂, post, e⟩
      exact ih b₂ sh' (by omega) (fun j hj => by rw [mine, List.map_append]; exact post j hj) e
end Unrolling
open Unrolling

theorem opening_of (turn : OnTurn) (keeps : Keeps) (recorded : Recorded) (quietly : Quietly) (tells : Tells) (along : Along) : Opening := by
  intro p X J _ _ _ C U w Q ε key g fine ok Z n K x N N' D u u' r up filed fresh staged hK offer string runs e
  have k : Unrolling.Kit J C U ε := ⟨fine, ok, turn, keeps, recorded, quietly, tells, along⟩
  have b : Unrolling.Base U w key g n x D N u := ⟨up, filed, staged, fresh, offer, by rw [string]; nofun⟩
  let d : J.R.Dg := (mid g).links (.inl (.name (n, x)))
  refine ended_of (r := (r, N')) (round k (W := fun a => .say n none a) (t := fun _ r => r) (fun _ => (id_map _).symm) (pre := fun j u => u.track.runs j n = none)
    (post := fun j m u => Holds n j ⟨d, d, []⟩ .talking [(⟨d, d, []⟩, m)] none u) (fun l _ _ s => ⟨s.1.trans, fun _ => (·.same s)⟩)
    (fun j hj _ _ _ b pre q => b.start k hj pre q) b (fun j _ => runs j) e) ?_
  rintro ⟨m, N₁, u₁, b₁, post, e⟩
  obtain ⟨a, u₂, h₂, e⟩ := path_bind.1 e
  rcases b₁.chain k (z := .inl (.name (n, x))) (fun _ _ q => by cases q; rfl) h₂ with bad | ⟨rfl, b₂, s₂⟩
  · exact .inl (k.stays e bad)
  refine talks_end k hK _ b₂ ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim, rfl, fun q => (q rfl).elim⟩ ?_ (fun j hj => (post j hj).same (s₂ j)) e
  unfold Course.Sight.rounds
  cases J.R.blocks n <;> simp

end RobustTables.Passes.Onward
