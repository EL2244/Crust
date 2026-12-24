import ExactSeeds.Robust.Proof.Join.AccountsTools
/-! The joined game as a caller of accounts, against the honest steps and against their simulation. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup
open RobustTools (Extra Checks Accounting Veiling veil)
open Engine (cells Capped)
open SlotRuns.Proof (beside)
open SlotRuns.Proof.Hop (quiet_bind bind_quiet quiet_via)
open Robust.Proof.Acc (quiet_talk noteProof noteAnswer)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (μ : G.Streams)
abbrev Up (J : Setup Γ G) := Prog (J.Inner ⊕ J.accounts.Act) (Two J.Told Accounting.Act.Ans)
def inner (x : J.Inner) : Up J (J.Told x) := call (R := Two J.Told Accounting.Act.Ans) (.inl x)
def act (x : J.accounts.Act) : Up J x.Ans := call (R := Two J.Told Accounting.Act.Ans) (.inr x)
/-- The message of an account, by a call. -/
def proving (st : J.State) (j : G.H) (g : G.Dg) (S : G.accounts.Statement) : Up J (Option G.accounts.Talk) := do
  let z : J.Tables ← inner (.inl (.inr ()))
  act (.prove j g (pulled (st.party j).books S) (hands a s μ st z j g S))
/-- The state after an account. -/
def accounted (st : J.State) (j : G.H) (y : Option (Option G.accounts.Talk) × Notes (G := G)) : J.Answer × J.State :=
  (y.1.elim .refused .proved, st.put j { st.party j with notes := y.2 })
/-- The parties, with calls for accounts and answers. -/
def acting : (x : J.Calls) → J.State → Up J (J.Answers x × J.State)
  | .inr (.account j l), st => accounted st j <$> account (fun z => inner (.inr (.inr z))) (a, image a.2 s) (st.party j).books
      (st.party j).notes j l (proving a s μ st j)
  | .inr (.answer l y), st => if st.known ≠ none ∧ l ∉ G.corrupt ∧ y.Admitted then do
      let sm : G.Dg ← inner (.inr (.inr (.summary y)))
      if y.j ∈ G.corrupt ∨ (st.party y.j).notes.signed sm then do
        let z : J.Tables ← inner (.inl (.inr ()))
        (fun v => (.value v, st)) <$> act (.answer y.j sm l (marks a s μ st z y sm))
      else pure (.refused, st)
    else pure (.refused, st)
  | x, st => (Setup.host H a s μ (reads μ) x st).via inner
/-- The chain of an account. -/
def folds (r : ℕ) (g : G.Dg) (e : G.accounts.Part) : J.Code (G.Dg × G.accounts.Coins) := oracle' (.fold r g e)
variable {H a s μ} {st : J.State} {w : Low J}
theorem acting_plain {x : J.Calls} (q : ¬ Special x) : acting H a s μ x st = (Setup.host H a s μ (reads μ) x st).via inner := by
  rcases x with _ | x
  · rfl
  cases x <;> first | exact (q trivial).elim | rfl
theorem special {x : J.Calls} (q : Special x) : (∃ j l, x = .inr (.account j l)) ∨ ∃ l y, x = .inr (.answer l y) := by
  rcases x with _ | x
  · exact q.elim
  cases x <;> first | exact q.elim | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, _, rfl⟩

section Account
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {pk : Online.Key} {books : List J.Book} {n : Notes (G := G)} {j : G.H} {l : G.Items ℕ}
/-- The test before an account. -/
def Gives (pk : Online.Key) (books : List J.Book) (n : Notes (G := G)) (j : G.H) (l : G.Items ℕ) : Prop := n.trail ≠ [] ∧
  (∀ c, ∀ y ∈ l c, (mem (ρ := noRule) books n).Has pk.2 j c y) ∧ Capped ((mem (ρ := noRule) books n).claim pk.1.2 pk.2 j l)
theorem account_via (o : (z : J.Hash) → Prog Q R z.Ans) (pr) (k : (x : Q) → Prog Q' R' (R x)) :
    (account o pk books n j l pr).via k = account (fun z => (o z).via k) pk books n j l fun g S => (pr g S).via k := by
  simp only [account, via_ite, via_bind, via_pure]
  congr 2; funext g
  split
  · rfl
  · rw [via_bind]
    congr 1; funext t
    cases t
    exacts [rfl, via_bind ..]
theorem account_notes (o : (z : J.Hash) → Prog Q R z.Ans) (pr) :
    Leaves (fun y => ∃ p d, y.2 = { n with proved := p, signed := d }) (account o pk books n j l pr) := by
  have seq {α β : Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
    induction p with
    | ret a => exact h a
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ih
  unfold account
  dsimp only
  split_ifs
  · refine seq _ fun g => ?_
    split
    · exact ⟨_, _, rfl⟩
    · refine seq _ fun t => ?_
      cases t
      exacts [⟨_, _, rfl⟩, seq _ fun _ => ⟨_, _, rfl⟩]
  · exact ⟨_, _, rfl⟩
/-- The message of an account counts by its law after the call on the statement. -/
theorem account_law {σ σ' : Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → σ' → PMF (R' x × σ')} (f : σ → σ') (P : σ → Prop)
    {o : (z : J.Hash) → Prog Q R z.Ans} {o' : (z : J.Hash) → Prog Q' R' z.Ans} {pr pr'}
    (ho : ∀ z u, (lawWith h (o z) u).map (fun r => (r.1, f r.2)) = lawWith h' (o' z) (f u))
    (keep : ∀ z u, P u → ∀ r ∈ (lawWith h (o z) u).support, P r.2)
    (hp : Gives pk books n j l → ∀ g u, P u → (lawWith h (pr g ((mem (ρ := noRule) books n).claim pk.1.2 pk.2 j l)) u).map (fun r => (r.1, f r.2)) =
      lawWith h' (pr' g ((mem (ρ := noRule) books n).claim pk.1.2 pk.2 j l)) (f u)) {u : σ} (i : P u) :
    (lawWith h (account o pk books n j l pr) u).map (fun r => (r.1, f r.2)) = lawWith h' (account o' pk books n j l pr') (f u) := by
  refine ext_mean fun φ => ?_
  unfold account
  dsimp only
  split_ifs with c
  swap
  · simp only [mean_map, mean_lawWith_pure]
  simp only [mean_map, mean_lawWith_seq, ← ho]
  refine mean_congr _ fun r hr => ?_
  have k := hp c r.1 r.2 (keep (.claim ..) _ i r hr)
  rcases n.proved r.1 with _ | t
  swap
  · simp only [mean_lawWith_pure]
  simp only [mean_lawWith_seq, ← k, mean_map]
  refine mean_congr _ fun y _ => ?_
  rcases y with ⟨_ | t, v⟩
  · simp only [mean_lawWith_pure]
  · simp only [mean_lawWith_seq, ← ho, mean_map, mean_lawWith_pure]
theorem account_inv {σ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {P : σ → Prop} {o : (z : J.Hash) → Prog Q R z.Ans} {pr}
    (ho : ∀ z u, P u → ∀ r ∈ (lawWith h (o z) u).support, P r.2) (hp : ∀ g S u, P u → ∀ r ∈ (lawWith h (pr g S) u).support, P r.2) {u : σ} (i : P u) :
    ∀ r ∈ (lawWith h (account o pk books n j l pr) u).support, P r.2 := by
  intro r hr
  unfold account at hr
  dsimp only at hr
  split_ifs at hr
  swap
  · rwa [mem_lawWith_pure.1 hr]
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  have k := ho (.claim ..) _ i x hx
  revert hr
  rcases n.proved x.1 with _ | t <;> intro hr
  swap
  · rwa [mem_lawWith_pure.1 hr]
  obtain ⟨⟨t, v⟩, hy, hr⟩ := mem_lawWith_seq.1 hr
  have k' := hp _ _ _ k _ hy
  cases t
  · rwa [mem_lawWith_pure.1 hr]
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  exact ho (.summary _) _ k' z hz
end Account

/-! ## The honest steps -/

theorem inner_real (wm ω) (x : J.Inner) : (inner x).via (Accounting.real (G := J.accounts) folds wm ω) = call x := via_call ..
theorem real_same (wm ω) (x : J.Calls)
    (k : ∀ j, (st.party j).notes.trail ≠ [] → st.known ≠ none ∧
      st.store a s (reads μ) j = unfold (st.party j).books (hold (st.key a s j) (w.tables.1, w.tables.2, mixed μ st) j)) :
    lawWith (low J) (Setup.host H a s (tab μ wm ω) (reads μ) x st) w =
      lawWith (low J) ((acting H a s μ x st).via (Accounting.real (G := J.accounts) folds wm ω)) w := by
  by_cases q : Special x
  swap
  · rw [acting_plain q, via_via, host_hid (hid' := μ) q]; simp only [inner_real, via_self]
  rcases special q with ⟨j, l, rfl⟩ | ⟨l, y, rfl⟩
  · rw [acting, via_map]
    refine (lawWith_map ..).trans (Eq.trans (congrArg _ ?_) (lawWith_map (accounted st j) _ w).symm)
    refine Eq.trans ?_ (congrArg (lawWith (low J) · w) (account_via _ _ _).symm)
    simp only [inner_real]
    refine (PMF.map_id _).symm.trans (account_law id (fun u : Low J => u.1 = w.1) (fun _ _ => PMF.map_id _) (fun z u e r hr => ?_) (fun c g u e => ?_) rfl)
    · rw [low_oracle] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact e
    · obtain ⟨kn, st'⟩ := k j c.1
      have t : u.tables = w.tables := by simp only [Low.tables, e]
      refine (PMF.map_id _).trans ?_
      simp only [proving, via_bind, inner_real, act, via_call, Accounting.real, lawWith_seq, id]
      erw [low_tables]
      rw [PMF.pure_bind, masked_hands (ω := ω) kn]
      erw [prove_pull]
      refine congrArg (fun h => lawWith (low J) (Checks.prove _ folds h g) u) (funext fun c => Prod.ext ?_ rfl)
      exact st'.trans (t ▸ unfold_tab (μ := μ) (w := μ.acct) (ω := μ.veil) _ 0 0)
  · simp only [acting, Setup.host, via_ite, via_bind, via_map, via_pure, inner_real, act, via_call, Accounting.real]
    split_ifs with c
    swap
    · rfl
    refine congrArg (lawWith (low J) · w) (congrArg _ (funext fun sm => ?_))
    split_ifs
    · refine congrArg _ (funext fun z => ?_)
      rw [answer_marks c.1]; rfl
    · rfl

/-! ## The simulation -/

/-- The simulation of accounts over the host below. -/
abbrev simHost (J : Setup Γ G) := under (low J) (Accounting.ideal (G := J.accounts) folds)
/-- The host below the parties that read no streams of batches. -/
abbrev lowB (J : Setup Γ G) := beside (under (J.extra.beside J.E.oracle).answer (batchFront J)) (ro J.laws)
theorem sim_inner (x : J.Inner) (L : J.accounts.Log) (w : Low J) :
    lawWith (simHost J) (inner x) (L, w) = (low J x w).map fun r => (r.1, L, r.2) := by
  rw [inner, lawWith_call, simHost, under, Accounting.ideal, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem sim_via {α : Type} (p : J.Code α) (L : J.accounts.Log) (w : Low J) :
    lawWith (simHost J) (p.via inner) (L, w) = (lawWith (low J) p w).map fun r => (r.1, L, r.2) := by
  rw [lawWith_via]
  exact (lawWith_abs (h := low J) (fun w => (L, w)) (fun x w => (sim_inner x L w).symm) p w).symm
/-- The simulated message of an account. -/
abbrev drawnTalk (S : G.accounts.Statement) (g : G.Dg) : J.Code (Option G.accounts.Talk) :=
  Checks.talk S folds (fun t => sample (Accounting.drawn S t)) (Checks.depth S + 2) g []
theorem sim_prove (j g S) (L : J.accounts.Log) (w : Low J) : lawWith (simHost J) (proving a s μ st j g S) (L, w) =
    (lawWith (low J) (drawnTalk S g) w).map fun r =>
      (r.1, noteProof L j g (pulled (st.party j).books S) (hands a s μ st w.tables j g S) r.1, r.2) := by
  rw [proving, lawWith_seq, sim_inner, low, PMF.pure_map, PMF.pure_bind, act, lawWith_call, simHost, under, Accounting.ideal, bind_pure_comp,
    lawWith_map, PMF.map_comp, depth_pull]
  erw [talk_pull]
  rfl
theorem sim_answer (j sm l y) (L : J.accounts.Log) (w : Low J) :
    lawWith (simHost J) (act (.answer j sm l y)) (L, w) = (unif G.accounts.veils.Vals).map fun u =>
      (L.said.next j sm l (fun i => y 0 i) u, noteAnswer L j sm l y (L.said.next j sm l (fun i => y 0 i) u), w) := by
  rw [act, lawWith_call, simHost, under, Accounting.ideal, bind_pure_comp, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
  exact congrArg₂ PMF.map rfl (by congr 1; exact Subsingleton.elim _ _)
/-- The reads of the streams of batches. -/
def reading : J.Inner → Bool | .inl (.inr _) => true | _ => false
theorem blind_law {α : Type} {p : J.Code α} (hp : p.Calls reading 0) (w : Low J) : lawWith (lowB J) (p.via blind) w = lawWith (low J) p w := by
  induction p generalizing w with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (hp b) w)
  | ask x k ih =>
    have e : lawWith (lowB J) (blind x) w = low J x w := by
      rcases x with (c | _) | z
      exacts [lawWith_call .., (nomatch hp.1), lawWith_call ..]
    have f : reading x = false := by simpa using hp.1
    refine (lawWith_seq _ (blind x) _ w).trans ?_
    rw [e]
    exact congrArg _ (funext fun r => ih r.1 (by simpa [f] using hp.2 r.1) r.2)
/-- Code that calls only the oracles of runs and accounts leaves the batches as they are. -/
theorem low_still {α : Type} {p : J.Code α} (hp : p.Calls Sum.isLeft 0) (w : Low J) : ∀ r ∈ (lawWith (low J) p w).support, r.2.1 = w.1 := fun r hr => by
  obtain ⟨_, -, e⟩ := lawWith_inv_calls (h := low J) (Inv := fun n u => n = 0 ∧ u.1 = w.1) (fun x u n c i y hy => by
    obtain ⟨rfl, i⟩ := i
    rcases x with x | z
    · cases c
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact ⟨Nat.zero_sub _, i⟩) hp.law ⟨rfl, rfl⟩ r hr
  exact e
theorem talk_still (S g) (w : Low J) : ∀ r ∈ (lawWith (low J) (drawnTalk S g) w).support, r.2.1 = w.1 :=
  low_still (quiet_talk _ (fun _ _ _ => .call_zero rfl _) (fun _ => .sample _ _) ..) w
abbrev Game (J : Setup Γ G) := J.State × J.accounts.Log × Low J
variable (H a s μ) in
/-- The game with simulated accounts and their log. -/
def game : (x : J.Calls) → Game J → PMF (J.Answers x × Game J) := under (simHost J) (acting H a s μ)
/-- The state of the parties that read no streams of batches. -/
def quieted (u : Game J) : Quiet J × Low J := (⟨u.1, u.2.2.1.1.2.known, u.2.1.said⟩, u.2.2)
theorem fix_law (t m) (w : Low J) : low J (.inl (.inl (.inr (.fix t m)))) w =
    .pure (.done, ((w.1.1.1, { w.1.1.2 with known := some (w.1.1.2.known.getD (t, m)) }), w.1.2), w.2) := by
  simp only [low, under, batchFront, Extra.front, Extra.parties, map_pure, lawWith_pure, PMF.pure_map]
theorem quiet_same (fit : J.Fits a.2) (fits : G.Fits) (x : J.Calls) {L : J.accounts.Log} (kn : st.known = none ↔ w.1.1.2.known = none)
    (keep : (∀ t m k y, x ≠ .inr (.fix t m k y)) → ∀ r ∈ (lawWith (low J) (Setup.host H a s μ (reads μ) x st) w).support,
      r.2.1.1.2.known = w.1.1.2.known) :
    (game H a s μ x (st, L, w)).map (fun r => (r.1, quieted r.2)) = under (lowB J) (quiet H a s (reads μ)) x (quieted (st, L, w)) := by
  have talk (S g) : (drawnTalk (J := J) S g).Calls reading 0 := quiet_talk _ (fun _ _ _ => .call_zero rfl _) (fun _ => .sample _ _) ..
  have plain {x : J.Calls} (q : ¬ Special x) := host_quiet (H := H) (a := a) (s := s) (hid := μ) (st := st) (streams := reads μ) (o := reading)
    (fun _ => rfl) (fun _ => rfl) q fun _ _ => rfl
  refine ext_mean fun φ => ?_
  simp only [game, under, mean_map, quieted]
  by_cases q : Special x
  · rcases special q with ⟨j, l, rfl⟩ | ⟨l, y, rfl⟩
    · simp only [acting, quiet, via_map, mean_lawWith_map]
      erw [account_via]
      have := account_law (J := J) (h := simHost J) (h' := lowB J) (pk := (a, image a.2 s)) (books := (st.party j).books) (n := (st.party j).notes)
        (j := j) (l := l) (fun u => u.2) (fun _ => True) (o := fun z => inner (.inr (.inr z))) (o' := fun z => (oracle' z).via blind)
        (pr := proving a s μ st j) (pr' := fun g S => (drawnTalk S g).via blind)
        (fun z u => by rw [sim_inner, blind_law (p := oracle' z) (.call_zero rfl _), PMF.map_comp]; exact (PMF.map_id _).trans (lawWith_call ..).symm)
        (fun _ _ _ _ _ => trivial) (fun _ g u _ => by rw [sim_prove, blind_law (p := drawnTalk _ g) (talk _ g), PMF.map_comp]; exact PMF.map_id _) (u := (L, w)) trivial
      have still := account_inv (J := J) (h := simHost J) (pk := (a, image a.2 s)) (books := (st.party j).books) (n := (st.party j).notes)
        (j := j) (l := l) (P := fun u => u.1.said = L.said ∧ u.2.1 = w.1) (o := fun z => inner (.inr (.inr z))) (pr := proving a s μ st j)
        (fun z u e r hr => by
          rw [sim_inner, low, PMF.map_comp] at hr
          obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
          exact e)
        (fun g S u e r hr => by
          rw [sim_prove] at hr
          obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
          exact ⟨e.1, (talk_still S g _ y hy).trans e.2⟩) (u := (L, w)) ⟨rfl, rfl⟩
      refine (mean_congr _ fun r hr => ?_).trans ((mean_map ..).symm.trans (congrArg (mean · _) this))
      simp only [(still r hr).1, (still r hr).2]; rfl
    · simp only [acting, quiet]
      rcases e : st.known with _ | k
      · simp only [ne_eq, not_true, false_and, if_false, mean_lawWith_pure]
      rcases e' : w.1.1.2.known with _ | z
      · exact absurd (kn.2 e') (by simp [e])
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      split_ifs with c
      swap
      · simp only [mean_lawWith_pure, e']
      rw [mean_lawWith_seq, mean_lawWith_seq, sim_inner, blind_law (p := oracle' (.summary y)) (.call_zero rfl _), low_oracle, low]
      simp only [mean_map]
      refine mean_congr _ fun r _ => ?_
      split_ifs
      swap
      · simp only [mean_lawWith_pure, e']
      rw [mean_lawWith_seq, sim_inner, low, PMF.pure_map, mean_pure, mean_lawWith_map, sim_answer, mean_map, mean_lawWith_sample_seq]
      refine mean_congr _ fun u _ => ?_
      have m : (fun i : J.accounts.veils.corrupt => marks a s μ st (w.1.1.2.table, w.1.1.2.marks) y r.1 0 i) = _ :=
        funext fun i => marks_corrupt fit fits e e' i.2
      simp only [mean_lawWith_pure, noteAnswer, m, e']
  · have law (φ : (J.Answers x × J.State) × Low J → ℝ≥0∞) : mean (lawWith (lowB J) ((Setup.host H a s (Classical.arbitrary _) (reads μ) x st).via blind) w) φ =
        mean (lawWith (low J) (Setup.host H a s μ (reads μ) x st) w) φ := by rw [host_hid (hid' := μ) q, blind_law (plain q)]
    rw [acting_plain q, sim_via, mean_map]
    by_cases f : ∀ t m k y, x ≠ .inr (.fix t m k y)
    · have e : quiet H a s (reads μ) x ⟨st, w.1.1.2.known, L.said⟩ = (fun y => (y.1, ⟨y.2, w.1.1.2.known, L.said⟩)) <$>
          (Setup.host H a s (Classical.arbitrary _) (reads μ) x st).via blind := by
        rcases x with _ | x
        · rfl
        cases x <;> first | exact (q trivial).elim | exact absurd rfl (f _ _ _ _) | rfl
      rw [e, mean_lawWith_map, law]
      exact mean_congr _ fun r hr => by rw [keep f r hr]
    · push Not at f
      obtain ⟨t, m, k, y, rfl⟩ := f
      rw [quiet, mean_lawWith_map, law]
      have e : Setup.host H a s μ (reads μ) (.inr (.fix t m k y)) st = if st.known = none then
        (fun _ => (.done, { st with known := some (k, y) })) <$> engine (.inr (.fix t m)) else pure (.refused, st) := rfl
      rw [e]
      split_ifs with c
      · simp only [mean_lawWith_map, engine, lawWith_call, fix_law, mean_pure]
      · obtain ⟨z, e'⟩ := Option.ne_none_iff_exists'.1 (mt kn.2 c)
        simp only [mean_lawWith_pure, e', Option.getD_some]
end ExactSeeds.Robust.Join.Proof.Acc
