import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordA1Seen
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Duty
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Own
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordWithdraw
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β : Type} {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables}

def reshareP (X : Tables) (p : Proc G) (joins : Bool) (x : Report) (y new : Bytes) (n : ℕ) : Proc G :=
  let key := (x.name, X.hashed "cohort" [new])
  if joins then { p with joining := assoc p.joining key (min most ((p.joining.lookup key).elim 0 (·.1) + n), y, x) }
  else { p with resharing := assoc p.resharing key (min most ((p.resharing.lookup key).getD 0 + n)) }
def ReshareRel (k : Kit G) (X : Tables) (d : Hosts G) (h : Party G) (p : Proc G) (joins : Bool) (df new : Bytes) (n : ℕ)
    (r : Bool × Proc G) (d' : Hosts G) (l' : List Point) : Prop :=
  (r = (false, p) ∧ (∃ s, d' = d.saw s) ∧ ¬ ∃ old y x σ rr, fileVal k X df = some (old, y, x, σ) ∧ Moves k old new n ∧
    ReshareOk k X d h joins (x, σ) old new rr) ∨
  ∃ old y x σ rr s, fileVal k X df = some (old, y, x, σ) ∧ Moves k old new n ∧ ReshareOk k X d h joins (x, σ) old new rr ∧
    r = (true, reshareP X p joins x y new n) ∧ d' = received X d s h joins rr old new n ∧
    (∀ z ∈ s, (Sum.inr (Fun.hash z) : Point) ∈ l') ∧ committeeIn old ∈ s ∧ committeeIn new ∈ s ∧
    (joins = false → ∀ z ∈ keyLog X rr ++ keyLog X x, z ∈ s) ∧
    (joins = true → ∀ z ∈ keyLog X x, (Sum.inr (Fun.hash z) : Point) ∈ l')

variable {d : Hosts G} {b : Lower k last} {l : List Point}
theorem wpRun_keyRead (x : Report) {P : Unit → Hosts G × Lower k last × List Point → Prop}
    (u : ∀ q, (∀ z ∈ keyLog X x, (Sum.inr (Fun.hash z) : Point) ∈ l ++ q) → P () (d, b, l ++ q)) :
    WpRun k last X ((fun _ => ()) <$> keyHashing (G := G) x.rho x.t) (d, b, l) P := by
  rw [wpRun_map]
  unfold keyHashing
  rw [wpRun_bind, wpRun_real]
  rintro A ⟨d1, b1, l1⟩ hg
  obtain ⟨rfl, rfl, rfl, rfl⟩ := gateRun_ora hg
  rw [wpRun_bind]
  refine wpRun_hashing _ _ ?_
  refine wpRun_hashing _ _ ?_
  rw [List.append_assoc, List.append_assoc]
  refine u _ fun z hz => ?_
  simp only [keyLog, List.mem_cons, List.not_mem_nil, or_false] at hz
  simp only [List.mem_append, List.mem_singleton]
  rcases hz with rfl | rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))
theorem wpRun_fileVal (df : Bytes) {P : Option (Bytes × Bytes × File) → Hosts G × Lower k last × List Point → Prop}
    (u : ∀ q, P (fileVal k X df) (d, b, l ++ q)) : WpRun k last X (fileIn k df) (d, b, l) P := by
  unfold fileIn
  unfold fileVal at u
  rcases e : fileParts df with _ | ⟨r, rep, c⟩
  · rw [e] at u; dsimp only; rw [wpRun_pure]; simpa using u []
  · rw [e] at u; dsimp only; rw [wpRun_map]; exact wpRun_hashing _ _ (u _)
theorem wpRun_reshare (h : Party G) (p : Proc G) (joins : Bool) (df new : Bytes) (n : ℕ) :
    WpRun k last X (p.reshare k h joins df new n) (d, b, l) fun r z' =>
      z'.2.1 = b ∧ ReshareRel k X d h p joins df new n r z'.1 z'.2.2 := by
  unfold Proc.reshare
  rw [wpRun_bind]
  refine wpRun_fileVal df fun q => ?_
  rcases hv : fileVal k X df with _ | ⟨old, y, x, σ⟩
  · dsimp only; rw [wpRun_pure]
    exact ⟨rfl, .inl ⟨rfl, ⟨[], rfl⟩, fun ⟨_, _, _, _, _, e, _⟩ => by rw [hv] at e; cases e⟩⟩
  dsimp only
  rw [wpRun_bind]
  cases joins
  · rw [if_neg Bool.false_ne_true, wpRun_pure]
    by_cases hm : Moves k old new n
    swap
    · rw [if_neg hm, wpRun_pure]
      exact ⟨rfl, .inl ⟨rfl, ⟨[], rfl⟩, fun ⟨_, _, _, _, _, e, m, _⟩ => by rw [hv] at e; cases e; exact hm m⟩⟩
    rw [if_pos hm, wpRun_bind]
    refine wpRun_saying _ ((wpR_reshare k d h _ (x, σ) old new n).mono ?_)
    rintro o d' ⟨s, ⟨rfl, no, rfl⟩ | ⟨rfl, rr, ok, rfl, i1, i2, i3⟩⟩ l' seen
    · simp only [passing, Option.isSome_none, Bool.false_eq_true, if_false, wpRun_pure]
      exact ⟨trivial, .inl ⟨rfl, ⟨s, rfl⟩, fun ⟨_, _, _, _, rr, e, _, ok⟩ => by rw [hv] at e; cases e; exact no ⟨rr, ok⟩⟩⟩
    · simp only [passing, Option.isSome_some, if_true]
      rw [wpRun_map, wpRun_map]
      refine wpRun_hashing _ _ ⟨rfl, .inr ⟨old, y, x, σ, rr, s, hv, hm, ok, rfl, rfl, fun z hz => ?_, i1, i2, i3, nofun⟩⟩
      exact List.mem_append_left _ (seen.mem (s := s) rfl z hz)
  · rw [if_pos rfl]
    refine wpRun_keyRead x fun qk hk => ?_
    by_cases hm : Moves k old new n
    swap
    · rw [if_neg hm, wpRun_pure]
      exact ⟨rfl, .inl ⟨rfl, ⟨[], rfl⟩, fun ⟨_, _, _, _, _, e, m, _⟩ => by rw [hv] at e; cases e; exact hm m⟩⟩
    rw [if_pos hm, wpRun_bind]
    refine wpRun_saying _ ((wpR_reshare k d h _ (x, σ) old new n).mono ?_)
    rintro o d' ⟨s, ⟨rfl, no, rfl⟩ | ⟨rfl, rr, ok, rfl, i1, i2, i3⟩⟩ l' seen
    · simp only [passing, Option.isSome_none, Bool.false_eq_true, if_false, wpRun_pure]
      exact ⟨trivial, .inl ⟨rfl, ⟨s, rfl⟩, fun ⟨_, _, _, _, rr, e, _, ok⟩ => by rw [hv] at e; cases e; exact no ⟨rr, ok⟩⟩⟩
    · simp only [passing, Option.isSome_some, if_true]
      rw [wpRun_map, wpRun_map]
      refine wpRun_hashing _ _ ⟨rfl, .inr ⟨old, y, x, σ, rr, s, hv, hm, ok, rfl, rfl, fun z hz => ?_, i1, i2, i3, fun _ z hz => List.mem_append_left _ (seen.1 _ (hk z hz))⟩⟩
      exact List.mem_append_left _ (seen.mem (s := s) rfl z hz)

theorem relay_resharing (N : ℕ) (s : St G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (df new : Bytes)
    (n c : ℕ) : WpRun k last X (St.ask k N s h (.approveResharing df new n) f c) (d, b, l) fun r z' => z'.2.1 = b ∧
      (¬ (s.Passes k N h p (.approveResharing df new n) ∧ c < 2 ^ 64) → r = (.word false, s) ∧ z'.1 = d) ∧
      (s.Passes k N h p (.approveResharing df new n) ∧ c < 2 ^ 64 → ∃ y : Bool × Proc G, r = (.word y.1, s.put h y.2) ∧
        ReshareRel k X d h { p with calls := p.calls + 1 } false df new n y z'.1 z'.2.2) := by
  by_cases hpass : s.Passes k N h p (.approveResharing df new n) ∧ c < 2 ^ 64
  · have h3 : St.Passes k N s h p (.approveResharing df new n) ∧ c < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.approveResharing df new n ≠ .start d' ∧ Public.approveResharing df new n ≠ .join d') :=
      ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
    simp only [St.ask, hp, if_pos h3]
    rw [if_neg (fun e => e), wpRun_map]
    simp only [Proc.word]
    rw [wpRun_bind]
    refine wpRun_certRead df fun q => (wpRun_reshare h _ false df new n).mono fun y z' v => ?_
    exact ⟨v.1, fun u => absurd hpass u, fun _ => ⟨y, by rw [put_twice], v.2⟩⟩
  · have h3 : ¬ (St.Passes k N s h p (.approveResharing df new n) ∧ c < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.approveResharing df new n ≠ .start d' ∧ Public.approveResharing df new n ≠ .join d')) :=
      fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3]
    rw [wpRun_pure]
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun u => absurd u hpass⟩
def JoinBlocked (s : St G) (h : Party G) (f : Fault) (new : Bytes) : Prop :=
  (∃ e ∈ s.committees, e.2.1 = new ∧ s.Has h e.2.2) ∨ f.taken = true
theorem relay_joining (N : ℕ) (s : St G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (df new : Bytes)
    (n c : ℕ) : WpRun k last X (St.ask k N s h (.approveJoining df new n) f c) (d, b, l) fun r z' => z'.2.1 = b ∧
      (¬ (s.Passes k N h p (.approveJoining df new n) ∧ c < 2 ^ 64) → r = (.word false, s) ∧ z'.1 = d) ∧
      (s.Passes k N h p (.approveJoining df new n) ∧ c < 2 ^ 64 →
        (JoinBlocked s h f new ∧ r = (.word false, s.put h { p with calls := p.calls + 1 }) ∧ z'.1 = d) ∨
        (¬ JoinBlocked s h f new ∧ ∃ y : Bool × Proc G, r = (.word y.1, s.put h y.2) ∧
          ReshareRel k X d h { p with calls := p.calls + 1 } true df new n y z'.1 z'.2.2)) := by
  by_cases hpass : s.Passes k N h p (.approveJoining df new n) ∧ c < 2 ^ 64
  · have h3 : St.Passes k N s h p (.approveJoining df new n) ∧ c < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.approveJoining df new n ≠ .start d' ∧ Public.approveJoining df new n ≠ .join d') :=
      ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
    simp only [St.ask, hp, if_pos h3]
    by_cases held : ∃ e ∈ s.committees, e.2.1 = new ∧ s.Has h e.2.2
    · rw [if_pos (by exact held), wpRun_map]
      exact wpRun_certRead df fun q => ⟨rfl, fun u => absurd hpass u, fun _ => .inl ⟨.inl held, rfl, rfl⟩⟩
    rw [if_neg (by exact held), wpRun_map]
    simp only [Proc.word]
    rw [wpRun_bind]
    refine wpRun_certRead df fun q => ?_
    by_cases tk : f.taken = true
    · rw [if_pos tk, wpRun_pure]
      exact ⟨rfl, fun u => absurd hpass u, fun _ => .inl ⟨.inr tk, by rw [put_twice], rfl⟩⟩
    rw [if_neg tk]
    refine (wpRun_reshare h _ true df new n).mono fun y z' v => ?_
    exact ⟨v.1, fun u => absurd hpass u, fun _ => .inr ⟨fun u => u.elim held tk, y, by rw [put_twice], v.2⟩⟩
  · have h3 : ¬ (St.Passes k N s h p (.approveJoining df new n) ∧ c < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.approveJoining df new n ≠ .start d' ∧ Public.approveJoining df new n ≠ .join d')) :=
      fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3]
    rw [wpRun_pure]
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun u => absurd u hpass⟩
end Refine.MoulinMajorityFull
