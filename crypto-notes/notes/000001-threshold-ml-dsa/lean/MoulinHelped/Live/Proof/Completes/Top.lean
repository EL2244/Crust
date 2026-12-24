import MoulinHelped.Live.Proof.Completes.FromLate
import MoulinHelped.Live.Proof.Commit
import MoulinHelped.Live.Proof.Completes.Lifetime
import MoulinHelped.Live.Proof.NoFinding.Alike
import MoulinHelped.Live.Proof.NoFinding.BeforeCommit
import MoulinHelped.Live.Proof.NoFinding.Commit
import MoulinHelped.Live.Proof.NoFinding.Join
import MoulinHelped.Proof.Findings.All
/-! # Liveness of helped Moulin: the network completes its batches -/
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s : FaithfulState G}

def Grew (n : ℕ) (z z' : St (later G g)) : Prop :=
  z'.1.runs.length ≤ z.1.runs.length + n ∧ cnt 1 z'.1 ≤ cnt 1 z.1 ∧ z'.2.1.attemptsSpent = z.2.1.attemptsSpent
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ in
theorem making_counts (i : Party G) : GivesF g D (coordKeygen D i) m z s fun _ _ z' _ => Grew #(G.members D.committee) z z' := by
  rw [coordKeygen]
  refine GivesF.bind ((early_counts hG hρ _ i).mono fun y m₁ z₁ s₁ ⟨c, h⟩ => GivesF.mono
    (Q := fun _ m' z' _ => m'.missed = m₁.missed ∧ Same z₁ z') ?_ fun _ _ _ _ e =>
      ⟨(h.soft e).1, ((h.soft e).2.2.1 1).trans (by simp [Task.cap]), (h.soft e).2.2.2.1⟩)
  rcases y with y | ⟨κ, h', c⟩
  · exact Soft.pure _ m₁ z₁ s₁
  refine Soft.bind (.gather fun _ => .reply hG hρ _ _ _) (fun y => .ite (.pure _) (.bind (.lateD _ _ _ _ _ _ _ _ _ fun _ => .next _ _ _) fun y => ?_)) m₁ z₁ s₁
  rcases y with y | ⟨_ | b, c⟩
  exacts [.pure _, .pure _, Soft.seen.bind fun _ => (Soft.gather fun _ => .next _ _ _).bind fun _ => .pure _]
include hG hρ in
theorem keyed_counts (i : Party G) (n : ℕ) : ∀ {z s}, ∀ r ∈ (lawWith (step Task.plan (strict G g)) (FaithfulState.keygenRuns D i n s) z).support,
    Grew (n * #(G.members D.committee)) z r.2 := by
  induction n with
  | zero => intro z s r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨Nat.le_add_right .., le_rfl, rfl⟩
  | succ n ih =>
    intro z s r hr
    rw [FaithfulState.keygenRuns] at hr
    erw [lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨h1, h2, h3⟩ := WpF.sound (fun _ _ => rfl) (fun _ _ _ => rfl)
      (making_counts (m := {}) (s := { s with phase := .early i, t := .keygen D.committee, views := none }) hG hρ i) nofun y hy
    rcases e : y.1.1.1 with _ | key <;> rw [e] at hr
    · obtain ⟨h4, h5, h6⟩ := ih r hr
      exact ⟨by rw [Nat.succ_mul]; omega, h5.trans h2, h6.trans h3⟩
    · cases (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨h1.trans (by rw [Nat.succ_mul]; omega), h2, h3⟩

def mark1 (P : Prop) : ℝ≥0∞ := if P then 1 else 0
theorem mark1_pos {P : Prop} (h : P) : mark1 P = 1 := if_pos h
theorem mark1_neg {P : Prop} (h : ¬ P) : mark1 P = 0 := if_neg h
theorem mark1_le (P : Prop) : mark1 P ≤ 1 := by unfold mark1; split_ifs <;> simp
theorem beside_drop (B : MoulinHelped.Cheaters G) (n : ℕ) : Find.modelFrom B n () =
    (fun y => (y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed)) <$>
      (forgetCommands (do let a ← Recording.askCorrupt {} none; pure (a.key, ← Recording.lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a))) {}).serve
        (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first := by
  let K (a : CorruptReply G) : ℕ := if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4
  have hp : (do let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (K a) n (startFrom (G := G) a)) : Coordinator G _) =
      (fun y => (y.1, y.2.1)) <$> forgetCommands (do let a ← Recording.askCorrupt {} none; pure (a.key, ← Recording.lifetime a.key (K a) n (startFrom (G := G) a))) := by
    simp only [drop_bind, drop_hearS, drop_pure, _root_.map_bind, map_pure, ← drop_life, bind_map_left]
  simp only [Find.modelFrom]
  rw [hp, StateT.run_map, serve_map', Functor.map_map]
  rfl
theorem tail_same (q : β → X α) (l : List β) : ∀ r ∈ (lawWith (step Task.plan (strict G g))
    (l.mapM fun w => (q w).via fun x => call (Move.online (.ora x))) z).support, r.2 = z := by
  induction l with
  | nil => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | cons w l ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    erw [lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [(via_support _ y hy).1] at hr
    erw [lawWith_bind] at hr
    obtain ⟨y', hy', hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ih y' hy'
theorem all_support {B : Cheaters G} {n r} (hr : r ∈ (lawWith (step Task.plan (strict G g)) (B.withRecords n ()) z).support) :
    ∃ y ∈ (lawWith (step Task.plan (strict G g)) (B.withFirstBatches n ()) z).support, r.1.1 = y.1.1 ∧ r.1.2.1 = y.1.2 ∧ r.2 = y.2 := by
  rw [Cheaters.withRecords] at hr
  erw [lawWith_bind] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  erw [lawWith_bind] at hr
  obtain ⟨y', hy', hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  exact ⟨y, hy, rfl, rfl, tail_same _ _ _ hy'⟩
theorem besideT_drop (B : MoulinHelped.Cheaters G) (n : ℕ) : B.lift.withFirstBatches n () =
    (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2)) <$>
      (forgetCommands (do let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a))) {}).serve
        (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first := by
  rw [Cheaters.withFirstBatches, forgetCommands, serve_via']
  congr 2
  funext z s
  rcases z with x | x
  · simp only [dropQ, call, Prog.serve]
    exact (bind_pure _).symm
  · simp only [dropQ, call, Prog.serve]
    exact (bind_pure _).symm
section
variable {σ : Type} (H : (x : Move G ⊕ CoordRuns G × View G) → σ → Prog (Move G) Move.Reply (Two Move.Reply (fun _ => CorruptReply G) x × σ))
def meanOf (F : α → St (later G g) → ℝ≥0∞) (p : Coordinator G α) (m : CoordRuns G) (b : σ) (z : St (later G g)) : ℝ≥0∞ :=
  avg (lawWith (step Task.plan (strict G g)) ((p m).serve H b) z) fun r => F r.1.1.1 r.2
theorem meanOf_bind (F : β → St (later G g) → ℝ≥0∞) (p : Coordinator G α) (f : α → Coordinator G β) (b : σ) : meanOf H F (p >>= f) m b z =
    avg (lawWith (step Task.plan (strict G g)) ((p m).serve H b) z) fun r => meanOf H F (f r.1.1.1) r.1.1.2 r.1.2 r.2 := by
  unfold meanOf
  erw [serve_bind'', lawWith_bind]
  exact avg_bind ..
theorem meanOf_pure (F : α → St (later G g) → ℝ≥0∞) (a : α) (b : σ) : meanOf H F (pure a) m b z = F a z := avg_pure ..
theorem early_stop_le (key : KeyInfo) (K n : ℕ) : ∀ (p : Selector G) (a : Prop) m b (z : St (later G g)),
    meanOf H (fun y z => mark1 ((a ∨ ∃ x ∈ y.1.2, ¬ x.2.Nonempty) ∧ ∃ j, (j, key) ∈ z.2.1.reports)) (forgetCommands (firstBatches key K n p)) m b z ≤
    meanOf H (fun y z => mark1 ((a ∨ ∃ x ∈ y.1.2, ¬ x.2.Nonempty) ∧ ∃ j, (j, key) ∈ z.2.1.reports)) (forgetCommands (Recording.lifetime key K (n + 1) p)) m b z := by
  induction n with
  | zero =>
    intro p a m b z
    refine (meanOf_pure ..).trans_le ?_
    by_cases h : a ∧ ∃ j, (j, key) ∈ z.2.1.reports
    swap
    · rw [mark1_neg (by simpa using h)]; exact zero_le
    refine ((mark1_le _).trans (le_of_eq (by simp [avg]))).trans (avg_le_avg (F := fun _ => 1) fun r hr => (mark1_pos ⟨.inl h.1, ?_⟩).ge)
    exact Steady.free (I := fun z : St (later G g) => ∃ j, (j, key) ∈ z.2.1.reports) (fun _ _ h _ hr => h.imp fun _ h => reports_step hr h)
      (free_of_calls (m := {}) (calls_none (fun x => decide_eq_false (by rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds])) _) r hr) h.2
  | succ n ih =>
    intro p a m b z
    rw [firstBatches, Recording.lifetime, drop_bind, drop_bind, meanOf_bind, meanOf_bind]
    refine avg_le_avg fun r _ => ?_
    rcases p.pick key.committee r.1.1.1.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact le_rfl
    · exact le_rfl
    dsimp only
    rw [drop_bind, drop_bind, meanOf_bind, meanOf_bind]
    refine avg_le_avg fun r _ => ?_
    rw [drop_bind, drop_bind, meanOf_bind, meanOf_bind]
    simp only [drop_pure, meanOf_pure, List.mem_append, or_and_right (c := ¬ Finding.Nonempty _), exists_or, ← or_assoc]
    exact ih _ _ _ _ _
end
include hG hρ in
theorem network_rule {msg} (hD : AllAt D msg) {n} (room : Room G D.committee D.runs n) (choice : Choice G D.committee D.late) {r}
    (hr : r ∈ (lawWith (step Task.plan (strict G g)) (network D n ()) (.empty, GameState.init.2, false)).support) (kept : r.2.2.2 = false)
    (home : r.1.1.1.committee = D.committee) : Done D.committee msg n r.1 ∨ Void (r.2.1, r.2.2.1) ∨
      (∃ x ∈ r.1.1.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports := by
  obtain ⟨y, hy, e1, e2, e3⟩ := all_support hr
  unfold Done
  rw [e1, e2, e3]
  rw [e1] at home
  rw [e3] at kept
  rw [besideT_drop, lawWith_map, PMF.mem_support_map_iff] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  rw [drop_bind, drop_hearS] at hy
  change y ∈ (lawWith _ (Prog.serve _ (.ask (.inr ({}, {})) fun a => (forgetCommands (firstBatches a.key
    (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a) >>= fun l => pure (a.key, l))) {}) _) _).support at hy
  rw [Prog.serve, lawWith_bind] at hy
  obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  have start : MoulinHelped.Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have hz := reached_law _ start x hx
  dsimp only [faithful] at hx
  rw [if_pos ⟨rfl, rfl, rfl⟩, lawWith_map] at hx
  obtain ⟨⟨s, z⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have first : z.2.2 = true ∨ s.key.committee ≠ D.committee ∨ Keyed g D s.key z s ∧ (G.members D.committee).Nonempty ∧
      Grew (D.runs * #(G.members D.committee)) (.empty, GameState.init.2, false) z := by
    rcases e : ((G.members D.committee).sort (· ≤ ·)).head? with _ | i <;> rw [e] at hs
    · cases (PMF.mem_support_pure_iff ..).1 hs; exact .inr (.inl (Nat.succ_ne_self _))
    · have hi := (mem_sort _).1 (List.mem_of_mem_head? e)
      exact (keyed_rule earlyRule keyDoor keyAlike hG hρ hi _ start _ hs).imp_right (Or.imp_right fun h => ⟨h, ⟨i, hi⟩, keyed_counts hG hρ i _ _ hs⟩)
  have sound {Q} (h : GivesF g D (forgetCommands (firstBatches s.key D.size n { queue := D.late.sort (· ≤ ·) }) >>= fun l => pure (s.key, l)) {} z
      { s with phase := .pick, plan := { queue := D.late.sort (· ≤ ·) }, left := n + 1 } Q) : Q y.1.1.1 y.1.1.2 y.2 y.1.2 := by
    refine WpF.sound (fun _ _ => rfl) (fun x s hs => if_neg fun e => hs ?_) h nofun y (by rw [drop_bind] at hy; exact hy)
    rcases e' : s.phase <;> simp [e'] at e ⊢
  have key : y.1.1.1.1 = s.key := sound (Q := fun a _ _ _ => a.1 = s.key) (GivesF.bind (anyF fun _ _ _ _ => GivesF.pure rfl))
  dsimp only at kept home ⊢
  rcases first with lost | ne | ⟨⟨hk, u, held, sh⟩, ne, c₁, c₂, c₃⟩
  · rw [lost_law _ lost y hy] at kept; cases kept
  · exact absurd (key ▸ home) ne
  rw [← hk] at room choice ne c₁
  obtain ⟨⟨hz', held'⟩, h⟩ := sound (Q := fun a m' z' _ => (MoulinHelped.Reached g z' ∧ Held g s.key u z') ∧ (Astray g s.key u z' ∨ (∃ x ∈ a.2.1.2, ¬ x.2.Nonempty) ∨
      n ≤ #(a.2.2.map (·.batch.transcript.sid)).toFinset ∧ ∀ w ∈ a.2.2, Fine s.key msg w ∧ Span z.1.runs.length none w.batch.transcript.sid))
    (GivesF.bind ((life_reach (p := { queue := D.late.sort (· ≤ ·) }) (s := { s with phase := .pick, plan := { queue := D.late.sort (· ≤ ·) }, left := n + 1 }) earlyRule loadDoor loadAlike signAlike hD hG hρ
      room choice ne n 0 (Nat.zero_add _) hz held ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩ rfl rfl rfl rfl (empty_subset _)
      (by simpa [World.empty] using c₁) c₂ c₃.le).both (I := fun z => MoulinHelped.Reached g z ∧ Held g s.key u z)
      (fun x z h r hr => ⟨reached_steady x z h.1 r hr, held_steady _ _ x z h.2 r hr⟩) ⟨hz, held⟩ fun _ _ _ _ h h' => GivesF.pure ⟨h, h'⟩))
  rcases h with ((e | ⟨i, hi, x, hx, e⟩) | v) | h | h
  · rw [kept] at e; cases e
  · exact absurd ((glob hG hρ hz').single i _ _ _ hx (held'.1 i hi)) e
  · exact .inr (.inl v.2)
  · exact .inr (.inr ⟨h, key ▸ held'.2⟩)
  · exact .inl ⟨home, h.1, fun w hw => key ▸ (h.2 w hw).1⟩

theorem watched_eq (last : α → GameState G → X Bool) (A : Adversary G α) :
    (Correct.watched last).chance A = (lazy Ora.law ((Correct.watched last).play A) (fun _ => none) true).toReal := by rw [chance_eq]; rfl
theorem fixed_ind (E : α → GameState G → Prop) [∀ a z, Decidable (E a z)] (A : Adversary G α) :
    fixed g ((Correct.watched fun a z => pure (decide (E a z))).play A) true =
      avg (lawWith (step Task.plan (strict G g)) (A ()) (.empty, GameState.init.2, false)) fun r => mark1 (E r.1 (r.2.1, r.2.2.1)) := by
  rw [Correct.play_strict]
  refine congrArg _ (funext fun r => ?_)
  by_cases h : E r.1 (r.2.1, r.2.2.1) <;> simp [Correct.drop, fixed_pure, h, mark1, show ∀ b : Bool, (pure b : PMF Bool) = PMF.pure b from fun _ => rfl]
theorem chance_le_add {E E₁ : α → GameState G → Prop} {E₂ : β → GameState G → Prop} [∀ a z, Decidable (E a z)] [∀ a z, Decidable (E₁ a z)]
    [∀ a z, Decidable (E₂ a z)] (A : Adversary G α) (A' : Adversary G β) {d : ℝ≥0∞} (hd : d ≠ ⊤)
    (h : ∀ g, let L {γ : Type} (A : Adversary G γ) := lawWith (step Task.plan (strict G g)) (A ()) (.empty, GameState.init.2, false)
      avg (L A) (fun r => mark1 (E r.1 (r.2.1, r.2.2.1))) ≤ avg (L A) (fun r => mark1 (E₁ r.1 (r.2.1, r.2.2.1))) +
        avg (L A') (fun r => mark1 (E₂ r.1 (r.2.1, r.2.2.1))) + d) :
    (Correct.watched fun a z => pure (decide (E a z))).chance A ≤ (Correct.watched fun a z => pure (decide (E₁ a z))).chance A +
      (Correct.watched fun a z => pure (decide (E₂ a z))).chance A' + d.toReal := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have l := lazy_le Ora.law ((Correct.watched fun a z => pure (decide (E a z))).play A) ((Correct.watched fun a z => pure (decide (E₁ a z))).play A)
    ((Correct.watched fun a z => pure (decide (E₂ a z))).play A') 1 d fun g => by rw [fixed_ind, fixed_ind, fixed_ind, one_mul]; exact h g
  have n (p : PMF Bool) := PMF.apply_ne_top p true
  rw [one_mul] at l
  simp only [watched_eq]
  rw [← ENNReal.toReal_add (n _) (n _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨n _, n _⟩) hd]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨n _, n _⟩, hd⟩) l
/-- With room under the caps, the network completes a session in each of its n batches, but for the chance that key
generation fails, that a batch is void or ends by chance (2^-22.88 each), and the errors of the check. -/
theorem completes : Completes := by
  intro G ρ runs tries search msg late fast n εk εv hG room choice D key void
  have hρ := planned G hG
  set B := faithful D (n + 1)
  have find := Find.finds_from ends keeps planned G B (n + 1) hG
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hd' : d.toReal ≤ checkError G := by
    rw [hd, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), checkError, div_eq_mul_one_div]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (half_le.trans (by norm_num)) (Nat.cast_nonneg _)) (by positivity)
  have one := chance_le_add (E := fun o _ => ¬ Done ρ msg n o) (E₁ := fun (o : Output G) z => o.1.1.committee ≠ D.committee ∨ Void z)
    (E₂ := fun (y : RunSummary G) z => (∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ z.2.reports) (network D n) (Find.modelFrom B (n + 1)) dt fun g => by
    have tale : avg (lawWith (step Task.plan (strict G g)) (network D n ()) (.empty, GameState.init.2, false))
        (fun r => mark1 ((∃ x ∈ r.1.1.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports)) ≤
        avg (lawWith (step Task.plan (strict G g)) (Find.modelFrom B (n + 1) ()) (.empty, GameState.init.2, false))
          fun r => mark1 ((∃ x ∈ r.1.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, r.1.1) ∈ r.2.2.1.reports) := by
      refine le_trans ?_ (show avg (lawWith (step Task.plan (strict G g)) (B.lift.withFirstBatches n ()) (.empty, GameState.init.2, false))
        (fun r => mark1 ((∃ x ∈ r.1.1.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports)) ≤ _ from ?_)
      swap
      · rw [besideT_drop, beside_drop, lawWith_map, lawWith_map, avg_map, avg_map, drop_bind, drop_bind]
        refine ((meanOf_bind _ (fun (y : KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (SessionRecord G)) z => mark1 ((∃ x ∈ y.2.1.2, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ z.2.1.reports)) ..).trans_le
          (avg_le_avg fun r _ => ?_)).trans_eq (meanOf_bind _ (fun (y : KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (SessionRecord G)) z => mark1 ((∃ x ∈ y.2.1.2, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ z.2.1.reports)) ..).symm
        rw [drop_bind, drop_bind, meanOf_bind, meanOf_bind]
        simp only [drop_pure, meanOf_pure]
        simpa only [false_or, meanOf] using early_stop_le _ _ _ n _ False _ _ _
      rw [network, Cheaters.withRecords]
      erw [lawWith_bind]
      refine (avg_bind ..).trans_le (avg_le_avg fun y _ => avg_le_of _ _ _ fun r hr => ?_)
      erw [lawWith_bind] at hr
      obtain ⟨y', hy', hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      cases (PMF.mem_support_pure_iff ..).1 hr
      rw [tail_same _ _ _ hy']
    refine le_trans ?_ (add_le_add (add_le_add le_rfl tale) (Correct.lost_le (g := g) hG (network D n)))
    rw [Hop.val, ← avg_add', ← avg_add']
    refine avg_le_avg fun r hr => ?_
    by_cases l : r.2.2.2 = true
    · rw [if_pos l]; exact le_add_left (mark1_le _)
    by_cases k : r.1.1.1.committee = D.committee
    · rcases network_rule hG hρ (msg := msg) (fun _ => rfl) room choice hr (by simpa using l) k with h | h | h
      · rw [mark1_neg (not_not.2 (show Done ρ msg n r.1 from h))]; exact zero_le
      · rw [mark1_pos (.inr h : _ ∨ _)]; exact le_add_right (le_add_right (mark1_le _))
      · rw [mark1_pos h]; exact le_add_right (le_add_left (mark1_le _))
    · rw [mark1_pos (.inl k : _ ∨ _)]; exact le_add_right (le_add_right (mark1_le _))
  have two := chance_le_add (E := fun (o : Output G) z => o.1.1.committee ≠ D.committee ∨ Void z) (E₁ := fun o _ => o.1.1.committee ≠ D.committee)
    (E₂ := fun (_ : Output G) z => Void z) (network D n) (network D n) ENNReal.zero_ne_top fun g => by
    intro L
    rw [add_zero, ← avg_add']
    refine avg_le_avg fun r _ => ?_
    by_cases a : r.1.1.1.committee ≠ D.committee <;> by_cases b : Void (r.2.1, r.2.2.1) <;> simp [a, b, mark1]
  have k' : (Correct.watched fun (o : Output G) _ => pure (decide (o.1.1.committee ≠ D.committee))).chance (network D n) ≤ εk := key
  have f' : (Correct.watched fun (y : RunSummary G) z => pure (decide ((∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ z.2.reports))).chance
      (Find.modelFrom B (n + 1)) ≤ blameError G + ((n + 1 : ℕ) : ℝ) / 2 ^ (22.88 : ℝ) := by
    refine le_of_eq_of_le (congrArg (fun l => (Correct.watched l).chance (Find.modelFrom B (n + 1))) (funext₂ fun y z => congrArg pure ?_)) find
    exact decide_eq_decide.2 .rfl
  have v' : (Correct.watched fun (_ : Output G) z => pure (decide (Void z))).chance (network D n) ≤ εv := void
  change (Correct.watched fun o _ => pure (decide ¬ Done ρ msg n o)).chance (network D n) ≤ _
  push_cast at f'
  simp only [ENNReal.toReal_zero] at two
  linarith
end MoulinHelped.Live
