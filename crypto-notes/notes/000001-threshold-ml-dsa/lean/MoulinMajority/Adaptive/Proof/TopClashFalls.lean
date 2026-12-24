import MoulinMajority.Adaptive.Proof.TopPlan
import MoulinMajority.Adaptive.Static.Proof.TopClashAll
/-! # Two messages with one μ, in the game with falls -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Share (leaves_logger calls_lower)
open Common.Hop.Pass (spends_up)
variable {G : Setup}

/-- The forgery is on a new message whose μ is not new. -/
def Stand.clash (o : Win) (z : Stand G) : X Bool := letI := Bad.of z.fallen; MoulinMajority.Adaptive.clash o z.s
theorem wins_le (O : Oracles) (o : Win) (z : Stand G) :
    fixed O (z.wins false o) true ≤ fixed O (z.wins true o) true + fixed O (z.clash o) true := by
  let _ := Bad.of z.fallen
  unfold Stand.wins Stand.clash
  by_cases c : z.Counts o
  · simp only [c, if_true]; exact verdict_le O o z.s
  · simp only [c, if_false]; exact le_self_add
open Shared.Gauss in
theorem splitFalls (A : Attacker G Win) :
    (gameFalls (Stand.wins false)).chance A ≤ (gameFalls (Stand.wins true)).chance A + (gameFalls Stand.clash).chance A := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have F (last : Win → Stand G → Box.X Bool) := tools.fixes _ _ _ _ _ _ _ Box.Ora.law (pure ((), Stand.init)) Stand.answer last A
  have e (last : Win → Stand G → Box.X Bool) : (gameFalls last).chance A =
      (lazy Box.Ora.law (play (pure ((), Stand.init)) Stand.answer last A) (fun _ => none) true).toReal := (F last).2.1
  have := (F (Stand.wins false)).2.2
    (play (pure ((), Stand.init)) Stand.answer (Stand.wins false) A)
    (play (pure ((), Stand.init)) Stand.answer (Stand.wins true) A)
    (play (pure ((), Stand.init)) Stand.answer Stand.clash A) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top
    fun O => by
      simp only [play, pure_bind, one_mul, add_zero, Up.fixed_bind, bind_true]
      rw [← Core.avg_add]
      exact Core.avg_mono fun r => wins_le O r.1 r.2
  rw [e, e, e]
  simpa only [ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this

section
variable [Bad]
theorem good_open (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) : Good s (State.open realHooks c ts msg s) := by
  dsimp only [State.open]
  split
  · split
    · split_ifs
      · rw [map_eq_pure_bind]
        exact good_bind ((good_settle _ _ _).of_same rfl) fun r => good_pure _ rfl
      · exact good_pure _ rfl
    · exact good_pure _ rfl
  · exact good_pure _ rfl
theorem goodT_begin {μ : Mode G (StateT (State G) X)} (hμ : ModeGood μ) (j : Party G) (t : Task G) (w : World G) : GoodT (begin μ j t w) := by
  dsimp only [begin]
  refine goodT_bind (hμ.takes t j) fun b => ?_
  split_ifs
  · exact goodT_settleW hμ _ _ _ _
  · exact goodT_pure _
variable {Q : Type} {R : Q → Type} {c : Q → Bool}
theorem spends_open {η : Hooks G (Prog Q R)} {a b : ℕ} (hη : η.Counts c a b) (i : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) (hs : s.Tame) :
    Law.Spends c (State.open η i ts msg s) (a * 1024 + b) fun y _ => y.2.Tame := by
  simp only [State.open]
  cases hr : s.runs[i]? with
  | none => exact hs
  | some run =>
    dsimp only
    have hrun := hs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
    cases hk : run.result with
    | none => exact hs
    | some o =>
      cases o with
      | none => exact hs
      | some pool =>
        dsimp only
        split_ifs
        · exact Law.spends_map.2 (spends_settle hη _ _ _ 1024 (calm_append (calm_set hs i
            { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
            ⟨run.party, ⟨run.transcript.task, { request := (ts, msg) } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl)
            (calm_map (calm_signing ..) _))
        · exact hs
theorem spends_begin {σ : Type} {μ : Mode G (StateT σ (Prog Q R))} {I : σ → Prop} {F N : ℕ} (hμ : μ.Counts c I F N) (j : Party G) (t : Task G)
    (w : World G) (s : σ) (hw : w.Oks) (hs : I s) : Law.Spends c ((begin μ j t w).run s) F fun y _ => y.1.2.Oks ∧ I y.2 := by
  simp only [begin]
  refine spends_free (hμ.takes t j s hs) fun y h => ?_
  split
  · rename_i hc
    refine spends_wsettle hμ _ _ _ _ _ (fun b hb => ?_) hc.1 h
    rcases List.mem_append.1 hb with hb | hb
    · exact hw b hb
    · rw [List.mem_singleton.1 hb]; exact hc.1
  · exact ⟨hw, h⟩
end

theorem answer_logged (x : Act G) (z : Stand G) (L) (h : Logged z.s L) :
    Leaves (fun r => Logged r.1.2.s r.2) ((Stand.answer x z).serve (logger Up.watched) L) := by
  let _ := Bad.of z.fallen
  have up {α β : Type} {p : X α} {f : α → β × Stand G} {P : α → State G} (hp : Leaves (fun r => Logged (P r.1) r.2) (p.serve (logger Up.watched) L))
      (e : ∀ a, (f a).2.s = P a) : Leaves (fun r => Logged r.1.2.s r.2) ((f <$> p).serve (logger Up.watched) L) := by
    rw [map_eq_pure_bind, Up.serve_bind]
    exact leaves_bind hp fun r hr => hr.same (congrArg State.sessions (e r.1))
  cases x with
  | fall j =>
    simp only [Stand.answer]
    split_ifs
    · exact h.same rfl
    · exact h
  | move x =>
    cases x with
    | start j t => exact up (goodT_begin modeGood_real j t z.w z.s L h) fun _ => rfl
    | reply c r p => exact up (host_logged (.reply c r (z.names c p)) (z.w, z.s) L h) fun _ => rfl
    | abort c => exact up (host_logged (.abort c) (z.w, z.s) L h) fun _ => rfl
    | look => exact up (host_logged .look (z.w, z.s) L h) fun _ => rfl
    | online y =>
      cases y with
      | sign c ts msg => exact up (good_open c ts msg z.s L h) fun _ => rfl
      | ora y => exact up (host_logged (.online (.ora y)) (z.w, z.s) L h) fun _ => rfl
      | next c r p => exact up (host_logged (.online (.next c r p)) (z.w, z.s) L h) fun _ => rfl
      | look => exact up (host_logged (.online .look) (z.w, z.s) L h) fun _ => rfl
theorem without_calm {z : Stand G} (h : z.w.Oks ∧ z.s.Tame) (j : Party G) : (z.without j).w.Oks ∧ (z.without j).s.Tame := by
  refine ⟨fun a ha => ?_, fun a ha k hk => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact h.1 b hb
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    split_ifs at hk
    · cases hk
    · exact h.2 b hb k hk
theorem answer_spends (c : Ora → Bool) (x : Act G) (z : Stand G) (h : z.w.Oks ∧ z.s.Tame) :
    Law.Spends c (Stand.answer x z) 1024 fun y _ => y.2.w.Oks ∧ y.2.s.Tame := by
  let _ := Bad.of z.fallen
  have old (x : Move G) : Law.Spends c (host (mode realHooks fun _ _ _ => pure 0) x (z.w, z.s)) 1024 fun y _ => y.2.1.Oks ∧ y.2.2.Tame :=
    spends_host (counts_real c) (fun _ _ _ => pure 0) (F := 0) (fun _ _ _ _ => trivial) (Nat.zero_le _) x (z.w, z.s) h
  cases x with
  | fall j =>
    simp only [Stand.answer]
    split_ifs
    · exact without_calm h j
    · exact h
  | move x =>
    cases x with
    | start j t =>
      exact Law.spends_map.2 (spends_up (spends_begin (mode_counts (counts_real c) (fun _ _ _ => pure 0) (F := 0) fun _ _ _ _ => trivial)
        j t z.w z.s h.1 h.2) (Nat.zero_le _) fun _ _ _ h _ => h)
    | reply i r p => exact Law.spends_map.2 (old (.reply i r (z.names i p)))
    | abort i => exact Law.spends_map.2 (old (.abort i))
    | look => exact Law.spends_map.2 (old .look)
    | online y =>
      cases y with
      | sign i ts msg => exact Law.spends_map.2 ((spends_open (counts_real c) i ts msg z.s h.2).imp fun _ _ t => ⟨h.1, t⟩)
      | ora y => exact Law.spends_map.2 (old (.online (.ora y)))
      | next i r p => exact Law.spends_map.2 (old (.online (.next i r p)))
      | look => exact Law.spends_map.2 (old (.online .look))
theorem clash_leFalls (A : Attacker G Win) (v : Gains) (M : ℕ) (hv : v.Bounds Act.isOra A) (hM : Sends Act.isOra A M) :
    (gameFalls Stand.clash).chance A ≤ v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  let _ := Bad.of (G := G) ∅
  show (Game.on Ora.law (pure ((), Stand.init)) Stand.answer Stand.clash).chance A ≤ _
  refine Tools.collide_le Ora.law (pure ((), Stand.init)) Stand.answer A Up.watched tools Act.isOra Stand.clash
    Up.mark (fun z L => Logged z.s L) (fun _ h => nomatch h) ?_ (fun x s L _ h => answer_logged x s L h)
    (fun o z L h => @last_logged (Bad.of z.fallen) G o (z.w, z.s) L h) v 1 _ _ (by positivity) ?_ hv ?_ ?_
  · intro x s L hx h
    rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | exact fun _ => h | cases hx
  · intro x s hx
    rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;>
      first | exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | cases hx
  · intro z z' y a b _
    cases z <;> first | exact Up.take_mass _ | cases a
  · refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun z : Stand G => z.w.Oks ∧ z.s.Tame) 1024 ⟨?_, ?_, ?_⟩
    · intro _
      exact calm_init
    · intro x s _ hs
      exact spends_lower (answer_spends _ x s hs)
    · intro o s _
      exact calls_lower _ (@calls_clash (Bad.of s.fallen) G _ o s.s)
theorem clashesFalls : ClashesFalls := fun _ A v M hv hM => (splitFalls A).trans (add_le_add le_rfl (clash_leFalls A v M hv hM))
end MoulinMajority.Adaptive
