import MoulinHelped.Strong.Statement
import MoulinHelped.Proof.TopCallsProfiles
import MoulinHelped.Strong.Proof.TightLong
import MoulinMajority.Proof.KeyOnly.RowTop
/-! # The simulator's calls -/
open Common.Hop MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority (Vals)
open MoulinMajority.Strong (Many outnumber idealGame oneKey twin keyLoss)
open MoulinHelped.Fast.Top
open Classical Shared.Games Moulin.Proof Common
open Common.Hop.Pass (spends_up)
variable {G : Setup}

section
variable {e : Call → Bool} {A B : ℕ} (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include ha hb
theorem spends_pad (r : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (hs : s.Tame) :
    Law.Spends e (pad r f x s) (32 * B) fun y _ => y.2.Tame := by
  unfold pad
  split
  · dsimp only
    have last (s' : State G) (h' : s'.Tame) (n : ℕ) : Law.Spends e (viaIdeal (State.ideal r f x s')) n fun y _ => y.2.Tame :=
      spends_of_both (calls_boxed ha (calls_ideal ..)) (leaves_via (leaves_ideal h' ..)) (by simp) fun _ _ h _ => h
    split
    · exact Law.spends_bind.2 (spends_of_both (P' := fun _ => True) (calls_sim_calls hb ..) (leaves_true _) (by split <;> omega)
        fun v m _ _ => last _ (by exact ⟨hs.runs, hs.waits⟩) m)
    · exact last _ (by exact ⟨hs.runs, hs.waits⟩) _
  · exact hs
theorem spends_late (i : ℕ) (x : Vals) (p : PostCommit G Unit) : ∀ (s : State G) (n : ℕ), s.Tame → Fine p n (fun _ _ => True) →
    Law.Spends e (State.fastSettle hooks i x p s) (A * n + 32 * B) fun y _ => y.2.Tame := by
  induction p with
  | done _ => intro s n hs _; exact hs
  | fail => intro s n hs _; exact hs
  | send f k _ =>
    intro s n hs hp
    simp only [State.fastSettle]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some r =>
      have hrun := hs.runs r (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      refine Law.spends_map.2 (spends_up (spends_pad ha hb r f x s hs) ?_ fun y m m' h' _ => ?_)
      · omega
      · obtain ⟨v, s'⟩ := y
        refine ⟨calm_set h'.runs i _ hrun, fun z hz r' l' => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hp r' l'
        · exact h'.waits z hz r' l'
  | ask z k ih =>
    intro s n hs hp
    simp only [State.fastSettle]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some r =>
      refine Law.spends_bind.2 (spends_of_both (calls_boxed ha (calls_serve s r z)) (leaves_via (leaves_serve s r z))
        (by have := Nat.mul_le_mul_left A hp.1; omega) fun y m hy hm => ?_)
      obtain ⟨y, s'⟩ := y
      have e : A * (n - z.cost) + A * z.cost = A * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hp.1]
      exact spends_up (ih y s' (n - z.cost) (tame_served hs hy) (hp.2 y)) (by omega) fun _ _ _ h _ => h
theorem counts_mode : (mode (hooks : Hooks G OverIdeal) Sim.firstCommit).Counts e State.Tame (8 * B) (A * 1024 + 32 * B) := by
  have m := mode_counts (counts_sim (G := G) ha hb) Sim.firstCommit (F := 8 * B) fun w r κ hr => calls_first hb w r κ hr
  refine ⟨m.table, m.dith, m.takes, m.first, fun x s hs => ?_, fun x s hs => ?_⟩
  · show Law.Spends e (State.enter hooks x s) _ _
    rw [Tight.enter_hooks]; exact m.enter x s hs
  show Law.Spends e (State.answer hooks x s) _ _
  by_cases c : Brief' x
  swap; · rw [Tight.answer_hooks x s c]; exact m.after x s hs
  cases x with
  | fastSign i ts msg x =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some run =>
      dsimp only
      have hrun := hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      cases hk : run.result with
      | none => exact hs
      | some o =>
        cases o with
        | none => exact hs
        | some pool =>
          dsimp only
          split_ifs
          all_goals first
            | exact hs
            | exact spends_late ha hb _ x _ _ 1024 ⟨calm_append (calm_set hs.runs i
                { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
                ⟨run.party, ⟨run.transcript.task, { request := (ts, msg), fast := true } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl,
                hs.waits⟩ (calm_short ..)
  | fastNext i r x =>
    simp only [State.answer]
    split
    · rename_i run k e
      obtain ⟨hr, hk⟩ := Prod.mk.inj e
      obtain ⟨y, hy, rfl⟩ := mem_of_lookup hk
      exact spends_late ha hb _ x _ _ 1024 ⟨calm_set hs.runs i _ (hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)),
        fun z hz => hs.waits z (List.mem_of_mem_filter hz)⟩ (hs.waits y hy r 0)
    · exact hs
  | _ => simp [Brief'] at c
end
theorem steps_simulator {c : Call ⊕ Empty → Bool} {A B w : ℕ} (ha : ∀ z, (c (.inl (.ora z))).toNat ≤ A)
    (hb : ∀ x, x.isOra = false → (c (.inl x)).toNat ≤ B) (hw : A * 1024 + 32 * B ≤ w) :
    (simulator G).Steps Move.isOra c (fun z => z.1.Oks ∧ z.2.Tame) w where
  first _ := calm_init
  host x s _ hs := spends_lowered (spends_up (Law.spends_map.2 (spends_answerW (counts_mode (e := fun y => c (.inl y)) ha hb) Task.plan x s.1 s.2 hs.1 hs.2
    (by omega))) hw fun _ _ _ h _ => h)
  last _ _ _ := trivial
theorem reads_simulator : (simulator G).Reads Move.isOra Call.isOra (fun _ => ()) ansSim id := by
  refine ⟨fun s x h => ?_, reads_sim.weigh⟩
  cases x with
  | online y => cases y <;> first | rfl | cases h
  | _ => cases h
theorem counted (G : Setup) : (simulator G).Steps Move.isOra (Sum.elim Call.isOra fun _ => true) (fun z => z.1.Oks ∧ z.2.Tame) 1024 ∧
    (simulator G).Steps Move.isOra (onBelow (!Call.isOra ·)) (fun z => z.1.Oks ∧ z.2.Tame) 32 :=
  ⟨steps_simulator (A := 1) (B := 0) (fun _ => le_rfl) (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num),
    steps_simulator (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)⟩
theorem passes_simulator : MoulinMajority.KeyOnly.Forwards (simulator G) Move.isOra MoulinMajority.IdealSigner.Call.isOra := fun x s h => by
  rcases x with _ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _) <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
end MoulinHelped.Strong
