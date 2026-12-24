import NilasRoot.Proof.MoulinMajority
import MoulinMajority.Threshold.Proof.Calls
/-! # The calls of one step of majority Moulin, on every branch

The counts of `MoulinMajority.Threshold.Proof.Calls` speak of the draws that can occur. Their invariant reads no draw, so they hold on
every branch. A step makes one move of the engine, and looks call no oracle. -/
open Moulin.Proof.Box
noncomputable section
namespace Common.Full
variable {Q : Type} {R : Q → Type} {α β : Type} {o : Q → Bool}
/-- `Law.Spends` on every branch of a draw. -/
def Spends (o : Q → Bool) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw _ k, n, P => ∀ b, Spends o (k b) n P
  | .ask x k, n, P => (o x).toNat ≤ n ∧ ∀ r, Spends o (k r) (n - (o x).toNat) P
theorem Spends.imp {p : Prog Q R α} {n : ℕ} {P P' : α → ℕ → Prop} (h : Spends o p n P) (i : ∀ a m, P a m → P' a m) :
    Spends o p n P' := by
  induction p generalizing n with
  | ret a => exact i _ _ h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Spends.add {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (h : Spends o p n P) (c : ℕ) :
    Spends o p (n + c) fun a m => ∃ j, P a j ∧ m = j + c := by
  induction p generalizing n with
  | ret a => exact ⟨n, h, rfl⟩
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => by
      rw [Nat.sub_add_comm h.1]; exact ih r (h.2 r)⟩
theorem spends_bind {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} :
    Spends o (p.bind f) n P ↔ Spends o p n fun a m => Spends o (f a) m P := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem spends_map {p : Prog Q R α} {f : α → β} {n : ℕ} {P : β → ℕ → Prop} :
    Spends o (f <$> p) n P ↔ Spends o p n fun a m => P (f a) m := spends_bind
theorem spends_of_calls {p : Prog Q R α} {k n : ℕ} {P : α → ℕ → Prop} (h : Prog.Calls o p k) (l : k ≤ n)
    (i : ∀ a m, n - k ≤ m → P a m) : Spends o p n P := by
  induction p generalizing k n with
  | ret a => exact i _ _ (Nat.sub_le ..)
  | draw p k ih => exact fun b => ih b (h b) l i
  | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _) fun a m hm =>
      i a m (by have := h.1; omega)⟩
theorem spends_up {c : Q → Bool} {p : Prog Q R β} {P P' : β → ℕ → Prop} {n n' : ℕ} (h : Spends c p n P) (l : n ≤ n')
    (up : ∀ b m m', P b m → m + (n' - n) = m' → P' b m') : Spends c p n' P' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (h.add d).imp fun b m ⟨j, e, e'⟩ => up b j m e (by omega)
theorem calls_one {c : Q → Bool} (x : Q) : Prog.Calls c (call x : Prog Q R (R x)) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem calls_sample {c : Q → Bool} {n : ℕ} (p : PMF α) : Prog.Calls c (sample p : Prog Q R α) n := fun _ => trivial
theorem ends {c : Q → Bool} {p : Prog Q R α} {n : ℕ} {P : α → Prop} (h : Spends c p n fun a _ => P a) : NilasRoot.Ends true c p n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Common.Full
namespace MoulinMajority.Port
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Full (calls_one calls_sample spends_up)
variable {G : Setup} {Q σ : Type} {R : Q → Type} {α β : Type}
structure HC (η : Hooks G (Prog Q R)) (c : Q → Bool) (a b : ℕ) : Prop where
  lift : ∀ {β : Type} (p : Box.X β) n, Prog.Calls (fun _ => true) p n → Prog.Calls c (η.lift p) (a * n)
  leaves : ∀ {β : Type} (p : Box.X β) (P : β → Prop), Leaves P p → Leaves P (η.lift p)
  wide : ∀ h, Prog.Calls c (η.wideMask h) 0
  before : ∀ r x s, s.Tame → Full.Spends c (η.before r x s) (if x.costly then b else 0) fun s' _ => s'.Tame

theorem spends_of_both {p : Prog Q R α} {c : Q → Bool} {k n : ℕ} {P' : α → Prop} {P : α → ℕ → Prop}
    (h : Prog.Calls c p k) (l : Leaves P' p) (hk : k ≤ n) (i : ∀ x m, P' x → n - k ≤ m → P x m) : Full.Spends c p n P := by
  induction p generalizing k n with
  | ret x => exact i x n l (Nat.sub_le ..)
  | draw p f ih => exact fun b => ih b (h b) (l b) hk i
  | ask x f ih => exact ⟨h.1.trans hk, fun r => ih r (h.2 r) (l r) (Nat.sub_le_sub_right hk _) fun y m hy hm =>
      i y m hy (by have := h.1; omega)⟩
theorem calls_serve (s : State G) (a : OnlineRun G) (x : Ask) : Prog.Calls (fun _ => true) (s.serve a x) x.cost := by
  cases x with
  | matrix rho => exact Prog.Calls.map (calls_one _)
  | weights rid ω => exact Prog.Calls.map (calls_one _)
  | spend key A msg => exact Prog.Calls.map ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩
  | offsets r A mu wt =>
    refine Prog.Calls.map (Prog.Calls.mono (Prog.Calls.each (a := 32) fun τ => ?_) (by simp [Ask.cost]))
    cases wt τ with
    | none => trivial
    | some w =>
      exact Prog.Calls.bind_le (Prog.Calls.each (a := 1) fun _ => (calls_one _).map)
        (fun _ => Prog.Calls.bind (Prog.Calls.each (a := 1) fun _ => (calls_one _).map) fun _ => .pure _ 0) (by omega)
  | store key share => trivial
  | report key => trivial
section
variable {η : Hooks G (Prog Q R)} {c : Q → Bool} {a b : ℕ} (hη : HC η c a b)
include hη
theorem spends_settle (i : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ (s : State G) (n : ℕ), s.Tame → Fine p n (fun _ _ => True) →
    Full.Spends c (State.settle η i p s) (a * n + b) fun y _ => y.2.Tame := by
  induction p with
  | done x => intro s n hs _; exact calm_modify hs i x
  | fail => intro s n hs _; exact hs
  | send f k ih =>
    intro s n hs hp
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some r =>
      refine Full.spends_bind.2 (spends_up (hη.before r f.step s hs) ?_ fun s' m m' h' _ => ?_)
      · split <;> omega
      · exact calm_set h' i _ fun k' hk' r l => by cases hk'; exact hp r l
  | ask x k ih =>
    intro s n hs hp
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some r =>
      have e : a * (n - x.cost) + a * x.cost = a * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hp.1]
      refine Full.spends_bind.2 (spends_of_both (hη.lift _ _ (calls_serve s r x)) (hη.leaves _ _ (leaves_serve s r x))
        (by have := Nat.mul_le_mul_left a hp.1; omega) fun y m hy hm => ?_)
      obtain ⟨y, s'⟩ := y
      have hs' : s'.Tame := by unfold State.Tame; rw [show s'.runs = s.runs from hy]; exact hs
      exact spends_up (ih y s' (n - x.cost) hs' (hp.2 y)) (by omega) fun _ _ _ h _ => h
theorem spends_settle_plain (i : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) (hs : s.Tame) (hp : p.Plain)
    (hc : Tame p) : Full.Spends c (State.settle η i p s) 0 fun y _ => y.2.Tame := by
  cases p with
  | send f k =>
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some r =>
      have := hη.before r f.step s hs
      rw [show f.step.costly = false from hp] at this
      exact Full.spends_bind.2 (this.imp fun s' m h' => calm_set h' i _ fun k' hk' r l => by cases hk'; exact hc r l)
  | _ => exact hp.elim
end
section
variable {η : Hooks G (Prog Q R)} {c : Q → Bool} {a b : ℕ} (hη : HC η c a b)
include hη
theorem spends_enter (e : Entry G) (s : State G) (hs : s.Tame) : Full.Spends c (State.enter η e s) 0 fun y _ => y.2.Tame := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  have go (p : PostCommit G (Option ReadyBatch)) (own : OutputShares) (hp : p.Plain) (hc : Tame p) :
      Full.Spends c (State.settle η s.runs.length p { s with runs := s.runs ++ [⟨j, ⟨t, past⟩, (no, own), [], none, none⟩] })
        0 fun y _ => y.2.Tame :=
    spends_settle_plain hη _ _ _ (calm_append hs _ rfl) hp hc
  cases t with
  | keygen ρ =>
    simp only [State.enter]
    exact Full.spends_bind.2 (Full.spends_map.2 (Full.spends_of_calls (hη.wide _) le_rfl fun w m _ =>
      spends_up (go _ _ ((plain_keying ..).map _) (calm_map (calm_keying (.keygen ρ) j _ no of) _)) (Nat.zero_le _) fun _ _ _ h _ => h))
  | batch S key K =>
    simp only [State.enter]
    exact go _ _ ((plain_loading ..).map _) (calm_map (calm_loading (.batch S key K) j key _ told) _)
  | reshare S key ρ =>
    simp only [State.enter]
    exact go _ _ ((plain_handing ..).map _) (calm_map (calm_handing (.reshare S key ρ) j key ρ no) _)
theorem spends_answer (x : OnlineMove G) (s : State G) (hs : s.Tame) :
    Full.Spends c (State.answer η x s) (a * 1024 + b) fun y _ => y.2.Tame := by
  cases x with
  | ora z =>
    simp only [State.answer]
    exact Full.spends_map.2 (Full.spends_of_calls (hη.lift _ 1 (calls_one _))
      (le_trans (Nat.mul_le_mul_left a (by norm_num : 1 ≤ 1024)) (Nat.le_add_right _ _)) fun _ _ _ => hs)
  | look => exact hs
  | next i r p =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some run =>
      dsimp only
      have hrun := hs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      cases ht : run.take s.tags (fun _ => False) r p with
      | none => exact hs
      | some y =>
        dsimp only
        cases y with
        | inl w => exact calm_set hs i _ fun k hk => by cases hk
        | inr q =>
          obtain ⟨k, hk, l, rfl⟩ := take_gives_inr ht
          refine spends_settle hη i _ _ 1024 ?_ (hrun k hk r l)
          exact calm_set hs i _ fun k hk => by cases hk
  | sign i ts msg =>
    simp only [State.answer]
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
          all_goals first
            | exact hs
            | exact spends_settle hη _ _ _ 1024 (calm_append (calm_set hs i
                { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
                ⟨run.party, ⟨run.transcript.task, { request := (ts, msg) } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl)
                (calm_map (calm_signing ..) _)
end
section
variable {c : Q → Bool}
theorem spends_run_bind {x : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} {s : σ} {n : ℕ}
    {P : β × σ → ℕ → Prop} (h : Full.Spends c (x.run s) n fun y m => Full.Spends c ((f y.1).run y.2) m P) :
    Full.Spends c ((x >>= f).run s) n P := Full.spends_bind.2 h
theorem spends_run_pure_bind {a : α} {f : α → StateT σ (Prog Q R) β} {s : σ} {n : ℕ} {P : β × σ → ℕ → Prop}
    (h : Full.Spends c ((f a).run s) n P) : Full.Spends c ((pure a >>= f).run s) n P := h
theorem spends_run_map {x : StateT σ (Prog Q R) α} {f : α → β} {s : σ} {n : ℕ} {P : β × σ → ℕ → Prop}
    (h : Full.Spends c (x.run s) n fun y m => P (f y.1, y.2) m) : Full.Spends c ((f <$> x).run s) n P := Full.spends_bind.2 h
theorem spends_free {x : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} {s : σ} {n : ℕ}
    {P : β × σ → Prop} {Q' : α × σ → Prop} (h0 : Full.Spends c (x.run s) 0 fun y _ => Q' y)
    (h : ∀ y, Q' y → Full.Spends c ((f y.1).run y.2) n fun z _ => P z) : Full.Spends c ((x >>= f).run s) n fun z _ => P z :=
  spends_run_bind (spends_up h0 (Nat.zero_le _) fun y m m' hy e => spends_up (h y hy) (by omega) fun _ _ _ h _ => h)
end

section
variable {c : Q → Bool} {μ : Mode G (StateT σ (Prog Q R))} {I : σ → Prop} {F N : ℕ}
structure MC (μ : Mode G (StateT σ (Prog Q R))) (c : Q → Bool) (I : σ → Prop) (F N : ℕ) : Prop where
  table : ∀ w s, I s → Full.Spends c ((μ.table w).run s) 0 fun y _ => I y.2
  dith : ∀ w a s, I s → Full.Spends c ((μ.dither w a).run s) 0 fun y _ => I y.2
  takes : ∀ t j s, I s → Full.Spends c ((μ.takes t j).run s) 0 fun y _ => I y.2
  first : ∀ w a κ s, a.transcript.task.Ok → I s → Full.Spends c ((μ.firstCommit w a κ).run s) F fun y _ => I y.2
  enter : ∀ e s, I s → Full.Spends c ((μ.enter e).run s) 0 fun y _ => I y.2
  after : ∀ x s, I s → Full.Spends c ((μ.online x).run s) N fun y _ => I y.2
variable (hμ : MC μ c I F N)
include hμ
theorem spends_pass (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : σ) (ha : a.transcript.task.Ok) (hs : I s) :
    Full.Spends c ((World.commit w μ a κ).run s) F fun y _ => y.1.2.runs = w.runs ∧ I y.2 := by
  unfold World.commit
  cases hr : a.transcript.sid with
  | none => exact ⟨rfl, hs⟩
  | some J =>
    dsimp only [Option.elim]
    split
    · refine spends_run_pure_bind ?_
      exact spends_run_map (spends_up (hμ.enter _ s hs) (Nat.zero_le _) fun b m m' hb _ => ⟨rfl, hb⟩)
    · refine spends_run_bind (spends_run_map (Full.Spends.imp (hμ.first w a κ s ha hs) fun y m h => ?_))
      exact spends_run_map (spends_up (hμ.enter _ _ h) (Nat.zero_le _) fun b m m' hb _ => ⟨rfl, hb⟩)
theorem spends_wsettle (w : World G) (i : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (s : σ) (hw : w.Oks)
    (ha : a.transcript.task.Ok) (hs : I s) : Full.Spends c ((World.settle w μ i a p).run s) F fun y _ => y.1.2.Oks ∧ I y.2 := by
  cases p with
  | send m k => exact ⟨fun b hb => (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; exact ha, hs⟩
  | done κ =>
    exact (spends_pass hμ { w with runs := w.runs.set i { a with result := κ } } { a with result := κ } κ s ha hs).imp
      fun y _ h => ⟨fun b hb => by
      rw [h.1] at hb
      exact (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; exact ha, h.2⟩
  | fail => exact ⟨fun b hb => (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; exact ha, hs⟩
  | ask x k => exact x.elim
theorem spends_answerW (ρ : Task G → Plan) (x : Move G) (w : World G) (s : σ) (hw : w.Oks) (hs : I s) (hFN : F ≤ N) :
    Full.Spends c ((answer ρ μ x w).run s) N fun y _ => y.1.2.Oks ∧ I y.2 := by
  cases x with
  | online x => exact spends_run_map ((hμ.after x s hs).imp fun y _ h => ⟨hw, h⟩)
  | look => exact ⟨hw, hs⟩
  | abort i =>
    simp only [answer]
    cases hr : w.runs[i]? with
    | none => exact ⟨hw, hs⟩
    | some a =>
      have ha : a.transcript.task.Ok := hw a (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      exact ⟨fun b hb => (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; exact ha, hs⟩
  | start j t =>
    simp only [answer]
    refine spends_free (hμ.takes t j s hs) fun y h => ?_
    split
    · rename_i hc
      refine spends_up (spends_wsettle hμ _ _ _ _ _ (fun b hb => ?_) hc.1 h) hFN fun _ _ _ h _ => h
      rcases List.mem_append.1 hb with hb | hb
      · exact hw b hb
      · rw [List.mem_singleton.1 hb]; exact hc.1
    · exact ⟨hw, h⟩
  | reply i r p =>
    simp only [answer]
    cases hr : w.runs[i]? with
    | none => exact ⟨hw, hs⟩
    | some a =>
      dsimp only
      have ha : a.transcript.task.Ok := hw a (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      have hset (y : PrepRun G) (hy : y.transcript.task = a.transcript.task) : ∀ b ∈ w.runs.set i y, b.transcript.task.Ok := fun b hb =>
        (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; rw [hy]; exact ha
      split
      all_goals first | exact ⟨hw, hs⟩ | skip
      split
      all_goals first | exact ⟨hset _ rfl, hs⟩ | skip
      rename_i k _
      have fin (W : World G) (hW : W.runs = w.runs) (b' : PrepRun G) (hb : b'.transcript.task = a.transcript.task) (s' : σ) (hs' : I s') :
          Full.Spends c ((W.settle μ i b' k).run s') N fun y _ => y.1.2.Oks ∧ I y.2 :=
        spends_up (spends_wsettle hμ W i b' k s' (fun b hb' => hw b (hW ▸ hb')) (hb ▸ ha) hs') hFN fun _ _ _ h _ => h
      split
      · split
        · refine spends_run_pure_bind ?_
          split
          · exact spends_free (hμ.dith _ _ _ hs) fun z hz => fin _ (by rfl) _ (by rfl) _ hz
          · exact spends_run_pure_bind (fin _ (by rfl) _ (by rfl) _ hs)
        · refine spends_free (Q' := fun y => y.1.runs = w.runs ∧ I y.2)
            (spends_run_map ((hμ.table _ s hs).imp fun _ _ h => ⟨rfl, h⟩)) fun y hy => ?_
          split
          · exact spends_free (hμ.dith _ _ _ hy.2) fun z hz => fin _ hy.1 _ (by rfl) _ hz
          · exact spends_run_pure_bind (fin _ hy.1 _ (by rfl) _ hy.2)
      · refine spends_run_pure_bind ?_
        split
        · exact spends_free (hμ.dith _ _ _ hs) fun z hz => fin _ (by rfl) _ (by rfl) _ hz
        · exact spends_run_pure_bind (fin _ (by rfl) _ (by rfl) _ hs)
end

theorem calls_true {c : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Prog.Calls (fun _ => true) p n) : Prog.Calls c p n := by
  induction p generalizing n with
  | ret _ => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.1, fun r => Prog.Calls.mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le (c x)) n)⟩
theorem counts_real (c : Box.Ora → Bool) : HC (realHooks : Hooks G Box.X) c 1 0 where
  lift p n h := by rw [Nat.one_mul]; exact calls_true h
  leaves p P h := h
  wide _ := Prog.Calls.map (calls_sample _)
  before _ _ _ hs := hs
theorem mode_counts {η : Hooks G (Prog Q R)} {c : Q → Bool} {a b F : ℕ} (hη : HC η c a b)
    (first : World G → PrepRun G → PrepResult G → Prog Q R (Party G → OutputShares)) (hf : ∀ w r κ, r.transcript.task.Ok → Prog.Calls c (first w r κ) F) :
    MC (mode η first) c State.Tame F (a * 1024 + b) where
  table w s hs := Full.spends_map.2 (Full.spends_of_calls (hη.lift _ 0 (calls_sample _)) (by simp) fun _ _ _ => hs)
  dith w r s hs := Full.spends_map.2 (Full.spends_of_calls (hη.lift _ 0 (calls_sample _)) (by simp) fun _ _ _ => hs)
  takes t j s hs := hs
  first w r κ s hr hs := Full.spends_map.2 (Full.spends_of_calls (hf w r κ hr) le_rfl fun _ _ _ => hs)
  enter e s hs := spends_enter hη e s hs
  after x s hs := spends_answer hη x s hs
theorem spends_host {η : Hooks G (Prog Q R)} {c : Q → Bool} {a b F : ℕ} (hη : HC η c a b)
    (first : World G → PrepRun G → PrepResult G → Prog Q R (Party G → OutputShares)) (hf : ∀ w r κ, r.transcript.task.Ok → Prog.Calls c (first w r κ) F)
    (hF : F ≤ a * 1024 + b) (x : Move G) (z : GameState G) (hz : z.1.Oks ∧ z.2.Tame) :
    Full.Spends c (host (mode η first) x z) (a * 1024 + b) fun y _ => y.2.1.Oks ∧ y.2.2.Tame :=
  Full.spends_map.2 (spends_answerW (mode_counts hη first hf) Task.plan x z.1 z.2 hz.1 hz.2 hF)

end MoulinMajority.Port
namespace MoulinMajority.Threshold.Port
open Classical Function Common Common.Threshold
open Moulin.Proof.Box (Ora)
open Common.Full (spends_up)
variable {G : Setup} {α : Type}
/-- Looks call no oracle. -/
def busy : Move G → Bool | .look => false | .online .look => false | _ => true
abbrev Inv (z : GameState G) : Prop := z.1.Oks ∧ z.2.Tame
theorem core_spends (c : Ora → Bool) (x : Move G) (z : GameState G) (i : Inv z) :
    Full.Spends c (core x z) (1024 * (busy x).toNat) fun y _ => Inv y.2 := by
  have h := MoulinMajority.Port.spends_host (MoulinMajority.Port.counts_real c) (fun _ _ _ => pure 0) (F := 0) (fun _ _ _ _ => trivial) (Nat.zero_le _) x z i
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _)
  exacts [h, h, h, i, h, h, h, i]
theorem serve_spends {c : Ora → Bool} {p : Moves G α} {m z} (v : Prog.Calls busy p m) (i : Inv z) :
    Full.Spends c (p.serve core z) (1024 * m) fun y _ => Inv y.2 := by
  induction p generalizing m z with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b (v b) i
  | ask x k ih =>
    obtain ⟨v₁, v₂⟩ := v
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le v₁
    rw [Nat.mul_add]
    refine Full.spends_bind.2 (((core_spends c x z i).add _).imp fun r n ⟨j, a, b⟩ =>
      spends_up (ih r.1 (m := m) (by simpa using v₂ r.1) a) (b ▸ Nat.le_add_left ..) fun _ _ _ h _ => h)
def Few (p : Moves G α) : Prop := Prog.Calls busy p 1
theorem few_step (i : Party G) (m n x) : Few ((step m n x).via (Ask.serve (some i))) := by
  have idle' : Few ((idle m).via (Ask.serve (some i))) := trivial
  have begin' (c t) : Few ((if c = commandOf t then begin m n t else idle m).via (Ask.serve (some i))) := by
    split_ifs
    exacts [⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩, idle']
  rcases x with (⟨c, t | _⟩ | ⟨h, c, t | _⟩ | ⟨h, S, msg, _ | ⟨sid, ts⟩⟩ | _ | t | _) | ⟨r, p⟩ | _
  rotate_left 5
  rotate_left 1
  · exact idle'
  · exact begin' _ _
  · exact idle'
  rotate_left 2
  · exact begin' _ _
  · exact idle'
  · exact begin' _ _
  · exact idle'
  · exact idle'
  · show Few ((sign m n _ sid ts).via _)
    unfold sign; split
    exacts [⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩, idle']
  · show Few ((if r.request.1 = [] then hear m n r p else idle m).via _)
    split_ifs
    swap; · exact idle'
    unfold hear; split
    iterate 2 exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩⟩⟩
    exact idle'
  · show Few ((match m.lookup n with
      | some (.early c _) => do let y ← call (Ask.act (.stop c)); pure (((y, none), []), (n, .over) :: m)
      | _ => idle m : Code G).via _)
    split
    exacts [⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩, idle']
theorem answer_spends (c : Ora → Bool) : ∀ (x : Threshold.Move (scheme G)) (g : Config (scheme G)),
    ¬ x.isOracle → Inv g.shared → Full.Spends c ((model G).answer x g) 1024 fun y _ => Inv y.2.shared := by
  intro x g n i
  cases x with
  | oracle z => exact (n rfl).elim
  | corrupt j => rw [Model.answer, if_neg fun u => u.1]; exact i
  | ideal who x =>
    rw [Model.answer]
    split_ifs with u
    swap; · exact i
    have : who.filter (fun i => decide (¬ g.log.Corrupt i)) = none := by
      rcases who with _ | i
      exacts [rfl, by simp [Option.filter, u i rfl]]
    show Full.Spends c (_ <$> (x.serve (who.filter _)).serve core g.shared) _ _
    rw [this]
    cases x <;> exact i
  | step j run x =>
    rw [Model.answer]
    split_ifs with u
    swap; · exact i
    refine fun a => show Full.Spends c (Prog.bind (((scheme G).step j run x a (g.state j)).serve _ g.shared) _) 1024 _ from
      Full.spends_bind.2 ?_
    have : (fun (a : Ask G) z => (call (R := Two Ora.Ans Ask.Ans) (.inr a)).serve ((scheme G).link g.log.Corrupt j) z) =
        fun a z => (a.serve (some j)).serve core z := by
      funext a z; rw [serve_call]
      show (a.serve (Option.filter _ (some j))).serve core z = _
      rw [show Option.filter (fun k => decide (¬ g.log.Corrupt k)) (some j) = some j by simp [Option.filter, u.1]]
    show Full.Spends c (((step (g.state j) run x).via _).serve _ g.shared) _ _
    rw [via_serve', this, ← via_serve']
    exact (serve_spends (few_step ..) i).imp fun ⟨⟨_, _⟩, _⟩ _ v => v
end MoulinMajority.Threshold.Port
