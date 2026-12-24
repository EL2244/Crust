import Refine.MoulinMajorityFull.Proof.JoinPointsLocalServe
import Refine.MoulinMajorityFull.Proof.JoinRefusedOnly
import Refine.MoulinMajorityFull.Proof.JoinStep
import Refine.MoulinMajorityFull.Proof.StartSeam
import Refine.MoulinMajorityFull.Proof.StartStoreOk
import MoulinMajority.Proof.Approvals.CoreEarly
open Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type}

def Host.Refuses (h : Host) (home : Bytes) : Prop := h.lacks (fix 64 home) = false ∨ h.fault 1 = false
def Refused (X : Tables) (home : Bytes) (q : Prog Query Query.Ans (Except Halt α)) : Prop :=
  ∀ h : Host, h.Refuses home → ∀ a, (∃ e made, (e = .fail ∨ e = .disk) ∧
    next X q ⟨[], some h, [], none, a, false⟩ = .done (.error e) ⟨[], some h, made, none, a, false⟩) ∧
    PointsIn X q ⟨[], some h, [], none, a, false⟩ []
def StoresIn (X : Tables) (home : Bytes) : ℕ → (Got → Prog Query Query.Ans (Except Halt α)) → Prop
  | 0, k => ∀ r, Refused X home (k (some r))
  | n + 1, k => ∀ r l m k' l', next X (k (some r)) l = .wait m k' l' → StoresIn X home n k'

theorem refused_store {X : Tables} {home : Bytes} {p : Paused G β} (hs : StoresIn X home 0 p.prog) (h : Host)
    (hf : h.Refuses home) (r : Bytes × Bytes × ℕ) (a : Option (Option Bytes)) :
    (∃ e made, (e = .fail ∨ e = .disk) ∧
      next X (p.prog (some r)) ⟨[], some h, [], none, a, false⟩ = .done (.error e) ⟨[], some h, made, none, a, false⟩) ∧
    PointsIn X (p.prog (some r)) ⟨[], some h, [], none, a, false⟩ [] := hs r h hf a
theorem Agree.also {k : Kit G} {out : β → Option Bytes} {tries h M D g} {e : Next (Except Halt (β × Here G))}
    (hA : Agree k out tries h M D g e) {S : (Got → Prog Query Query.Ans (Except Halt (β × Here G))) → Prop}
    (hS : ∀ m k' l', e = .wait m k' l' → S k') : Agree k out tries h (fun s p => M s p ∧ S p.prog) D g e := by
  cases e with
  | wait m k' l' =>
    obtain ⟨a, p', rfl, b, c⟩ := hA
    exact ⟨a, p', rfl, ⟨b, hS _ _ _ rfl⟩, c⟩
  | done a l => rcases a with (_ | _ | _ | _ | _) | _ <;> exact hA
  | _ => trivial
theorem Agree.stores {k : Kit G} {X : Tables} {out : β → Option Bytes} {tries h M D g home n l r} {p : Paused G β}
    (hA : Agree k out tries h M D g (next X (p.prog (some r)) l)) (hs : StoresIn X home (n + 1) p.prog) :
    Agree k out tries h (fun s p' => M s p' ∧ StoresIn X home n p'.prog) D g (next X (p.prog (some r)) l) :=
  hA.also (hs r l)

namespace Refused
variable {X : Tables} {home : Bytes} {γ : Type} {n : ℕ} {H : Here G}
def After (X : Tables) (home : Bytes) : ℕ → Prog Query Query.Ans (Except Halt α) → Prop
  | 0, q => Refused X home q
  | n + 1, q => ∀ l m k l', next X q l = .wait m k l' → StoresIn X home n k
theorem stores_of {k : Got → Prog Query Query.Ans (Except Halt α)} (h : ∀ r, After X home n (k (some r))) :
    StoresIn X home n k := by cases n <;> exact h
theorem after_bind {P : α → Here G → Prop} {x : Run G α} (hx : OnlyR (n = 0) P x H) {f : α → Run G β}
    (hf : ∀ a H', P a H' → After X home n (Run.prog (f a) H')) : After X home n (Run.prog (x >>= f) H) := by
  cases n with
  | zero =>
    intro h hr a
    obtain ⟨⟨v, hv, e1, e2⟩, pts⟩ := Only.ends X hx rfl ⟨[], some h, [], none, a, false⟩
    refine ⟨?_, pointsIn_run_bind X pts fun b H' l' e => ?_⟩
    · rw [next_run_bind, show next X (Run.prog x H) _ = _ from e2]
      rcases v with e | ⟨b, H'⟩
      exacts [⟨e, [], .inl (hv rfl), rfl⟩, (hf b H' hv h hr a).1]
    · obtain ⟨e', rfl⟩ := Prod.mk.inj (e.symm.trans e1)
      obtain rfl := Exit.ok.inj e'
      exact (hf b H' hv h hr a).2
  | succ n =>
    intro l m k l' e
    have := Only.next X hx l
    rw [next_run_bind] at e
    split at e
    · next a H' l₁ c => exact hf a H' (this.1 _ _ c) l₁ m k l' e
    · cases e
    · next c => exact absurd c (this.2 _ _ _)
    all_goals cases e
theorem after_fail (f : α → Run G β) : After X home n (Run.prog (lift (halt .fail) >>= f) H) :=
  after_bind (P := fun _ _ => False) (onlyR_halt fun _ => rfl) fun _ _ => False.elim
theorem after_pure (v : β) : After X home (n + 1) (Run.prog (pure v) H) := fun _ _ _ _ e => by cases e
theorem after_get {f : Here G → Run G β} (h : After X home n (Run.prog (f H) H)) : After X home n (Run.prog (get >>= f) H) := h
theorem after_set {H' : Here G} {f : PUnit → Run G β} (h : After X home n (Run.prog (f ⟨⟩) H')) :
    After X home n (Run.prog (set H' >>= f) H) := h
theorem after_store (d : Duty G) (key : KeyInfo) (share : Vals) (f : Unit → Run G β) :
    After X (List.ofFn (X.hashOf "cohort" [d.committee])) 0 (Run.prog (store d key share >>= f) H) := by
  intro h hr a
  have wrote (b : h.lacks (fix 64 (storedAt X d key share H).rh) = true) (y : Bytes) :
      h.create (fix 64 (storedAt X d key share H).rh) y = (false, h) :=
    if_neg fun c => by rcases hr with r | r; exacts [absurd (b.symm.trans r) nofun, absurd (c.2.symm.trans r) nofun]
  refine ⟨?_, pointsIn_run_bind X (pointsIn_of_allQ X (allR_store _ d key share H) _) fun b H' l' e => ?_⟩
  · rw [next_run_bind, store_next]
    simp only [Line.lacks, Line.create, Line.onHost, Bool.false_eq_true, if_false]
    cases b : h.lacks (fix 64 (storedAt X d key share H).rh)
    · exact ⟨_, _, .inr rfl, rfl⟩
    · simp only [if_true, wrote b, Bool.false_eq_true, if_false]; exact ⟨_, _, .inr rfl, rfl⟩
  · rw [Run.prog, store_exec] at e
    simp only [Line.lacks, Line.create, Line.onHost, Bool.false_eq_true, if_false] at e
    cases c : h.lacks (fix 64 (storedAt X d key share H).rh)
    · simp [c] at e
    · simp [c, wrote c] at e
theorem after_send (K : Kem) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step)
    (g : Last (Broadcast G × (Party G → Vals)) → Run G β) (ht : H.l.task.attempts = 0) (hn : n = 0 → 2 ≤ H.l.n ∧ H.l.n ≠ 22)
    (last : ∀ m H', After X home (n + 1) (Run.prog (g (.last m)) H'))
    (done : ∀ y H', H'.l.n = H.l.n + 1 → H'.l.task = H.l.task → After X home n (Run.prog (g (.done y)) H')) :
    After X home (n + 1) (Run.prog (Here.send K b echo lists spread step >>= g) H) := by
  rw [Here.send_eq]
  simp only [LawfulMonad.bind_assoc]
  refine after_get (after_bind (onlyR_lift (any_message ..)) fun m _ _ => after_set ?_)
  generalize hH : (Here.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ : Here G) = H'
  have e1 : H'.l.n = H.l.n := hH ▸ rfl
  have e2 : H'.l.task = H.l.task := hH ▸ rfl
  split
  · exact last _ _
  · intro l m' k l' e
    obtain ⟨-, rfl, -⟩ := Next.wait.inj e
    refine stores_of fun ⟨c, p, i⟩ => ?_
    show After X home n (Run.prog ((Last.done <$> Here.take K c p) >>= g) H')
    rw [bind_map_left]
    exact after_bind (only_take K H' c p (e2 ▸ ht) (e1 ▸ hn)) fun y H₂ a => done y H₂ (e1 ▸ a.1) (a.2.trans e2)

theorem late_send (K : Kem) (keep serve s) (k : Broadcast G → (Party G → Vals) → PostCommit G γ) : late K keep serve (.send s k) =
    Here.send K (s.body keep) s.echo s.lists s.spread s.step >>= Here.onward fun r l => late K keep serve (k r l) := by
  simp only [late, lateP]
  refine congrArg _ (funext fun x => ?_)
  rcases x with ⟨r, l⟩ | m <;> rfl
theorem early_send (K : Kem) (s) (k : Broadcast G → (Party G → Vals) → PreCommit G γ) : early K (.send s k) = get >>= fun H =>
    Here.send K (s.body H.own) s.echo s.lists s.spread s.step >>= Here.onward fun r l => early K (k r l) := by
  simp only [early, earlyP]
  refine congrArg _ (funext fun H => congrArg _ (funext fun x => ?_))
  rcases x with ⟨r, l⟩ | m <;> rfl

def LateIn : ℕ → PostCommit G γ → Prop
  | _, .fail => True
  | 0, .ask (.store ..) _ => True
  | n + 1, .ask (.matrix _) k => ∀ y, LateIn (n + 1) (k y)
  | n + 1, .ask (.weights ..) k => ∀ y, LateIn (n + 1) (k y)
  | n + 1, .send _ k => ∀ r l, LateIn n (k r l)
  | _, _ => False
variable (K : Kem) (d : Duty G) {T : ℕ} {t : MoulinMajority.Task G}
theorem after_late (keep : OutputShares) (rest : Last γ → Run G β) (ht : t.attempts = 0) (hT : 3 ≤ T ∧ T ≠ 23)
    (last : ∀ m H n, After X (List.ofFn (X.hashOf "cohort" [d.committee])) (n + 1) (Run.prog (rest (.last m)) H)) (F : PostCommit G γ) :
    ∀ n (H : Here G), LateIn n F → H.l.n + n = T → H.l.task = t →
      After X (List.ofFn (X.hashOf "cohort" [d.committee])) n (Run.prog (late K keep (serve d keep) F >>= rest) H) := by
  induction F with
  | done b => intro n H h; cases n <;> exact h.elim
  | fail => exact fun n H _ _ _ => after_fail _
  | ask x k ih =>
    intro n H h e1 e2
    simp only [late, lateP, LawfulMonad.bind_assoc]
    cases n <;> cases x <;> try exact h.elim
    · exact after_store d _ _ _
    all_goals exact after_bind (onlyR_lift (any_query (q := .ora _) fun a => by omega)) fun y _ a => a.2 ▸ ih y _ H (h y) e1 e2
  | send s k ih =>
    intro n H h e1 e2
    rcases n with _ | n
    · exact h.elim
    rw [late_send, LawfulMonad.bind_assoc]
    exact after_send K _ _ _ _ _ _ (e2 ▸ ht) (by omega) (fun m H' => last m H' n) fun y H' a b =>
      ih y.1 y.2 n H' (h _ _) (by omega) (b.trans e2)
theorem after_early (rest : Last (PrepResult G) → Run G β) (ht : t.attempts = 0) (hT : Linking.passAt t < T)
    (last : ∀ m H n, After X home (n + 1) (Run.prog (rest (.last m)) H))
    (done : ∀ κ (H : Here G) n, H.l.n = Linking.passAt t → H.l.n + n = T → H.l.task = t → After X home n (Run.prog (rest (.done κ)) H))
    {i : Party G} (F : PreCommit G (PrepResult G)) : ∀ past n (H : Here G), Core.Timed t i F past → past.length = H.l.n → H.l.n + n = T → H.l.task = t →
      After X home n (Run.prog (early K F >>= rest) H) := by
  induction F with
  | done b => exact fun past n H h e0 e1 e2 => done b H n (e0 ▸ h.1) e1 e2
  | fail => exact fun _ n H _ _ _ _ => after_fail _
  | ask x => exact x.elim
  | send s k ih =>
    intro past n H h e0 e1 e2
    have := h.1
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [early_send, LawfulMonad.bind_assoc]
    refine after_get ?_
    rw [LawfulMonad.bind_assoc]
    exact after_send (H := H) K _ _ _ _ _ _ (e2 ▸ ht) (by omega) (fun m H' => last m H' n) fun y H' a b =>
      ih y.1 y.2 (y.1 :: past) n H' (h.2.2 _ _) (by rw [List.length_cons]; omega) (by omega) (b.trans e2)
theorem only_pass {s} (κ : PrepResult G) (share : Vals) (H : Here G) (hk : H.l.task.slots = 0) :
    OnlyR s (fun _ H' => H'.l.n = H.l.n ∧ H'.l.task = H.l.task) (pass κ share) H := by
  unfold pass
  refine get_bind ?_
  simp only [hk, if_true]
  exact set_bind (onlyR_pure ⟨rfl, rfl⟩)

theorem after_start (hG : G.Ok) (ok : t.Ok) {j : Party G} (hj : j ∈ t.parties ∪ t.receivers) (parts : List Bytes) (ht : t.attempts = 0)
    (hT : Linking.passAt t < T ∧ 3 ≤ T ∧ T ≠ 23) (share : Vals) (F : Here G → PostCommit G Unit)
    (hF : ∀ H, LateIn (T - Linking.passAt t) (F H)) (rest : Last (PrepResult G) → Run G (Last Bytes))
    (e1 : ∀ m, rest (.last m) = lift (halt .fail)) (e2 : ∀ κ, rest (.done κ) = do
      let keep ← pass κ share
      let H ← get
      let e ← late K keep (serve d keep) (F H)
      match e with | .done _ => (Last.done ·.report) <$> get | .last m => pure (.last m)) :
    After X (List.ofFn (X.hashOf "cohort" [d.committee])) T (Run.prog (startRun K d rest) (Here.begin j t parts)) := by
  unfold startRun
  have z : (T = 0) = False := eq_false (by omega)
  refine after_bind (z ▸ only_setup K d _) fun _ H ⟨a, b, c⟩ => after_get ?_
  replace a : H.l.n = 0 := a
  replace b : H.l.task = t := b
  replace c : H.l.party = j := c
  rw [b, c]
  refine after_early K rest ht hT.1 (fun m H n => by rw [e1, ← bind_pure (lift _)]; exact after_fail _) (fun κ H n u v w => ?_) _ [] T H
    (Core.timed_member hG ok hj) a.symm (by omega) b
  rw [e2]
  have hk0 : t.slots = 0 := by
    cases t with
    | batch S key K => obtain ⟨K, k, w⟩ := K; simp only [Task.attempts] at ht; simp only [Task.Ok] at ok; omega
    | _ => rfl
  refine after_bind (only_pass κ share H (by rw [w]; exact hk0)) fun keep H' ⟨x, y⟩ => after_get ?_
  refine after_late K d keep _ ht hT.2 ?_ (F H') n H' ((show T - Linking.passAt t = n by omega) ▸ hF H') (x ▸ v) (y.trans w)
  exact fun _ _ _ => after_pure _
theorem late_fitted {s f l} {k : (ℕ → Vals) → PostCommit G γ} (h : ∀ x, LateIn n (k x)) : LateIn n (fitted s f l >>= k) := by
  unfold fitted; cases fit G.point s f l
  exacts [by cases n <;> trivial, h _]
theorem late_inner {δ s f l} {g : (ℕ → Vals) → PostCommit G δ} {k : δ → PostCommit G γ} (h : ∀ x, LateIn n (g x >>= k)) :
    LateIn n (fitted s f l >>= g >>= k) := by
  unfold fitted; cases fit G.point s f l
  exacts [by cases n <;> trivial, h _]
theorem late_require {p} {k : Unit → PostCommit G γ} (h : LateIn n (k ())) : LateIn n (require p >>= k) := by
  unfold require; split
  exacts [h, by cases n <;> trivial]
theorem late_keygen (t : MoulinMajority.Task G) (i rid no of) : LateIn 4 (keygenFinish t i rid no of) := by
  intro _ _ _ _
  refine late_inner fun _ => ?_
  intro _ _ _ _
  refine late_inner fun _ => ?_
  intro _ _
  exact late_inner fun _ => late_require (late_require True.intro)
theorem late_resharing (t : MoulinMajority.Task G) (i key ρ no) : LateIn 3 (resharing t i key ρ no) := by
  intro _ _ _ _
  refine late_fitted fun _ => ?_
  intro _ _
  exact late_require (late_fitted fun _ => late_fitted fun _ => late_require True.intro)
end Refused
open Refine.MoulinMajorityFull.Refused
theorem key_stores (K : Kem) (X : Tables) (d : Duty G) (hG : G.Ok) {j : Party G} {ρ : ℕ} (ht : (Task.keygen ρ : MoulinMajority.Task G).Ok)
    (hj : j ∈ (Task.keygen ρ : MoulinMajority.Task G).parties ∪ (Task.keygen ρ : MoulinMajority.Task G).receivers) (parts : List Bytes) {l m k l'}
    (e : next X (Run.prog (startRun K d (keyRest K d)) (Here.begin j (.keygen ρ) parts)) l = .wait m k l') :
    StoresIn X (List.ofFn (X.hashOf "cohort" [d.committee])) 26 k :=
  after_start K d hG ht hj parts rfl (T := 27) (by simp [Linking.passAt]) 0 (fun H => keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0)
    (fun _ => late_keygen _ _ _ _ _) _ (fun _ => rfl) (fun _ => rfl) l m k l' e
theorem reshare_stores (K : Kem) (X : Tables) (d : Duty G) (hG : G.Ok) {j : Party G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (ht : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) (hj : j ∈ (Task.reshare S key ρ : MoulinMajority.Task G).parties ∪ (Task.reshare S key ρ : MoulinMajority.Task G).receivers)
    (key' : KeyInfo) (ρ' : ℕ) (parts : List Bytes) {l m k l'}
    (e : next X (Run.prog (startRun K d (reshareRest K d key' ρ')) (Here.begin j (.reshare S key ρ) parts)) l = .wait m k l') :
    StoresIn X (List.ofFn (X.hashOf "cohort" [d.committee])) 5 k :=
  after_start K d hG ht hj parts rfl (T := 6) (by simp [Linking.passAt]) d.share (fun H => resharing H.l.task H.l.party key' ρ' 0)
    (fun _ => late_resharing _ _ _ _ _) _ (fun _ => rfl) (fun _ => rfl) l m k l' e
end Refine.MoulinMajorityFull
