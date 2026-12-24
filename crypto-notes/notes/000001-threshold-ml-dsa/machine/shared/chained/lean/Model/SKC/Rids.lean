import Model.SK.Eff
namespace E2E.SKC
open MM Classical Skel E2E E2E.RO E2E.SK
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {l : List Y} {s : RWorld K} {h : Nat} {P : RProc K} {rid : Y}

abbrev RK (l : List Y) (T : RP K) : Prop := All (fun r => r.2.rids = l) T
theorem rk_ite {c : Prop} [Decidable c] {a b : RP K} (ha : RK l a) (hb : RK l b) : RK l (if c then a else b) := by split <;> assumption
theorem rk_map {α : Type} (X : BP K α) {f : α → RAns K × RWorld K} (hf : ∀ x, (f x).2.rids = l) : RK l (X.map f) := All.bind' _ hf
variable (e : s.rids = l)
include e
theorem rk_onOk {v} {k : (Id → Vec) → RP K} (hk : ∀ v, RK l (k v)) : RK l (ronOk s h P v k) := by
  unfold ronOk; split
  · exact e
  · exact e
  · exact hk _
theorem rk_receive {x sum rc} {k : Common → Y → RP K} (hk : ∀ c th, RK l (k c th)) : RK l (receive U s h P x sum rc k) :=
  All.bind' _ fun _ => All.bind' _ fun _ => rk_ite e (All.bind' _ fun _ => hk _ _)
theorem rk_echo {th nm sent len x} {k : (Id → Vec) → RP K} (hk : ∀ v, RK l (k v)) : RK l (echoIn U s h P th nm sent len x k) :=
  All.bind' _ fun _ => rk_ite e (rk_onOk e hk)
theorem rk_spread {th nm sent x} {k : (Id → Vec) → RP K} (hk : ∀ v, RK l (k v)) : RK l (spreadIn U s h P th nm sent x k) :=
  All.bind' _ fun _ => rk_ite e (rk_onOk e hk)
theorem rk_emit (m hs) : RK l (emit U s h P rid m hs) := All.bind' _ fun _ => rk_map _ fun _ => e
theorem rk_write (k d) : RK l (rwrite U s h P rid k d) := All.bind' _ fun _ => rk_emit (by exact e) _ _
theorem rk_passed (cs first) : RK l (rpassed U cap E s h P rid cs first) := by
  unfold rpassed; split
  · exact rk_ite (All.fail _) (rk_emit (by exact e) _ _)
  · exact rk_ite (All.fail _) (All.bind' _ fun _ => rk_emit (by exact e) _ _)
  · split
    · exact rk_write e _ _
    · exact All.fail _
theorem rk_last (x sum rc) : RK l (rlast U s h P x sum rc) := by
  refine rk_receive e fun _ _ => rk_echo e fun _ => ?_
  split
  · exact e
  · exact All.fail _
theorem rk_keygen (cs x sum rc) : RK l (rkeygen U E s h P rid cs x sum rc) :=
  rk_ite (rk_last e _ _ _) (rk_receive e fun _ _ => rk_ite (rk_ite e (All.bind' _ fun _ => rk_emit e _ _))
    (rk_ite (rk_echo e fun _ => All.bind' _ fun _ => All.bind' _ fun _ => rk_emit e _ _)
      (rk_ite (rk_spread e fun _ => All.bind' _ fun _ => rk_emit e _ _) (rk_echo e fun _ => rk_ite e (rk_write e _ _)))))
theorem rk_batch (cs x sum rc) : RK l (rbatch U s h P rid cs x sum rc) :=
  rk_ite e (rk_receive e fun _ _ => rk_ite (rk_spread e fun _ => All.bind' _ fun _ => rk_emit e _ _) (rk_echo e fun _ => e))
theorem rk_begin (cs k nm I M) : RK l (rbegin U E s h P rid cs k nm I M) :=
  All.bind' _ fun _ => rk_ite e (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => rk_map _ fun _ => e)
theorem rk_online (cs k nm t φ x sum) : RK l (ronline U E s h P cs k nm t φ x sum) := by
  unfold ronline
  refine rk_ite e (All.bind' _ fun _ => rk_ite e (rk_ite (All.bind' _ fun _ => rk_ite e (rk_echo e fun _ => All.bind' _ fun o => ?_))
    (rk_echo e fun _ => rk_map _ fun _ => e)))
  cases o with
  | none => exact e
  | some L => exact All.bind' _ fun _ => rk_map _ fun _ => e
theorem rk_free (t φ j x) : RK l (rfree s h P t φ j x) := rk_ite e (rk_ite e (rk_ite e e))
attribute [local irreducible] Par.step in
theorem rk_run (x sum rc) : RK l (rrun U cap E s h P rid x sum rc) := by
  refine rk_ite e (rk_receive e fun _ _ => rk_ite e (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ?_))
  dsimp only
  split
  · exact All.bind' _ fun _ => rk_emit e _ _
  · exact rk_passed e _ _
  · exact e
  · exact e
theorem rk_hello (p hd name per seed) : RK l (rhello U s p hd name per seed) :=
  All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => rk_map _ fun _ => e
omit e

theorem rk_step (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) (hq : ∀ h ns cts rc, q ≠ .first h ns cts rc) :
    RK s.rids (rstep U cap E np named s q) := by
  cases q with
  | first h ns cts rc => exact absurd rfl (hq h ns cts rc)
  | hash x => exact rk_map _ fun _ => rfl
  | ro c => exact rk_map _ fun _ => rfl
  | ek p => exact rk_map _ fun _ => rfl
  | setEk p e => simp only [rstep]; split <;> exact rfl
  | okRun p a => exact rfl
  | approve p a => exact rk_ite rfl rfl
  | withdraw p a => exact rfl
  | task p hd name per seed =>
    refine rk_ite rfl (rk_ite (All.fail _) (rk_ite (rk_hello rfl _ _ _ _ _) ?_))
    split
    · exact rk_hello (by rfl) _ _ _ _ _
    · exact rfl
  | drop h => simp only [rstep]; split <;> exact rfl
  | copy h => simp only [rstep]; split; exact rk_ite (All.fail _) rfl; exact rfl
  | handed h t =>
    simp only [rstep]; split
    · exact rk_ite rfl (rk_ite rfl (All.bind' _ fun _ => rfl))
    · exact rfl
  | fin h =>
    simp only [rstep]; split
    · split
      · exact rk_ite rfl (All.bind' _ fun _ => rk_map _ fun _ => rfl)
      · exact rfl
    · exact rfl
  | reply h x sum rc =>
    simp only [rstep]; split
    · split
      · exact rk_run rfl _ _ _
      · split
        · exact rk_keygen rfl _ _ _ _
        · exact rk_batch rfl _ _ _ _
        · exact rk_last rfl _ _ _
      · exact rfl
    · exact rfl
  | request h I M =>
    simp only [rstep]; split
    · split
      · exact rk_begin rfl _ _ _ _ _
      · exact rfl
    · exact rfl
  | phase h t x sum =>
    simp only [rstep]; split
    · split
      · exact rk_ite rfl (rk_online rfl _ _ _ _ _ _ _)
      · exact rfl
    · exact rfl
  | free h t j x =>
    simp only [rstep]; split
    · exact rk_ite rfl (rk_free rfl _ _ _ _)
    · exact rfl

def Named (s : RWorld K) : Prop :=
  (∀ P ∈ s.procs, ∀ y, P.rid = some y → y ∈ s.rids) ∧ ∀ hd y i r th, .tagged hd y i r th ∈ s.log → y ∈ s.rids
def Step1 (s t : RWorld K) : Prop := t.rids = s.rids ∨ (t.log = s.log ∧ ∃ y, t.rids = s.rids ++ [y])
attribute [local irreducible] Par.step in
theorem first_all (np : Nat) (named : Bool) (s : RWorld K) (h ns cts rc) (N : Named s) :
    All (fun r => Named r.2 ∧ Step1 s r.2) (rstep U cap E np named s (.first h ns cts rc)) := by
  have mem : ∀ {X Q : RProc K}, Q ∈ s.procs.set h X → Q ∈ s.procs ∨ Q = X := List.mem_or_eq_of_mem_set
  simp only [rstep]; split
  case h_2 => exact ⟨N, .inl rfl⟩
  rename_i P hP
  split
  · exact ⟨N, .inl rfl⟩
  rename_i c
  have hr : P.rid = none := by cases e : P.rid with | none => rfl | some _ => exact absurd (.inr (by rw [e]; rfl)) c
  unfold rfirst
  refine All.bind' _ fun u => ?_
  split
  · exact ⟨⟨fun Q hQ y e => (mem hQ).elim (fun a => N.1 Q a y e) fun a => (by rw [a] at e; cases hr.symm.trans e), N.2⟩, .inl rfl⟩
  rename_i y _ _ _
  refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
  dsimp only
  split
  case h_2 => exact All.fail _
  have up : ∀ z ∈ s.rids, z ∈ (if y ∈ s.rids then s.rids else s.rids ++ [y]) := fun z hz => by split <;> simp [hz]
  refine ⟨⟨fun Q hQ z e => (mem hQ).elim (fun a => up z (N.1 Q a z e)) fun a => ?_, fun a b d f g m => up _ (N.2 a b d f g m)⟩, ?_⟩
  · rw [a] at e; cases e; show y ∈ (if _ then _ else _); split <;> simp [*]
  · by_cases g : y ∈ s.rids
    · exact .inl (if_pos g)
    · exact .inr ⟨rfl, y, if_neg g⟩
theorem all_and {Q A α : Type} {p p' : α → Prop} {T : Prog Q A α} (a : All p T) (b : All p' T) : All (fun x => p x ∧ p' x) T := by
  induction T with
  | ret x => exact ⟨a, b⟩
  | ask q k ih => exact fun x => ih x (a x) (b x)
  | coin d k ih => exact fun x => ih x (a x) (b x)
theorem wake_parts (s : RWorld K) (q : RCmd K) : (s.wake q).procs = s.procs ∧ (s.wake q).rids = s.rids ∧ (s.wake q).log = s.log := by
  cases q <;> exact ⟨rfl, rfl, rfl⟩
theorem ctrl_all (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) (N : Named s) :
    All (fun r => Named r.2 ∧ Step1 s r.2) (rctrl U cap E np named s q) := by
  obtain ⟨w1, w2, w3⟩ := wake_parts s q
  have N' : Named (s.wake q) := by unfold Named; rw [w1, w2, w3]; exact N
  by_cases c : ∃ h ns cts rc, q = .first h ns cts rc
  · obtain ⟨h, ns, cts, rc, rfl⟩ := c
    exact first_all np named _ h ns cts rc N'
  have a := rk_step (U := U) (cap := cap) (E := E) np named (s.wake q) q fun h ns cts rc e => c ⟨h, ns, cts, rc, e⟩
  refine (all_and a (L.rctrl_all U cap E np named s q)).mono fun r ⟨e, f⟩ => ⟨?_, .inl (e.trans w2)⟩
  generalize s.wake q = t at N' e f
  have set : ∀ {h P P'}, t.procs[h]? = some P → P'.rid = P.rid → r.2.procs = t.procs.set h P' →
      ∀ Q ∈ r.2.procs, ∀ y, Q.rid = some y → y ∈ r.2.rids := fun {h P P'} hP b d Q hQ y g => by
    rw [e]; rw [d] at hQ
    rcases List.mem_or_eq_of_mem_set hQ with u | u
    · exact N'.1 Q u y g
    · exact N'.1 P (List.mem_of_getElem? hP) y (by rw [← b, ← u]; exact g)
  have old : r.2.log = t.log → ∀ hd y i n th, .tagged hd y i n th ∈ r.2.log → y ∈ r.2.rids := fun d => by rw [d, e]; exact N'.2
  have same : r.2.procs = t.procs → ∀ Q ∈ r.2.procs, ∀ y, Q.rid = some y → y ∈ r.2.rids := fun d => by rw [d, e]; exact N'.1
  cases f with
  | same a _ _ d => exact ⟨same a, old d⟩
  | put _ _ _ hP sm a _ _ d => exact ⟨set hP sm.rid a, old d⟩
  | approve _ _ _ _ a _ _ d => exact ⟨same a, fun hd y i n th m => e ▸ N'.2 hd y i n th (by rw [d] at m; simpa using m)⟩
  | task P _ _ _ _ _ _ hr _ _ a _ _ d =>
    refine ⟨fun Q hQ y g => ?_, old d⟩
    rw [a] at hQ; rw [e]
    rcases List.mem_append.1 hQ with u | u
    · exact N'.1 Q u y g
    · rw [List.mem_singleton.1 u, hr] at g; cases g
  | copy _ P _ hP a _ _ d =>
    refine ⟨fun Q hQ y g => ?_, old d⟩
    rw [a] at hQ; rw [e]
    rcases List.mem_append.1 hQ with u | u
    · exact N'.1 Q u y g
    · exact N'.1 P (List.mem_of_getElem? hP) y (List.mem_singleton.1 u ▸ g)
  | first h _ _ ns cts rc a => exact absurd ⟨h, ns, cts, rc, a⟩ c
  | emit _ P _ rid _ l _ hP hr _ b _ _ _ _ hl a _ _ d =>
    refine ⟨set hP b a, fun hd y i n th m => ?_⟩
    rw [d] at m; rw [e]
    rcases List.mem_cons.1 m with u | u
    · cases u; exact N'.1 P (List.mem_of_getElem? hP) _ hr
    · rcases List.mem_append.1 u with u | u
      · obtain ⟨_, _, _, v⟩ := hl _ u; cases v
      · exact N'.2 hd y i n th u
  | fail _ _ _ _ _ hP _ sm _ _ _ a _ _ d => exact ⟨set hP sm.rid a, fun hd y i n th m => e ▸ N'.2 hd y i n th (by rw [d] at m; simpa using m)⟩
  | begin _ _ _ _ _ _ _ _ _ _ hP _ _ b _ _ _ _ _ _ _ _ _ _ a _ _ d =>
    refine ⟨set hP b a, fun hd y i n th m => e ▸ N'.2 hd y i n th ?_⟩
    rw [d] at m; split at m <;> simpa using m

end E2E.SKC
