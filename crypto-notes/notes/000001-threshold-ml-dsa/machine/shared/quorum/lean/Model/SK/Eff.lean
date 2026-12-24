import Model.RO.Stmt2
import Model.SK.All
namespace E2E.SK.L
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK
variable {K : Kem1}

def Fix (P P' : RProc K) : Prop := P'.p = P.p ∧ P'.hd = P.hd ∧ P'.name = P.name ∧ P'.i = P.i ∧ P'.nonce = P.nonce
def kOf (hd : Head) : Nat := if hd.kap ≠ 0 then 10 else 9
def Rdy (P : RProc K) : Prop := P.hd.kind = .batch ∧ kOf P.hd + 9 ≤ (P.cs.getD []).length
/-- Phases belong to a ready process, and their numbers are distinct and spent. -/
def PhOk (P : RProc K) : Prop := (P.phases ≠ [] → Rdy P ∧ P.rid.isSome) ∧ (P.phases.map (·.I.getLastD 0)).Nodup ∧
  ∀ φ ∈ P.phases, Shape φ.I ∧ 1 ≤ φ.r ∧ φ.I.getLastD 0 ∉ P.unused
def Rnd (P : RProc K) : Prop := (P.cs = none → P.round ≤ 2 + (P.t.tr P.i).length) ∧ PhOk P
def used (P : RProc K) : List Nat := P.phases.flatMap (·.I)
/-- The item a has served a phase and is not at hand. -/
def Gone (P : RProc K) (a : Nat) : Prop := a ∈ used P ∧ a ∉ P.unused
structure Same (P P' : RProc K) : Prop where
  fix : Fix P P'
  rid : P'.rid = P.rid
  round : P'.round = P.round
  dead : P.dead = true → P'.dead = true
  rdy : Rdy P → Rdy P' ∧ ∀ a, Gone P a → Gone P' a
  rnd : Rnd P → Rnd P'
structure Pre (P Q : RProc K) : Prop where
  fix : Fix P Q
  rid : Q.rid = P.rid
  round : Q.round = P.round
  live : P.dead = false
  early : ¬ Rdy P
  rnd : Rnd P → Q.cs = none → Q.round + 1 ≤ 2 + (Q.t.tr Q.i).length
  ph : Q.phases = P.phases
def SameW (s s' : RWorld K) : Prop := s'.procs = s.procs ∧ s'.idle = s.idle ∧ s'.disk = s.disk ∧ s'.log = s.log ∧ s'.appr = s.appr
def placeOf (p : Party) (hd : Head) : Id := if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2

inductive Eff (U : Setup) (named : Bool) (q : RCmd K) (s t : RWorld K) : Prop
  | same : t.procs = s.procs → t.idle = s.idle → t.disk = s.disk → t.log = s.log → t.appr ⊆ s.appr → Eff U named q s t
  | put (h P P') : s.procs[h]? = some P → Same P P' →
      t.procs = s.procs.set h P' → t.idle = s.idle → t.disk = s.disk → t.log = s.log → t.appr = s.appr → Eff U named q s t
  | approve (p a) : q = .approve p a → ¬ (a.M.head? = some 255 ∨ (named ∧ a.set = none)) → t.procs = s.procs → t.idle = s.idle →
      t.disk = s.disk → t.log = .approved p a :: s.log → t.appr = (p, a) :: s.appr → Eff U named q s t
  | task (P : RProc K) (per seed) : q = .task P.p P.hd P.name per seed → RAdmit U s P.p P.hd P.name →
      P.p.2.val < (U.com P.p.1).N → P.i = placeOf P.p P.hd → P.rid = none → P.round = 1 → P.phases = [] →
      t.procs = s.procs ++ [P] → t.idle = s.idle → t.disk = s.disk → t.log = s.log → t.appr = s.appr → Eff U named q s t
  | copy (h P) : q = .copy h → s.procs[h]? = some P → t.procs = s.procs ++ [P] → t.idle = s.procs.length :: s.idle →
      t.disk = s.disk → t.log = s.log → t.appr = s.appr → Eff U named q s t
  | first (h P P' ns cts rc) : q = .first h ns cts rc → s.procs[h]? = some P → P.rid = none → Fix P P' → P'.round = 2 →
      P'.dead = P.dead → P'.cs = P.cs → P'.phases = P.phases →
      t.procs = s.procs.set h P' → t.idle = s.idle → t.disk = s.disk → t.log = s.log → t.appr = s.appr → Eff U named q s t
  | emit (h P P' rid th) (l : List REv) : h ∉ s.idle → s.procs[h]? = some P → P.rid = some rid → Fix P P' → P'.rid = P.rid →
      P'.round = P.round + 1 → P.dead = false → ¬ Rdy P → (Rnd P → Rnd P') → (∀ e ∈ l, ∃ a b c, e = .wrote a b c) →
      t.procs = s.procs.set h P' → t.idle = s.idle → (∀ p, s.disk p ⊆ t.disk p) →
      t.log = .tagged P.hd rid P.i (P.round + 1) th :: (l ++ s.log) → t.appr = s.appr → Eff U named q s t
  | fail (h P P' rid) : h ∉ s.idle → s.procs[h]? = some P → P.rid = some rid → Same P P' → P'.dead = true → P.cs = none →
      (P.t.tr P.i).length < (U.par P.hd).k + 6 → t.procs = s.procs.set h P' → t.idle = s.idle → t.disk = s.disk →
      t.log = .failed P.hd rid P.i :: s.log → t.appr = s.appr → Eff U named q s t
  | begin (h P P' rid th1 k ms I M) : h ∉ s.idle → s.procs[h]? = some P → P.rid = some rid → Fix P P' → P'.rid = P.rid →
      P'.round = P.round → P'.dead = P.dead → P'.cs = P.cs → P'.t = P.t → Rdy P → (∀ a ∈ I, a ∈ P.unused) →
      ((∀ a, Gone P a → Gone P' a) ∧ (Rnd P → Rnd P' ∧ ∀ a ∈ I, ¬ Gone P a ∧ Gone P' a)) → P.hd.kh = some k → Masks U P.hd P.i ms → Shape I →
      t.procs = s.procs.set h P' → t.idle = s.idle → t.disk = s.disk →
      t.log = .begun P.hd rid P.i P.th I (ms ++ M) :: I.map (fun a => .started rid P.i a th1) ++ s.log → t.appr = s.appr → Eff U named q s t

theorem Fix.refl (P : RProc K) : Fix P P := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem used_set {l : List RPhase} {t : Nat} {φ ψ : RPhase} (h : l[t]? = some φ) (e : ψ.I = φ.I) :
    (l.set t ψ).flatMap (·.I) = l.flatMap (·.I) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    cases t with
    | zero => cases h; simp only [List.set_cons_zero, List.flatMap_cons, e]
    | succ n => simp only [List.set_cons_succ, List.flatMap_cons, ih h]
theorem mem_set {l : List RPhase} {t : Nat} {φ ψ : RPhase} (h : l[t]? = some φ) (e : ψ.I = φ.I) {a : Nat} (m : a ∈ l.flatMap (·.I)) :
    a ∈ (l.set t ψ).flatMap (·.I) := by rw [used_set h e]; exact m
theorem phOk_nil {P : RProc K} (e : P.phases = []) : PhOk P := by
  unfold PhOk; rw [e]; exact ⟨fun n => absurd rfl n, .nil, fun _ m => nomatch m⟩
theorem PhOk.early {P : RProc K} (h : PhOk P) (n : ¬ Rdy P ∨ P.rid = none) : P.phases = [] :=
  Classical.byContradiction fun c => n.elim (fun n => n (h.1 c).1) fun n => by have := (h.1 c).2; rw [n] at this; cases this
theorem shape_lt {I : List Nat} (h : Shape I) : 1024 ≤ I.getLastD 0 ∧ I.getLastD 0 < 1056 ∧ I.getLastD 0 ∈ I ∧ ∀ a ∈ I, a < 1056 := by
  obtain ⟨-, b, -, c, d, e, -⟩ := h
  have ne : I ≠ [] := fun n => by rw [n] at b; cases b
  have q : I.getLastD 0 = I.getLast ne := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]; rfl
  have l : I.getLastD 0 < 1056 := by unfold phNo at d; omega
  refine ⟨c, l, q ▸ List.getLast_mem ne, fun a m => ?_⟩
  rw [← List.dropLast_concat_getLast ne] at m
  rcases List.mem_append.1 m with m | m
  · have := e a m; omega
  · rw [List.mem_singleton.1 m, ← q]; exact l
/-- One phase moves on, and items below 1024 that are not in use may return. -/
theorem same_set {P P' : RProc K} {t : Nat} {φ ψ : RPhase} (hφ : P.phases[t]? = some φ) (e : ψ.I = φ.I) (r : φ.r ≤ ψ.r) {u k : List Nat}
    (hP : P' = { P with phases := P.phases.set t ψ, unused := u, psk := k }) (hu : ∀ a ∈ u, a ∈ P.unused ∨ a ∉ used P) : Same P P' := by
  subst hP
  have lt := (List.getElem?_eq_some_iff.1 hφ).1
  have mφ := List.mem_of_getElem? hφ
  refine ⟨.refl P, rfl, rfl, id, fun y => ⟨y, fun a g => ?_⟩, fun y => ⟨y.1, fun _ => y.2.1 (List.ne_nil_of_mem mφ), ?_, fun x m => ?_⟩⟩
  · exact ⟨mem_set hφ e g.1, fun m => (hu a m).elim g.2 fun n => n g.1⟩
  · show ((P.phases.set t ψ).map _).Nodup
    have : (P.phases.set t ψ).map (·.I.getLastD 0) = P.phases.map (·.I.getLastD 0) := by
      refine List.ext_getElem? fun n => ?_
      simp only [List.getElem?_map]
      by_cases c : t = n
      · subst c; rw [List.getElem?_set_self lt, hφ]; simp only [Option.map_some, e]
      · rw [List.getElem?_set_ne c]
    rw [this]; exact y.2.2.1
  · have k : ∀ x ∈ P.phases, x.I.getLastD 0 ∉ u := fun x m n => (hu _ n).elim (y.2.2.2 x m).2.2 fun n =>
      n (List.mem_flatMap.2 ⟨x, m, (shape_lt (y.2.2.2 x m).1).2.2.1⟩)
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact ⟨(y.2.2.2 x m).1, (y.2.2.2 x m).2.1, k x m⟩
    · exact ⟨e ▸ (y.2.2.2 φ mφ).1, Nat.le_trans (y.2.2.2 φ mφ).2.1 r, e ▸ k φ mφ⟩
theorem SameW.refl (s : RWorld K) : SameW s s := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem k_batch (U : Setup) {hd : Head} (h : hd.kind = .batch) : (U.par hd).k = kOf hd := by
  unfold Par.k kOf
  by_cases c : hd.kap ≠ 0
  · rw [if_pos (show (U.par hd).pk from ⟨h, c⟩), if_pos c]
  · rw [if_neg fun x : (U.par hd).pk => c x.2, if_neg c]
    unfold Par.lens; rw [if_pos (show (U.par hd).kind = .batch from h)]; rfl
theorem step_tr (R : Par) (ω : Om) (t : RunSt) (i : Id) (x : Reply) :
    (t.tr i).length ≤ ((R.step ω t (.reply i x)).2.tr i).length ∧
      ∀ m, (R.step ω t (.reply i x)).1 = .msg m → (t.tr i).length + 1 ≤ ((R.step ω t (.reply i x)).2.tr i).length := by
  have em : ∀ J tr, ((R.emit ω t J i tr).2.tr i) = tr := fun J tr => by unfold Par.emit; split <;> simp [E2E.upd]
  simp only [Par.step]
  repeat' split
  all_goals first
    | exact ⟨Nat.le_refl _, fun _ e => nomatch e⟩
    | (rw [em]; simp)

abbrev Ok (U : Setup) (named : Bool) (q : RCmd K) (s : RWorld K) (X : RP K) : Prop := All (fun r => Eff U named q s r.2) X
section
variable {U : Setup} {named : Bool} {cap : Caps} {E : Env} {q : RCmd K} {s : RWorld K} {h : Nat} {P Q : RProc K} {rid : Y}
local notation "OK" => Ok U named q s

theorem eff_refl : Eff U named q s s := .same rfl rfl rfl rfl (List.Subset.refl _)
theorem ok_map {α : Type} (X : BP K α) {f : α → RAns K × RWorld K} (hf : ∀ x, Eff U named q s (f x).2) : OK (X.map f) :=
  All.bind' _ hf
theorem ok_ite {c : Prop} [Decidable c] {a b : RP K} (ha : c → OK a) (hb : ¬ c → OK b) : OK (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
variable (hP : s.procs[h]? = some P)
include hP
theorem eff_put {X : RProc K} (e : Same P X) : Eff U named q s (s.put h X) := .put h P X hP e rfl rfl rfl rfl rfl
theorem ok_refuse (j : Option Id) : OK (rrefuse s h P j) :=
  eff_put hP ⟨.refl P, rfl, rfl, fun _ => rfl, fun r => ⟨r, fun _ a => a⟩, id⟩
theorem ok_onOk {v} {k : (Id → Vec) → RP K} (hk : ∀ e, OK (k e)) : OK (ronOk s h P v k) := by
  unfold ronOk; split
  · exact ok_refuse hP _
  · exact ok_refuse hP _
  · exact hk _
theorem ok_receive {x sum rc} {k : Common → Y → RP K} (hk : ∀ c th, OK (k c th)) : OK (receive U s h P x sum rc k) :=
  All.bind' _ fun _ => All.bind' _ fun _ => ok_ite (fun _ => ok_refuse hP _) fun _ => All.bind' _ fun _ => hk _ _
theorem ok_echo {th nm sent len x} {k : (Id → Vec) → RP K} (hk : ∀ v, OK (k v)) : OK (echoIn U s h P th nm sent len x k) :=
  All.bind' _ fun _ => ok_ite (fun _ => ok_refuse hP _) fun _ => ok_onOk hP hk
theorem ok_spread {th nm sent x} {k : (Id → Vec) → RP K} (hk : ∀ v, OK (k v)) : OK (spreadIn U s h P th nm sent x k) :=
  All.bind' _ fun _ => ok_ite (fun _ => ok_refuse hP _) fun _ => ok_onOk hP hk
theorem ok_last (x sum rc) : OK (rlast U s h P x sum rc) := by
  refine ok_receive hP fun _ _ => ok_echo hP fun _ => ?_
  split
  · exact Eff.put h P { P with dead := true } hP ⟨.refl P, rfl, rfl, fun _ => rfl, fun r => ⟨r, fun _ a => a⟩, id⟩ rfl rfl rfl rfl rfl
  · exact All.fail _
attribute [local irreducible] form picksOf shut Counted in
theorem ok_online (cs k) {t φ} (hφ : P.phases[t]? = some φ) (x sum lk) : OK (ronline U E s h P cs k t φ x sum lk) := by
  have put : ∀ ψ : RPhase, ψ.I = φ.I → φ.r ≤ ψ.r → Eff U named q s (s.put h { P with phases := P.phases.set t ψ }) := fun ψ e r =>
    eff_put hP (same_set hφ e r rfl fun _ m => .inl m)
  unfold ronline
  refine ok_ite (fun r => All.bind' _ fun _ => ok_ite (fun _ => eff_refl) fun _ => All.bind' _ fun _ => ok_ite (fun _ => eff_refl) fun _ =>
    All.bind' _ fun o => ?_) fun _ => ok_ite (fun r => All.bind' _ fun _ => ok_ite (fun _ => eff_refl) fun _ =>
      ok_map _ fun _ => put _ rfl (by rw [r]; exact Nat.le_succ 2)) fun _ => eff_refl
  cases o with
  | none => exact eff_refl
  | some L => exact All.bind' _ fun _ => ok_map _ fun _ => put _ rfl (by rw [r]; exact Nat.le_succ 1)
theorem ok_free {t φ} (hφ : P.phases[t]? = some φ) (j bit x) : OK (rfree s h P t φ j bit x) := by
  unfold rfree
  refine ok_ite (fun _ => eff_put hP (same_set (ψ := { φ with over := true }) hφ rfl (Nat.le_refl _) rfl fun _ m => .inl m)) fun _ =>
    ok_ite (fun _ => eff_refl) fun _ => ok_ite (fun _ => ok_map _ fun _ => eff_put hP
      (same_set (ψ := { φ with over := true }) hφ rfl (Nat.le_refl _) rfl fun a m => ?_)) fun _ => ok_refuse hP _
  rcases List.mem_append.1 m with m | m
  · exact .inl m
  · exact .inr (of_decide_eq_true (List.mem_filter.1 m).2).1
omit hP in
theorem ok_unseal (φ tags) : OK (runseal U s P φ tags) :=
  ok_ite (fun _ => eff_refl) fun _ => All.bind' _ fun _ => ok_ite (fun _ => eff_refl) fun _ => ok_map _ fun _ => eff_refl
omit hP in
theorem ok_check (φ j ys) : OK (rcheck U s P rid φ j ys) := ok_ite (fun _ => eff_refl) fun _ => ok_map _ fun _ => eff_refl
omit hP in
theorem ok_inPhase {t f} (hf : ∀ P rid cs k φ, s.procs[h]? = some P → P.phases[t]? = some φ → OK (f P rid cs k φ)) : OK (inPhase s h t f) := by
  unfold inPhase; split
  · next P hP =>
    split
    · next hφ => exact ok_ite (fun _ => eff_refl) fun _ => hf _ _ _ _ _ hP hφ
    · exact eff_refl
  · exact eff_refl
theorem ok_handed (tags) : OK (rhanded U s h P tags) :=
  ok_ite (fun _ => eff_refl) fun _ => All.bind' _ fun _ => ok_refuse hP _
attribute [local irreducible] Par.step in
theorem ok_first (hr : P.rid = none) (ns cts rc) : Ok U named (.first h ns cts rc) s (rfirst U cap s h P ns cts rc) := by
  unfold rfirst
  refine All.bind' _ fun u => ?_
  split
  · exact ok_refuse hP _
  refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
  dsimp only
  split
  · refine Eff.first h P _ ns cts rc rfl hP hr ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl
    · exact .refl P
    all_goals rfl
  · exact All.fail _
variable (hi : h ∉ s.idle) (hr : P.rid = some rid)
include hi hr
attribute [local irreducible] form in
theorem ok_begin {cs k} (hc : P.cs = some cs) (hk : P.hd.kh = some k) (ms I M) : OK (rbegin U E s h P rid cs k ms I M) := by
  unfold rbegin
  refine ok_ite (fun _ => eff_refl) fun c => ?_
  have c := Classical.not_not.1 c
  refine All.bind' _ fun μ => All.bind' _ fun th => All.bind' _ fun th' => All.bind' _ fun _ => All.bind' _ fun _ =>
    All.bind' _ fun sk => ok_map _ fun r => ?_
  have rd : Rdy P := ⟨c.1, by rw [hc, ← k_batch U c.1]; exact Nat.le_of_eq c.2.1.symm⟩
  have sh := shape_lt c.2.2.1; have hI := c.2.2.2.1
  have out : ∀ a ∈ I, a ∉ P.unused.filter (· ∉ I) := fun a m n => of_decide_eq_true (List.mem_filter.1 n).2 m
  refine Eff.begin h P { P with
      unused := P.unused.filter (· ∉ I), psk := P.psk ++ [sk]
      phases := P.phases ++ [{ I := I, ms := ms, M := M, μ := μ, th1 := th, th := th' }] }
    rid th k ms I M hi hP hr (.refl P) rfl rfl rfl rfl rfl rd hI ⟨fun a g => ?_, fun y => ⟨⟨y.1, fun _ => ⟨rd, by rw [hr]; rfl⟩, ?_,
      fun x m => ?_⟩, fun a m => ⟨fun g => g.2 (hI a m), by simp [used, m], out a m⟩⟩⟩ hk c.2.2.2.2 c.2.2.1 rfl rfl rfl rfl rfl
  · exact ⟨by have := g.1; simp only [used, List.flatMap_append, List.mem_append] at this ⊢; exact .inl this,
      fun m => g.2 (List.mem_filter.1 m).1⟩
  · show ((P.phases ++ _).map _).Nodup
    rw [List.map_append]
    refine List.nodup_append.2 ⟨y.2.2.1, List.pairwise_singleton _ _, fun a m b n e => ?_⟩
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    cases List.mem_singleton.1 n
    exact (y.2.2.2 x mx).2.2 (e ▸ hI _ sh.2.2.1)
  · rcases List.mem_append.1 m with m | m
    · exact ⟨(y.2.2.2 x m).1, (y.2.2.2 x m).2.1, fun n => (y.2.2.2 x m).2.2 (List.mem_filter.1 n).1⟩
    · cases List.mem_singleton.1 m; exact ⟨c.2.2.1, Nat.le_refl _, out _ sh.2.2.1⟩
theorem ok_fin (hc : P.cs = none) : OK (rfin U s h P rid) := by
  unfold rfin
  refine ok_ite (fun _ => eff_refl) fun c => All.bind' _ fun _ => ok_map _ fun _ => ?_
  have c := Classical.not_not.1 c
  refine Eff.fail h P { P with dead := true } rid hi hP hr ⟨.refl P, rfl, rfl, fun _ => rfl, fun r => ⟨r, fun _ a => a⟩, id⟩ rfl hc ?_
    rfl rfl rfl rfl rfl
  exact c.2.2
theorem ok_emit' {s' : RWorld K} {l : List REv} (w1 : s'.procs = s.procs) (w2 : s'.idle = s.idle) (w3 : ∀ p, s.disk p ⊆ s'.disk p)
    (w4 : s'.log = l ++ s.log) (w5 : s'.appr = s.appr) (hl : ∀ e ∈ l, ∃ a b c, e = .wrote a b c) (hQ : Pre P Q) (m hs) :
    OK (emit U s' h Q rid m hs) := by
  refine All.bind' _ fun _ => ok_map _ fun r => ?_
  refine Eff.emit h P { Q with sk := r.2.1, round := Q.round + 1 } rid Q.th l hi hP hr hQ.fix hQ.rid (congrArg (· + 1) hQ.round)
    hQ.live hQ.early (fun y => ⟨hQ.rnd y, phOk_nil (hQ.ph.trans (y.2.early (.inl hQ.early)))⟩) hl ?_ w2 w3 ?_ w5
  · show s'.procs.set h _ = _
    rw [w1]
  obtain ⟨_, b, _, d, _⟩ := hQ.fix
  show _ :: s'.log = _
  rw [b, d, hQ.round, w4]
theorem ok_emit {s' : RWorld K} (w : SameW s s') (hQ : Pre P Q) (m hs) : OK (emit U s' h Q rid m hs) :=
  ok_emit' hP hi hr (l := []) w.1 w.2.1 (fun _ => w.2.2.1 ▸ List.Subset.refl _) w.2.2.2.1 w.2.2.2.2 (fun _ e => nomatch e) hQ m hs
theorem ok_write (hQ : Pre P Q) (k d) : OK (rwrite U s h Q rid k d) := by
  refine All.bind' _ fun _ => ok_emit' hP hi hr (l := [.wrote Q.hd Q.p k]) (by rfl) (by rfl) (fun p x e => ?_) (by rfl) (by rfl)
    (fun _ e => ⟨_, _, _, List.mem_singleton.1 e⟩) (by exact ⟨hQ.fix, hQ.rid, hQ.round, hQ.live, hQ.early, hQ.rnd, hQ.ph⟩) _ _
  show x ∈ E2E.upd s.disk Q.p _ p
  unfold E2E.upd
  split
  · next z => rw [z] at e; exact List.mem_cons_of_mem _ e
  · exact e
theorem ok_passed (hQ : Pre P Q) (cs first) : OK (rpassed U cap E s h Q rid cs first) := by
  have pre : ∀ v, Pre P { Q with sent := v } := fun _ => ⟨hQ.fix, hQ.rid, hQ.round, hQ.live, hQ.early, hQ.rnd, hQ.ph⟩
  unfold rpassed
  split
  · exact ok_ite (fun _ => All.fail _) fun _ => ok_emit hP hi hr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (pre _) _ _
  · refine ok_ite (fun _ => All.fail _) fun _ => ?_
    generalize form E Q.out Q.share.sec (.load _ _) = v
    exact All.bind' _ fun _ => ok_emit hP hi hr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (pre _) _ _
  · split
    · exact ok_write hP hi hr hQ _ _
    · exact All.fail _
variable (hd : P.dead = false)
include hd
theorem ok_keygen (hk : P.hd.kind = .keygen) (cs x sum rc) : OK (rkeygen U E s h P rid cs x sum rc) := by
  have pre : ∀ c th v, Pre P { P with cs := some c, th := th, sent := v } := fun _ _ _ =>
    ⟨.refl P, rfl, rfl, hd, fun r => (by have := r.1; rw [hk] at this; cases this), fun _ e => (nomatch e), rfl⟩
  unfold rkeygen
  refine ok_ite (fun _ => ok_last hP _ _ _) fun _ => ok_receive hP fun c th =>
    ok_ite (fun _ => ok_ite (fun _ => ok_refuse hP _) fun _ => ?_) fun _ =>
    ok_ite (fun _ => ok_echo hP fun _ => All.bind' _ fun _ => ?_) fun _ =>
    ok_ite (fun _ => ok_spread hP fun _ => ?_) fun _ =>
      ok_echo hP fun _ => ok_ite (fun _ => ok_refuse hP _) fun _ => ok_write hP hi hr (pre _ _ _) _ _
  all_goals exact All.bind' _ fun _ => ok_emit hP hi hr (SameW.refl s) (pre _ _ _) _ _
theorem ok_batch {cs} (hc : P.cs = some cs) (x sum rc) : OK (rbatch U s h P rid cs x sum rc) := by
  unfold rbatch
  refine ok_ite (fun _ => eff_refl) fun c => ?_
  have nr : ¬ Rdy P := fun r => c (by have := r.2; rwa [hc, ← k_batch U r.1] at this)
  refine ok_receive hP fun _ _ => ok_ite (fun _ => ok_spread hP fun _ => All.bind' _ fun _ => ok_emit hP hi hr (SameW.refl s)
    (by exact ⟨.refl P, rfl, rfl, hd, nr, fun _ e => (nomatch e), rfl⟩) _ _) fun _ => ok_echo hP fun _ => ?_
  exact eff_put hP ⟨.refl P, rfl, rfl, id, fun r => absurd r nr, fun _ => ⟨fun e => (nomatch e), phOk_nil rfl⟩⟩
theorem ok_run (hc : P.cs = none) (x sum rc) : OK (rrun U cap E s h P rid x sum rc) := by
  have nr : ¬ Rdy P := fun r => by have := r.2; rw [hc] at this; simp at this
  unfold rrun
  refine ok_ite (fun _ => eff_refl) fun _ => ok_receive hP fun c th => ok_ite (fun _ => ok_refuse hP _) fun _ =>
    All.bind' _ fun ω => All.bind' _ fun wd => All.bind' _ fun ok => ?_
  have st := step_tr (alone (U.par P.hd) P.i) ω P.t P.i ⟨innerCom P (P.t.tr P.i).length c wd, { x.x.prv with ok := ok }⟩
  dsimp only
  generalize (alone (U.par P.hd) P.i).step ω P.t _ = y at st
  have sm : Same P { P with t := y.2 } := ⟨.refl P, rfl, rfl, id, fun r => absurd r nr, fun r => ⟨fun e => Nat.le_trans (r.1 e) (by
    have := st.1; dsimp only; omega), r.2⟩⟩
  split
  · next m e =>
    exact All.bind' _ fun _ => ok_emit hP hi hr (SameW.refl s) (by
      exact ⟨.refl P, rfl, rfl, hd, nr, fun r z => (by have := r.1 hc; have := st.2 m e; dsimp only; omega), rfl⟩) _ _
  · exact ok_passed hP hi hr (by exact ⟨.refl P, rfl, rfl, hd, nr, fun _ e => (nomatch e), rfl⟩) _ _
  · exact eff_put hP sm
  · exact eff_put hP sm
omit hP hi hr hd in
theorem ok_hello {s' : RWorld K} {p hd name per seed} (ad : RAdmit U s p hd name) (lt : p.2.val < (U.com p.1).N) (w : SameW s s') :
    Ok U named (.task p hd name per seed) s (rhello U s' p hd name per seed) := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := w
  unfold rhello
  refine All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ok_map _ fun _ => ?_
  refine Eff.task _ per seed ?_ ?_ ?_ ?_ ?_ ?_ ?_ (congrArg (· ++ _) w1) w2 w3 w4 w5
  · rfl
  · exact ad
  · exact lt
  · simp [placeOf]
  · rfl
  · rfl
  · rfl
end

theorem woke (s : RWorld K) (h : Nat) : h ∉ s.idle.filter (· ≠ h) := fun m => by simpa using (List.mem_filter.1 m).2
theorem rctrl_all (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s₀ : RWorld K) (q : RCmd K) :
    All (fun r => Eff U named q (s₀.wake q) r.2) (rctrl U cap E np named s₀ q) := by
  unfold rctrl
  have wk : ∀ h, (∃ a b c, q = .reply h a b c) ∨ q = .fin h ∨ (∃ a b c, q = .request h a b c) → h ∉ (s₀.wake q).idle := fun h c => by
    rcases c with ⟨_, _, _, rfl⟩ | rfl | ⟨_, _, _, rfl⟩ <;> exact woke s₀ h
  generalize s₀.wake q = s at wk
  have rf := List.Subset.refl s.appr
  cases q with
  | hash x => exact ok_map _ fun _ => eff_refl
  | ro c => exact ok_map _ fun _ => eff_refl
  | ek p => exact ok_map _ fun _ => eff_refl
  | setEk p e => simp only [rstep]; split <;> exact Eff.same rfl rfl rfl rfl rf
  | okRun p a => exact Eff.same rfl rfl rfl rfl rf
  | approve p a => exact ok_ite (fun _ => eff_refl) fun c => Eff.approve p a rfl c rfl rfl rfl rfl rfl
  | withdraw p a => exact Eff.same rfl rfl rfl rfl List.filter_sublist.subset
  | task p hd name per seed =>
    refine ok_ite (fun _ => eff_refl) fun c => ok_ite (fun _ => All.fail _) fun _ => ?_
    have c := Classical.not_not.1 c
    refine ok_ite (fun _ => ok_hello c.2.2.1 c.1 (SameW.refl s)) fun _ => ?_
    split
    · exact ok_hello c.2.2.1 c.1 (by exact SameW.refl s)
    · exact eff_refl
  | drop h =>
    simp only [rstep]; split
    · next P hP => exact eff_put hP ⟨.refl P, rfl, rfl, fun _ => rfl, fun r => ⟨r, fun _ a => a⟩, id⟩
    · exact eff_refl
  | copy h =>
    simp only [rstep]; split
    · next P hP => exact ok_ite (fun _ => All.fail _) fun _ => Eff.copy h P rfl hP rfl rfl rfl rfl rfl
    · exact eff_refl
  | first h ns cts rc =>
    simp only [rstep]; split
    · next P hP => exact ok_ite (fun _ => eff_refl) fun c => ok_first hP (by
        cases e : P.rid with | none => rfl | some _ => exact absurd (.inr (by rw [e]; rfl)) c) _ _ _
    · exact eff_refl
  | fin h =>
    simp only [rstep]; split
    · next P hP =>
      split
      · next _ hr hc => exact ok_fin hP (wk h (.inr (.inl rfl))) hr hc
      · exact eff_refl
    · exact eff_refl
  | handed h tags =>
    simp only [rstep]; split
    · next P hP => exact ok_ite (fun _ => eff_refl) fun _ => ok_handed hP _
    · exact eff_refl
  | reply h x sum rc =>
    have hi := wk h (.inl ⟨_, _, _, rfl⟩)
    simp only [rstep]; split
    · next P hP =>
      split
      · next hd hr hc => exact ok_run hP hi hr hd hc _ _ _
      · next hd hr hc =>
        split
        · next hk => exact ok_keygen hP hi hr hd hk _ _ _ _
        · exact ok_batch hP hi hr hd hc _ _ _
        · exact ok_last hP _ _ _
      · exact eff_refl
    · exact eff_refl
  | request h ms I M =>
    simp only [rstep]; split
    · next P hP =>
      split
      · next _ hr hc hk => exact ok_begin hP (wk h (.inr (.inr ⟨_, _, _, rfl⟩))) hr hc hk _ _ _
      · exact eff_refl
    · exact eff_refl
  | «unseal» h t tags => exact ok_inPhase fun _ _ _ _ _ _ _ => ok_unseal _ _
  | phase h t x sum lk => exact ok_inPhase fun _ _ _ _ _ hP hφ => ok_online hP _ _ hφ _ _ _
  | check h t j ys => exact ok_inPhase fun _ _ _ _ _ _ _ => ok_check _ _ _
  | free h t j bit x => exact ok_inPhase fun _ _ _ _ _ hP hφ => ok_free hP hφ _ _ _
  | hear p name x => exact ok_map _ fun _ => eff_refl

end E2E.SK.L
