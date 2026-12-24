import Moulin.JBoxDef
import Model.SK.All
import Lang.Eval
/-! What a command of the model does to marks, disks and the entries on written keys. -/
namespace Threshold.Moulin.Ty
open Skel E2E E2E.RO E2E.SK Fields MM Classical

/-- A process that holds a key waits for the reply to the echo stored, and its stored share stands on its disk. -/
def Fine (s : RWorld K) (Q : RProc K) : Prop := ∀ k, Q.key = some k → Q.rid.isSome ∧
  (∃ cs, Q.cs = some cs ∧ (Q.hd.kind = .keygen ∧ 26 ≤ cs.length ∨ Q.hd.kind = .reshare)) ∧ ∃ d ∈ s.disk Q.p, d.name = Q.th ∧ d.key = k ∧ d.old = Q.name ∧
    ∃ rid hd i n, Q.rid = some rid ∧ .tagged hd rid i n d.name ∈ s.log
def Filed (s : RWorld K) : Prop := ∀ Q ∈ s.procs, Fine s Q
/-- From s to the result r of a command; on P says that the command is a reply to the process P. -/
structure Step (s : RWorld K) (on : RProc K → Prop) (r : RAns K × RWorld K) : Prop where
  marks : s.marks ⊆ r.2.marks
  keeps : ∀ p, s.disk p ⊆ r.2.disk p
  filed : Filed r.2
  log : s.log ⊆ r.2.log
  disk : r.2.disk = s.disk ∨ ∃ P d, on P ∧ (d.old = P.name ∧ ∃ rid hd i n, P.rid = some rid ∧ .tagged hd rid i n d.name ∈ r.2.log) ∧ r.2.disk = E2E.upd s.disk P.p (d :: s.disk P.p)
  wrote : ∀ hd p k, .wrote hd p k ∈ r.2.log → .wrote hd p k ∈ s.log ∨ ∃ P, on P
  report : ∀ a y k o, r.1 = .report a y k o → ∃ P, on P ∧ (P.p, y) ∈ r.2.marks ∧ ∃ d ∈ r.2.disk P.p, d.name = y ∧ d.key = k ∧ d.old = P.name ∧
    ∃ rid hd i n, P.rid = some rid ∧ .tagged hd rid i n d.name ∈ r.2.log
/-- The log grows by entries that are not on written keys. -/
def More (l l' : List REv) : Prop := l ⊆ l' ∧ ∀ hd p k, .wrote hd p k ∈ l' → .wrote hd p k ∈ l
theorem More.refl (l : List REv) : More l l := ⟨fun _ a => a, fun _ _ _ a => a⟩
theorem More.cons {l l' : List REv} {v : REv} (h : More l l') (hv : ∀ hd p k, .wrote hd p k ≠ v) : More l (v :: l') :=
  ⟨fun _ a => List.mem_cons_of_mem _ (h.1 a), fun _ _ _ a => h.2 _ _ _ ((List.mem_cons.1 a).resolve_left (hv _ _ _))⟩
/-- t has the marks, disks, processes and written keys of s. -/
structure Like (s t : RWorld K) : Prop where
  marks : t.marks = s.marks
  disk : t.disk = s.disk
  procs : t.procs = s.procs
  wrote : More s.log t.log

variable {U : Setup} {cap : Caps} {E : Env} {s t : RWorld K} {on : RProc K → Prop} {h : Nat} {P Q : RProc K} {rid : Y}
abbrev St (s : RWorld K) (on : RProc K → Prop) (T : RP K) : Prop := All (Step s on) T
def NoRep : RAns K → Prop | .report .. => False | _ => True
theorem map' {α : Type} (X : BP K α) {f : α → RAns K × RWorld K} (hf : ∀ x, Step s on (f x)) : St s on (X.map f) := All.bind' _ hf
theorem Like.refl (s : RWorld K) : Like s s := ⟨rfl, rfl, rfl, .refl _⟩
theorem Fine.none (h : Q.key = none) : Fine s Q := fun _ e => by rw [h] at e; cases e
theorem Fine.mono (h : Fine s Q) (e : ∀ p, s.disk p ⊆ t.disk p) (l : s.log ⊆ t.log) : Fine t Q := fun k z =>
  let ⟨a, b, d, c, x, y, o, rid, hd, i, n, u, v⟩ := h k z; ⟨a, b, d, e _ c, x, y, o, rid, hd, i, n, u, l v⟩
theorem ite' {c : Prop} [Decidable c] {a b : RP K} (ha : c → St s on a) (hb : ¬ c → St s on b) : St s on (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
/-- A result without report whose processes are those of s or fine. -/
theorem mk' (I : Filed s) {a : RAns K} (ha : NoRep a) (e1 : t.marks = s.marks) (e2 : t.disk = s.disk)
    (e3 : ∀ X ∈ t.procs, X ∈ s.procs ∨ Fine s X) (e4 : More s.log t.log) : Step s on (a, t) :=
  ⟨e1 ▸ fun _ x => x, fun p => e2 ▸ fun _ x => x, fun X x => ((e3 X x).elim (I X) id).mono (fun _ => e2 ▸ fun _ x => x) e4.1, e4.1, .inl e2,
    fun _ _ _ x => .inl (e4.2 _ _ _ x), fun _ _ _ _ x => by cases x; exact ha.elim⟩
theorem set_mem (g : Fine s Q) : ∀ X ∈ s.procs.set h Q, X ∈ s.procs ∨ Fine s X := fun _ x =>
  (List.mem_or_eq_of_mem_set x).imp id fun e => by rw [e]; exact g
theorem same (I : Filed s) : Step s on (.quiet, s) := mk' I (by trivial) rfl rfl (fun _ x => .inl x) (.refl _)
theorem stay (I : Filed s) {a : RAns K} (ha : NoRep a) : Step s on (a, s) := mk' I ha rfl rfl (fun _ x => .inl x) (.refl _)
theorem inPhase' (I : Filed s) {n : Nat} {f : RProc K → Y → List Common → Key → RPhase → RP K}
    (hf : ∀ P rid cs k φ, Fine s P → St s on (f P rid cs k φ)) : St s on (inPhase s h n f) := by
  unfold inPhase
  split
  · next P hP =>
    split
    · exact ite' (fun _ => same I) fun _ => hf _ _ _ _ _ (I _ (List.mem_of_getElem? hP))
    · exact same I
  · exact same I
theorem iteN {c : Prop} [Decidable c] {b : BP K (RAns K)} {a : RAns K} (ha : NoRep a) (hb : All NoRep b) :
    All NoRep (if c then .ret a else b) := by
  split
  · exact ha
  · exact hb
theorem hear' (p name x) : All NoRep (rhear U s p name x) := by
  unfold rhear rhearBy
  split
  · split
    · unfold hearOn
      cases x with
      | row => exact All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => trivial
      | accuse => exact iteN trivial (All.bind' _ fun _ => iteN trivial (All.bind' _ fun _ => iteN trivial (All.bind' _ fun _ => iteN trivial
          (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => trivial))))
      | witness => exact iteN trivial (All.bind' _ fun _ => All.bind' _ fun _ => iteN trivial (All.bind' _ fun _ => trivial))
      | «show» => exact iteN trivial (All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => iteN trivial (All.bind' _ fun _ =>
          iteN trivial (All.bind' _ fun _ => iteN trivial fun a => by cases a <;> trivial)))
      | held => exact iteN trivial (All.bind' _ fun _ => All.bind' _ fun _ => trivial)
    · trivial
  · trivial
theorem put (I : Filed s) (g : Fine s Q) {a : RAns K} (ha : NoRep a) : Step s on (a, s.put h Q) :=
  mk' I ha rfl rfl (set_mem g) (.refl _)
section
variable (I : Filed s) (g : Fine s Q)
include I g
theorem refuse (j : Option Place) : St s on (rrefuse s h Q j) :=
  put I (Q := { Q with dead := true }) g (by split; split <;> trivial; trivial)
theorem onOk {v : Verdict} {k : (Place → Vec) → RP K} (hk : ∀ e, St s on (k e)) : St s on (ronOk s h Q v k) := by
  cases v
  · exact refuse I g none
  · exact refuse I g (some _)
  · exact hk _
theorem receive' {x sum rc} {k : Common → Y → RP K} (hk : ∀ c th, St s on (k c th)) : St s on (receive U s h Q x sum rc k) :=
  All.bind' _ fun _ => All.bind' _ fun _ => ite' (fun _ => refuse I g _) fun _ => All.bind' _ fun _ => hk _ _
theorem echo {th nm sent len x} {k : (Place → Vec) → RP K} (hk : ∀ e, St s on (k e)) : St s on (echoIn U s h Q th nm sent len x k) :=
  All.bind' _ fun _ => ite' (fun _ => refuse I g _) fun _ => onOk I g hk
theorem spread {th nm sent x} {k : (Place → Vec) → RP K} (hk : ∀ e, St s on (k e)) : St s on (spreadIn U s h Q th nm sent x k) :=
  All.bind' _ fun _ => ite' (fun _ => refuse I g _) fun _ => onOk I g hk
theorem emit' (l : Like s t) (m hs) : St s on (emit U t h Q rid m hs) :=
  All.bind' _ fun _ => map' _ fun r => mk' I (by trivial) l.marks l.disk
    (fun X x => set_mem (h := h) (Q := { Q with sk := r.2.1, round := Q.round + 1 }) g X (l.procs ▸ x))
    (l.wrote.cons nofun)
theorem last (o : on Q) (x sum rc) : St s on (rlast U s h Q x sum rc) := by
  refine receive' I g fun _ _ => echo I g fun _ => ?_
  split
  · next k hk =>
    have a := mk' (on := on) (t := s.put h { Q with dead := true }) (a := .quiet) I trivial rfl rfl (set_mem g) (.refl _)
    refine ⟨List.subset_cons_self .., a.keeps, a.filed, a.log, a.disk, a.wrote, fun _ _ _ _ e => ?_⟩
    cases e
    exact ⟨Q, o, List.mem_cons_self, (g k hk).2.2⟩
  · exact All.fail _
theorem online (cs k n φ x sum lk) : St s on (ronline U E s h Q cs k n φ x sum lk) := by
  have p : ∀ ψ (a : RAns K), NoRep a → Step s on (a, s.put h { Q with phases := Q.phases.set n ψ }) :=
    fun _ _ => put I (by exact g)
  unfold ronline
  refine ite' (fun _ => All.bind' _ fun _ => ite' (fun _ => same I) fun _ => All.bind' _ fun _ => ite' (fun _ => same I) fun _ =>
    All.bind' _ fun o => ?_) fun _ => ite' (fun _ => All.bind' _ fun _ => ite' (fun _ => same I) fun _ => map' _ fun _ => p _ _ trivial)
    fun _ => same I
  cases o with
  | none => exact stay I trivial
  | some _ => exact All.bind' _ fun _ => map' _ fun _ => p _ _ trivial
theorem free (n φ j bit x) : St s on (rfree s h Q n φ j bit x) :=
  ite' (fun _ => put I (by exact g) trivial) fun _ => ite' (fun _ => same I) fun _ =>
    ite' (fun _ => map' _ fun _ => put I (by exact g) trivial) fun _ => refuse I g _
end
theorem write (I : Filed s) (o : on P) (e : Q.p = P.p ∧ Q.name = P.name) (hP : P.rid = some rid) (hr : Q.rid = some rid)
    (hc : ∃ cs, Q.cs = some cs ∧ (Q.hd.kind = .keygen ∧ 26 ≤ cs.length ∨ Q.hd.kind = .reshare)) (k d) : St s on (rwrite U s h Q rid k d) := by
  have up : ∀ (x : RDisk) p, s.disk p ⊆ E2E.upd s.disk Q.p (x :: s.disk Q.p) p := fun x p y m => by
    unfold E2E.upd
    split
    · next e => rw [e] at m; exact List.mem_cons_of_mem _ m
    · exact m
  refine All.bind' _ fun _ => All.bind' _ fun _ => map' _ fun r => ⟨fun _ x => x, up _, fun X x => ?_,
    fun _ x => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x),
    .inr ⟨P, ⟨Q.th, Q.name, k, E2E.stored Q.hd.kind Q.out d, fun j => if Q.hd.kind = .reshare then Q.pk (j + 128) else Q.pk j⟩, o,
      ⟨e.2, rid, _, _, _, hP, List.mem_cons_self⟩, by rw [← e.1]; rfl⟩, fun _ _ _ _ => .inr ⟨P, o⟩, nofun⟩
  rcases List.mem_or_eq_of_mem_set x with x | rfl
  · exact (I X x).mono (up _) fun _ x => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x)
  · intro k' z; cases z
    exact ⟨Option.isSome_iff_exists.2 ⟨rid, hr⟩, hc, _, (congrArg (_ ∈ ·) (if_pos rfl : E2E.upd s.disk Q.p _ Q.p = _)).mpr List.mem_cons_self,
      rfl, rfl, rfl, rid, _, _, _, hr, List.mem_cons_self⟩
theorem passed (I : Filed s) (o : on P) (e : Q.p = P.p ∧ Q.name = P.name) (hP : P.rid = some rid) (hk : Q.key = none) (hr : Q.rid = some rid)
    {cs} (hc : Q.cs = some cs) (first) : St s on (rpassed U cap E s h Q rid cs first) := by
  unfold rpassed
  split
  · exact ite' (fun _ => All.fail _) fun _ => emit' I (.none (by exact hk)) (by exact ⟨rfl, rfl, rfl, .refl _⟩) _ _
  · refine ite' (fun _ => All.fail _) fun _ => ?_
    generalize form E Q.out Q.share.sec (.load (rhoAt Q.hd.kh) Q.hd.K) = v
    dsimp only
    exact All.bind' _ fun _ => emit' I (.none (by exact hk)) (by exact ⟨rfl, rfl, rfl, .refl _⟩) _ _
  · next hs =>
    split
    · exact write I o e hP hr ⟨cs, hc, .inr hs⟩ _ _
    · exact All.fail _
theorem keygen (I : Filed s) (g : Fine s P) (o : on P) (hr : P.rid = some rid) {cs} (hc : P.cs = some cs) (hk : P.hd.kind = .keygen)
    (hl : 22 ≤ cs.length) (x sum rc) :
    St s on (rkeygen U E s h P rid cs x sum rc) := by
  unfold rkeygen
  refine ite' (fun _ => last I g o _ _ _) fun l => ?_
  have n : P.key = none := by
    cases e : P.key with
    | none => rfl
    | some k => obtain ⟨-, ⟨c, a, b⟩, -⟩ := g k e; rw [hc] at a; cases a; rw [hk] at b; exact b.elim (fun b => absurd b.2 l) nofun
  refine receive' I g fun c th => ite' (fun _ => ite' (fun _ => refuse I g _) fun _ => ?_) fun l1 =>
    ite' (fun _ => echo I g fun _ => All.bind' _ fun _ => ?_) fun l2 => ite' (fun _ => spread I g fun _ => ?_) fun l3 => ?_
  · exact All.bind' _ fun _ => emit' I (.none (by exact n)) (.refl s) _ _
  · exact All.bind' _ fun _ => emit' I (.none (by exact n)) (.refl s) _ _
  · exact All.bind' _ fun _ => emit' I (.none (by exact n)) (.refl s) _ _
  · refine echo I g fun _ => ite' (fun _ => refuse I g _) fun _ => ?_
    exact write (Q := { P with cs := some (cs ++ [bare c]), th := th }) I o ⟨rfl, rfl⟩ hr hr
      ⟨cs ++ [bare c], rfl, .inl ⟨hk, by rw [List.length_append, List.length_singleton]; omega⟩⟩ _ _
theorem batch (I : Filed s) (g : Fine s P) (hk : P.hd.kind = .batch) (cs x sum rc) : St s on (rbatch U s h P rid cs x sum rc) := by
  have n : P.key = none := by
    cases e : P.key with
    | none => rfl
    | some k => obtain ⟨-, ⟨c, -, b⟩, -⟩ := g k e; rw [hk] at b; exact b.elim (nomatch ·.1) nofun
  unfold rbatch
  refine ite' (fun _ => same I) fun _ => receive' I g fun _ _ => ite' (fun _ => spread I g fun _ => ?_) fun _ => echo I g fun _ => ?_
  · exact All.bind' _ fun _ => emit' I (.none (by exact n)) (.refl s) _ _
  · exact put I (.none (by exact n)) (by trivial)
attribute [local irreducible] Par.step in
theorem run' (I : Filed s) (g : Fine s P) (o : on P) (hr : P.rid = some rid) (hc : P.cs = none) (x sum rc) :
    St s on (rrun U cap E s h P rid x sum rc) := by
  have n : P.key = none := by
    cases e : P.key with
    | none => rfl
    | some k => obtain ⟨-, ⟨c, a, -⟩, -⟩ := g k e; rw [hc] at a; cases a
  unfold rrun
  refine ite' (fun _ => same I) fun _ => receive' I g fun c th => ite' (fun _ => refuse I g _) fun _ =>
    All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ?_
  dsimp only
  split
  · exact All.bind' _ fun _ => emit' I (.none (by exact n)) (.refl s) _ _
  · exact passed I o (by exact ⟨rfl, rfl⟩) hr (by exact n) (by exact hr) rfl _
  · exact put I (.none (by exact n)) (by trivial)
  · exact put I (.none (by exact n)) (by trivial)
theorem hello (I : Filed s) (l : Like s t) (p hd name per seed) : St s on (rhello U t p hd name per seed) :=
  All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => map' _ fun _ =>
    mk' I (by trivial) l.marks l.disk (fun X x => (List.mem_append.1 x).imp (l.procs ▸ id) fun e => by rw [List.mem_singleton.1 e]; exact .none rfl) l.wrote

attribute [local irreducible] Par.step in
theorem step_all (np : Nat) (named : Bool) (I : Filed s) (q : RCmd K)
    (ho : ∀ h x sum rc P, q = .reply h x sum rc → s.procs[h]? = some P → on P ∧ (P.hd.kind = .keygen → ∀ cs, P.cs = some cs → 22 ≤ cs.length)) :
    St s on (rstep U cap E np named s q) := by
  have m : ∀ {h P}, s.procs[h]? = some P → Fine s P := fun e => I _ (List.mem_of_getElem? e)
  have keep : ∀ {t : RWorld K} {a : RAns K}, NoRep a → Like s t → Step s on (a, t) := fun ha l =>
    mk' I ha l.marks l.disk (fun _ x => .inl (l.procs ▸ x)) l.wrote
  cases q with
  | hash x => exact map' _ fun _ => keep (by trivial) (.refl s)
  | ro c => exact map' _ fun _ => keep (by trivial) (.refl s)
  | ek p => exact map' _ fun _ => keep (by trivial) (.refl s)
  | setEk p e => simp only [rstep]; split <;> exact keep (by trivial) ⟨rfl, rfl, rfl, .refl _⟩
  | okRun p a => exact keep (by trivial) ⟨rfl, rfl, rfl, .refl _⟩
  | approve p a => exact ite' (fun _ => same I) fun _ => keep (by trivial) ⟨rfl, rfl, rfl, (More.refl _).cons nofun⟩
  | withdraw p a => exact keep (by trivial) ⟨rfl, rfl, rfl, .refl _⟩
  | task p hd name per seed =>
    refine ite' (fun _ => same I) fun _ => ite' (fun _ => All.fail _) fun _ => ite' (fun _ => hello I (.refl s) _ _ _ _ _) fun _ => ?_
    split
    · exact hello I (by exact ⟨rfl, rfl, rfl, .refl _⟩) _ _ _ _ _
    · exact same I
  | drop h =>
    simp only [rstep]; split
    · next P hP => exact put I (Q := { P with dead := true }) (show Fine s P from m hP) (by trivial)
    · exact same I
  | copy h =>
    simp only [rstep]; split
    · next P hP =>
      exact ite' (fun _ => All.fail _) fun _ => mk' I (by trivial) rfl rfl
        (fun X x => (List.mem_append.1 x).imp id fun e => by rw [List.mem_singleton.1 e]; exact m hP) (.refl _)
    · exact same I
  | first h ns cts rc =>
    simp only [rstep]; split
    · next P hP =>
      refine ite' (fun _ => same I) fun c => All.bind' _ fun u => ?_
      have n : P.key = none := by
        cases e : P.key with
        | none => rfl
        | some k => exact absurd (.inr (m hP k e).1) c
      split
      · exact refuse I (m hP) _
      · refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
        dsimp only; split
        · exact mk' I (by trivial) rfl rfl (set_mem (.none (by exact n))) (.refl _)
        · exact All.fail _
    · exact same I
  | fin h =>
    simp only [rstep]; split
    · next P hP =>
      split
      · exact ite' (fun _ => same I) fun _ => All.bind' _ fun _ => map' _ fun _ => mk' I (by trivial) rfl rfl
          (set_mem (Q := { P with dead := true }) (show Fine s P from m hP)) ((More.refl _).cons nofun)
      · exact same I
    · exact same I
  | handed h tags =>
    simp only [rstep]; split
    · next P hP => exact ite' (fun _ => same I) fun _ => ite' (fun _ => same I) fun _ => All.bind' _ fun _ => refuse I (m hP) _
    · exact same I
  | reply h x sum rc =>
    simp only [rstep]; split
    · next P hP =>
      obtain ⟨o, l⟩ := ho h x sum rc P rfl hP
      split
      · next _ hr hc => exact run' I (m hP) o hr hc _ _ _
      · next _ hr hc =>
        split
        · next hk => exact keygen I (m hP) o hr hc hk (l hk _ hc) _ _ _
        · next hk => exact batch I (m hP) hk _ _ _ _
        · exact last I (m hP) o _ _ _
      · exact same I
    · exact same I
  | request h ms J M =>
    simp only [rstep]; split
    · next P hP =>
      split
      · refine ite' (fun _ => same I) fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ =>
          All.bind' _ fun _ => All.bind' _ fun _ => map' _ fun _ => mk' I (by trivial) rfl rfl (set_mem (by exact (show Fine s P from m hP)))
          ⟨fun _ a => List.mem_append_right _ a, fun _ _ _ a => ?_⟩
        simpa only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, reduceCtorEq, false_or, and_false, exists_false] using a
      · exact same I
    · exact same I
  | «unseal» h n tags =>
    exact inPhase' I fun _ _ _ _ _ _ => ite' (fun _ => same I) fun _ => All.bind' _ fun _ => ite' (fun _ => stay I trivial) fun _ =>
      map' _ fun _ => stay I trivial
  | phase h n x sum lk => exact inPhase' I fun _ _ _ _ _ g => online I g _ _ _ _ _ _ _
  | check h n j ys => exact inPhase' I fun _ _ _ _ _ _ => ite' (fun _ => same I) fun _ => map' _ fun _ => stay I trivial
  | free h n j bit x => exact inPhase' I fun _ _ _ _ _ g => free I g _ _ _ _ _
  | hear p name x => exact All.bind (hear' p name x) fun _ a => stay I a
theorem ctrl_all (np : Nat) (named : Bool) (I : Filed s) (q : RCmd K)
    (ho : ∀ h x sum rc P, q = .reply h x sum rc → s.procs[h]? = some P → on P ∧ (P.hd.kind = .keygen → ∀ cs, P.cs = some cs → 22 ≤ cs.length)) :
    St s on (rctrl U cap E np named s q) := by
  have e : (s.wake q).marks = s.marks ∧ (s.wake q).disk = s.disk ∧ (s.wake q).procs = s.procs ∧ (s.wake q).log = s.log := by
    cases q <;> exact ⟨rfl, rfl, rfl, rfl⟩
  refine All.mono (fun r a => ?_) (step_all (on := on) np named (s := s.wake q) (fun X x => (I X (e.2.2.1 ▸ x)).mono (fun _ => e.2.1 ▸ fun _ x => x) (e.2.2.2 ▸ fun _ x => x)) q (e.2.2.1 ▸ ho))
  exact ⟨e.1 ▸ a.marks, e.2.1 ▸ a.keeps, a.filed, e.2.2.2 ▸ a.log, e.2.1 ▸ a.disk, e.2.2.2 ▸ a.wrote, a.report⟩
/-- What all paths give, a run under Ω gives. -/
theorem all_gives {Q A Q' A' τ α : Type} {O : Q' → A'} {impl : τ → Q → Prog Q' A' (A × τ)} {p : α → Prop} {T : Prog Q A α} (h : All p T)
    {b b' : τ} {a : α} (g : Gives O (T.via impl b) (a, b')) : p a := by
  induction T generalizing b with
  | ret x => cases g; exact h
  | ask q k ih => obtain ⟨r, -, g⟩ := Gives.bind_iff.1 g; exact ih r.1 (h r.1) g
  | coin d k ih => exact g.elim
theorem all_via {Q A Q' A' τ α : Type} {impl : τ → Q → Prog Q' A' (A × τ)} {p : α → Prop} {T : Prog Q A α} (h : All p T) (b : τ) :
    All (fun r => p r.1) (T.via impl b) := by
  induction T generalizing b with
  | ret x => exact h
  | ask q k ih => exact All.bind' _ fun r => ih r.1 (h r.1) r.2
  | coin d k ih => exact fun x => ih x (h x) b
end Threshold.Moulin.Ty
