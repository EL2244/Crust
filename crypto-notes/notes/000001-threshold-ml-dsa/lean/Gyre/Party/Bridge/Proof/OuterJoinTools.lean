import Gyre.Party.Bridge.Proof.Eval
import Gyre.Party.Bridge.Proof.DeliverClaims
/-! # Parts of the move join: the record, the name of the task and the notes on link keys -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Calm)
variable {p : Setup} {κ : Fixed} {α β : Type} {H : Bytes → Out} {E : Rho → Mat} {gt : (x : In p (prims κ)) → x.Out} {gp : Table}
  {z : Seeds p.N (prims κ)} {h : (x : Service p.N (prims κ)) → TBook p κ → PMF (x.Reply × TBook p κ)} {d : Desk p} {s : TState p κ}
  {b : TBook p κ}

theorem bytes_back {u : Bytes} (hu : u.length = 64) : digestBytes (digestOf u) = u :=
  List.ext_getElem (by simp [hu]) fun i _ h => by simp only [digestBytes, digestOf, List.getElem_ofFn, List.getD_eq_getElem _ _ h]
theorem digest_back (e : Digest) : digestOf (digestBytes e) = e := digestBytes_inj.1 (bytes_back (length_digestBytes e))
theorem rc_calm {o} {c : Code p (prims κ) α} (hc : Calm o c) : rc gt (realSvc z) c b = .pure (evC gt z b c, b) := by
  induction c with
  | ret a => rfl
  | draw => exact False.elim hc
  | ask x k ih =>
    rcases x with x | x
    · have : realSvc z x b = .pure (look z b x, b) := by
        rw [← det_reads (R := default) hc.1]; cases x <;> first | rfl | exact False.elim hc.1
      simp only [rc, lawWith, fixedN, Gyre.Keyed.Typed.fixedly, this, PMF.pure_bind]; exact ih _ (hc.2 _)
    · have : fixedN gt (realSvc z) (.inr x) b = .pure (gt x, b) := by
        cases x <;> first | rfl | exact absurd rfl (hc.1 _ _ _ _)
      simp only [rc, lawWith, this, PMF.pure_bind]; exact ih _ (hc.2 _)
theorem rc_step {o} {c : Code p (prims κ) α} (hc : Calm o c) (f : α → Code p (prims κ) β) :
    rc gt (realSvc z) (c >>= f) b = rc gt (realSvc z) (f (evC gt z b c)) b := by rw [rc_bind, rc_calm hc, PMF.pure_bind]
theorem mem_all {c : Committee} {i : ℕ} : i ∈ c.all ↔ 1 ≤ i ∧ i ≤ c.keys.length := by
  simp only [Committee.all, upTo, List.mem_range'_1]; omega
theorem val_valid (c : Committee) : Val gt gp d (validT κ wd c) (c.Valid (seen κ gt gp)) := by
  refine (val_purpose c).bind ((Val.mapM _ fun i _ => val_dig 3 _).bind ?_)
  have e (i) (hi : i ∈ c.all) : (c.all.map fun i => (seen κ gt gp).digest 3 (c.purpose (seen κ gt gp) ++ c.linkKey i)).getD (c.all.idxOf i) [] =
      (seen κ gt gp).digest 3 (c.purpose (seen κ gt gp) ++ c.linkKey i) := by
    have lt := List.idxOf_lt_length_of_mem hi
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
  have : ∀ a a' : Prop, (a ↔ a') → Val gt gp d (pure a : Tr p κ Prop) a' := fun a a' k => propext k ▸ .pure a
  refine this _ _ ?_
  unfold Committee.Valid
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (forall₂_congr fun i hi => ?_)))))))
  rw [e i hi]; rfl
theorem val_taskName {x : Task} (hx : x.target = none) : Val gt gp d (taskNameT κ wd x) (x.name (seen κ gt gp)) := by
  unfold taskNameT Task.name
  rw [hx, Option.elim_none, List.append_nil]
  refine Val.bind (a := x.sharing.elim [] fun s => s.name ++ keyName (seen κ gt gp) s.rho s.t) ?_ ((val_record _).bind (val_dig _ _))
  cases x.sharing
  exacts [.pure _, (val_keyName _ _).map _]
/-- The desk after the texts `f a` of kind `k` are noted. -/
def notes (κ : Fixed) (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (k : ℕ) (f : ℕ → Bytes) (l : List ℕ) (d : Desk p) : Desk p :=
  l.foldl (fun d a => noted d (byte k :: f a) ((seen κ gt gp).digest k (f a))) d
theorem rt_notes (k f) (l : List ℕ) (g : Tr p κ β) :
    rt H E gt gp z h ((l.mapM fun a => noteSig κ wd k (f a)) >>= fun _ => g) d s b = rt H E gt gp z h g (notes κ gt gp k f l d) s b := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, LawfulMonad.bind_assoc, rt_note, LawfulMonad.bind_assoc]; simp only [pure_bind]; exact ih
theorem noted_shape (t y) : ∃ l w, noted d t y = { d with signed := l, twin := w } ∧ (d.twin = true → w = true) := by
  unfold noted; split
  exacts [⟨_, _, rfl, fun e => by simp [e]⟩, ⟨_, _, rfl, id⟩]
theorem notes_shape (k f) (l : List ℕ) : ∃ u w, notes κ gt gp k f l d = { d with signed := u, twin := w } ∧ (d.twin = true → w = true) := by
  induction l generalizing d with
  | nil => exact ⟨_, _, rfl, id⟩
  | cons a l ih =>
    obtain ⟨u, w, e, k₁⟩ := noted_shape (d := d) (byte k :: f a) ((seen κ gt gp).digest k (f a))
    obtain ⟨u', w', e', k₂⟩ := ih (d := { d with signed := u, twin := w })
    exact ⟨u', w', by rw [notes, List.foldl_cons, e]; exact e', fun q => k₂ (k₁ q)⟩
/-- Unless the mark is set, noted texts with one digest are equal. -/
theorem notes_apart (k f) (l : List ℕ) (short : ∀ a ∈ l, (f a).length + 1 < 2 ^ 64) (free : (notes κ gt gp k f l d).twin = false) :
    (∀ e ∈ d.signed, ∀ a ∈ l, e.2 = (seen κ gt gp).digest k (f a) → e.1 = byte k :: f a) ∧
    ∀ a ∈ l, ∀ a' ∈ l, (seen κ gt gp).digest k (f a) = (seen κ gt gp).digest k (f a') → f a = f a' := by
  induction l generalizing d with
  | nil => simp
  | cons a l ih =>
    have e : noted d (byte k :: f a) ((seen κ gt gp).digest k (f a)) = _ := if_pos (short a List.mem_cons_self)
    rw [notes, List.foldl_cons, e] at free
    obtain ⟨i₁, i₂⟩ := ih (fun a h => short a (List.mem_cons_of_mem _ h)) free
    obtain ⟨_, _, e', k'⟩ := notes_shape (gt := gt) (gp := gp) k f l (d := { d with
      signed := (byte k :: f a, (seen κ gt gp).digest k (f a)) :: d.signed
      twin := d.twin || decide (∃ e ∈ d.signed, e.1 ≠ byte k :: f a ∧ e.2 = (seen κ gt gp).digest k (f a)) })
    have no : ¬ ∃ e ∈ d.signed, e.1 ≠ byte k :: f a ∧ e.2 = (seen κ gt gp).digest k (f a) := fun q => by
      rw [show List.foldl _ _ l = _ from e', k' (by simp only [decide_eq_true q, Bool.or_true])] at free; cases free
    have one (a') (h' : a' ∈ l) (q : (seen κ gt gp).digest k (f a) = (seen κ gt gp).digest k (f a')) : f a = f a' :=
      (List.cons.inj (i₁ _ List.mem_cons_self a' h' q)).2
    refine ⟨fun u hu a' h' q => ?_, fun a₁ h₁ a₂ h₂ q => ?_⟩
    · rcases List.mem_cons.1 h' with k₁ | k₁
      · subst k₁; exact by_contra fun ne => no ⟨u, hu, ne, q⟩
      · exact i₁ u (List.mem_cons_of_mem _ hu) a' k₁ q
    · rcases List.mem_cons.1 h₁ with k₁ | k₁ <;> rcases List.mem_cons.1 h₂ with k₂ | k₂
      exacts [by rw [k₁, k₂], k₁ ▸ one _ k₂ (k₁ ▸ q), k₂ ▸ (one _ k₁ (k₂ ▸ q.symm)).symm, i₂ _ k₁ _ k₂ q]
theorem length_digest (k u) : ((seen κ gt gp).digest k u).length = 64 := List.length_ofFn
section Names
variable (hN : p.N < 256)
include hN
theorem seen_link {u ek : Bytes} (hu : u.length = 64) (he : ek.length = kemBytes) :
    (seen κ gt gp).digest 3 (u ++ ek) = digestBytes (gt (.hash (.link u ek))) :=
  seen_digest hN rfl he (by simp [hu, he, kemBytes])
theorem seen_hello (task v : Digest) (j : Party p) {ek : Bytes} (he : ek.length = kemBytes) :
    (seen κ gt gp).digest 12 (digestBytes task ++ byte (num j) :: (digestBytes v ++ ek)) = digestBytes (gt (.hash (.hello task j v ek))) :=
  seen_digest hN (by simp [raw]) he (by simp [he, kemBytes])
theorem seen_keygen (c : Committee) (held) : (Job.keygen.task c wd held).name (seen κ gt gp) =
    digestBytes (gt (.hash (.task .keygen (digestOf (c.name (seen κ gt gp))) none))) :=
  seen_digest hN (by
    simp only [raw, bytes_back (length_digest _ _), Job.task, Option.elim_none, List.append_nil, Committee.name]; rfl) trivial
    (by simp [Job.task, Committee.name, length_digest])
theorem seen_sign (c : Committee) (name B w) {a : Sharing} (ha : a.name.length = 64) (hB : B ≤ 64) (hw : 1 ≤ w ∧ w ≤ 8) :
    ((Job.sign name B w).task c wd (some a)).name (seen κ gt gp) = digestBytes (gt (.hash (.task (.sign (digestOf a.name) (w - 1) B)
      (digestOf (c.name (seen κ gt gp))) (some (gt (.hash (.key a.rho a.t))))))) :=
  seen_digest hN (by
    simp only [raw, bytes_back (length_digest _ _), bytes_back ha, Job.task, Option.elim_none, Option.elim_some,
      List.append_nil, Committee.name, seen_key hN, Nat.sub_add_cancel hw.1, List.append_assoc]; rfl) ⟨by omega, by omega⟩
    (by simp only [Job.task, Committee.name, keyName, Option.elim_some, Option.elim_none, List.length_append, List.length_cons,
      List.length_nil, length_digest, ha]; omega)
end Names
end Gyre.Party.Bridge
