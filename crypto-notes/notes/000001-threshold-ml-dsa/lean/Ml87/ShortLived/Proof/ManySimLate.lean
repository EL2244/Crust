import Ml87.ShortLived.Proof.ManyLate
import Ml87.ShortLived.Proof.ManyPlan
-- A copy of `ShortLived.Proof.ManySimLate` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The real signers of a reduction's host may draw their shares at their keys' requests

Nothing reads a real signer's share before its key is fixed, so a reduction's game keeps its chance if each real signer
draws its share only then (`simHostL`, `hybTL`). The proof is that of `ShortLived.Proof.ManyLate`, on the host of a reduction. -/
noncomputable section
namespace ShortLived.Many
open Common Common.Ladder Classical Function
variable (S : Signer)

/-- The signer's steps with the hash `hash`, where the share is drawn at the key's request. -/
def lateStepWith (hash : Bytes → Prg Out) (a : Rho × Mat) : (x : ShortLived.Move S.X S.Off) → State S → Prg (x.Reply × State S)
  | .key r o, st => if st.t = none then do stepWith S hash a (.key r o) { st with s := ← sample S.share }
    else stepWith S hash a (.key r o) st
  | x, st => stepWith S hash a x st
/-- A reduction's host whose real signers draw their shares at their keys' requests. -/
def simHostL (U : ℕ) (a : Rho × Mat) (make : ℕ → Prg (Slot S × Vec 7 ℤ)) :
    (x : Move S.X S.Off) → Desk S → Prg (x.Reply × Desk S)
  | .hash x, d => (·, d) <$> look d.table x
  | .new, d => if d.next < U then do
      let m ← make d.next
      pure (some d.next, ⟨d.table, update d.slots d.next (some m.1), update d.shifts d.next m.2, d.next + 1⟩)
    else pure (none, d)
  | .signer j m, d => match d.slots j with
    | some (.real st) =>
      (fun r => (r.1, { d with slots := update d.slots j (some (.real r.2)) })) <$> lateStepWith S (look d.table) a m st
    | some (.sim p t ss) =>
      (fun r => (r.1, ⟨r.2.table, update d.slots j (some (.sim p r.2.t r.2.sessions)), d.shifts, d.next⟩)) <$>
        simStep S a p m ⟨d.table, t, ss⟩
    | none => (·, d) <$> refuse S (look d.table) m
/-- Signers before `j` real, with no share until their keys are requested, and the others ideal with uniform keys. -/
def makeLate (W : Widths) (j i : ℕ) : Prg (Slot S × Vec 7 ℤ) :=
  if i < j then pure (.real ⟨0, none, 0, fun _ => none⟩, 0)
  else do let t ← sample (unif (Vec 8 Fq)); idealSlot S W (fun o => (t + o, t)) 0
/-- Game `j`, decided by the verdict, with the real shares drawn late. -/
def hybTL (W : Widths) (U j : ℕ) (𝒜 : Judged S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); (·.1.1) <$> (𝒜 a).serve (simHostL S U a (makeLate S W j)) .empty

/-! ## The signer's steps with a hash -/
variable {S}
theorem stepWith_keeps_some (hash : Bytes → Prg Out) (a : Rho × Mat) (x : ShortLived.Move S.X S.Off) {st : State S}
    (ht : st.t ≠ none) : Leaves (fun y => y.2.t ≠ none) (stepWith S hash a x st) := by
  cases x with
  | hash x => exact leaves_then _ fun _ => ht
  | key r o => rw [stepWith]; split <;> first | contradiction | exact ht
  | «open» k msg g o =>
    rw [stepWith]; split
    · split_ifs
      · exact leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => ht
      · exact ht
    · exact ht
  | answer k => rw [stepWith]; split <;> [split_ifs; skip] <;> exact ht
theorem stepWith_early (hash : Bytes → Prg Out) (a : Rho × Mat) {x : ShortLived.Move S.X S.Off} (hx : ∀ r o, x ≠ .key r o)
    (r : ZMod 512) : ∃ q : Prg x.Reply, ∀ s, stepWith S hash a x ⟨s, none, r, fun _ => none⟩ =
      q >>= fun y => pure (y, ⟨s, none, r, fun _ => none⟩) := by
  cases x with
  | hash x => exact ⟨hash x, fun _ => rfl⟩
  | key r o => exact absurd rfl (hx r o)
  | «open» k msg g o => exact ⟨pure none, fun _ => rfl⟩
  | answer k => exact ⟨pure none, fun _ => rfl⟩
theorem lateStepWith_some (hash : Bytes → Prg Out) (a : Rho × Mat) (x : ShortLived.Move S.X S.Off) {st : State S}
    (ht : st.t ≠ none) : lateStepWith S hash a x st = stepWith S hash a x st := by
  cases x <;> first | rfl | exact if_neg ht

/-! ## Pending shares -/
/-- Gives a real signer the share `s`. -/
def Slot.withShare (s : Pair) : Slot S → Slot S | .real st => .real { st with s := s } | x => x
def setShareD (d : Desk S) (j : ℕ) (s : Pair) : Desk S :=
  { d with slots := update d.slots j ((d.slots j).map (Slot.withShare s)) }
variable (S) in
/-- Draws a fresh share for each slot of `K`, in order. -/
def drawAllD : List ℕ → Desk S → Prg (Desk S)
  | [], d => pure d
  | j :: K, d => do let s ← sample S.share; drawAllD K (setShareD d j s)
variable {α β γ : Type}
theorem drawAllD_comm (K : List ℕ) (d : Desk S) (x : Prg β) (f : Desk S → β → Prg γ) :
    Same (drawAllD S K d >>= fun d' => x >>= f d') (x >>= fun b => drawAllD S K d >>= fun d' => f d' b) := by
  induction K generalizing d with
  | nil => exact Same.of_eq (by simp [drawAllD])
  | cons j K ih =>
    simp only [drawAllD, LawfulMonad.bind_assoc]
    exact (Same.right _ fun s => ih _).trans (Same.sample_comm _ _ _)
theorem drawAllD_unread (K : List ℕ) (d : Desk S) (x : Prg β) : Same (drawAllD S K d >>= fun _ => x) x := by
  induction K generalizing d with
  | nil => exact Same.of_eq (by simp [drawAllD])
  | cons j K ih =>
    simp only [drawAllD, LawfulMonad.bind_assoc]
    exact (Same.right _ fun s => ih _).trans (Same.sample_const _ _)
/-- A change of the state that commutes with the draws may come before them. -/
theorem drawAllD_map (K : List ℕ) (f : Desk S → Desk S) (hf : ∀ j ∈ K, ∀ s d, setShareD (f d) j s = f (setShareD d j s))
    (d : Desk S) (F : Desk S → Prg β) : (drawAllD S K (f d) >>= F) = (drawAllD S K d >>= fun d' => F (f d')) := by
  induction K generalizing d with
  | nil => rfl
  | cons m K ih =>
    simp only [drawAllD, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun s => ?_)
    rw [hf m List.mem_cons_self s d]
    exact ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) _
/-- What the draws do not change may be read before them. -/
theorem drawAllD_read (K : List ℕ) (r : Desk S → γ) (hr : ∀ j ∈ K, ∀ s d, r (setShareD d j s) = r d) (d : Desk S)
    (F : Desk S → γ → Prg β) : (drawAllD S K d >>= fun d' => F d' (r d')) = (drawAllD S K d >>= fun d' => F d' (r d)) := by
  induction K generalizing d with
  | nil => rfl
  | cons m K ih =>
    simp only [drawAllD, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun s => (ih (fun j hj => hr j (List.mem_cons_of_mem _ hj)) _).trans ?_)
    rw [hr m List.mem_cons_self s d]
theorem setShareD_comm (d : Desk S) {k m : ℕ} (ne : k ≠ m) (s s' : Pair) :
    setShareD (setShareD d m s) k s' = setShareD (setShareD d k s') m s := by
  unfold setShareD; dsimp only; congr 1; funext x
  by_cases a : x = k
  · subst a; rw [update_self, update_of_ne ne, update_of_ne ne, update_self]
  · by_cases b : x = m
    · subst b; rw [update_of_ne a, update_self, update_self, update_of_ne a]
    · rw [update_of_ne a, update_of_ne b, update_of_ne b, update_of_ne a]
/-- The share of a slot of `K` may be drawn last. -/
theorem drawAllD_last (K : List ℕ) (nd : K.Nodup) (j : ℕ) (hj : j ∈ K) (d : Desk S) (F : Desk S → Prg β) :
    Same (drawAllD S K d >>= F) (drawAllD S (K.erase j) d >>= fun d1 => sample S.share >>= fun s => F (setShareD d1 j s)) := by
  induction K generalizing d with
  | nil => exact absurd hj List.not_mem_nil
  | cons m K ih =>
    obtain ⟨nm, nd'⟩ := List.nodup_cons.1 nd
    by_cases e : m = j
    · subst e
      rw [List.erase_cons_head]
      simp only [drawAllD, LawfulMonad.bind_assoc]
      have k (s : Pair) := drawAllD_map K (setShareD · m s) (fun x hx s' d' => setShareD_comm d' (fun c => nm (by rw [← c]; exact hx)) s s') d F
      simp only [k]
      exact Same.sample_comm _ _ _
    · rw [List.erase_cons_tail (by simpa using e)]
      simp only [drawAllD, LawfulMonad.bind_assoc]
      exact Same.right _ fun s => ih nd' ((List.mem_cons.1 hj).resolve_left (Ne.symm e)) _

theorem drawAllD_table (K : List ℕ) (d : Desk S) (F : Desk S → (Bytes → Option Out) → Prg β) :
    (drawAllD S K d >>= fun d' => F d' d'.table) = (drawAllD S K d >>= fun d' => F d' d.table) :=
  drawAllD_read K (·.table) (fun _ _ _ _ => rfl) d F
theorem drawAllD_next (K : List ℕ) (d : Desk S) (F : Desk S → ℕ → Prg β) :
    (drawAllD S K d >>= fun d' => F d' d'.next) = (drawAllD S K d >>= fun d' => F d' d.next) :=
  drawAllD_read K (·.next) (fun _ _ _ _ => rfl) d F
theorem drawAllD_slot (K : List ℕ) (d : Desk S) (j : ℕ) (hj : j ∉ K) (F : Desk S → Option (Slot S) → Prg β) :
    (drawAllD S K d >>= fun d' => F d' (d'.slots j)) = (drawAllD S K d >>= fun d' => F d' (d.slots j)) :=
  drawAllD_read K (·.slots j) (fun m hm _ _ => update_of_ne (fun c : j = m => hj (c ▸ hm)) ..) d F
theorem drawAllD_append (K : List ℕ) (n : ℕ) (d : Desk S) (G : Desk S → Prg β) :
    (drawAllD S (K ++ [n]) d >>= G) = (drawAllD S K d >>= fun d1 => sample S.share >>= fun s => G (setShareD d1 n s)) := by
  induction K generalizing d with
  | nil => simp [drawAllD]
  | cons j K ih => simp only [List.cons_append, drawAllD, LawfulMonad.bind_assoc]; exact congrArg _ (funext fun s => ih _)
/-- A change of slot `j` and of the table commutes with the draws at the other slots. -/
theorem setShareD_put (d : Desk S) {j m : ℕ} (ne : m ≠ j) (T : Bytes → Option Out) (v : Option (Slot S)) (s : Pair) :
    setShareD ⟨T, update d.slots j v, d.shifts, d.next⟩ m s = ⟨T, update (setShareD d m s).slots j v, d.shifts, d.next⟩ := by
  unfold setShareD; dsimp only; congr 1; funext x
  by_cases a : x = m
  · subst a; rw [update_self, update_of_ne ne, update_of_ne ne, update_self]
  · by_cases b : x = j
    · subst b; rw [update_of_ne a, update_self, update_self]
    · rw [update_of_ne a, update_of_ne b, update_of_ne b, update_of_ne a]
/-- A keyless real slot stays keyless, with some share. -/
theorem leaves_drawAllD (K : List ℕ) (d : Desk S) (j : ℕ) (h : ∃ s, d.slots j = some (.real ⟨s, none, 0, fun _ => none⟩)) :
    Leaves (fun d' => ∃ s, d'.slots j = some (.real ⟨s, none, 0, fun _ => none⟩)) (drawAllD S K d) := by
  induction K generalizing d with
  | nil => exact h
  | cons m K ih =>
    refine fun s => ih _ ?_
    obtain ⟨s', e⟩ := h
    by_cases c : j = m
    · subst c; exact ⟨s, by unfold setShareD; dsimp only; rw [update_self, e]; rfl⟩
    · exact ⟨s', (update_of_ne c ..).trans e⟩
/-- The slots of `K` are real and keyless with no share in the late game, every keyless real slot is among them, and no
slot from `next` on is made. -/
def PendingD (d : Desk S) (K : List ℕ) : Prop :=
  K.Nodup ∧ (∀ j ∈ K, d.slots j = some (.real ⟨0, none, 0, fun _ => none⟩)) ∧
    (∀ j st, d.slots j = some (.real st) → st.t = none → j ∈ K) ∧ ∀ j, d.next ≤ j → d.slots j = none
variable (a : Rho × Mat) (U : ℕ) (W : Widths) (jj : ℕ)
theorem late_sim (A : Prog (Move S.X S.Off) Move.Reply α) (last : α → Prg β) : ∀ (d : Desk S) (K : List ℕ), PendingD d K →
    Same (drawAllD S K d >>= fun d' => A.serve (simHost S U a (Plan.makeAt S W jj)) d' >>= fun y => last y.1)
      (A.serve (simHostL S U a (makeLate S W jj)) d >>= fun y => last y.1) := by
  induction A with
  | ret x => intro d K _; exact drawAllD_unread K d (last x)
  | draw l k ih =>
    intro d K hK
    exact (drawAllD_comm K d (sample l) fun d' b => (k b).serve (simHost S U a (Plan.makeAt S W jj)) d' >>= fun y =>
      last y.1).trans (Same.right _ fun b => ih b d K hK)
  | ask x k ih =>
    intro d K hK
    obtain ⟨nd, pend, every, fresh⟩ := hK
    cases x with
    | hash y =>
      let H := simHost S U a (Plan.makeAt S W jj)
      let H' := simHostL S U a (makeLate S W jj)
      have l : (drawAllD S K d >>= fun d' => (Prog.ask (Move.hash y) k).serve H d' >>= fun y => last y.1) =
          (drawAllD S K d >>= fun d' => look d'.table y >>= fun v => (k v).serve H d' >>= fun y => last y.1) :=
        congrArg _ (funext fun d' => (LawfulMonad.bind_assoc (H (.hash y) d') _ _).trans (bind_map_left ..))
      have r : ((Prog.ask (Move.hash y) k).serve H' d >>= fun y => last y.1) =
          (look d.table y >>= fun v => (k v).serve H' d >>= fun y => last y.1) :=
        (LawfulMonad.bind_assoc (H' (.hash y) d) _ _).trans (bind_map_left ..)
      rw [l, r, drawAllD_table K d fun d' T => look T y >>= fun v => (k v).serve H d' >>= fun y => last y.1]
      exact (drawAllD_comm K d (look d.table y) fun d' v => (k v).serve H d' >>= fun y => last y.1).trans
        (Same.right _ fun v => ih v d K ⟨nd, pend, every, fresh⟩)
    | new =>
      let H := simHost S U a (Plan.makeAt S W jj)
      let H' := simHostL S U a (makeLate S W jj)
      let G : Move.Reply (X := S.X) (Off := S.Off) .new → Desk S → Prg β := fun y d' => (k y).serve H d' >>= fun y => last y.1
      have hnK : d.next ∉ K := fun m => by have := pend _ m; rw [fresh _ le_rfl] at this; cases this
      let F : Desk S → ℕ → Prg β := fun d' n => (if n < U then do
          let m ← Plan.makeAt S W jj n
          pure ((some n : Option ℕ), (⟨d'.table, update d'.slots n (some m.1), update d'.shifts n m.2, n + 1⟩ : Desk S))
        else pure (none, d')) >>= fun r => G r.1 r.2
      have l : (drawAllD S K d >>= fun d' => (Prog.ask (Move.new : Move S.X S.Off) k).serve H d' >>= fun y => last y.1) =
          (drawAllD S K d >>= fun d' => F d' d'.next) :=
        congrArg _ (funext fun d' => LawfulMonad.bind_assoc (H .new d') _ _)
      have r : ((Prog.ask (Move.new : Move S.X S.Off) k).serve H' d >>= fun y => last y.1) =
          (H' .new d >>= fun r => (k r.1).serve H' r.2 >>= fun y => last y.1) := LawfulMonad.bind_assoc (H' .new d) _ _
      rw [l, r, drawAllD_next]
      by_cases hn : d.next < U
      · simp only [F, if_pos hn, H', simHostL, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
        by_cases hj : d.next < jj
        · simp only [Plan.makeAt, makeLate, if_pos hj, realSlot, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
          let zero : State S := ⟨0, none, 0, fun _ => none⟩
          let f : Desk S → Desk S := fun d' => ⟨d'.table, update d'.slots d.next (some (.real zero)), update d'.shifts d.next 0,
            d.next + 1⟩
          have hf : ∀ j ∈ K, ∀ s d', setShareD (f d') j s = f (setShareD d' j s) := fun j hj s d' => by
            have ne : j ≠ d.next := fun c => hnK (c ▸ hj)
            unfold setShareD; simp only [f]; congr 1; funext x
            by_cases a : x = j
            · subst a; rw [update_self, update_of_ne ne, update_of_ne ne, update_self]
            · by_cases b : x = d.next
              · subst b; rw [update_of_ne a, update_self, update_self]
              · rw [update_of_ne a, update_of_ne b, update_of_ne b, update_of_ne a]
          have P0 : PendingD (f d) (K ++ [d.next]) := by
            refine ⟨List.nodup_append.2 ⟨nd, List.nodup_singleton _, fun x hx y hy e => hnK (by
              rw [List.mem_singleton.1 hy] at e; exact e ▸ hx)⟩, fun j hj => ?_, fun j st e t => ?_, fun j hj => ?_⟩
            · rcases List.mem_append.1 hj with hj | hj
              · have ne : j ≠ d.next := fun c => hnK (c ▸ hj)
                exact (update_of_ne ne ..).trans (pend j hj)
              · rw [List.mem_singleton.1 hj]; exact update_self ..
            · by_cases c : j = d.next
              · exact List.mem_append_right _ (List.mem_singleton.2 c)
              · exact List.mem_append_left _ (every j st ((update_of_ne c ..).symm.trans e) t)
            · have ne : j ≠ d.next := by simp only [f] at hj; omega
              exact (update_of_ne ne ..).trans (fresh j (by simp only [f] at hj; omega))
          have := ih (some d.next) (f d) (K ++ [d.next]) P0
          rw [drawAllD_append, drawAllD_map K f hf] at this
          refine Same.trans (Same.of_eq ?_) this
          refine congrArg _ (funext fun d' => congrArg _ (funext fun s => ?_))
          simp only [f, setShareD, update_self, update_idem, Option.map_some, Slot.withShare]
          rfl
        · simp only [Plan.makeAt, makeLate, if_neg hj, LawfulMonad.bind_assoc]
          refine (drawAllD_comm K d _ _).trans (Same.right _ fun t => (drawAllD_comm K d _ _).trans
            (same_leaves (X := fun m : Slot S × Vec 7 ℤ => ∃ p, m.1 = .sim p none fun _ => none)
              (leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => ⟨_, rfl⟩) fun m hm => ?_))
          let f : Desk S → Desk S := fun d' => ⟨d'.table, update d'.slots d.next (some m.1), update d'.shifts d.next m.2,
            d.next + 1⟩
          have hf : ∀ j ∈ K, ∀ s d', setShareD (f d') j s = f (setShareD d' j s) := fun j hj s d' => by
            have ne : j ≠ d.next := fun c => hnK (c ▸ hj)
            unfold setShareD; simp only [f]; congr 1; funext x
            by_cases a : x = j
            · subst a; rw [update_self, update_of_ne ne, update_of_ne ne, update_self]
            · by_cases b : x = d.next
              · subst b; rw [update_of_ne a, update_self, update_self]
              · rw [update_of_ne a, update_of_ne b, update_of_ne b, update_of_ne a]
          have P1 : PendingD (f d) K := by
            refine ⟨nd, fun j hj => ?_, fun j st e t => ?_, fun j hj => ?_⟩
            · exact (update_of_ne (fun c : j = d.next => hnK (c ▸ hj)) ..).trans (pend j hj)
            · by_cases c : j = d.next
              · subst c
                obtain ⟨p, hp⟩ := hm
                have := (update_self ..).symm.trans e
                rw [hp] at this; cases this
              · exact every j st ((update_of_ne c ..).symm.trans e) t
            · have ne : j ≠ d.next := by simp only [f] at hj; omega
              exact (update_of_ne ne ..).trans (fresh j (by simp only [f] at hj; omega))
          rw [← drawAllD_map K f hf]
          exact ih _ (f d) K P1
      · simp only [F, if_neg hn, H', simHostL, LawfulMonad.pure_bind]
        exact ih none d K ⟨nd, pend, every, fresh⟩
    | signer j m =>
      let H := simHost S U a (Plan.makeAt S W jj)
      let H' := simHostL S U a (makeLate S W jj)
      let G : m.Reply → Desk S → Prg β := fun y d' => (k y).serve H d' >>= fun y => last y.1
      let G' : m.Reply → Desk S → Prg β := fun y d' => (k y).serve H' d' >>= fun y => last y.1
      have l : (drawAllD S K d >>= fun d' => (Prog.ask (Move.signer j m) k).serve H d' >>= fun y => last y.1) =
          (drawAllD S K d >>= fun d' => H (.signer j m) d' >>= fun r => G r.1 r.2) :=
        congrArg _ (funext fun d' => LawfulMonad.bind_assoc (H (.signer j m) d') _ _)
      have r : ((Prog.ask (Move.signer j m) k).serve H' d >>= fun y => last y.1) =
          (H' (.signer j m) d >>= fun r => G' r.1 r.2) := LawfulMonad.bind_assoc (H' (.signer j m) d) _ _
      rw [l, r]
      /- the host's step at slot `j`, as a function of the slot and the table that it reads -/
      let Z : Desk S → Option (Slot S) → (Bytes → Option Out) → Prg β := fun d' sl T => (match sl with
        | some (.real st) =>
          (fun r => (r.1, { d' with slots := update d'.slots j (some (.real r.2)) })) <$> stepWith S (look T) a m st
        | some (.sim p t ss) =>
          (fun r => (r.1, ⟨r.2.table, update d'.slots j (some (.sim p r.2.t r.2.sessions)), d'.shifts, d'.next⟩)) <$>
            simStep S a p m ⟨T, t, ss⟩
        | none => (·, d') <$> refuse S (look T) m : Prg (m.Reply × Desk S)) >>= fun r => G r.1 r.2
      have eZ : (drawAllD S K d >>= fun d' => H (.signer j m) d' >>= fun r => G r.1 r.2) =
          (drawAllD S K d >>= fun d' => Z d' (d'.slots j) d.table) := by
        rw [← drawAllD_table K d fun d' T => Z d' (d'.slots j) T]
        refine congrArg _ (funext fun d' => ?_)
        simp only [Z, H, simHost]
        rcases d'.slots j with _ | (_ | _) <;> rfl
      rw [eZ]
      by_cases hj : j ∈ K
      · have hs := pend j hj
        let zero : State S := ⟨0, none, 0, fun _ => none⟩
        by_cases hm : ∃ r o, m = .key r o
        · obtain ⟨r', o, rfl⟩ := hm
          have hj' : j ∉ K.erase j := fun c => (nd.mem_erase_iff.1 c).1 rfl
          refine (drawAllD_last K nd j hj d _).trans ?_
          let f (y : (ShortLived.Move.key r' o : ShortLived.Move S.X S.Off).Reply × State S) (d1 : Desk S) : Desk S :=
            ⟨d1.table, update d1.slots j (some (.real y.2)), d1.shifts, d1.next⟩
          let x : Prg ((ShortLived.Move.key r' o : ShortLived.Move S.X S.Off).Reply × State S) :=
            sample S.share >>= fun s => stepWith S (look d.table) a (.key r' o) { zero with s := s }
          have e1 : (drawAllD S (K.erase j) d >>= fun d1 => sample S.share >>= fun s =>
              Z (setShareD d1 j s) ((setShareD d1 j s).slots j) d.table) =
              (drawAllD S (K.erase j) d >>= fun d1 => x >>= fun y => G y.1 (f y d1)) := by
            have e := drawAllD_slot (K.erase j) d j hj' fun d1 sl => sample S.share >>= fun s =>
              Z ⟨d1.table, update d1.slots j (sl.map (Slot.withShare s)), d1.shifts, d1.next⟩
                ((update d1.slots j (sl.map (Slot.withShare s))) j) d.table
            refine e.trans (congrArg _ (funext fun d1 => ?_))
            simp only [x, hs, update_self, Option.map_some, Slot.withShare, Z, LawfulMonad.bind_assoc, bind_map_left, f,
              update_idem]
            rfl
          rw [e1]
          refine (drawAllD_comm (K.erase j) d x fun d1 y => G y.1 (f y d1)).trans ?_
          have e2 : (H' (.signer j (.key r' o)) d >>= fun r => G' r.1 r.2) = (x >>= fun y => G' y.1 (f y d)) := by
            simp only [H', simHostL, hs, lateStepWith, x, f, LawfulMonad.bind_assoc, bind_map_left]
            rfl
          rw [e2]
          refine same_leaves (X := fun y => y.2.t ≠ none)
            (leaves_then _ fun s => by exact Option.some_ne_none _) fun y hy => ?_
          have e := drawAllD_map (K.erase j) (f y) (fun m' hm s d' => setShareD_put d' (nd.mem_erase_iff.1 hm).1 d'.table _ s)
            d (G y.1)
          refine (Same.of_eq e.symm).trans (ih y.1 _ (K.erase j) ⟨nd.erase j, fun x hx => ?_, fun x st e t => ?_, fun x hx => ?_⟩)
          · exact (update_of_ne (nd.mem_erase_iff.1 hx).1 ..).trans (pend x (nd.mem_erase_iff.1 hx).2)
          · by_cases c : x = j
            · subst c; cases (update_self ..).symm.trans e; exact absurd t hy
            · exact nd.mem_erase_iff.2 ⟨c, every x st ((update_of_ne c ..).symm.trans e) t⟩
          · have c : x ≠ j := fun c => by have := fresh x hx; rw [c, hs] at this; cases this
            exact (update_of_ne c ..).trans (fresh x hx)
        · have hm' : ∀ r o, m ≠ .key r o := fun r o c => hm ⟨r, o, c⟩
          obtain ⟨q, e⟩ := stepWith_early (look d.table) a hm' 0
          have e' : lateStepWith S (look d.table) a m ⟨0, none, 0, fun _ => none⟩ =
              stepWith S (look d.table) a m ⟨0, none, 0, fun _ => none⟩ := by
            cases m <;> first | rfl | exact absurd rfl (hm' _ _)
          have left : (drawAllD S K d >>= fun d' => Z d' (d'.slots j) d.table) =
              (drawAllD S K d >>= fun d' => q >>= fun y => G y d') := by
            refine bind_congr_leaves (leaves_drawAllD K d j ⟨0, hs⟩) fun d' ⟨s, h⟩ => ?_
            simp only [Z, h, e, LawfulMonad.bind_assoc, bind_map_left, LawfulMonad.pure_bind]
            refine congrArg _ (funext fun y => congrArg _ ?_)
            rw [← h, update_eq_self]
          have right : (H' (.signer j m) d >>= fun r => G' r.1 r.2) = (q >>= fun y => G' y d) := by
            simp only [H', simHostL, hs, bind_map_left]
            rw [e', e 0, LawfulMonad.bind_assoc]
            simp only [LawfulMonad.pure_bind]
            refine congrArg _ (funext fun y => congrArg _ ?_)
            rw [← hs, update_eq_self]
          rw [left, right]
          exact (drawAllD_comm K d q fun d' y => G y d').trans (Same.right _ fun y => ih y d K ⟨nd, pend, every, fresh⟩)
      · rw [drawAllD_slot K d j hj fun d' sl => Z d' sl d.table]
        have hK (m : ℕ) (hm : m ∈ K) : m ≠ j := fun c => hj (c ▸ hm)
        rcases hs : d.slots j with _ | (st | ⟨p, t, ss⟩)
        · simp only [Z, bind_map_left]
          simp only [H', simHostL, hs, bind_map_left]
          exact (drawAllD_comm K d (refuse S (look d.table) m) fun d' y => G y d').trans
            (Same.right _ fun y => ih y d K ⟨nd, pend, every, fresh⟩)
        · have ht : st.t ≠ none := fun c => hj (every j st hs c)
          simp only [Z, bind_map_left]
          simp only [H', simHostL, hs, bind_map_left, lateStepWith_some _ a m ht]
          refine (drawAllD_comm K d (stepWith S (look d.table) a m st) _).trans
            (same_leaves (stepWith_keeps_some _ a m ht) fun y hy => ?_)
          have e := drawAllD_map K (fun d' : Desk S => ⟨d'.table, update d'.slots j (some (.real y.2)), d'.shifts, d'.next⟩)
            (fun m' hm s d' => setShareD_put d' (hK m' hm) d'.table _ s) d (G y.1)
          refine (Same.of_eq e.symm).trans (ih y.1 _ K ⟨nd, fun x hx => ?_, fun x st' e t => ?_, fun x hx => ?_⟩)
          · exact (update_of_ne (hK x hx) ..).trans (pend x hx)
          · by_cases c : x = j
            · subst c; cases (update_self ..).symm.trans e; exact absurd t hy
            · exact every x st' ((update_of_ne c ..).symm.trans e) t
          · have c : x ≠ j := fun c => by have := fresh x hx; rw [c, hs] at this; cases this
            exact (update_of_ne c ..).trans (fresh x hx)
        · simp only [Z, bind_map_left]
          simp only [H', simHostL, hs, bind_map_left]
          refine (drawAllD_comm K d (simStep S a p m ⟨d.table, t, ss⟩) _).trans (Same.right _ fun y => ?_)
          have e := drawAllD_map K (fun d' : Desk S => ⟨y.2.table, update d'.slots j (some (.sim p y.2.t y.2.sessions)),
            d'.shifts, d'.next⟩) (fun m' hm s d' => setShareD_put d' (hK m' hm) y.2.table _ s) d (G y.1)
          refine (Same.of_eq e.symm).trans (ih y.1 _ K ⟨nd, fun x hx => ?_, fun x st' e t => ?_, fun x hx => ?_⟩)
          · exact (update_of_ne (hK x hx) ..).trans (pend x hx)
          · by_cases c : x = j
            · subst c; cases (update_self ..).symm.trans e
            · exact every x st' ((update_of_ne c ..).symm.trans e) t
          · have c : x ≠ j := fun c => by have := fresh x hx; rw [c, hs] at this; cases this
            exact (update_of_ne c ..).trans (fresh x hx)

/-- **The real shares may be drawn late.** -/
theorem hybT_late (S : Signer) (W : Widths) (U j : ℕ) (𝒜 : Judged S) : Pr (Plan.hybT S W U j 𝒜) = Pr (hybTL S W U j 𝒜) := by
  refine (rom_pr _).symm.trans ((Same.pr (Same.right (sample (unif (Rho × Mat))) fun a => ?_) World.rom.env).trans (rom_pr _))
  have := late_sim a U W j (𝒜 a) (fun y => pure y.1) .empty [] ⟨List.nodup_nil, fun _ h => (nomatch h), fun _ _ h => (nomatch h),
    fun _ _ => rfl⟩
  simp only [drawAllD, LawfulMonad.pure_bind] at this
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact this
end ShortLived.Many
