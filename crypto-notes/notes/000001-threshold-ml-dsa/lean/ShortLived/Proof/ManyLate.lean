import ShortLived.Statement.Many
import ShortLived.Proof.Late
/-! # The shares of ShortLived.Many may be drawn at the keys' requests

Nothing reads a signer's share before its key is fixed, so the game keeps its chance if each signer draws its share only
then (`lateStep`). -/
noncomputable section
namespace ShortLived.Many
open Common Common.Ladder Classical Function
variable (S : Signer)

/-- The steps, where a new signer has no share until its key is requested. -/
def lateStep (U : ℕ) (a : Rho × Mat) : (x : Move S.X S.Off) → Signers S → Prg (x.Reply × Signers S)
  | .hash x, g => (·, g) <$> call x
  | .new, g => if g.next < U then pure (some g.next, ⟨update g.slots g.next (some ⟨0, none, 0, fun _ => none⟩), g.next + 1⟩)
    else pure (none, g)
  | .signer j m, g => match g.slots j with
    | some st => (fun r => (r.1, { g with slots := update g.slots j (some r.2) })) <$> ShortLived.lateStep S a m st
    | none => (·, g) <$> refuse S call m
def lateGame (U : ℕ) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat))
  let r ← (𝒜 a).serve (lateStep S U a) ⟨fun _ => none, 0⟩
  wins S call a r.1 (fun j => (r.2.slots j).bind (·.t)) fun j k => (r.2.slots j).bind (·.sessions k)
/-- The shares drawn at the keys' requests give the chance of the game. -/
def ChanceLate : Prop := ∀ (S : Signer) (U : ℕ) (𝒜 : Adversary S), chance S U 𝒜 = Pr (lateGame S U 𝒜)

/-! ## Pending shares -/
variable {S}
/-- Gives slot `j` the share `s`. -/
def setShare (g : Signers S) (j : ℕ) (s : Pair) : Signers S :=
  { g with slots := update g.slots j ((g.slots j).map fun st => { st with s := s }) }
variable (S) in
/-- Draws a fresh share for each slot of `K`, in order. -/
def drawAll : List ℕ → Signers S → Prg (Signers S)
  | [], g => pure g
  | j :: K, g => do let s ← sample S.share; drawAll K (setShare g j s)
/-- What the last test reads of a state: each slot's key vector, rotation and sessions. -/
def strip (g : Signers S) : ℕ → Option (Option (Vec 6 Fq) × ZMod 512 × (ℕ → Option Session)) :=
  fun j => (g.slots j).map fun st => (st.t, st.r, st.sessions)
theorem strip_setShare (g : Signers S) (j : ℕ) (s : Pair) : strip (setShare g j s) = strip g := by
  funext m; unfold strip setShare; by_cases e : m = j
  · subst e; simp only [update_self, Option.map_map]; rfl
  · simp only [update_of_ne e]
theorem next_setShare (g : Signers S) (j : ℕ) (s : Pair) : (setShare g j s).next = g.next := rfl
/-- A draw of the shares commutes with a program that does not read them. -/
theorem drawAll_comm {β γ : Type} (K : List ℕ) (g : Signers S) (x : Prg β) (f : Signers S → β → Prg γ) :
    Same (drawAll S K g >>= fun g' => x >>= f g') (x >>= fun b => drawAll S K g >>= fun g' => f g' b) := by
  induction K generalizing g with
  | nil => exact Same.of_eq (by simp [drawAll])
  | cons j K ih =>
    simp only [drawAll, LawfulMonad.bind_assoc]
    exact (Same.right _ fun s => ih _).trans (Same.sample_comm _ _ _)
/-- A draw of shares that the rest does not read. -/
theorem drawAll_const {β : Type} (K : List ℕ) (g : Signers S) (f : (ℕ → Option (Option (Vec 6 Fq) × ZMod 512 ×
    (ℕ → Option Session))) → Prg β) : Same (drawAll S K g >>= fun g' => f (strip g')) (f (strip g)) := by
  induction K generalizing g with
  | nil => exact Same.of_eq (by simp [drawAll])
  | cons j K ih =>
    simp only [drawAll, LawfulMonad.bind_assoc]
    refine (Same.right _ fun s => ih _).trans ?_
    simp only [strip_setShare]
    exact Same.sample_const _ _

theorem drawAll_append {β : Type} (K : List ℕ) (n : ℕ) (g : Signers S) (G : Signers S → Prg β) :
    (drawAll S (K ++ [n]) g >>= G) = (drawAll S K g >>= fun g1 => sample S.share >>= fun s => G (setShare g1 n s)) := by
  induction K generalizing g with
  | nil => simp [drawAll]
  | cons j K ih => simp only [List.cons_append, drawAll, LawfulMonad.bind_assoc]; exact congrArg _ (funext fun s => ih _)
theorem drawAll_next {β : Type} (K : List ℕ) (g : Signers S) (F : Signers S → ℕ → Prg β) :
    (drawAll S K g >>= fun g' => F g' g'.next) = (drawAll S K g >>= fun g' => F g' g.next) := by
  induction K generalizing g with
  | nil => rfl
  | cons j K ih => simp only [drawAll, LawfulMonad.bind_assoc]; exact congrArg _ (funext fun s => ih _)
/-- A slot outside `K` may be set before or after the draws. -/
theorem drawAll_set {β : Type} (K : List ℕ) (g : Signers S) (j : ℕ) (v : Option (State S)) (n : ℕ) (hj : j ∉ K)
    (F : Signers S → Prg β) : (drawAll S K { g with slots := update g.slots j v, next := n } >>= F) =
      (drawAll S K g >>= fun g' => F { g' with slots := update g'.slots j v, next := n }) := by
  induction K generalizing g with
  | nil => rfl
  | cons m K ih =>
    have hm : m ≠ j := fun e => hj (e ▸ List.mem_cons_self)
    simp only [drawAll, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun s => ?_)
    have e : setShare { g with slots := update g.slots j v, next := n } m s =
        { setShare g m s with slots := update (setShare g m s).slots j v, next := n } := by
      unfold setShare; dsimp only
      congr 1
      funext k
      by_cases a : k = m
      · subst a; rw [update_self, update_of_ne hm, update_of_ne hm, update_self]
      · by_cases b : k = j
        · subst b; rw [update_of_ne a, update_self, update_self]
        · rw [update_of_ne a, update_of_ne b, update_of_ne b, update_of_ne a]
    rw [e]; exact ih _ fun c => hj (List.mem_cons_of_mem _ c)

theorem setShare_comm (g : Signers S) {k m : ℕ} (ne : k ≠ m) (s s' : Pair) :
    setShare (setShare g m s) k s' = setShare (setShare g k s') m s := by
  unfold setShare; dsimp only; congr 1; funext x
  by_cases a : x = k
  · subst a; rw [update_self, update_of_ne ne, update_of_ne ne, update_self]
  · by_cases b : x = m
    · subst b; rw [update_of_ne a, update_self, update_self, update_of_ne a]
    · rw [update_of_ne a, update_of_ne b, update_of_ne b, update_of_ne a]
/-- A share of a slot outside `K` may be set before or after the draws. -/
theorem drawAll_setShare {β : Type} (K : List ℕ) (g : Signers S) (m : ℕ) (hm : m ∉ K) (F : Signers S → Prg β) (s : Pair) :
    (drawAll S K (setShare g m s) >>= F) = (drawAll S K g >>= fun g1 => F (setShare g1 m s)) := by
  induction K generalizing g with
  | nil => rfl
  | cons k K ih =>
    have hk : k ≠ m := fun e => hm (e ▸ List.mem_cons_self)
    simp only [drawAll, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun s' => ?_)
    rw [setShare_comm g hk]; exact ih _ fun c => hm (List.mem_cons_of_mem _ c)
/-- The share of a slot of `K` may be drawn last. -/
theorem drawAll_last {β : Type} (K : List ℕ) (nd : K.Nodup) (j : ℕ) (hj : j ∈ K) (g : Signers S) (F : Signers S → Prg β) :
    Same (drawAll S K g >>= F) (drawAll S (K.erase j) g >>= fun g1 => sample S.share >>= fun s => F (setShare g1 j s)) := by
  induction K generalizing g with
  | nil => exact absurd hj List.not_mem_nil
  | cons m K ih =>
    obtain ⟨nm, nd'⟩ := List.nodup_cons.1 nd
    by_cases e : m = j
    · subst e
      rw [List.erase_cons_head]
      simp only [drawAll, LawfulMonad.bind_assoc]
      simp only [fun s => drawAll_setShare K g m nm F s]
      exact (Same.sample_comm _ _ _)
    · rw [List.erase_cons_tail (by simpa using e)]
      simp only [drawAll, LawfulMonad.bind_assoc]
      exact Same.right _ fun s => ih nd' ((List.mem_cons.1 hj).resolve_left (Ne.symm e)) _

theorem drawAll_out {β : Type} (K : List ℕ) (g : Signers S) (j : ℕ) (hj : j ∉ K) (F : Signers S → Option (State S) → Prg β) :
    (drawAll S K g >>= fun g' => F g' (g'.slots j)) = (drawAll S K g >>= fun g' => F g' (g.slots j)) := by
  induction K generalizing g with
  | nil => rfl
  | cons m K ih =>
    simp only [drawAll, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun s => (ih _ fun c => hj (List.mem_cons_of_mem _ c)).trans ?_)
    have e : (setShare g m s).slots j = g.slots j := update_of_ne (fun c : j = m => hj (c ▸ List.mem_cons_self)) ..
    rw [e]
theorem drawAll_put {β : Type} (K : List ℕ) (g : Signers S) (j : ℕ) (v : Option (State S)) (hj : j ∉ K) (F : Signers S → Prg β) :
    (drawAll S K g >>= fun g' => F { g' with slots := update g'.slots j v }) =
      (drawAll S K { g with slots := update g.slots j v } >>= F) :=
  (drawAll_next K g fun g' n => F ⟨update g'.slots j v, n⟩).trans (drawAll_set K g j v g.next hj F).symm
/-- A keyless slot stays keyless, with some share. -/
theorem leaves_drawAll (K : List ℕ) (g : Signers S) (j : ℕ) (h : ∃ s, g.slots j = some ⟨s, none, 0, fun _ => none⟩) :
    Leaves (fun g' => ∃ s, g'.slots j = some ⟨s, none, 0, fun _ => none⟩) (drawAll S K g) := by
  induction K generalizing g with
  | nil => exact h
  | cons m K ih =>
    refine fun s => ih _ ?_
    obtain ⟨s', e⟩ := h
    by_cases c : j = m
    · subst c; exact ⟨s, by unfold setShare; dsimp only; rw [update_self, e]; rfl⟩
    · exact ⟨s', (update_of_ne c ..).trans e⟩
theorem same_leaves {γ β : Type} {X : γ → Prop} {p : Prg γ} {f f' : γ → Prg β} (hp : Leaves X p)
    (e : ∀ y, X y → Same (f y) (f' y)) : Same (p >>= f) (p >>= f') :=
  (Same.of_eq (bind_congr_leaves (f' := fun y => if X y then f y else f' y) hp fun y h => (if_pos h).symm)).trans
    (Same.right _ fun y => by split_ifs with h; exacts [e y h, Same.refl _])
/-- A move at a slot outside `K` may come before the draws. -/
theorem outside {β : Type} (a : Rho × Mat) (U : ℕ) {K : List ℕ} {g : Signers S} {j : ℕ} {st : State S} (m : ShortLived.Move S.X S.Off)
    (hj : j ∉ K) (hs : g.slots j = some st) (G : m.Reply → Signers S → Prg β) :
    Same (drawAll S K g >>= fun g' => step S U a (.signer j m) g' >>= fun r => G r.1 r.2)
      (ShortLived.step S a m st >>= fun r => drawAll S K { g with slots := update g.slots j (some r.2) } >>= G r.1) := by
  have e := drawAll_out K g j hj fun g' o => (match o with
    | some st => (fun r => (r.1, { g' with slots := update g'.slots j (some r.2) })) <$> ShortLived.step S a m st
    | none => (·, g') <$> refuse S call m : Prg (m.Reply × Signers S)) >>= fun r => G r.1 r.2
  refine (Same.of_eq e).trans ?_
  simp only [hs, bind_map_left]
  exact (drawAll_comm K g (ShortLived.step S a m st) fun g' r => G r.1 { g' with slots := update g'.slots j (some r.2) }).trans
    (Same.right _ fun r => Same.of_eq (drawAll_put K g j _ hj _))
/-- The slots of `K` are new and keyless in the late game, every keyless slot is among them, and no slot from `next` on is
made. -/
def Pending (g : Signers S) (K : List ℕ) : Prop :=
  K.Nodup ∧ (∀ j ∈ K, g.slots j = some ⟨0, none, 0, fun _ => none⟩) ∧ (∀ j st, g.slots j = some st → st.t = none → j ∈ K) ∧
    ∀ j, g.next ≤ j → g.slots j = none
abbrev Strip := ℕ → Option (Option (Vec 6 Fq) × ZMod 512 × (ℕ → Option Session))
variable (a : Rho × Mat) (U : ℕ) {α β : Type}
theorem late_many (A : Prog (Move S.X S.Off) Move.Reply α) (last : α → Strip → Prg β) :
    ∀ (g : Signers S) (K : List ℕ), Pending g K →
    Same (drawAll S K g >>= fun g' => A.serve (step S U a) g' >>= fun y => last y.1 (strip y.2))
      (A.serve (lateStep S U a) g >>= fun y => last y.1 (strip y.2)) := by
  induction A with
  | ret x =>
    intro g K _
    exact drawAll_const K g (last x)
  | draw l k ih =>
    intro g K hK
    exact (drawAll_comm K g (sample l) fun g' b => (k b).serve (step S U a) g' >>= fun y => last y.1 (strip y.2)).trans
      (Same.right _ fun b => ih b g K hK)
  | ask x k ih =>
    intro g K hK
    obtain ⟨nd, pend, every, fresh⟩ := hK
    cases x with
    | hash y =>
      exact (drawAll_comm K g (call y) fun g' r => (k r).serve (step S U a) g' >>= fun y => last y.1 (strip y.2)).trans
        (Same.right _ fun r => ih r g K ⟨nd, pend, every, fresh⟩)
    | new =>
      have hnK : g.next ∉ K := fun m => by have := pend _ m; rw [fresh _ le_rfl] at this; cases this
      let zero : State S := ⟨0, none, 0, fun _ => none⟩
      let F : Signers S → ℕ → Prg β := fun g' n => ((if n < U then (sample S.share >>= fun s =>
          pure ((some n : Option ℕ), (⟨update g'.slots n (some ⟨s, none, 0, fun _ => none⟩), n + 1⟩ : Signers S)))
          else pure (none, g')) >>= fun r => (k r.1).serve (step S U a) r.2) >>= fun y => last y.1 (strip y.2)
      have e1 : (drawAll S K g >>= fun g' => (Prog.ask (Move.new : Move S.X S.Off) k).serve (step S U a) g' >>= fun y =>
          last y.1 (strip y.2)) = (drawAll S K g >>= fun g' => F g' g'.next) := rfl
      rw [e1, drawAll_next]
      by_cases hn : g.next < U
      · simp only [F, if_pos hn, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
        let g0 : Signers S := { g with slots := update g.slots g.next (some zero), next := g.next + 1 }
        have P0 : Pending g0 (K ++ [g.next]) := by
          refine ⟨List.nodup_append.2 ⟨nd, List.nodup_singleton _, fun x hx y hy e => hnK (by
            rw [List.mem_singleton.1 hy] at e; exact e ▸ hx)⟩,
            fun j hj => ?_, fun j st e t => ?_, fun j hj => ?_⟩
          · rcases List.mem_append.1 hj with hj | hj
            · have ne : j ≠ g.next := fun c => hnK (c ▸ hj)
              exact (update_of_ne ne ..).trans (pend j hj)
            · rw [List.mem_singleton.1 hj]; exact update_self ..
          · by_cases c : j = g.next
            · exact List.mem_append_right _ (List.mem_singleton.2 c)
            · exact List.mem_append_left _ (every j st ((update_of_ne c ..).symm.trans e) t)
          · have ne : j ≠ g.next := by simp only [g0] at hj; omega
            exact (update_of_ne ne ..).trans (fresh j (by simp only [g0] at hj; omega))
        have := ih (some g.next) g0 (K ++ [g.next]) P0
        rw [drawAll_append] at this
        have e2 : (drawAll S K g0 >>= fun g1 => sample S.share >>= fun s =>
            (k (some g.next)).serve (step S U a) (setShare g1 g.next s) >>= fun y => last y.1 (strip y.2)) =
            (drawAll S K g >>= fun g' => sample S.share >>= fun s =>
              (k (some g.next)).serve (step S U a) ⟨update g'.slots g.next (some ⟨s, none, 0, fun _ => none⟩), g.next + 1⟩ >>=
                fun y => last y.1 (strip y.2)) := by
          rw [drawAll_set K g g.next (some zero) (g.next + 1) hnK]
          refine congrArg _ (funext fun g' => congrArg _ (funext fun s => ?_))
          unfold setShare; dsimp only; rw [update_self, update_idem]; rfl
        rw [e2] at this
        refine this.trans (Same.of_eq ?_)
        show _ = (((lateStep S U a Move.new g) >>= fun r => (k r.1).serve (lateStep S U a) r.2) >>= fun y => last y.1 (strip y.2))
        simp only [lateStep, if_pos hn, LawfulMonad.pure_bind]
        rfl
      · simp only [F, if_neg hn, LawfulMonad.pure_bind]
        refine (ih none g K ⟨nd, pend, every, fresh⟩).trans (Same.of_eq ?_)
        show _ = (((lateStep S U a Move.new g) >>= fun r => (k r.1).serve (lateStep S U a) r.2) >>= fun y => last y.1 (strip y.2))
        simp only [lateStep, if_neg hn, LawfulMonad.pure_bind]
    | signer j m =>
      let G : m.Reply → Signers S → Prg β := fun y g' => (k y).serve (step S U a) g' >>= fun y => last y.1 (strip y.2)
      let G' : m.Reply → Signers S → Prg β := fun y g' => (k y).serve (lateStep S U a) g' >>= fun y => last y.1 (strip y.2)
      have l : (drawAll S K g >>= fun g' => (Prog.ask (Move.signer j m) k).serve (step S U a) g' >>= fun y => last y.1 (strip y.2)) =
          (drawAll S K g >>= fun g' => step S U a (.signer j m) g' >>= fun r => G r.1 r.2) :=
        congrArg _ (funext fun g' => LawfulMonad.bind_assoc (step S U a (.signer j m) g') _ _)
      have r : ((Prog.ask (Move.signer j m) k).serve (lateStep S U a) g >>= fun y => last y.1 (strip y.2)) =
          (lateStep S U a (.signer j m) g >>= fun r => G' r.1 r.2) := LawfulMonad.bind_assoc (lateStep S U a (.signer j m) g) _ _
      rw [l, r]
      by_cases hj : j ∈ K
      · have hs := pend j hj
        by_cases hm : ∃ r o, m = .key r o
        · obtain ⟨r', o, rfl⟩ := hm
          have hj' : j ∉ K.erase j := fun c => (nd.mem_erase_iff.1 c).1 rfl
          refine (drawAll_last K nd j hj g _).trans ?_
          have e := drawAll_out (K.erase j) g j hj' fun g1 v => sample S.share >>= fun s =>
            step S U a (.signer j (.key r' o)) { g1 with slots := update g1.slots j (v.map fun st => { st with s := s }) } >>=
              fun r => G r.1 r.2
          refine (Same.of_eq e).trans ((drawAll_comm (K.erase j) g (sample S.share) fun g1 s =>
            step S U a (.signer j (.key r' o)) { g1 with slots := update g1.slots j ((g.slots j).map fun st => { st with s := s }) } >>=
              fun r => G r.1 r.2).trans ?_)
          have late : lateStep S U a (.signer j (.key r' o)) g = sample S.share >>= fun s =>
              (fun r => (r.1, { g with slots := update g.slots j (some r.2) })) <$>
                ShortLived.step S a (.key r' o) ⟨s, none, 0, fun _ => none⟩ := by
            simp only [lateStep, hs, ShortLived.lateStep, if_true, _root_.map_bind]
          rw [late, LawfulMonad.bind_assoc]
          refine Same.right _ fun s => ?_
          rw [hs, Option.map_some]
          refine (Same.of_eq (drawAll_put (K.erase j) g j _ hj' fun g' => step S U a (.signer j (.key r' o)) g' >>=
            fun r => G r.1 r.2)).trans ((outside a U (.key r' o) hj' (update_self ..) G).trans ?_)
          rw [bind_map_left]
          refine same_leaves (X := fun y : _ × State S => y.2.t ≠ none) (by exact Option.some_ne_none _) fun y hy => ?_
          dsimp only
          rw [update_idem]
          refine ih y.1 _ _ ⟨nd.erase j, fun x hx => ?_, fun x st e t => ?_, fun x hx => ?_⟩
          · exact (update_of_ne (nd.mem_erase_iff.1 hx).1 ..).trans (pend x (nd.mem_erase_iff.1 hx).2)
          · by_cases c : x = j
            · subst c; cases (update_self ..).symm.trans e; exact absurd t hy
            · exact nd.mem_erase_iff.2 ⟨c, every x st ((update_of_ne c ..).symm.trans e) t⟩
          · have c : x ≠ j := fun c => by have := fresh x hx; rw [c, hs] at this; cases this
            exact (update_of_ne c ..).trans (fresh x hx)
        · have hm' : ∀ r o, m ≠ .key r o := fun r o c => hm ⟨r, o, c⟩
          obtain ⟨q, e⟩ := step_early a hm' 0
          have one (g' : Signers S) (s : Pair) (h : g'.slots j = some ⟨s, none, 0, fun _ => none⟩) :
              ((fun r => (r.1, { g' with slots := update g'.slots j (some r.2) })) <$>
                ShortLived.step S a m ⟨s, none, 0, fun _ => none⟩ : Prg (m.Reply × Signers S)) = (·, g') <$> q := by
            rw [e, _root_.map_bind]
            simp only [map_pure, ← h, update_eq_self]
            rfl
          have e' : ShortLived.lateStep S a m ⟨0, none, 0, fun _ => none⟩ = ShortLived.step S a m ⟨0, none, 0, fun _ => none⟩ := by
            cases m <;> first | rfl | exact absurd rfl (hm' _ _)
          have late : lateStep S U a (.signer j m) g = (·, g) <$> q := by
            simp only [lateStep, hs, e']; exact one g 0 hs
          rw [late, bind_map_left]
          refine (Same.of_eq (bind_congr_leaves (f' := fun g' => q >>= fun y => G y g') (leaves_drawAll K g j ⟨0, hs⟩)
            fun g' ⟨s, h⟩ => ?_)).trans ((drawAll_comm K g q fun g' y => G y g').trans
              (Same.right _ fun y => ih y g K ⟨nd, pend, every, fresh⟩))
          simp only [step, h]
          rw [one g' s h, bind_map_left]
      · rcases hs : g.slots j with _ | st
        · have e := drawAll_out K g j hj fun g' o => (match o with
            | some st => (fun r => (r.1, { g' with slots := update g'.slots j (some r.2) })) <$> ShortLived.step S a m st
            | none => (·, g') <$> refuse S call m : Prg (m.Reply × Signers S)) >>= fun r => G r.1 r.2
          refine (Same.of_eq e).trans ?_
          simp only [lateStep, hs, bind_map_left]
          exact (drawAll_comm K g _ fun g' y => G y g').trans (Same.right _ fun y => ih y g K ⟨nd, pend, every, fresh⟩)
        · have ht : st.t ≠ none := fun t => hj (every j st hs t)
          have e' : ShortLived.lateStep S a m st = ShortLived.step S a m st := by cases m <;> first | rfl | exact if_neg ht
          refine (outside a U m hj hs G).trans ?_
          simp only [lateStep, hs, e', bind_map_left]
          refine same_leaves (step_keeps_some a m ht) fun y hy => ih y.1 _ _ ⟨nd, fun x hx => ?_, fun x st' e t => ?_, fun x hx => ?_⟩
          · exact (update_of_ne (fun c : x = j => hj (c ▸ hx)) ..).trans (pend x hx)
          · by_cases c : x = j
            · subst c; cases (update_self ..).symm.trans e; exact absurd t hy
            · exact every x st' ((update_of_ne c ..).symm.trans e) t
          · have c : x ≠ j := fun c => by have := fresh x hx; rw [c, hs] at this; cases this
            exact (update_of_ne c ..).trans (fresh x hx)
/-- The shares drawn at the keys' requests give the chance of the game. -/
theorem chanceLate : ChanceLate := fun S U 𝒜 => by
  have e (a : Rho × Mat) (st : (x : Move S.X S.Off) → Signers S → Prg (x.Reply × Signers S)) :
      ((𝒜 a).serve st ⟨fun _ => none, 0⟩ >>= fun r => wins S call a r.1 (fun j => (r.2.slots j).bind (·.t))
        fun j k => (r.2.slots j).bind (·.sessions k)) = ((𝒜 a).serve st ⟨fun _ => none, 0⟩ >>= fun r =>
          wins S call a r.1 (fun j => (strip r.2 j).bind (·.1)) fun j k => (strip r.2 j).bind (·.2.2 k)) := by
    refine congrArg _ (funext fun r => ?_)
    congr 1
    · funext j; unfold strip; cases r.2.slots j <;> rfl
    · funext j k; unfold strip; cases r.2.slots j <;> rfl
  refine (rom_pr _).symm.trans ((Same.pr (Same.right (sample (unif (Rho × Mat))) fun a => ?_) World.rom.env).trans (rom_pr _))
  exact (Same.of_eq (e a _)).trans ((late_many a U (𝒜 a)
    (fun out v => wins S call a out (fun j => (v j).bind (·.1)) fun j k => (v j).bind (·.2.2 k)) ⟨fun _ => none, 0⟩ []
    ⟨List.nodup_nil, fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ => rfl⟩).trans (Same.of_eq (e a _).symm))
end ShortLived.Many
