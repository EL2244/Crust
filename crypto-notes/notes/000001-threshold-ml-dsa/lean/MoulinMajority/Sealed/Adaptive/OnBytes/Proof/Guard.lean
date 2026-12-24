import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.GuardInner
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.GuardChain
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.World
/-! # With no collision the guard never acts on the machines -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Guard
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type} [Naming G]

/-- Each seal was made on the hash of a node among its taggers, or on an identifier among its parties. -/
def Fair (s : Mid G) : Prop := ∀ y ∈ s.formed,
  (y.1.1 = .view ∧ ∃ t rid d, Rung s.seen t rid d y.1.2.1 ∧ y.2 = taggers t (d + 1)) ∨
  (y.1.1 = .failed ∧ ∃ t, Named s.seen t y.1.2.1 ∧ y.2 = t.parties)
structure Ext (s s' : Mid G) : Prop where
  (seen : s.seen ⊆ s'.seen) (gave : ∀ l v j, s.Gave l v j → s'.Gave l v j) (fair : Fair s → Fair s')
variable {s s' s'' : Mid G}
theorem Ext.rfl : Ext s s := ⟨List.Subset.refl _, fun _ _ _ u => u, id⟩
theorem Ext.trans (h : Ext s s') (h' : Ext s' s'') : Ext s s'' :=
  ⟨List.Subset.trans h.seen h'.seen, fun l v j u => h'.gave l v j (h.gave l v j u), fun u => h'.fair (h.fair u)⟩
theorem Ext.of (a : s.seen ⊆ s'.seen) (b : s'.formed = s.formed) : Ext s s' :=
  ⟨a, fun l v j u => by unfold Mid.Gave at u ⊢; rwa [b], fun u y m => (u y (b ▸ m)).imp
    (fun ⟨e, t, r, p, c, e'⟩ => ⟨e, t, r, p, c.mono a, e'⟩) fun ⟨e, t, c, e'⟩ => ⟨e, t, c.mono a, e'⟩⟩
def guards : Want G → Bool | .close .. | .due .. | .expects .. => true | _ => false
structure Calm (p : Steps G α) : Prop where out : Law.Calls guards p 0
theorem Calm.bind {p : Steps G α} {f : α → Steps G β} (h : Calm p) (h' : ∀ a, Calm (f a)) : Calm (p >>= f) := ⟨calls_add (m := 0) h.1 fun a => (h' a).1⟩
theorem calm_want {x : Want G} (h : guards x = false) : Calm (want x) := ⟨by simp [h], fun _ => trivial⟩
theorem calm_mapM {f : α → Steps G β} (h : ∀ a, Calm (f a)) (l : List α) : Calm (l.mapM f) := by
  induction l with
  | nil => exact ⟨trivial⟩
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => ⟨trivial⟩
theorem calm_each {n} {f : Fin n → Steps G β} (h : ∀ a, Calm (f a)) : Calm (each n f) := by
  induction n with
  | zero => exact ⟨trivial⟩
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => ⟨trivial⟩
theorem leaves_via {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} {P : α → Prop} {p : Prog Z W α} (h : Leaves P p) (r : (z : Z) → Prog Z' W' (W z)) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact Rule.leaves_bind (Rule.leaves_true (r z)) fun v _ => ih v (h v)
section
variable {i : Party G} {a : Proc G}
theorem formed_eq (f : Fair s) (A : s.Apart) {t r p v} (c : Rung s.seen t r p v) (u : s.Gave .view v i) :
    s.formed.lookup (.view, v, i) = some (taggers t (p + 1)) := by
  obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
  obtain ⟨-, t', r', p', c', e₂⟩ | ⟨e₁, -⟩ := f ((.view, v, i), S) (by rw [e']; simp)
  · obtain ⟨rfl, rfl⟩ := c.unique A c'; rw [e]; exact congrArg some e₂
  · cases e₁
/-- The hash of a process has a chain of records, and a process that waits has sealed on it. -/
structure Placed (s : Mid G) (i : Party G) (a : Proc G) : Prop where
  (sane : Sane a.memory) (none : a.memory.batch = none → a.past = [])
  chain : a.memory.batch.isSome → Rung s.seen a.t a.rid a.past.length a.th
  gave : a.live → a.waits → 2 ≤ a.depth → s.Gave .view a.th i
  named : Naming.task a.parts = some a.t
theorem Placed.mono (h : Placed s i a) (e : Ext s s') : Placed s' i a :=
  ⟨h.sane, h.none, fun u => (h.chain u).mono e.seen, fun x y z => e.gave _ _ _ (h.gave x y z), h.named⟩
theorem depth_eq (h : a.memory.batch.isSome) : a.depth = a.past.length + 1 := if_pos h
def AllPlaced (d : Desk G V) (s : Mid G) (i : Party G) : Prop := ∀ p, ∀ a ∈ d.procs p, Placed s i a
end

section
variable [Bad] (g : Tbl G) (i : Party G)
/-- The run without the guard meets Q, and the guard does not change it if it ends with no collision. -/
def Fine (p : Steps G α) (s : Mid G) (Q : α → Mid G → Prop) : Prop := let r := runs g false false i p s
  Ext s r.2 ∧ Q r.1 r.2 ∧ (r.2.Apart → runs g true false i p s = r)
variable {g i} {Q : α → Mid G → Prop} {Q' : β → Mid G → Prop}
theorem Fine.ret {a : α} (h : Q a s) : Fine g i (pure a) s Q := ⟨.rfl, h, fun _ => rfl⟩
theorem Fine.bind {p : Steps G α} {f : α → Steps G β} (h : Fine g i p s Q) (h' : ∀ a s', Ext s s' → Q a s' → Fine g i (f a) s' Q') :
    Fine g i (p >>= f) s Q' := by
  obtain ⟨a, b, c⟩ := h' _ _ h.1 h.2.1
  unfold Fine; simp only [runs_bind]
  exact ⟨h.1.trans a, b, fun A => by rw [h.2.2 (raw_mono A a.seen)]; exact c A⟩
theorem fine_want {x : Want G} {Q : x.Ans → Mid G → Prop} (h : Ext s (does g false false i x s).2 ∧ Q (does g false false i x s).1 (does g false false i x s).2 ∧
    ((does g false false i x s).2.Apart → does g true false i x s = does g false false i x s)) : Fine g i (want x) s Q := by
  have e (b) : runs g b false i (want x) s = does g b false i x s := runs_want ..
  unfold Fine; rw [e, e]; exact h
theorem Fine.calm {p : Steps G α} {P : α → Prop} (h : Law.Calls guards p 0) (n : NoDraw p) (l : Leaves P p) : Fine g i p s fun a _ => P a := by
  induction p generalizing s with
  | ret a => exact .ret l
  | draw q k ih => exact n.elim
  | ask x k ih =>
    have c : guards x = false := by simpa using h.1
    refine Fine.bind (p := want x) (Q := fun _ _ => True) ?_ fun y s' _ _ => ih y (by simpa [c] using h.2 y) (n y) (l y)
    refine fine_want ?_
    cases x with
    | close | due | expects => cases c
    | hash | nonce => exact ⟨.of (List.subset_cons_self ..) rfl, trivial, fun _ => rfl⟩
    | check => simp only [does_check]; exact ⟨.rfl, trivial, fun _ => trivial⟩
    | tag => simp only [does_tag]; exact ⟨.of (List.Subset.refl _) rfl, trivial, fun _ => trivial⟩
    | pub => simp only [does_pub]; exact ⟨.rfl, trivial, fun _ => trivial⟩
    | runKey => simp only [does_runKey]; exact ⟨.rfl, trivial, fun _ => trivial⟩
    | _ => exact ⟨.rfl, trivial, fun _ => rfl⟩
theorem fine_hash (x : Hashed G) : Fine g i (want (.hash x)) s fun y s' => (.inl x, y) ∈ s'.seen :=
  ⟨.of (List.subset_cons_self ..) rfl, .head _, fun _ => rfl⟩
theorem fine_close {l v S last m} (f : Fair s)
    (h : (l = .view ∧ ∃ t rid d, Rung s.seen t rid d v ∧ S = taggers t (d + 1)) ∨ (l = .failed ∧ ∃ t, Named s.seen t v ∧ S = t.parties)) :
    Fine g i (want (.close l v S last m)) s fun _ s' => s'.Gave l v i := by
  refine fine_want ?_; simp only [does_close, Bool.false_eq_true, false_and, if_false, true_and]
  have seen : (s.closed g false i l v S m).seen = s.seen := by unfold Mid.closed; split <;> rfl
  refine ⟨?_, ?_, fun A => if_neg (not_not.2 fun y my e => ?_)⟩
  · unfold Mid.closed; split
    · exact .rfl
    · refine ⟨List.Subset.refl _, fun l' v' j u => ?_, fun u y m => (List.mem_cons.1 m).elim (fun e => by subst e; exact h) (u y)⟩
      unfold Mid.Gave at u ⊢; simp only [List.lookup_cons]; split
      exacts [rfl, u]
  · unfold Mid.closed; split
    · assumption
    · simp [Mid.Gave]
  · replace A : RawApart s.seen := seen ▸ A
    clear seen
    obtain ⟨e₁, t, r, p, c, e₂⟩ | ⟨e₁, t, c, e₂⟩ := f y my <;> rw [e] at c <;>
      obtain ⟨rfl, t', r', p', c', rfl⟩ | ⟨rfl, t', c', rfl⟩ := h
    · obtain ⟨rfl, rfl⟩ := c.unique A c'; exact ⟨e₁, e₂⟩
    · exact (c.ne_rid A c').elim
    · exact (c'.ne_rid A c).elim
    · obtain rfl := c.eq A c'; exact ⟨e₁, e₂⟩
theorem fine_due {t r p v y} (f : Fair s) (c : Rung s.seen t r p v) (u : s.Gave .view v i) :
    Fine g i (want (.due v (taggers t (p + 1)) y)) s fun _ _ => True := by
  refine fine_want ?_; simp only [does_due]
  exact ⟨.rfl, trivial, fun A => by simp [formed_eq f A c u]⟩
theorem fine_expects {t r p v} (y : Party G → Mark) (f : Fair s) (c : Rung s.seen t r p v) (u : s.Gave .view v i) (l : List (Party G))
    (h : ∀ j ∈ l, j ∈ (taggers t (p + 1)).erase i) :
    Fine g i (l.mapM fun j => (want (.expects v j (y j)) : Steps G Bool)) s fun _ _ => True := by
  induction l generalizing s with
  | nil => exact .ret trivial
  | cons j l ih =>
    rw [List.mapM_cons]
    refine Fine.bind (Q := fun _ _ => True) ?_ fun _ s' e _ => (ih (e.fair f) (c.mono e.seen) (e.gave _ _ _ u) fun j m => h j (.tail _ m)).bind
      fun _ _ _ _ => .ret trivial
    show Fine g i (want (.expects v j (y j))) s _
    refine fine_want ?_; simp only [does_expects]
    exact ⟨.rfl, trivial, fun A => by have := h j (.head _); simp only [formed_eq f A c u]; simp [mem_erase.1 this]⟩

theorem fine_one {x : Want G} (h : guards x = false) : Fine g i (want x) s fun _ _ => True := .calm (calm_want h).1 (still_want x).1 (Rule.leaves_true _)
theorem fine_any {p : Steps G α} (h : Calm p) (n : Still p) : Fine g i p s fun _ _ => True := .calm h.1 n.1 (Rule.leaves_true _)
variable {D : Form G V} {l : Shares G} {a : Proc G}
theorem fine_inner {c old new k x} {P : Out G × Memory G → Prop} (h : Leaves P (Sessions.step D.level i l c a.memory k x))
    (hP : ∀ y tags, P y → P ((y.1.1, tags), y.2) := by exact fun _ _ u => u) : Fine g i (a.inner i D l c old new k x) s fun y _ => P y := by
  refine .calm (Calm.out (Calm.bind ⟨?_⟩ fun y => ?_)) (still_inner ..).1 (Rule.leaves_bind (leaves_via h _) fun y u => ?_)
  · refine calls_via (k := 0) (MoulinMajority.Sessions.calls_none _) fun x => Calm.out ?_
    rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
    exacts [calm_want rfl, (calm_want rfl).bind fun _ => calm_want rfl, (calm_want rfl).bind fun _ => calm_want rfl, ⟨trivial⟩, calm_want rfl]
  · dsimp only; split
    · split_ifs
      exacts [Calm.bind (calm_each fun _ => by exact calm_want (x := .tag ..) rfl) fun _ => ⟨trivial⟩, ⟨trivial⟩]
    · exact ⟨trivial⟩
  · dsimp only; split
    · split_ifs
      exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => hP y _ u, hP y _ u]
    · exact hP y _ u

theorem Placed.drop (h : Placed s i a) (w) : Fine g i (a.drop w) s fun y s' => ∀ b ∈ y, Placed s' i b.2 :=
  .ret fun _ e => by cases e; exact ⟨h.sane, h.none, h.chain, nofun, h.named⟩
theorem fine_take (f : Fair s) (h : Placed s i a) (armed x) : Fine g i (a.take i D l armed x) s fun y s' => ∀ b ∈ y, Placed s' i b.2 := by
  have no {s} : Fine g i (pure none : Steps G (Option (Word G × Proc G))) s fun y s' => ∀ b ∈ y, Placed s' i b.2 := .ret nofun
  unfold Proc.take
  split
  · exact no
  rename_i live
  have live : a.live := by simpa using live
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact no
    rename_i d
    have past : a.past = [] := h.none (by by_contra c; rw [depth_eq (by simpa [Option.isSome_iff_ne_none] using c)] at d; cases d)
    refine (fine_one rfl).bind fun _ _ e₀ _ => ?_
    split
    · exact (h.mono e₀).drop _
    refine (fine_hash _).bind fun rid _ e₁ u₁ => (fine_hash _).bind fun th _ e₂ u₂ => ?_
    refine Fine.bind (Q := fun y _ => Sane y.2) (fine_inner ?_) fun y _ e₃ u₃ => ?_
    · exact leaves_begin _ _ _ _ h.sane _
    refine (fine_one rfl).bind fun _ _ e₄ _ => ?_
    refine Fine.bind (fine_any (calm_mapM (fun _ => ?_) _) (still_mapM (fun _ => ?_) _)) fun _ _ e₅ _ => ?_
    · exact calm_want (x := .pub _) rfl
    · exact still_want (.pub _)
    refine Fine.bind (fine_any (calm_mapM (fun _ => ?_) _) (still_mapM (fun _ => ?_) _)) fun _ _ e₆ _ => .ret fun b e => ?_
    · exact (calm_want (x := .runKey ..) rfl).bind fun _ => calm_want (x := .pub _) rfl
    · exact (still_want (.runKey ..)).bind fun _ => still_want (.pub _)
    cases e
    have x := ((e₃.trans e₄).trans e₅).trans e₆
    exact ⟨u₃, fun _ => past, fun _ => by rw [past]; exact .first ⟨_, x.seen (e₂.seen u₁), h.named⟩ (x.seen u₂), fun _ _ c => (by
      simp only [Proc.depth, past] at c; split at c <;> simp at c), h.named⟩
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b := h.sane.waits w
    have c := h.chain b
    refine (fine_one rfl).bind fun _ s₀ e₀ _ => ?_
    split
    · exact (h.mono e₀).drop _
    have rest (ok : Bool) (s₁) (e₁ : Ext s₀ s₁) : Fine g i (if ¬ ok ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) s₁ fun y s' => ∀ b ∈ y, Placed s' i b.2 := by
      have e₁ := e₀.trans e₁
      split
      · exact (h.mono e₁).drop _
      rename_i q
      have q : r.request.1 = [] := by by_contra c; exact q (.inr c)
      refine (fine_hash _).bind fun th _ e₂ u₂ => (fine_any ⟨?_⟩ (still_coins ..)).bind fun _ _ e₃ _ =>
        (fine_inner (leaves_reply _ _ _ _ h.sane w q handed tags)).bind fun y s₄ e₄ u₄ => ?_
      · unfold Proc.coins; split
        exacts [((calm_want rfl).bind fun _ => Calm.bind (calm_each fun _ => by exact (calm_want (x := .pub _) rfl).bind fun _ => ⟨trivial⟩) fun _ => by exact ⟨trivial⟩).1, trivial]
      have c' := (c.mono (e₁.trans e₂).seen).next u₂ |>.mono (e₃.trans e₄).seen
      have e := ((e₁.trans e₂).trans e₃).trans e₄
      have off (u : isSent y.1 = false) : Placed s₄ i { a with th := th, past := r :: a.past, memory := y.2 } :=
        ⟨u₄.1, fun c => (by have := u₄.2.1; rw [show y.2.batch = none from c] at this; cases this), fun _ => c',
          fun _ c _ => (by have := u₄.2.2 c; rw [u] at this; cases this), h.named⟩
      dsimp only
      split
      · refine (fine_one rfl).bind fun _ _ e₅ _ => (fine_close ((e.trans e₅).fair f) (.inl ⟨rfl, _, _, _, c'.mono e₅.seen, ?_⟩)).bind
          fun _ _ e₆ u₆ => .ret fun b e => ?_
        · simp only [Proc.depth, u₄.2.1, if_true, List.length_cons]
        · cases e
          exact ⟨u₄.1, fun c => (by have := u₄.2.1; rw [show y.2.batch = none from c] at this; cases this),
            fun _ => c'.mono (e₅.trans e₆).seen, fun _ _ _ => u₆, h.named⟩
      · rename_i e'; exact (off (by simp [isSent, e'])).drop _
      · rename_i e' _
        have u : isSent y.1 = false := by unfold isSent; split; exacts [(e' _ ‹_›).elim, rfl]
        split
        exacts [.ret fun _ e => by cases e; exact off u, (off u).drop _]
    dsimp only
    split
    · exact (Fine.ret (Q := fun _ _ => True) trivial).bind fun ok s₁ e₁ _ => rest ok s₁ e₁
    · rename_i d
      cases sum
      · exact (Fine.ret (Q := fun _ _ => True) (a := false) trivial).bind fun ok s₁ e₁ _ => rest ok s₁ e₁
      refine Fine.bind (Q := fun _ _ => True) ?_ fun ok s₁ e₁ _ => rest ok s₁ e₁
      rw [depth_eq b]
      exact fine_due (e₀.fair f) (c.mono e₀.seen) (e₀.gave _ _ _ (h.gave live w (by rw [depth_eq b] at d ⊢; omega)))
  | handed marks =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b := h.sane.waits w.1
    have c := h.chain b
    exact Fine.bind (fine_expects marks f c (h.gave live w.1 w.2) _ fun j m => by rw [← depth_eq b]; simpa [others] using m)
      fun _ _ e _ => (h.mono e).drop _
  | stop =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have c := h.chain (h.sane.waits w)
    unfold Proc.stop; split
    · exact no
    exact (fine_one rfl).bind fun _ _ e₁ _ => Fine.bind (fine_any (calm_mapM (fun _ => by exact calm_want (x := .runKey ..) rfl) _)
      (still_mapM (fun _ => by exact still_want (.runKey ..)) _)) fun _ _ e₂ _ =>
      (fine_close ((e₁.trans e₂).fair f) (.inr ⟨rfl, _, c.named.mono (e₁.trans e₂).seen, rfl⟩)).bind fun _ _ e₃ _ => (h.mono ((e₁.trans e₂).trans e₃)).drop _
  | sign k r =>
    dsimp only; split
    swap; · exact no
    unfold Proc.sign; split
    swap; · exact no
    refine (fine_one rfl).bind fun _ _ e₁ _ => (fine_inner (leaves_phase _ _ _ _ h.sane k _)).bind fun y _ e₂ u => .ret fun b e => ?_
    have h := h.mono (e₁.trans e₂)
    split at e <;> cases e
    exact ⟨u.1, fun c => h.none (u.2.1 ▸ c), fun c => h.chain (u.2.1 ▸ c), fun x y z => h.gave x (u.2.2.symm.trans y) (by simpa only [Proc.depth, u.2.1] using z), h.named⟩
  | online k x tags =>
    dsimp only; unfold Proc.online; split
    swap; · exact no
    split
    swap; · exact no
    refine (fine_one rfl).bind fun _ _ e₁ _ => (fine_inner (leaves_phase _ _ _ _ h.sane k _)).bind fun y _ e₂ u => .ret fun b e => ?_
    have h := h.mono (e₁.trans e₂)
    cases e
    exact ⟨u.1, fun c => h.none (u.2.1 ▸ c), fun c => h.chain (u.2.1 ▸ c), fun x y z => h.gave x (u.2.2.symm.trans y) (by simpa only [Proc.depth, u.2.1] using z), h.named⟩
  | drop =>
    dsimp only; split
    exacts [h.drop _, no]
  | spoil k =>
    refine .ret fun b e => ?_
    obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨h.sane.setPhase (h.sane.after _ (by rw [q]; rfl)) _ nofun, h.none, h.chain,
      fun x y z => h.gave x (by simpa [Proc.waits] using y) z, h.named⟩
  | pass => exact no
theorem fine_reads (y) : Fine g i (a.reads i D l y) s fun _ _ => True := by
  refine fine_any ?_ (still_reads ..)
  cases y with
  | reply y =>
    rw [Proc.reads]; dsimp only; split_ifs
    all_goals first | exact (calm_want (x := .pub _) rfl).bind fun _ => ⟨True.intro⟩ | exact ⟨True.intro⟩
  | _ => exact ⟨trivial⟩
theorem fine_desk {d : Desk G V} (f : Fair s) (h : AllPlaced d s i) (hN : ∀ y, D.wire.task (l.map (·.2.1)) y = Naming.task y) (x) :
    Fine g i (d.step i D l x) s fun y s' => AllPlaced y.2 s' i := by
  have put {s'} (e : Ext s s') (p) (o : Option (Proc G)) (u : ∀ a ∈ o, Placed s' i a) : AllPlaced { d with procs := update d.procs p o } s' i := fun p' a m => by
    by_cases c : p' = p
    · subst c; simp only [update_self] at m; exact u a m
    · simp only [update_of_ne c] at m; exact (h p' a m).mono e
  have give {s₀} (e₀ : Ext s s₀) (p x) : Fine g i (d.give i D l p x) s₀ fun y s' => AllPlaced y.2 s' i := by
    unfold Desk.give; split
    swap; · exact .ret fun p a m => (h p a m).mono e₀
    rename_i e
    refine (fine_take (e₀.fair f) ((h _ _ e).mono e₀) _ _).bind fun y s' e' u => ?_
    split
    · exact .ret (put (e₀.trans e') _ _ fun _ m => by cases m; exact let v := u _ rfl; ⟨v.sane, v.none, v.chain, v.gave, v.named⟩)
    · exact .ret fun p a m => (h p a m).mono (e₀.trans e')
  unfold Desk.step
  split
  · exact .ret h
  · exact .ret h
  · split
    · rename_i c
      exact (fine_one rfl).bind fun _ _ e _ => .ret (put e _ _ fun _ m => by cases m; exact ⟨sane_fresh, fun _ => rfl, nofun, fun _ => nofun, (hN _).symm.trans c.2.2⟩)
    · exact .ret h
  · refine .ret ?_
    dsimp only; split
    exacts [put .rfl _ _ (h _), h]
  · exact give .rfl _ _
  · rename_i p y
    refine Fine.bind (Q := fun _ _ => True) ?_ fun x s₀ e₀ _ => (give e₀ p x).bind fun z _ _ u => .ret u
    cases d.procs p
    exacts [.ret trivial, fine_reads _]
end

/-- Two hosts that agree on states that meet Inv, until the left one loses. -/
theorem val_until' {Q σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (Inv bad : σ → Prop)
    (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) (lost : ∀ a s, bad s → fin a s = 0)
    (same : ∀ x s, Inv s → ∃ r, h x s = .pure r ∧ Inv r.2 ∧ (¬ bad r.2 → h' x s = .pure r)) (p : Prog Q R α) (s : σ) (i : Inv s) :
    val h fin p s ≤ val h' fin p s := by
  have zero (p : Prog Q R α) : ∀ s, bad s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s i
  | ask x k ih =>
    obtain ⟨r, e, i', u⟩ := same x s i
    rw [val_ask, val_ask, e, avg_pure]
    by_cases b : bad r.2
    · rw [zero _ _ b]; exact zero_le
    · rw [u b, avg_pure]; exact ih _ _ i'
end MoulinMajority.Adaptive.Sealed.OnBytes.Guard
