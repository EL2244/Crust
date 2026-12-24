import MoulinMajority.Sealed.Adaptive.Moves.Proof.Eval
import MoulinMajority.Sealed.Adaptive.Moves.Proof.GuardChain
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.GuardTop
/-! # With no collision the guard never acts: calls one by one -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Guard
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Gear G}

/-- The shares of each machine under their names, in a setup that fits. -/
structure Kept (W : Gear G) where (of : Party G → List (Bytes × Record G)) (ok : G.Fit)
instance : CoeFun (Kept W) fun _ => Party G → List (Bytes × Record G) := ⟨Kept.of⟩
variable (W) (g : Tbl G) (sd : Party G → Dig) (R : Kept W)
/-- The ciphertexts of party i on the task t, for each draw, where sd are the seeds of all keys. -/
def cipher (i : Party G) (t : Deal G) (u : Source) (j : Party G) : Ct := (g.capsule W i sd u t j).1
/-- The run that the keys of a key run name. -/
def madeAt (d : Deal G) : Made :=
  ⟨if isMove d.t then g.extra (.base (.context d.parts d.t.committee (target d.t))) else block 64 (d.parts.getD 3 []) 0, d.t.committee, target d.t⟩
/-- Party i seals under the label l on the hash v among S with the names κ, as its node has it. -/
def Proper (l : Seen G) (y : (Label × Dig × Party G) × Finset (Party G) × Ring G) : Prop :=
  (y.1.1 = .view ∧ ∃ N, At W l y.1.2.1 N ∧ y.2.1 = tagging N.t (N.d + 1) ∧ Ringed W l (cipher W g sd y.1.2.2) (madeAt g) (R y.1.2.2) y.1.2.2 N.t N.u N.row y.2.2) ∨
  (y.1.1 = .failed ∧ ∃ t u z, Root W l t u y.1.2.1 ∧ y.2.1 = t.parties ∧ heldIn W (R y.1.2.2) y.1.2.2 t u.parts = some z ∧ y.2.2 = z.2)
def Paid (s : Mid G) : Prop := s.ring.seeds = sd ∧ s.toChest.Posted W g
def Fair (s : Mid G) : Prop := (∀ y ∈ s.formed, Proper W g sd R s.seen y) ∧ (∀ x ∈ s.kinds, Kind W s.seen x.1 x.2) ∧ (∀ x ∈ s.roles, Role W s.seen x.1 x.2) ∧ Paid W g sd s
structure Ext (s s' : Mid G) : Prop where
  (seen : s.seen ⊆ s'.seen) (gave : ∀ l v j, s.Gave l v j → s'.Gave l v j) (fair : Fair W g sd R s → Fair W g sd R s')
variable {W g sd R} {s s' s'' : Mid G}
theorem Proper.mono {l l' : Seen G} {y} (h : Proper W g sd R l y) (u : l ⊆ l') : Proper W g sd R l' y :=
  h.imp (fun ⟨e, N, a, b, c⟩ => ⟨e, N, Rung.mono a u, b, by simpa using c.mono u []⟩) fun ⟨e, t, n, z, a, b⟩ => ⟨e, t, n, z, a.mono u, b⟩
theorem Proper.grow {l : Seen G} {y} (h : Proper W g sd R l y) {R' : Kept W} (u : ∀ j, ∃ x, R' j = R j ++ x) : Proper W g sd R' l y := by
  obtain ⟨x, e⟩ := u y.1.2.2
  exact h.imp (fun ⟨e', N, a, b, c⟩ => ⟨e', N, a, b, e ▸ c.mono (List.Subset.refl _) x⟩) fun ⟨e', t, n, z, a, b, c, d⟩ => ⟨e', t, n, z, a, b, e ▸ held_append c x, d⟩
/-- Two proper seals on one hash agree. -/
theorem Proper.agree {l : Seen G} (A : RawApart l) {y y'} (h : Proper W g sd R l y) (h' : Proper W g sd R l y') (e : y.1.2.1 = y'.1.2.1) :
    y.1.1 = y'.1.1 ∧ y.2.1 = y'.2.1 ∧ (y.1.2.2 = y'.1.2.2 → y.2.2 = y'.2.2) ∧ y.2.2.new = y'.2.2.new := by
  obtain ⟨⟨a, v, i⟩, S, κ⟩ := y; obtain ⟨⟨a', v', i'⟩, S', κ'⟩ := y'
  obtain rfl : v = v' := e
  obtain ⟨e₁, N, c, e₂, r⟩ | ⟨e₁, t, n, z, c, e₂, r, e₃⟩ := h <;> obtain ⟨e₁', N', c', e₂', r'⟩ | ⟨e₁', t', n', z', c', e₂', r', e₃'⟩ := h'
  · obtain ⟨x, y, z⟩ := Rung.unique A c c'
    exact ⟨e₁.trans e₁'.symm, by rw [e₂, e₂', z, (bare_eq x.1).tagging], fun u => by obtain rfl : i = i' := u; exact r.unique A x (y ▸ r'),
      r.new.trans ((bare_eq x.1).receivers.trans r'.new.symm)⟩
  · exact (Rung.ne_rid A c c').elim
  · exact (Rung.ne_rid A c' c).elim
  · obtain ⟨x, y, -⟩ := c.eq A c'
    exact ⟨e₁.trans e₁'.symm, by rw [e₂, e₂', (bare_eq x).parties], fun u => (by
      obtain rfl : i = i' := u; cases held_eq x r (y ▸ r'); exact e₃.trans e₃'.symm), by
      rw [show κ = z.2 from e₃, show κ' = z'.2 from e₃', held_new r, held_new r', (bare_eq x).receivers]⟩
/-- The numbers of those who seal differ. -/
theorem Proper.apart {l : Seen G} {y} (h : Proper W g sd R l y) : Set.InjOn (number y.2.2.new) y.2.1 := by
  obtain ⟨-, N, c, e, r⟩ | ⟨-, t, n, z, c, e, r, e'⟩ := h
  · rw [e, r.new]; exact (numbers_apart R.ok (Rung.named c).2.2.2).mono (by exact_mod_cast tagging_sub ..)
  · rw [e, e', held_new r]; exact (numbers_apart R.ok c.2.2.2).mono (by exact_mod_cast (subset_union_left : t.parties ⊆ everyone t))
theorem Ext.rfl : Ext W g sd R s s := ⟨List.Subset.refl _, fun _ _ _ u => u, id⟩
theorem Ext.trans (h : Ext W g sd R s s') (h' : Ext W g sd R s' s'') : Ext W g sd R s s'' :=
  ⟨List.Subset.trans h.seen h'.seen, fun l v j u => h'.gave l v j (h.gave l v j u), fun u => h'.fair (h.fair u)⟩
theorem Ext.of (a : s.seen ⊆ s'.seen) (b : s'.formed = s.formed) (c : ∀ x ∈ s'.kinds, x ∈ s.kinds ∨ Kind W s.seen x.1 x.2)
    (r : ∀ x ∈ s'.roles, x ∈ s.roles ∨ Role W s.seen x.1 x.2) (d : Paid W g sd s → Paid W g sd s') : Ext W g sd R s s' :=
  ⟨a, fun l v j u => by unfold Mid.Gave at u ⊢; rwa [b], fun u => ⟨fun y m => (u.1 y (b ▸ m)).mono a, fun x m => ((c x m).elim (u.2.1 x) id).mono a,
    fun x m => ((r x m).elim (u.2.2.1 x) id).mono a, d u.2.2.2⟩⟩
theorem Ext.same (a : s.seen ⊆ s'.seen) (b : s'.formed = s.formed) (c : s'.kinds = s.kinds) (r : s'.roles = s.roles := by rfl)
    (d : Paid W g sd s → Paid W g sd s' := by exact id) : Ext W g sd R s s' := .of a b (fun _ m => .inl (c ▸ m)) (fun _ m => .inl (r ▸ m)) d
theorem Ext.noted {x b} (k : Kind W s.seen x b) (a : s'.seen = s.seen) (b' : s'.formed = s.formed) (c : s'.kinds = (x, b) :: s.kinds)
    (r : ∀ x ∈ s'.roles, x ∈ s.roles ∨ Role W s.seen x.1 x.2 := by exact fun _ => .inl) (d : Paid W g sd s → Paid W g sd s' := by exact id) : Ext W g sd R s s' :=
  .of (a ▸ List.Subset.refl _) b' (fun y m => by rw [c] at m; exact (List.mem_cons.1 m).elim (fun e => .inr (by rw [e]; exact k)) .inl) r d
theorem Fair.uncrossed (f : Fair W g sd R s) (A : RawApart s.seen) {x b} (k : Kind W s.seen x b) : ¬ s.Crossed x b := fun c => by
  have := (f.2.1 _ c).unique A k; cases b <;> cases this
variable (W) in
/-- The call needs no seal, and names an identifier or a hash of its own kind. -/
def Free (l : Seen G) : Wish G → Prop
  | .old _ (.seeds _ x) => Kind W l x false | .old κ (.runKey _ x) => Kind W l x false ∧ κ.new = ∅ | .flow _ _ x _ R => Kind W l x true ∧ Role W l x R
  | .wide _ x => Kind W l x true
  | .old _ (.close ..) | .old _ (.due ..) | .old _ (.expects ..) => False | _ => True
/-- The steps draw nothing, and each call meets P. -/
def Only (P : Wish G → Prop) : Acts G α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => P x ∧ ∀ r, Only P (k r)
variable {P : Wish G → Prop}
theorem Only.bind {p : Acts G α} {f : α → Acts G β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  show Only P (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_wish {x : Wish G} (h : P x) : Only P (wish x) := ⟨h, fun _ => trivial⟩
theorem only_mapM {f : α → Acts G β} (h : ∀ a, Only P (f a)) (l : List α) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem only_each {n} {f : Fin n → Acts G β} (h : ∀ a, Only P (f a)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => trivial
theorem only_via {Z : Type} {V : Z → Type} {p : Prog Z V α} (n : NoDraw p) {r : (z : Z) → Acts G (V z)} (h : ∀ z, Only P (r z)) : Only P (p.via r) := by
  induction p with
  | ret a => trivial
  | draw => exact n.elim
  | ask z k ih => exact Only.bind (p := r z) (h z) fun v => ih v (n v)
theorem formed_eq {i : Party G} {κ : Ring G} (f : Fair W g sd R s) (A : RawApart s.seen) {v S} (h : Proper W g sd R s.seen ((.view, v, i), S, κ)) (u : s.Gave .view v i) :
    s.formed.lookup (.view, v, i) = some (S, κ) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
  obtain ⟨-, a, b, -⟩ := (f.1 ((.view, v, i), y) (by rw [e']; simp)).agree A h rfl
  rw [e]; exact congrArg some (Prod.ext a (b rfl))
variable [Bad] (W g sd R) (i : Party G)
/-- The run without the guard meets Q, and the guard does not change it if it ends with no collision. -/
def Fine (p : Acts G α) (s : Mid G) (Q : α → Mid G → Prop) : Prop := let r := runs W g false false false i p s
  Ext W g sd R s r.2 ∧ Q r.1 r.2 ∧ (RawApart r.2.seen → runs W g true false false i p s = r)
variable {W g sd R i} {Q : α → Mid G → Prop} {Q' : β → Mid G → Prop}
theorem Fine.ret {a : α} (h : Q a s) : Fine W g sd R i (pure a) s Q := ⟨.rfl, h, fun _ => rfl⟩
theorem Fine.bind {p : Acts G α} {f : α → Acts G β} (h : Fine W g sd R i p s Q) (h' : ∀ a s', Ext W g sd R s s' → Q a s' → Fine W g sd R i (f a) s' Q') :
    Fine W g sd R i (p >>= f) s Q' := by
  obtain ⟨a, b, c⟩ := h' _ _ h.1 h.2.1
  unfold Fine; simp only [runs_bind]
  exact ⟨h.1.trans a, b, fun A => by rw [h.2.2 (A.mono a.seen)]; exact c A⟩
theorem Fine.imp {p : Acts G α} {Q₁ : α → Mid G → Prop} (h : Fine W g sd R i p s Q) (u : ∀ a s', Ext W g sd R s s' → Q a s' → Q₁ a s') : Fine W g sd R i p s Q₁ :=
  ⟨h.1, u _ _ h.1 h.2.1, h.2.2⟩
theorem fine_wish {x : Wish G} {Q : x.Ans → Mid G → Prop} (h : Ext W g sd R s (does W g false false false i x s).2 ∧
    Q (does W g false false false i x s).1 (does W g false false false i x s).2 ∧
    (RawApart (does W g false false false i x s).2.seen → does W g true false false i x s = does W g false false false i x s)) : Fine W g sd R i (wish x) s Q := by
  have e (b) : runs W g b false false i (wish x) s = does W g b false false i x s := runs_wish ..
  unfold Fine; rw [e, e]; exact h
theorem ext_send (u t j) : Ext W g sd R s (does W g false false false i (.send u t j) s).2 := by
  have e : does W g false false false i (.send u t j) s = _ := eval_map ..
  obtain ⟨a, b, e'⟩ := posted_eq W g i s.toChest u t j
  refine .same ?_ (by rw [e]) (by rw [e]) ?_ fun p => ⟨(does_vault ..).2.1.trans p.1, by rw [e]; exact (p.2.send ..).2⟩
  all_goals rw [does_send, e']; cases s.sends.lookup _
  exacts [List.Subset.refl _, List.Subset.refl _, rfl, rfl]
theorem fine_free {l : Seen G} {x : Wish G} (f : Fair W g sd R s) (u : l ⊆ s.seen) (h : Free W l x) : Fine W g sd R i (wish x) s fun _ _ => True := by
  refine fine_wish ?_
  cases x with
  | cts => exact ⟨.same (List.subset_cons_self ..) rfl rfl, trivial, fun _ => rfl⟩
  | send => exact ⟨ext_send .., trivial, fun _ => rfl⟩
  | context => exact ⟨.rfl, trivial, fun _ => rfl⟩
  | flow j h' rid _ N =>
    have k := Kind.mono h.1 u; have r := Role.mono h.2 u
    obtain ⟨a, b, e⟩ := s.toChest.enter_eq W i j h'
    simp only [does_flow, Bool.false_eq_true, false_and, if_false, true_and]
    have seen : (s.entered W i j h' rid N).seen = s.seen := (congrArg Chest.seen e :)
    have roles : (s.entered W i j h' rid N).roles = (rid, N) :: s.roles := (congrArg (fun k : Chest G => (rid, N) :: k.roles) e :)
    exact ⟨.noted k seen rfl rfl (fun x m => (List.mem_cons.1 (roles ▸ m)).elim (fun e => .inr (by rw [e]; exact r)) .inl) (by unfold Paid Mid.entered; dsimp only; rw [e]; exact id),
      fun A => if_neg fun c => c.elim (f.uncrossed (seen ▸ A) k) fun ⟨y, m, e, n⟩ => n ((f.2.2.1 y m).unique (seen ▸ A) (e ▸ r))⟩
  | wide =>
    have k := Kind.mono h u
    simp only [does_wide, Bool.false_eq_true, false_and, if_false, true_and]
    exact ⟨.noted k rfl rfl rfl, fun A => if_neg (f.uncrossed A k)⟩
  | old κ x =>
    cases x with
    | close | due | expects => exact h.elim
    | hash | nonce => exact ⟨.same (List.subset_cons_self ..) rfl rfl, trivial, fun _ => rfl⟩
    | check => simp only [does_check]; exact ⟨.rfl, trivial, fun _ => trivial⟩
    | tag => simp only [does_tag]; exact ⟨.same (List.Subset.refl _) rfl rfl, trivial, fun _ => trivial⟩
    | pub => simp only [does_pub]; exact ⟨.rfl, trivial, fun _ => trivial⟩
    | ora => exact ⟨.rfl, trivial, fun _ => rfl⟩
    | seeds =>
      have k := Kind.mono h u
      simp only [does_seeds, Bool.false_eq_true, false_and, if_false, true_and]
      exact ⟨.noted k rfl rfl rfl, fun A => if_neg (f.uncrossed A k)⟩
    | runKey j rid =>
      have k := Kind.mono h.1 u
      simp only [does_runKey, Bool.false_eq_true, false_and, if_false, true_and]
      have seen : (s.listed i κ j rid).seen = s.seen := by unfold Mid.listed; split <;> rfl
      refine ⟨?_, fun A => if_neg fun c => c.elim (f.uncrossed (seen ▸ A) k) (· h.2)⟩
      unfold Mid.listed; split <;> exact .noted k rfl rfl rfl
theorem Fine.calm {l : Seen G} {p : Acts G α} {P : α → Prop} (f : Fair W g sd R s) (u : l ⊆ s.seen) (h : Only (Free W l) p) (c : Leaves P p) :
    Fine W g sd R i p s fun a _ => P a := by
  induction p generalizing s with
  | ret a => exact .ret c
  | draw => exact h.elim
  | ask x k ih => exact Fine.bind (p := wish x) (fine_free f u h.1) fun y s' e _ => ih y (e.fair f) (List.Subset.trans u e.seen) (h.2 y) (c y)
theorem fine_any {p : Acts G α} (f : Fair W g sd R s) (h : Only (Free W s.seen) p) : Fine W g sd R i p s fun _ _ => True :=
  .calm f (List.Subset.refl _) h (Rule.leaves_true _)
variable {κ : Ring G}
theorem fine_hash (x : Hashed G) : Fine W g sd R i (wish (.old κ (.hash x))) s fun y s' => (.inl x, y) ∈ s'.seen :=
  fine_wish ⟨.same (List.subset_cons_self ..) rfl rfl, .head _, fun _ => rfl⟩
theorem fine_nonce (u) : Fine W g sd R i (wish (.old κ (.nonce u))) s fun y s' => (.inr (.inl (i, u)), y) ∈ s'.seen :=
  fine_wish ⟨.same (List.subset_cons_self ..) rfl rfl, .head _, fun _ => rfl⟩
theorem fine_cts (c) : Fine W g sd R i (wish (.cts c)) s fun y s' => (.inr (.inr c), y) ∈ s'.seen :=
  fine_wish ⟨.same (List.subset_cons_self ..) rfl rfl, .head _, fun _ => rfl⟩
theorem fine_sends (f : Fair W g sd R s) (u t) (l : List (Party G)) : Fine W g sd R i (l.mapM fun j => (wish (.send u t j) : Acts G Ct)) s fun y _ => y = l.map (cipher W g sd i t u) := by
  induction l generalizing s with
  | nil => exact .ret rfl
  | cons j l ih =>
    rw [List.mapM_cons]
    refine Fine.bind (Q := fun c _ => c = cipher W g sd i t u j) (fine_wish (x := .send u t j) ⟨ext_send .., ?_, fun _ => rfl⟩)
      fun _ _ v e => (ih (v.fair f)).bind fun _ _ _ e' => .ret (by rw [e, e']; rfl)
    exact (congrArg Prod.fst (eval_map ..)).trans ((f.2.2.2.2.send ..).1.trans (by rw [f.2.2.2.1]; rfl))
theorem fine_context (t : Task G) (parts) : Fine W g sd R i (contextOf t parts) s fun y _ => (⟨y, t.committee, target t⟩ : Made) = madeAt g ⟨bare t, parts⟩ := by
  cases t with
  | reshare => exact fine_wish (x := .context ..) ⟨.rfl, rfl, fun _ => rfl⟩
  | _ => exact .ret rfl
theorem fine_admits (t : Task G) (parts) : Fine W g sd R i (admits t κ parts) s fun y s' => y → Hashes s'.seen t parts :=
  Fine.bind (fine_hash _) fun u _ _ a => Fine.bind (fine_hash _) fun v _ e b => .ret fun c => by
    obtain ⟨c₁, c₂⟩ := of_decide_eq_true c
    refine ⟨⟨u, e.seen a, c₁⟩, ?_⟩
    cases t
    exacts [c₂, c₂, ⟨c₂.1, v, b, c₂.2⟩]
theorem fine_close {l v S last m} (f : Fair W g sd R s) (h : Proper W g sd R s.seen ((l, v, i), S, κ)) (inside : i ∈ S) :
    Fine W g sd R i (wish (.old κ (.close l v S last m))) s fun _ s' => s'.Gave l v i := by
  refine fine_wish ?_; simp only [does_close, Bool.false_eq_true, false_and, if_false, true_and]
  have seen : (s.closed W g false i κ l v S m).seen = s.seen := by unfold Mid.closed; split <;> rfl
  refine ⟨?_, ?_, fun A => if_neg (not_not.2 ⟨fun y my e => (f.1 y my).agree (seen ▸ A) h e, inside, h.apart⟩)⟩
  · unfold Mid.closed; split
    · exact .rfl
    · refine ⟨List.Subset.refl _, fun l' v' j u => ?_, fun u => ⟨fun y m => (List.mem_cons.1 m).elim (fun e => by subst e; exact h) (u.1 y), u.2⟩⟩
      unfold Mid.Gave at u ⊢; simp only [List.lookup_cons]; split
      exacts [rfl, u]
  · unfold Mid.closed; split
    · assumption
    · simp [Mid.Gave]
theorem fine_due {v S y} (f : Fair W g sd R s) (h : Proper W g sd R s.seen ((.view, v, i), S, κ)) (u : s.Gave .view v i) :
    Fine W g sd R i (wish (.old κ (.due v S y))) s fun _ _ => True := by
  refine fine_wish ?_; simp only [does_due]
  exact ⟨.rfl, trivial, fun A => by simp [formed_eq f A h u]⟩
theorem fine_expects {v S} (y : Party G → Mark) (f : Fair W g sd R s) (h : Proper W g sd R s.seen ((.view, v, i), S, κ)) (u : s.Gave .view v i) (l : List (Party G))
    (m : ∀ j ∈ l, j ∈ S.erase i) : Fine W g sd R i (l.mapM fun j => (wish (.old κ (.expects v j (y j))) : Acts G Bool)) s fun _ _ => True := by
  induction l generalizing s with
  | nil => exact .ret trivial
  | cons j l ih =>
    rw [List.mapM_cons]
    refine Fine.bind (Q := fun _ _ => True) ?_ fun _ s' e _ => (ih (e.fair f) (h.mono e.seen) (e.gave _ _ _ u) fun j x => m j (.tail _ x)).bind
      fun _ _ _ _ => .ret trivial
    refine fine_wish (x := .old κ (.expects v j (y j))) ?_; simp only [does_expects]
    exact ⟨.rfl, trivial, fun A => by have := m j (.head _); simp only [formed_eq f A h u]; simp [mem_erase.1 this]⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Guard
