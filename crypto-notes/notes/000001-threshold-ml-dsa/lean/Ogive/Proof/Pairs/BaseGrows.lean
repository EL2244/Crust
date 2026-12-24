import Ogive.Proof.Pairs.BaseVals
/-! # Code whose shadow grows by its public calls alone -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
variable {slots : Bool} {Γ : Setting} {α β σ ι : Type}
/-- The points of the public calls in a trace. -/
def pubs (ℓ : Trace slots Γ) : List (Ora slots Γ) := ℓ.filterMap fun | .pub z => some z | _ => none
theorem mem_pubs {ℓ : Trace slots Γ} {z} : z ∈ pubs ℓ ↔ .pub z ∈ ℓ := by
  simp only [pubs, List.mem_filterMap]
  exact ⟨fun ⟨x, m, e⟩ => by cases x <;> cases e; exact m, fun m => ⟨_, m, rfl⟩⟩
theorem pubs_append (ℓ ℓ' : Trace slots Γ) : pubs (ℓ ++ ℓ') = pubs ℓ ++ pubs ℓ' := List.filterMap_append
theorem pubs_map (l : List (Ora slots Γ)) : pubs (l.map .pub) = l := by simp [pubs, List.filterMap_map]
/-- The code draws nothing, its public calls meet W, and its shadow is the first one with the answers of G to these calls. -/
def Grows (ans : Answers slots Γ) (G : Table slots Γ) (W : Ora slots Γ → Prop) (x : Code slots Γ α) : Prop :=
  Still x ∧ ∀ t, (eval ans (x t)).2 = grown G t (pubs (asked ans (x t))) ∧ ∀ z ∈ pubs (asked ans (x t)), W z
namespace Grows
variable {ans : Answers slots Γ} {G : Table slots Γ} {W : Ora slots Γ → Prop} {x y : Code slots Γ α}
theorem pure (a : α) : Grows ans G W (Pure.pure a : Code slots Γ α) := ⟨.pure a, fun t => ⟨(grown_nil t).symm, nofun⟩⟩
theorem bind {f : α → Code slots Γ β} (h : Grows ans G W x) (h' : ∀ a, Grows ans G W (f a)) : Grows ans G W (x >>= f) :=
  ⟨h.1.bind fun a => (h' a).1, fun t => by
    rw [eval_codeBind, asked_codeBind, pubs_append, ((h' _).2 _).1, ← grown_grown, ← (h.2 t).1]
    exact ⟨rfl, fun z m => (List.mem_append.1 m).elim (((h' _).2 _).2 z) ((h.2 t).2 z)⟩⟩
theorem map (j : α → β) (h : Grows ans G W x) : Grows ans G W (j <$> x) := ⟨h.1.map j, fun t => by rw [eval_codeMap, asked_codeMap]; exact h.2 t⟩
theorem get : Grows ans G W (MonadState.get : Code slots Γ _) := ⟨.get, fun t => ⟨(grown_nil t).symm, nofun⟩⟩
theorem op {z : Op slots Γ} (h : ∀ y, z ≠ .pub y := by nofun) : Grows ans G W (Sym.op z) :=
  ⟨.op z, fun t => by
    have e : pubs [z] = [] := by cases z <;> first | rfl | exact (h _ rfl).elim
    rw [asked_op, e]; exact ⟨(grown_nil t).symm, nofun⟩⟩
theorem mark (e : Event slots Γ) : Grows ans G W (Sym.mark e) := op
theorem check (c : Prop) : Grows ans G W (Sym.check c : Code slots Γ _) := op
theorem ite {c : Prop} [Decidable c] (h : Grows ans G W x) (h' : Grows ans G W y) : Grows ans G W (if c then x else y) := by split_ifs <;> assumption
theorem ite' {c : Prop} [Decidable c] (h : c → Grows ans G W x) (h' : ¬ c → Grows ans G W y) : Grows ans G W (if c then x else y) := by
  split_ifs with e; exacts [h e, h' e]
theorem elim {o : Option β} {f : β → Code slots Γ α} (h : Grows ans G W x) (h' : ∀ b, Grows ans G W (f b)) : Grows ans G W (o.elim x f) := by
  cases o; exacts [h, h' _]
theorem forM {l : List ι} {f : ι → Code slots Γ Unit} (h : ∀ i, Grows ans G W (f i)) : Grows ans G W (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons i l ih => exact (h i).bind fun _ => ih
theorem step {x : OptionT (Code slots Γ) α} {f : α → OptionT (Code slots Γ) β} (h : Grows ans G W x.run) (h' : ∀ a, Grows ans G W (f a).run) :
    Grows ans G W (x >>= f).run := by
  have e : (x >>= f).run = x.run >>= fun o => o.elim (Pure.pure none) fun a => (f a).run := by
    show OptionT.bind x f = _
    unfold OptionT.bind OptionT.mk OptionT.run
    congr 1; funext o; cases o <;> rfl
  rw [e]; exact h.bind fun _ => (pure _).elim h'
theorem need {o : Option α} {f : α → OptionT (Code slots Γ) β} (h : ∀ a, o = some a → Grows ans G W (f a).run) :
    Grows ans G W (Ogive.need o >>= f).run := by
  cases o with
  | none => exact pure none
  | some a => rw [need_some]; exact h a rfl
theorem lift (h : Grows ans G W x) : Grows ans G W (OptionT.lift x).run := h.bind fun _ => pure _
theorem orElse {s : σ} {x : OptionT (Code slots Γ) (α × σ)} (h : Grows ans G W x.run) : Grows ans G W (Ogive.orElse s x) := h.map _
theorem run (e : ∀ z, ans (.pub z) = G z) {p : Pairs.Code slots Γ α} (n : NoDraw p) (o : Only W p) : Grows ans G W (Sym.run p) :=
  ⟨.run n, fun t => by rw [eval_run t e, asked_run t e, pubs_map]; exact ⟨rfl, o.asked G⟩⟩
/-- The table is as before at each point off W. -/
theorem table (h : Grows ans G W x) (t) {z} (n : ¬ W (.inr z)) : (eval ans (x t)).2.table z = t.table z := by
  rw [(h.2 t).1, grown_table, if_neg fun m => n ((h.2 t).2 _ m)]
end Grows

/-! ## Real code draws nothing -/
section
variable (pid : Hash) (S : Seats slots Γ) (c : Fin 2)
theorem noDraw_both {x : Fin 4 → Pairs.Code slots Γ α} (h : ∀ j, NoDraw (x j)) : NoDraw (both c x) := noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_link (j) : NoDraw (link pid S j) := noDraw_stream _ _ _ _
theorem noDraw_taken (p x) : NoDraw (taken pid S p x) := noDraw_map _ (noDraw_F _)
theorem noDraw_read (u : Under) (lk) : NoDraw (u.read lk : Pairs.Code slots Γ _) := by cases u <;> exact noDraw_H _
theorem noDraw_coinOf (d) : NoDraw (coinOf pid S d c) :=
  noDraw_bind (noDraw_both _ fun _ => noDraw_bind (noDraw_link _ _ _) fun _ => noDraw_H _) fun _ => noDraw_bind (noDraw_halves _ _ _ _) fun _ => trivial
theorem noDraw_keys (d n b) : NoDraw (keys pid S c d n b) := noDraw_both _ fun _ => noDraw_bind (noDraw_link _ _ _) fun _ => noDraw_H _
theorem noDraw_begin (d) : NoDraw (Pairs.begin pid S c d) :=
  noDraw_bind (noDraw_both _ fun _ => noDraw_stream _ _ _ _) fun _ =>
    noDraw_bind (noDraw_both _ fun _ => noDraw_bind (noDraw_link _ _ _) fun _ => noDraw_H _) fun _ => noDraw_H _
theorem noDraw_tested (A s x e) : NoDraw (tested S A s c x e) := noDraw_bind (noDraw_nonce _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_stream _ _ _ _) fun _ => trivial
theorem noDraw_filled (p x d n w) : NoDraw (filled pid S p x d n w) := noDraw_ite trivial (noDraw_map _ (noDraw_stream _ _ _ _))
end

/-! ## The parts of Flags -/
/-- W holds at the cells of A for a set, and at the link pads that B takes. -/
structure Reach (W : Ora slots Γ → Prop) (S : Seats slots Γ) : Prop extends Wide W where
  pool : ∀ pid c, c ≠ hidden Γ → W (onF (.pool (S.group c) pid))
  link : ∀ pid p, groupOf p = hidden Γ → W (onF (.link (S (mateOf p)) (S p) pid))
theorem reach_askable {S : Seats slots Γ} (h : Seated (.pairs slots) S) : Reach Askable S :=
  ⟨wide_askable, fun _ _ => askable_pool h, fun _ _ => askable_taken h⟩
theorem reach_noCommit (S : Seats slots Γ) : Reach NoCommit S := ⟨wide_noCommit, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
theorem reach_unwritten (S : Seats slots Γ) : Reach Unwritten S := ⟨wide_unwritten, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
namespace Reach
variable {ans : Answers slots Γ} {G : Table slots Γ} {W : Ora slots Γ → Prop} {S : Seats slots Γ} (w : Reach W S) (e : ∀ z, ans (.pub z) = G z)
  (A : Mat) (t : Vec 6 Fq) (rest : Pair) (pid : Hash) (p : Fin 4) (x : Key) (n : ℕ)
theorem seated (i) : Grows ans G W (seated i pid S p) := (Grows.check _).bind fun _ => .mark _
theorem pairOf (u) : Grows ans G W (pairOf pid S u) := Grows.bind .op fun _ => Grows.bind .op fun _ => .pure _
theorem pieceOf (d) : Grows ans G W (pieceOf pid S d) := Grows.bind .op fun _ => Grows.bind .op fun _ => (pairOf pid _).bind fun _ => .pure _
theorem response (y c) : Grows ans G W (response S y c) := (Grows.mark _).bind fun _ => (Grows.mark _).bind fun _ => .op
theorem fillOf (d m) : Grows ans G W (fillOf pid S p x n d m) := .ite (.pure _) (.map _ .op)
include w e
theorem H {z : Point slots Γ} (m : Mild z) : Grows ans G W (run (Ogive.H z)) := .run e (noDraw_H _) (w.toWide.H m)
theorem via (u) : Grows ans G W (via pid S p x u) :=
  .ite' (fun m => .run e (noDraw_bind (noDraw_taken _ _ _ _) fun _ => noDraw_read _ _) (.bind (only_taken (w.link _ _ m)) fun _ => w.toWide.read ..))
    fun _ => Grows.bind .op fun _ => .ite ((Grows.mark _).bind fun _ => .op) .op
theorem tested {c : Fin 2} (m : c ≠ hidden Γ) (s y z) : Grows ans G W (run (tested S A s c y z)) :=
  .run e (noDraw_tested _ _ _ _ _ _) (w.toWide.tested (w.pool _ _ m) ..)
theorem coinOf {c : Fin 2} (m : c ≠ hidden Γ) (d) : Grows ans G W (run (coinOf pid S d c)) := .run e (noDraw_coinOf _ _ _ _) (w.toWide.coinOf (w.pool _ _ m) _)
theorem passed (c y full) : Grows ans G W (passed A rest pid S p x c y full) :=
  .bind (.map _ (w.tested e A (succ_ne _) ..)) fun _ => (Grows.mark _).bind fun _ => (Grows.mark _).bind fun _ =>
    .ite ((pairOf pid _).bind fun _ => .bind (w.H e trivial) fun _ => .bind (w.H e trivial) fun _ => .pure _)
      (.ite (Grows.bind .op fun _ => (pairOf pid _).bind fun _ => .bind (w.H e trivial) fun _ => .pure _)
        ((Grows.pure _).bind fun _ => (pairOf pid _).bind fun _ => .bind (w.H e trivial) fun _ => .pure _))
theorem alive (live l m r) : Grows ans G W (alive A rest pid S p x n live l m r) := by
  induction l generalizing m r with
  | nil => exact .pure _
  | cons y l ih =>
    refine (Grows.check _).bind fun _ => .bind (w.H e trivial) fun _ => (w.via e ..).bind fun _ => ?_
    refine .ite ((response ..).bind fun _ => ?_) ((Grows.pure _).bind fun _ => ?_) <;>
      exact .ite ((w.passed e ..).bind fun _ => ih ..) (.bind (.map _ (w.H e trivial)) fun _ => ih ..)
theorem dead (l m r) : Grows ans G W (dead pid S p x n l m r) := by
  induction l generalizing m r with
  | nil => exact .pure _
  | cons y l ih =>
    exact (Grows.check _).bind fun _ => Grows.bind .op fun _ => (Grows.mark _).bind fun _ => Grows.bind .op fun _ => Grows.bind .op fun _ =>
      Grows.bind .op fun _ => (w.via e ..).bind fun _ => .ite (Grows.bind .op fun _ => ih ..) ((Grows.pure _).bind fun _ => ih ..)
theorem enterB (d₁ node c coin) : Grows ans G W (enterB pid S p x d₁ node c coin).run := by
  unfold Sym.enterB; split
  · exact .step (.lift (pieceOf ..)) fun _ => .step (.pure _) fun _ => .lift <| .bind (w.H e trivial) fun _ => (w.coinOf e pid (succ_ne _) _).bind fun _ =>
      (Grows.mark _).bind fun _ => (Grows.mark _).bind fun _ => Grows.bind .op fun _ => (w.via e ..).bind fun _ =>
      .ite (Grows.bind .op fun _ => Grows.bind .op fun _ => (pairOf pid _).bind fun _ => .bind (w.H e trivial) fun _ => .pure _) (.pure _)
  · exact .pure _
  · exact .pure _
variable {p} (m : groupOf p ≠ hidden Γ)
include m
theorem bodiesA (l k used out c) : Grows ans G W (bodiesA A rest pid S p x n l k used out c) := by
  induction l generalizing k used out c with
  | nil => exact .pure _
  | cons y l ih =>
    have q := w.pool pid _ m
    exact (w.tested e A m ..).bind fun _ => (Grows.mark _).bind fun _ => .bind (w.H e trivial) fun _ => (w.via e ..).bind fun _ =>
      .bind (.run e (noDraw_bind (noDraw_keys _ _ _ _ _ _) fun _ => noDraw_H _) (.bind (w.toWide.keys q ..) fun _ => w.toWide.H trivial)) fun _ =>
      .bind (w.H e trivial) fun _ => .bind (.run e (noDraw_ite (noDraw_bind (noDraw_keys _ _ _ _ _ _) fun _ => noDraw_H _) (noDraw_bind trivial fun _ => noDraw_H _))
        (.ite (fun _ => .bind (w.toWide.keys q ..) fun _ => w.toWide.H trivial) fun _ => .bind (.pure _) fun _ => w.toWide.H trivial)) fun _ => ih ..
theorem enterA (d₁ c coin) : Grows ans G W (enterA pid S p x d₁ c coin).run := by
  unfold Sym.enterA; split
  · exact .step (.lift (w.coinOf e pid m _)) fun _ => .step (.pure _) fun _ => .lift <| .bind (w.H e trivial) fun _ =>
      (Grows.mark _).bind fun _ => (Grows.mark _).bind fun _ => .bind (.run e (noDraw_stream _ _ _ _) (w.toWide.stream (w.pool pid _ m) _)) fun _ =>
      (w.via e ..).bind fun _ => .bind (.run e (noDraw_begin _ _ _ _) (w.toWide.begin (w.pool pid _ m) _)) fun _ => .pure _
  · exact .pure _
  · exact .pure _
end Reach
end Ogive.Pairs.Sym
