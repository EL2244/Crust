import Refine.Nunatak.Proof.Whole.Stays
/-! # The programs of signing ask online alone, and spend nonces but add none -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 B64 PairKey hiddenKey RState RandState Seed Part toCap toCount verifierPiece
  Body View RAsk Bad Hook records)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Sim Listed Alive)
open nunatak (Abort)
open Refine.Nunatak.Code (relayStep Step)

variable {α β : Type}
/-- Each unspent nonce of n' is an unspent nonce of n. -/
def Wanes (n n' : Note) : Prop :=
  ∀ m' ∈ n'.nonces, m'.spent = false → ∃ m ∈ n.nonces, m.id = m'.id ∧ m.roles = m'.roles ∧ m.spent = false
theorem Wanes.refl (n : Note) : Wanes n n := fun m h e => ⟨m, h, rfl, rfl, e⟩
theorem Wanes.trans {a b c : Note} (h : Wanes a b) (h' : Wanes b c) : Wanes a c := fun m hm e =>
  let ⟨_, x, i, r, s⟩ := h' m hm e
  let ⟨y, z, i', r', s'⟩ := h _ x s
  ⟨y, z, i'.trans i, r'.trans r, s'⟩
theorem wanes_map {n n' : Note} {f : NonceNote → NonceNote} (e : ∀ m' ∈ n'.nonces, ∃ m ∈ n.nonces, m' = m ∨ m' = f m)
    (hf : ∀ m, (f m).id = m.id ∧ (f m).roles = m.roles ∧ ((f m).spent = false → m.spent = false)) : Wanes n n' := by
  intro m' hm s
  obtain ⟨m, h, rfl | rfl⟩ := e m' hm
  exacts [⟨_, h, rfl, rfl, s⟩, ⟨m, h, (hf m).1.symm, (hf m).2.1.symm, (hf m).2.2 s⟩]
theorem wanes_forget (n : Note) : Wanes n n.forget := by
  intro m h e
  refine ⟨m, ?_, rfl, rfl, e⟩
  unfold Note.forget at h
  split at h
  exacts [h, List.mem_of_mem_filter h]
theorem wanes_dropPlan (plan) (n : Note) : Wanes n (dropPlan plan n) := by
  intro m h e
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  refine ⟨a, ha, ?_⟩
  split at e
  · cases e
  · rename_i d; simp only [d, if_false]; exact ⟨trivial, trivial, e⟩
/-- The program asks online alone, and its results meet P. -/
def Onl (P : α → Prop) : Below α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Onl P (k b)
  | .ask x k => OnlineAsk x ∧ ∀ r, Onl P (k r)
theorem Onl.bind {P : α → Prop} {Q : β → Prop} {p : Below α} {f : α → Below β} (h : Onl P p) (hf : ∀ a, P a → Onl Q (f a)) :
    Onl Q (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Onl.split {P : α → Prop} {p : Below α} (h : Onl P p) : Online p ∧ Leaves P p := by
  induction p with
  | ret a => exact ⟨trivial, h⟩
  | draw l k ih => exact ⟨fun b => (ih b (h b)).1, fun b => (ih b (h b)).2⟩
  | ask x k ih => exact ⟨⟨h.1, fun r => (ih r (h.2 r)).1⟩, fun r => (ih r (h.2 r)).2⟩
def Since (N₀ N : Notes) : Prop := ∀ q, Wanes (N₀.party q) (N.party q)
def Calm (prog : Run α) : Prop := ∀ N₀ N, Since N₀ N → Onl (fun r => Since N₀ r.2) (prog.run.run N)
theorem Calm.bind {x : Run α} {f : α → Run β} (h : Calm x) (hf : ∀ a, Calm (f a)) : Calm (x >>= f) := fun N₀ N i => by
  rw [ex_bind]
  refine (h N₀ N i).bind fun r j => ?_
  rcases r with ⟨_ | a, N'⟩
  exacts [j, hf a N₀ N' j]
theorem Calm.tryCatch {x : Run α} {f : Abort → Run α} (h : Calm x) (hf : ∀ e, Calm (f e)) : Calm (tryCatch x f) := fun N₀ N i => by
  show Onl _ (x.run.run N >>= _)
  refine (h N₀ N i).bind fun r j => ?_
  rcases r with ⟨e | a, N'⟩
  exacts [hf e N₀ N' j, j]
theorem Calm.mapM {f : α → Run β} (h : ∀ a, Calm (f a)) (l : List α) : Calm (l.mapM f) := by
  induction l with
  | nil => exact fun _ _ i => i
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ _ _ i => i
theorem Calm.forM {f : α → Run PUnit} (h : ∀ a, Calm (f a)) (l : List α) : Calm (l.forM f) := by
  induction l with
  | nil => exact fun _ _ i => i
  | cons a l ih => exact (h a).bind fun _ => ih
theorem calm_ask {x : Protocol.Ask etaMac} (h : OnlineAsk (.inr x)) : Calm (Wire.ask x) := fun _ _ i => ⟨h, fun _ => i⟩
variable (mac : Mac) (c : Corruption) (p : Party)
theorem calm_change {f : Note → Note} (h : ∀ n, Wanes n (f n)) : Calm (change p f) := fun N₀ N i q => by
  show Wanes _ (update N.party p (f (N.party p)) q)
  by_cases e : q = p
  · subst e; rw [update_self]; exact (i q).trans (h _)
  · rw [update_of_ne e]; exact i q
theorem calm_pure (a : α) : Calm (pure a) := fun _ _ i => i
theorem calm_throw (e : Abort) : Calm (throw e : Run α) := fun _ _ i => i
theorem calm_me : Calm (me p) := fun _ _ i => i
theorem calm_index (t) : Calm (Wire.index p t) := fun _ _ i => i
theorem calm_tagOf (t s d) : Calm (tagOf mac p t s d) := fun _ _ i => i
theorem calm_send (t s l b) : Calm (send mac p t s l b) := fun _ _ i => i
theorem calm_released (k) : Calm (released p k) := fun _ _ i => i
theorem calm_keep {f : Note → Note} (h : ∀ n, (f n).nonces = n.nonces := by exact fun _ => rfl) : Calm (change p f) :=
  calm_change p fun n m hm e => ⟨m, h n ▸ hm, rfl, rfl, e⟩
theorem calm_inSession (f) : Calm (inSession p f) := calm_keep p
theorem calm_mark (t) {f : NonceNote → NonceNote}
    (hf : ∀ m, (f m).id = m.id ∧ (f m).roles = m.roles ∧ ((f m).spent = false → m.spent = false)) : Calm (mark p t f) :=
  calm_change p fun n => wanes_map (f := f) (fun m hm => by
    obtain ⟨j, e⟩ := List.getElem?_of_mem hm
    rw [List.getElem?_modify] at e
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨a, List.mem_of_getElem? ha, by split; exacts [.inr rfl, .inl rfl]⟩) hf
theorem calm_idle (t b) : Calm (mark p t ({ · with busy := b })) := calm_mark p t fun _ => ⟨rfl, rfl, id⟩
theorem calm_drop (t) : Calm (dropNonce p t) := calm_mark p t fun _ => ⟨rfl, rfl, nofun⟩
theorem calm_fail (t e) : Calm (fail p t e : Run α) := (calm_drop p t).bind fun _ _ _ i => i
theorem calm_dropStage (s) : Calm (dropStage p s) := by cases s <;> first | exact calm_drop p _ | exact fun _ _ i => i
theorem calm_use (t) : Calm (use p t) := Calm.bind (by exact calm_keep p) fun _ => calm_idle p t true
theorem calm_end : Calm (endSession p) := (calm_me p).bind fun _ => (Calm.forM (calm_dropStage p) _).bind fun _ =>
  Calm.bind (by exact calm_keep p) fun _ => calm_ask (x := .abandon p) trivial
theorem calm_check {stop : Abort → Run Unit} (hs : ∀ e, Calm (stop e)) (t s len l x) : Calm (check mac c p stop t s len l x) := by
  intro N₀ N i
  have w (a b d : Prop) [Decidable a] [Decidable b] [Decidable d] : Onl (fun r => Since N₀ r.2) ((if a then stop .Malformed else
      if b then stop .Mac else if d then set { N with forged := true } else pure () : Run Unit).run.run N) := by
    split_ifs
    exacts [hs _ N₀ N i, hs _ N₀ N i, i, i]
  exact w _ _ _
theorem calm_receive (t s len l x) : Calm (receive mac c p t s len l x) := calm_check mac c p (calm_fail p t) t s len l x
theorem calm_takeStep (pos) : Calm (takeStep p pos) :=
  Calm.bind (fun _ _ i => i) fun _ => by split; exacts [fun _ _ i => i, (calm_inSession p _).bind fun _ _ _ i => i]
theorem calm_orEnd {x : Run α} (h : Calm x) : Calm (orEnd p x) := h.tryCatch fun _ => (calm_end p).bind fun _ _ _ i => i
theorem calm_forget {x : Run α} (h : Calm x) : Calm (thenForget p x) :=
  (h.tryCatch fun e => (calm_change p wanes_forget).bind fun _ => calm_throw e).bind fun a =>
    (calm_change p wanes_forget).bind fun _ => calm_pure a
theorem calm_find (id) : Calm (findAttempt p id) := Calm.bind (fun _ _ i => i) fun _ => by split <;> exact fun _ _ i => i
theorem calm_release (k) : Calm (release p k) := (calm_inSession p _).bind fun _ _ _ i => i
theorem calm_startOne (msg t) : Calm (startOne mac p msg t) := by
  unfold startOne
  repeat' first
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | with_reducible exact calm_use _ _ | with_reducible exact calm_index _ _ | with_reducible exact calm_fail _ _ _
    | with_reducible exact calm_send _ _ _ _ _ _ | with_reducible exact calm_inSession _ _
    | ((with_reducible refine calm_ask ?_); exact trivial)
    | ((with_reducible refine calm_keep _ fun _ => ?_); rfl) | with_reducible refine Calm.bind ?_ fun _ => ?_ | split
    | dsimp only
theorem calm_startSet  : Calm (startSet mac p) := by
  unfold startSet
  repeat' first
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | exact Calm.mapM (calm_startOne _ _ _) _ | with_reducible refine Calm.bind ?_ fun _ => ?_ | split | dsimp only
theorem calm_sign (roles ctx msg width) : Calm (Wire.sign mac p roles ctx msg width) := by
  unfold Wire.sign
  repeat' first
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | with_reducible exact calm_end _ | with_reducible exact calm_startSet _ _
    | ((with_reducible refine calm_keep _ fun _ => ?_); rfl) | with_reducible refine Calm.bind ?_ fun _ => ?_ | split
    | dsimp only
theorem calm_open (pos t log x) : Calm (openItem mac c p pos t log x) := by
  unfold openItem
  repeat' first
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | with_reducible exact calm_index _ _ | with_reducible exact calm_fail _ _ _ | with_reducible exact calm_send _ _ _ _ _ _
    | with_reducible exact calm_inSession _ _ | with_reducible exact calm_receive _ _ _ _ _ _ _ _
    | with_reducible exact calm_idle _ _ _
    | with_reducible exact calm_tagOf _ _ _ _ _ | with_reducible exact calm_drop _ _
    | ((with_reducible refine calm_ask ?_); exact trivial)
    | with_reducible refine Calm.bind ?_ fun _ => ?_ | split | dsimp only
theorem Calm.ite {a : Prop} [Decidable a] {x y : Run α} (hx : Calm x) (hy : Calm y) : Calm (if a then x else y) := by
  split <;> assumption
theorem calm_finish (t log hi x) : Calm (finishItem mac c p t log hi x) := by
  unfold finishItem
  repeat' first
    | with_reducible refine Calm.bind ?_ fun _ => ?_ | with_reducible refine Calm.ite ?_ ?_ | split
    | ((with_reducible refine calm_ask ?_); exact trivial)
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | with_reducible exact calm_index _ _ | with_reducible exact calm_fail _ _ _
    | with_reducible exact calm_receive _ _ _ _ _ _ _ _
    | dsimp only
theorem calm_item (i) : Calm (signingItem mac c p i) := by
  unfold signingItem
  repeat' first
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | with_reducible exact calm_index _ _ | with_reducible exact calm_open _ _ _ _ _ _ _
    | with_reducible exact calm_finish _ _ _ _ _ _ _
    | with_reducible exact calm_takeStep _ _ | with_reducible exact calm_receive _ _ _ _ _ _ _ _
    | with_reducible exact calm_dropStage _ _
    | ((with_reducible refine calm_ask ?_); exact trivial) | with_reducible refine Calm.bind ?_ fun _ => ?_ | split | dsimp only
theorem calm_signing (reply) : Calm (Wire.signing mac c p reply) := by
  unfold Wire.signing
  repeat' first
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | with_reducible exact calm_startSet _ _ | with_reducible exact calm_end _ | with_reducible refine calm_forget _ ?_
    | with_reducible refine calm_orEnd _ ?_ | with_reducible exact Calm.mapM (calm_item _ _ _) _
    | with_reducible refine Calm.bind ?_ fun _ => ?_ | split | dsimp only
theorem calm_answer (k i) : Calm (answerItem mac c p k i) := by
  unfold answerItem
  repeat' first
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | with_reducible exact calm_released _ _ | with_reducible exact calm_find _ _ | with_reducible exact calm_inSession _ _
    | with_reducible exact calm_use _ _ | with_reducible exact calm_index _ _ | with_reducible exact calm_fail _ _ _
    | with_reducible exact calm_send _ _ _ _ _ _ | ((with_reducible refine calm_ask ?_); exact trivial)
    | with_reducible exact calm_check _ _ _ calm_throw _ _ _ _ _ | with_reducible refine Calm.bind ?_ fun _ => ?_ | split
    | dsimp only
theorem calm_cosignItem (k i) : Calm (cosignItem mac c p k i) := by
  unfold cosignItem
  repeat' first
    | with_reducible refine Calm.bind ?_ fun _ => ?_ | with_reducible refine Calm.ite ?_ ?_ | split
    | ((with_reducible refine calm_ask ?_); exact trivial)
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | with_reducible exact calm_answer _ _ _ _ _ | with_reducible exact calm_takeStep _ _
    | with_reducible exact calm_receive _ _ _ _ _ _ _ _
    | with_reducible exact calm_idle _ _ _ | with_reducible exact calm_index _ _ | with_reducible exact calm_fail _ _ _
    | with_reducible exact calm_drop _ _ | with_reducible exact calm_released _ _ | with_reducible exact calm_release _ _
    | with_reducible exact calm_tagOf _ _ _ _ _ | with_reducible exact calm_send _ _ _ _ _ _
    | with_reducible exact calm_dropStage _ _
    | dsimp only
theorem calm_frame (k own msg roles x) : Calm (cosignFrame mac c p k own msg roles x) := by
  unfold cosignFrame
  repeat' first
    | with_reducible exact calm_pure _ | with_reducible exact calm_throw _ | with_reducible exact calm_me _
    | with_reducible exact calm_end _ | with_reducible exact calm_find _ _ | with_reducible refine calm_orEnd _ ?_
    | ((with_reducible refine calm_keep _ fun _ => ?_); rfl) | with_reducible exact Calm.mapM (calm_cosignItem _ _ _ _) _
    | with_reducible exact calm_check _ _ _ calm_throw _ _ _ _ _
    | (show Calm (Option.elim (readItems true x) _ _); cases readItems true x <;> exact fun _ _ i => i)
    | with_reducible refine Calm.bind ?_ fun _ => ?_ | split
    | dsimp only
theorem calm_abandon : Calm (Wire.abandon p) := (calm_end p).bind fun _ => calm_change p fun n => by
  refine .trans (b := { (n.working.bind (·.drops)).elim id dropPlan n with working := none }) ?_ (wanes_forget _)
  cases n.working.bind (·.drops)
  exacts [.refl n, wanes_dropPlan _ n]
theorem calm_discard (roles) : Calm (Wire.discard p roles) := by
  have rest : Calm (do
      change p fun n => if ∃ w ∈ n.working, w.roles = roles then
        { (n.working.bind (·.drops)).elim id dropPlan n with working := none } else n
      change p fun n => Note.forget { n with
        nonces := n.nonces.map fun m => if m.roles = roles then { m with spent := true } else m } : Run Unit) := by
    refine (calm_change p fun n => ?_).bind fun _ => calm_change p fun n => ?_
    · split
      · cases n.working.bind (·.drops)
        exacts [.refl n, wanes_dropPlan _ n]
      · exact .refl n
    refine .trans (b := { n with nonces := n.nonces.map fun m => if m.roles = roles then { m with spent := true } else m }) ?_
      (wanes_forget _)
    intro m h e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    refine ⟨a, ha, ?_⟩
    split at e
    · cases e
    · rename_i d; simp only [d, if_false]; exact ⟨trivial, trivial, e⟩
  refine (calm_me p).bind fun n => ?_
  split
  exacts [(calm_end p).bind fun _ => rest, rest]
theorem calm_step (rho) (m : Step) (N : Notes) : Onl (fun r => Since N r.2) (relayStep mac c rho m N) := by
  have i : Since N N := fun q => .refl _
  have play' {γ : Type} (p) {prog : Run γ} (h : Calm prog) : Onl (fun r => Since N r.2) (Code.play c rho p N prog) := by
    unfold Code.play; split
    · rw [← bind_pure_comp]; exact (h N N i).bind fun _ x => x
    · exact i
  cases m <;> simp only [relayStep]
  · split; exacts [i, play' _ (calm_sign _ _ _ _ _ _)]
  · split; exacts [i, play' _ (calm_signing _ _ _ _)]
  · split
    · exact i
    · refine play' _ ?_
      split <;> exact fun _ _ i => i
  · split
    · exact i
    · split; exacts [i, play' _ (calm_forget _ (calm_frame _ _ _ _ _ _ _ _))]
  · exact play' _ (calm_abandon _)
  · exact play' _ (calm_discard _ _)

end Refine.Nunatak.Whole
