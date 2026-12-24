import Nunatak.Engine.Keygen.Proof.Bind.Core
/-! # What a delivery does to an instance and to its note -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}

theorem third_facts : ∀ i c : Party, i ≠ c → third i c ≠ c ∧ third i c ≠ i ∧ third (third i c) c = i := by decide
theorem peer_of : ∀ i w c : Party, i ≠ c → w ≠ c → w ≠ i → w = third i c := by decide
theorem leaves_and {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem leaves_of_ev {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : ∀ a, Ev (fun _ _ => True) p a → P a) :
    Leaves P p := by
  induction p with
  | ret a => exact h a rfl
  | draw l k ih => exact fun b => ih b fun a e => h a ⟨b, e⟩
  | ask x k ih => exact fun b => ih b fun a e => h a ⟨b, trivial, e⟩
theorem leaves_post {P : α → Prop} {p : PProg G κ α} (h : Post P p) : Leaves (fun o => ∀ a, o = some a → P a) p.run :=
  leaves_of_ev fun _ e a ha => h _ a (ha ▸ e :)

variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ)

/-! ## The step -/

/-- Broadcasts as they travel. -/
def plain (i : Party) (out : Outbox G κ) : Sent G κ := Wire.pairUp c i ((out c).map .inl) ((out (third i c)).map .inl)
theorem plain_left {i j : Party} (hi : i ≠ c) (hj : j ≠ i) (out : Outbox G κ) : (plain c i out j).bind Sum.getLeft? = out j := by
  unfold plain Wire.pairUp
  split_ifs with a b
  · subst a; cases out j <;> rfl
  · subst b; cases out (third i c) <;> rfl
  · exact absurd (peer_of i j c hi a hj) b
theorem sends_plain (cs : Party → κ.Coins) (st : PState G κ) (i : Party) (rd : ℕ) {out : Outbox G κ}
    (h : ∀ j, Wire.bodyOf (out j) = none) : sends c C nm Mac F cs st i rd out = pure (plain c i out) := by
  have e (j : Party) : Wire.travel C nm st.sid (out j) = pure ((out j).map .inl) := by
    have := h j
    generalize out j = m at this
    rcases m with _ | _ | _ | _ <;> first | rfl | cases this
  simp only [sends, e, via_pure, pure_bind, plain]
/-- In rounds 0 and 1 a party sends broadcasts and keeps no share. -/
theorem post_early (st : PState G κ) (ib : Outbox G κ) (h : st.stage ≤ 1) :
    Post (fun o => o.2.kept = st.kept ∧ ∀ j, Wire.bodyOf (o.1 j) = none) (st.step (fun _ => none) expandA ib) := by
  unfold PState.step
  split
  · exact Post.bind fun _ => Post.pure ⟨rfl, fun j => by dsimp only; split <;> rfl⟩
  · exact Post.bind fun _ => Post.bind fun _ => Post.bind fun _ => Post.pure ⟨rfl, fun j => by dsimp only; split <;> rfl⟩
  all_goals first | omega | exact Post.fail
/-- What a step gives: a stop, or messages and a state one round later. -/
def Acts (st : PState G κ) (i : Party) (y : Option (Sent G κ) × Option (Outbox G κ × PState G κ)) : Prop :=
  y = (none, none) ∨ ∃ z out st', y = (some z, some (out, st')) ∧ Frame st st' ∧
    (st.stage ≤ 1 → st'.kept = st.kept ∧ z = plain c i out)
theorem act_spec (cs : Party → κ.Coins) (st : PState G κ) (i : Party) (ib : Option (Outbox G κ)) :
    Leaves (Acts c st i) (act c C nm Mac F expandA cs st i ib) := by
  unfold act
  rcases ib with _ | ib
  · exact .inl rfl
  refine leaves_bind (leaves_via (leaves_post (P := fun o => Frame st o.2 ∧
    (st.stage ≤ 1 → o.2.kept = st.kept ∧ ∀ j, Wire.bodyOf (o.1 j) = none)) fun τ o e =>
      ⟨post_step st _ expandA ib τ o e, fun l => post_early expandA st ib l τ o e⟩) _) fun o ho => ?_
  rcases o with _ | ⟨out, st'⟩
  · exact .inl rfl
  obtain ⟨f, e⟩ := ho _ rfl
  by_cases l : st.stage ≤ 1
  · simp only [Option.elim, sends_plain c C nm Mac F cs st' i _ (e l).2]
    exact .inr ⟨_, _, _, rfl, f, fun _ => ⟨(e l).1, rfl⟩⟩
  · exact leaves_map _ (leaves_all (fun z => .inr ⟨z, _, _, rfl, f, fun h => absurd h l⟩) _)
/-- The broadcast of round 0 of party `i` on its draws. -/
def hello (i : Party) (f : Str32) (cs : Party → κ.Coins) : Hello κ :=
  (f, ((List.finRange 3).filter (i < ·)).map fun j => (κ.keygen (cs j)).1)
/-- Its messages of round 0, and its state after them. -/
def zeroth (st : PState G κ) (cs : Party → κ.Coins) : Outbox G κ × PState G κ :=
  (fun j => if j = st.me then none else some (.hello (hello st.me st.fresh cs)),
    { st with stage := 1, heard₀ := update st.heard₀ st.me (some (hello st.me st.fresh cs)) })
theorem act_zero (cs : Party → κ.Coins) {st : PState G κ} (h : st.stage = 0) (i : Party) (ib : Outbox G κ) :
    act c C nm Mac F expandA cs st i (some ib) = pure (some (plain c i (zeroth st cs).1), some (zeroth st cs)) := by
  have keys (l : List Party) : (l.mapM fun j => (kem (.keypair j) : PProg G κ κ.EK)).run.via (ans F cs) =
      pure (some (l.map fun j => (κ.keygen (cs j)).1)) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.mapM_cons, OptionT.run_bind, Option.elimM, via_bind]
      show ((OptionT.run (l.mapM (fun j => (kem (.keypair j) : PProg G κ κ.EK)) >>= fun x => pure (_ :: x))).via _) = _
      rw [OptionT.run_bind, Option.elimM, via_bind, ih]; rfl
  have e : (st.step (fun _ => none) expandA ib).run.via (ans F cs) = pure (some (zeroth st cs)) := by
    rw [PState.step, h]
    show (OptionT.run (st.round₀)).via _ = _
    rw [PState.round₀, OptionT.run_bind, Option.elimM, via_bind, keys]; rfl
  simp only [act, Option.elim, e, pure_bind]
  rw [sends_plain]
  · rfl
  · intro j; dsimp only [zeroth]; split <;> rfl
/-- A party in round 2 stops at an empty input, with no call. -/
theorem act_empty (cs : Party → κ.Coins) {st : PState G κ} (h : st.stage = 2) (i : Party) :
    act c C nm Mac F expandA cs st i (some fun _ => none) = act c C nm Mac F expandA cs st i none := by
  have e : (st.step (fun _ => none) expandA fun _ => none).run = pure none := by
    rw [PState.step, h]
    show OptionT.run (st.round₂ _) = _
    rw [PState.round₂, PState.expect, need, if_neg]
    · rfl
    · intro a
      have n : st.me + 1 ≠ st.me := (by decide : ∀ i : Party, i + 1 ≠ i) _
      simpa [PState.others, n] using a _ n
  simp only [act, Option.elim, e, via_pure]

/-! ## The note -/

variable (s : List (Run G κ Y)) (r : Run G κ Y) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ)) (d : Str64)
  (src : Option ℕ) (o : Option (Sent G κ))
/-- The broadcasts of round 0 as the party hears them. -/
def hears (n : Note κ) : Party → Hello κ := fun j => (if j = i then n.own i else if j = c then helloOf bad else peer).getD default
/-- The digest, if the party forms one. -/
def digestOf (round : ℕ) (n : Note κ) : OProg G κ (Option Str64) :=
  if round = 1 ∧ o.isSome then some <$> dg n.roles (hears c i bad peer n) else pure none
/-- The note after the delivery. -/
def noteAfter (round : ℕ) (ok : Prop) (n : Note κ) (g : Option Str64) : Note κ :=
  if round = 1 then
    { n with peer := update n.peer i peer, heard := update n.heard i (hears c i bad peer n), digest := update n.digest i g }
  else if round = 0 then { n with own := update n.own i (helloOf ((o.bind (· c)).bind Sum.getLeft?)) }
  else if round = 2 ∧ ok then { n with passed := update n.passed i src } else n
theorem mark_eq (u : Keygen.Run G κ Y) : mark c dg s r i bad peer d src o u =
    (fun g => (o.map (·, g), ⟨u, noteAfter c i bad peer src o (r.run.party i).stage (Checks c s r i d src) r.note g⟩)) <$>
      digestOf c dg i bad peer o (r.run.party i).stage r.note := by
  unfold mark digestOf noteAfter
  by_cases h : (r.run.party i).stage = 1
  · simp only [h, if_true, true_and, bind_pure_comp]; split <;> rfl
  · simp only [h, if_false, false_and, map_pure]
/-- The note `n'` keeps what `n` holds. -/
structure Grows (n n' : Note κ) : Prop where
  roles : n'.roles = n.roles
  own : ∀ j h, n.own j = some h → n'.own j = some h
  peer : ∀ j h, n.peer j = some h → n'.peer j = some h
  digest : ∀ j g, n.digest j = some g → n'.digest j = some g ∧ n'.heard j = n.heard j
  passed : ∀ j a, n.passed j = some a → n'.passed j = some a
  opened : ∀ j, n.opened j → n'.opened j
theorem Grows.refl (n : Note κ) : Grows n n :=
  ⟨rfl, fun _ _ => id, fun _ _ => id, fun _ _ h => ⟨h, rfl⟩, fun _ _ => id, fun _ => id⟩
/-- The entries of the rounds that a party has yet to take are empty. -/
def Blank (round : ℕ) (n : Note κ) (j : Party) : Prop :=
  (round = 0 → n.own j = none) ∧ (round ≤ 1 → n.peer j = none ∧ n.digest j = none) ∧ (round ≤ 2 → n.passed j = none)
/-- So for each party that has not stopped. -/
def Tidy (r : Run G κ Y) : Prop := ∀ j, ¬ (r.run.party j).stopped → Blank (r.run.party j).stage r.note j
variable {i}
theorem noteAfter_grows {round : ℕ} {n : Note κ} (h : Blank round n i) (ok : Prop) (g : Option Str64) :
    Grows n (noteAfter c i bad peer src o round ok n g) := by
  have keep {β : Type} {f : Party → Option β} (e : f i = none) (v : Option β) (j : Party) (a : β) (ha : f j = some a) :
      j ≠ i ∧ update f i v j = some a := by
    have : j ≠ i := fun x => by rw [x, e] at ha; cases ha
    exact ⟨this, (update_of_ne this _ _).trans ha⟩
  unfold noteAfter
  split_ifs with a b e
  · have := h.2.1 a.le
    exact { Grows.refl n with
      peer := fun j x hx => (keep this.1 _ j x hx).2
      digest := fun j x hx => ⟨(keep this.2 _ j x hx).2, update_of_ne (keep this.2 none j x hx).1 _ _⟩ }
  · exact { Grows.refl n with own := fun j x hx => (keep (h.1 b) _ j x hx).2 }
  · exact { Grows.refl n with passed := fun j x hx => (keep (h.2.2 e.1.le) _ j x hx).2 }
  · exact .refl n
theorem noteAfter_ne {j : Party} (hj : j ≠ i) (round : ℕ) (ok : Prop) (n : Note κ) (g : Option Str64) :
    let n' := noteAfter c i bad peer src o round ok n g
    n'.own j = n.own j ∧ n'.peer j = n.peer j ∧ n'.heard j = n.heard j ∧ n'.digest j = n.digest j ∧ n'.passed j = n.passed j := by
  unfold noteAfter
  split_ifs <;> simp [hj]
theorem noteAfter_blank {round : ℕ} {n : Note κ} (h : Blank round n i) (ok : Prop) (g : Option Str64) :
    Blank (round + 1) (noteAfter c i bad peer src o round ok n g) i := by
  unfold noteAfter
  refine ⟨fun e => by omega, fun e => ?_, fun e => ?_⟩
  · rw [if_neg (by omega), if_pos (by omega)]; exact h.2.1 (by omega)
  · split_ifs with a b e'
    any_goals exact h.2.2 (by omega)
    omega
/-- In the run `u` party `i` has stopped or is one round further than in `r`, and the others are as there. -/
def Moved (r u : Keygen.Run G κ Y) (i : Party) : Prop :=
  ((u.party i).stopped ∨ (u.party i).stage = (r.party i).stage + 1) ∧ ∀ j ≠ i, u.party j = r.party j
theorem moved_after (r : Keygen.Run G κ Y) (i : Party) (m : ℕ) {o : Option (Outbox G κ × PState G κ)}
    (h : ∀ x, o = some x → x.2.stage = (r.party i).stage + 1) : Moved r (r.after i m o) i := by
  rcases o with _ | ⟨out, st⟩
  · exact ⟨.inl (by simp [Run.after, PState.stop]), fun j hj => update_of_ne hj _ _⟩
  · exact ⟨.inr (by simpa only [Run.after, update_self] using h _ rfl), fun j hj => update_of_ne hj _ _⟩
variable {r} in
theorem Tidy.next (t : Tidy r) (live : ¬ (r.run.party i).done) {u : Keygen.Run G κ Y} (m : Moved r.run u i) (ok : Prop)
    (g : Option Str64) : Tidy ⟨u, noteAfter c i bad peer src o (r.run.party i).stage ok r.note g⟩ := by
  intro j hj
  by_cases e : j = i
  · subst e
    rw [m.1.resolve_left hj]
    exact noteAfter_blank c bad peer src o (t j fun x => live (.inl x)) ok g
  · obtain ⟨a, b, -, x, y⟩ := noteAfter_ne c bad peer src o e (r.run.party i).stage ok r.note g
    dsimp only at hj ⊢
    rw [m.2 j e] at hj ⊢
    unfold Blank
    rw [a, b, x, y]
    exact t j hj
end Nunatak.Engine.Keygen.Bind
