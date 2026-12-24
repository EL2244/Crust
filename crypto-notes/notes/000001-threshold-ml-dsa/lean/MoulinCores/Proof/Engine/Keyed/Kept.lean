import MoulinCores.Proof.Engine.Keyed.Plan
import MoulinCores.Proof.Engine.Keyed.Tracks
import MoulinCores.Proof.Engine.Keyed.Views
import MoulinCores.Proof.Engine.Keyed.Memory

/-! # Second kind on keys: the invariant of the memories and the functionality -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire (Label look)
open Run.Frame Frame.Supply Enters AfterMessage Follow
open Run.Swap (hosting barePorts)
open Stack (move Firm)
open SeedEngine.Keyed.Proof (Ends.map' Ends.map Ends.triv Ends.and)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} {X : F.Rules C C'} (L : Later K) {B : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) {Z : K.setup.Simulator B RB} (w : K.Lots Z) (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key)

/-! ## Paths of code above the functionality -/
section Walks
variable {α β : Type} {Φ Φ' : α → Below X → Prop} {Ψ : β → Below X → Prop} {f : Below X}
theorem Walk.bind {x : F.Code (F.setting C C').Both (Both.Ans _) α} {g : α → F.Code (F.setting C C').Both (Both.Ans _) β} (h : Walk X Φ x f)
    (k : ∀ a f', Φ a f' → Walk X Ψ (g a) f') : Walk X Ψ (x >>= g) f := by
  induction x generalizing f with
  | ret a => exact k a f h
  | draw l c ih => exact fun b hb => ih b (h b hb)
  | ask z c ih =>
    rcases z with (z | z) | z
    exacts [fun r hr => ih r.1 (h r hr), fun r => ih r (h r), fun r => ih r (h r)]
theorem Walk.map {x : F.Code (F.setting C C').Both (Both.Ans _) α} {g : α → β} (h : Walk X Φ x f) (k : ∀ a f', Φ a f' → Ψ (g a) f') : Walk X Ψ (g <$> x) f :=
  h.bind k
theorem walk_port {x : Prog (F.setting C C').Both (Both.Ans _) α} (h : ∀ r ∈ (lawWith (entered X) x f).support, Φ r.1 r.2) : Walk X Φ (port x) f := by
  induction x generalizing f with
  | ret a => exact h (a, f) (mem_lawWith_pure.2 rfl)
  | draw l c ih => exact fun b hb => ih b fun r hr => h r ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩)
  | ask z c ih => exact fun y hy => ih y.1 fun r hr => h r ((PMF.mem_support_bind_iff _ _ _).2 ⟨y, hy, hr⟩)
theorem walk_call {c} {Φ : Both.Ans (F.setting C C') c → Below X → Prop} (h : ∀ r ∈ (entered X c f).support, Φ r.1 r.2) : Walk X Φ (port (call c)) f :=
  walk_port (by rwa [lawWith_call])
end Walks

variable (X) in
/-- The invariant. -/
structure Bond (u : St Z) (f : Below X) : Prop where
  tied : ∃ b, Tied X u.1.toFront u.1.results u.2.2.toTrack f b
  owned : Client.Owned C u.1.toFront
  passed : ∀ j n, u.1.desk.book.status j n = .passed ↔ u.1.results j n ≠ none
  views : Views u.1.desk.book u.2.2.view
  firm : Firm u.2.1
  keyed : ∀ j ∈ u.2.2.keyed, Stack.Admitted u.2.1 j
/-- What a move that is no step after the message gives. -/
def After (u u' : St Z) (f' : Below X) : Prop := Bond X u' f' ∧ Stays Z u u' ∧ u'.1.desk.marks = u.1.desk.marks
@[reducible] def someDraws : Draws where
  law _ _ := .pure 0
  tau _ := 0
  move := MoulinCores.Wire.moveWith fun _ => .pure 0
  hash _ _ _ _ _ _ := rfl
  other C C' N key x a b s h := by
    rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
    cases x <;> first | rfl | exact h.elim
  enter _ _ _ _ _ _ _ _ _ _ _ := rfl
attribute [local instance] someDraws

variable (X) in
theorem barring_quiet (z : K.Post B) (m : K.Memory Z) : (((K.barring B RB L.own).pass z).serve (K.stack X opens Z w) m).Calls Stack.isUser 0 := by
  have cases : (∃ a, (K.barring B RB L.own).pass z = pure a) ∨ (K.barring B RB L.own).pass z = call z.port := by
    cases z
    case stream j a x => exact (Classical.em (x ∈ L.own)).imp (fun e => ⟨none, if_pos e⟩) fun e => if_neg e
    all_goals exact .inr rfl
  rcases cases with ⟨a, e⟩ | e <;> rw [e]
  · trivial
  · rw [serve_call]; with_reducible exact Stack.post_user K X opens Z w z m

variable {L w} {u : St Z} {f f' : Below X}
theorem Bond.named (h : Bond X u f) {m'} (s : Stack.Step u.2.1 m') (e : u.2.2.keyed.Nonempty) : m'.1.2.2 = u.2.1.1.2.2 :=
  let ⟨j, hj⟩ := e; s.2 (h.firm j (h.keyed j hj))
/-- A move that keeps results, passes, phases, marks and views. -/
theorem Bond.after (h : Bond X u f) {s' : F.Home C C'} {m' t'} (tied : ∃ b, Tied X s'.toFront u.1.results t' f' b) (owned : Client.Owned C s'.toFront)
    (results : s'.results = u.1.results) (passed : ∀ j n, s'.desk.book.status j n = .passed ↔ u.1.desk.book.status j n = .passed)
    (phase : s'.desk.book.phase = u.1.desk.book.phase) (marks : s'.desk.marks = u.1.desk.marks)
    (orders : ∀ (n : ℕ) o, u.1.orders[n]? = some o → s'.orders[n]? = some o) (m : Firm m' ∧ Stack.Step u.2.1 m') :
    After u (s', m', { u.2.2 with toTrack := t' }) f' := by
  obtain ⟨b, k⟩ := tied
  obtain ⟨_, k₀⟩ := h.tied
  exact ⟨⟨⟨b, results.symm ▸ k⟩, owned, fun j n => (passed j n).trans (results.symm ▸ h.passed j n), fun j a s v z => h.views j a s v (phase ▸ z), m.1,
    fun j hj => m.2.1 j (h.keyed j hj)⟩, ⟨fun _ _ _ z => results.symm ▸ z, subset_rfl, h.named m.2, fun n o z => k.orders ▸ orders n o (k₀.orders ▸ z)⟩, marks⟩
theorem Bond.still (h : Bond X u f) (tied : ∃ b, Tied X u.1.toFront u.1.results u.2.2.toTrack f' b) : After u u f' :=
  h.after tied h.owned rfl (fun _ _ => .rfl) rfl rfl (fun _ _ z => z) ⟨h.firm, .refl _⟩
/-- Code of the adversary, with no call of an honest party. -/
theorem walk_quiet {β : Type} {x : Prog (F.setting C C').Both (Both.Ans _) β} (hx : x.Calls Stack.isUser 0) {P : β → Prop} (hP : Leaves P x) {s res t b}
    (k : Tied X s res t f b) (h : F.Home C C') : Walk X (fun r f' => r.2 = h ∧ P r.1.1 ∧ Tied X s res r.1.2 f' b)
      ((x.serve (fun c t => (fun a => (a, Track.see t c a)) <$> moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x)))
        (fun c => move (.inr (.engine c))) c) t).serve (hosting ν N (barePorts F C C') key) h) f := by
  rw [serve_tracked (e := fun c => port (call c)) (fun c h => by rw [serve_call]; rfl) hx]
  refine Walk.map (Φ := fun r f' => P r.1 ∧ Tied X s res r.2 f' b) (walk_port fun r hr => ⟨?_, (k.tracked hx r hr).1⟩) fun _ _ z => ⟨rfl, z⟩
  exact lawWith_leaves (Stack.leaves_fst _ hP t) f r hr

theorem after_key (h : Bond X u f) (a b) : Walk X (fun r f' => After u (r.2, u.2) f') (turnWith ν N (barePorts F C C') key (.key a b) u.1) f := by
  simp only [turnWith, Frame.turn]
  split
  · exact h.still h.tied
  have done {f'} (k) (t : ∃ b, Tied X u.1.toFront u.1.results u.2.2.toTrack f' b) :
      After u ({ u.1 with toFront := { u.1.book { u.1.desk.book with key := k, keyed := True } with named := a } }, u.2) f' :=
    h.after (t.imp fun _ t => t.same rfl rfl rfl rfl rfl) (h.owned.same rfl rfl rfl rfl rfl rfl) rfl (fun _ _ => .rfl) rfl rfl (fun _ _ z => z) ⟨h.firm, .refl _⟩
  split
  swap
  · exact done _ h.tied
  refine Walk.bind (Φ := fun _ f' => ∃ b, Tied X u.1.toFront u.1.results u.2.2.toTrack f' b) ?_ fun _ _ t => done _ t
  have t := h.tied
  generalize (univ : Finset (F.Position × Frame.Entry)).toList = l
  clear h done
  induction l generalizing f with
  | nil => exact t
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]
    exact Walk.bind (walk_call fun r hr => t.imp fun _ t => t.entered (c := .inl (.store ..)) trivial hr) fun _ _ t => ih t
theorem after_fail (h : Bond X u f) (j m) : Walk X (fun r f' => After u (r.2, u.2) f') (turnWith ν N (barePorts F C C') key (.fail j m) u.1) f := by
  show After u ((u.1.runs j m).elim u.1 _, u.2) f
  rcases u.1.runs j m with _ | n
  · exact h.still h.tied
  have o := h.owned.fail (N := N) n j
  dsimp only [Option.elim]
  rcases Client.local_fail (N := N) (C := C) u.1.toFront n j with e | ⟨hs, e⟩ <;> rw [e] at o ⊢
  · exact h.still h.tied
  refine h.after (h.tied.imp fun _ t => t.same rfl rfl rfl rfl rfl) o rfl (fun l k => ?_) rfl rfl (fun _ _ z => z) ⟨h.firm, .refl _⟩
  refine Iff.trans (iff_of_eq (congrArg (· = Status.passed) (Client.status_set ..))) ?_
  split_ifs with z
  · obtain ⟨rfl, rfl⟩ := z; simp [hs]
  · rfl
/-- The notes after a signer has taken a pass, or not. -/
def collected (u : Side Z) (j : p.Party) (m : ℕ) (ok : Prop) : Side Z := if ok then (u.1, { u.2 with toTrack := u.2.pass j m }) else u
theorem after_collect (h : Bond X u f) (j m) : Walk X (fun r f' => After u (r.2, collected u.2 j m r.1) f')
    (turnWith ν N (barePorts F C C') key (.collect j m) u.1) f := by
  have no : After u (u.1, collected u.2 j m False) f := by rw [collected, if_neg id]; exact h.still h.tied
  simp only [turnWith, Frame.turn]
  split
  swap
  · exact no
  rename_i n r e
  obtain ⟨n', hm, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨r', hr, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  split
  swap
  · exact no
  rename_i hs
  refine Walk.bind (walk_call (Φ := fun o f' => f' = f ∧ ∀ out, o = some out → f.1.stand j m = .passed out) fun r hr => ?_) ?_
  · exact result_eq (entered_call (c := .inl (.result j m)) (by rintro _ _ _ _ ⟨⟩) f ▸ hr)
  rintro (_ | o) f' ⟨e, ho⟩ <;> subst f'
  · exact no
  show After u (_, collected u.2 j m True) _
  rw [collected, if_pos trivial]
  obtain ⟨b, t⟩ := h.tied
  have st (l k) : (u.1.pass j n r o.digest).desk.book.status l k = if l = j ∧ k = n then .passed else u.1.desk.book.status l k := Client.status_set ..
  have res (l k) : update u.1.results j (update (u.1.results j) n (some o)) l k = if l = j ∧ k = n then some o else u.1.results l k :=
    put_apply (G := F.setting C C') ..
  have t' := t.pass (r := r) (ho o rfl) hm
  refine ⟨⟨⟨b, t'⟩, h.owned.pass _ hr hs, fun l k => ?_, fun l a s v z => ?_, h.firm, h.keyed⟩,
    ⟨fun l k o' z => (res l k).trans ((if_neg ?_).trans z), subset_rfl, fun _ => rfl, fun k x z => t'.orders ▸ (t.orders ▸ z : u.1.orders[k]? = some x)⟩, rfl⟩
  · refine Iff.trans (iff_of_eq (congrArg (· = Status.passed) (st l k))) (Iff.trans ?_ (iff_of_eq (congrArg (· ≠ none) (res l k).symm)))
    split_ifs
    exacts [by simp, h.passed l k]
  · by_cases y : l = j
    · subst y
      simp only [Front.pass, Front.book, Book.pass, update_self] at z
      split_ifs at z
      exacts [by cases z; rfl, h.views _ _ _ _ z]
    · exact h.views l a s v (by simpa only [Front.pass, Front.book, Book.pass, update_of_ne y] using z)
  · rintro ⟨rfl, rfl⟩
    cases hs.symm.trans ((h.passed _ _).2 (by simp [z]))
theorem join_book {s s' : F.Front} {j o} (e : s.join N C j o = some s') :
    (∀ l n, s'.desk.book.status l n = .passed ↔ s.desk.book.status l n = .passed) ∧ s'.desk.book.phase = s.desk.book.phase ∧ s'.desk.marks = s.desk.marks := by
  simp only [Front.join] at e
  split_ifs at e with z
  cases e
  obtain ⟨r, -, -, hs, -, e⟩ := Client.local_join _ _ j z.1
  have l : (s.list o).desk.book.status = s.desk.book.status ∧ (s.list o).desk.book.phase = s.desk.book.phase ∧ (s.list o).desk.marks = s.desk.marks := by
    unfold Front.list; split <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun l' n => ?_, (congrArg (·.phase) e).trans l.2.1, l.2.2⟩
  refine Iff.trans (iff_of_eq (congrArg (· = Status.passed) ((congrArg (·.status l' n) e).trans (Client.status_set ..)))) ?_
  split_ifs with y
  · obtain ⟨rfl, rfl⟩ := y; rw [← l.1, hs]; simp
  · rw [← l.1]; rfl
/-- A start in the game, with the notes on it. -/
theorem after_start (h : Bond X u f) (j x) : Walk X (fun r f' => After u (r.2, u.2.1, { u.2.2 with toTrack := u.2.2.see (.inl (.start j x 0)) r.1 }) f')
    (turnWith ν N (barePorts F C C') key (.start j x) u.1) f := by
  obtain ⟨b, t⟩ := h.tied
  have plain (hj : ∀ o, x = .inl o → j ∉ p.signers o.crew) : Walk X (fun r f' => After u (r.2, u.2.1, { u.2.2 with toTrack := u.2.2.see (.inl (.start j x 0)) r.1 }) f')
      ((·, u.1) <$> port ((barePorts F C C').start j x 0)) f := by
    refine Walk.map (walk_call (Φ := fun a f' => After u (u.1, u.2.1, { u.2.2 with toTrack := u.2.2.see (.inl (.start j x 0)) a }) f') ?_) fun _ _ z => z
    rintro ⟨_ | y, f'⟩ hr
    · exact h.still ⟨b, t.refused hr⟩
    · exact h.after ⟨_, (t.helps hr hj).1⟩ h.owned rfl (fun _ _ => .rfl) rfl rfl (fun _ _ z => z) ⟨h.firm, .refl _⟩
  rcases x with o | x
  swap
  · exact plain nofun
  simp only [turnWith]
  split
  swap
  · next hj => exact plain (by rintro _ ⟨⟩; exact hj)
  rename_i hj
  split
  · exact h.still ⟨b, t⟩
  rename_i s' e
  refine Walk.bind (Φ := fun _ f' => f' = f) (fun _ _ => rfl) fun y f' e' => ?_
  subst f'
  refine Walk.bind (walk_call (Φ := fun a f' => (a, f') ∈ (entered X _ f).support) fun _ hr => hr) ?_
  rintro (_ | a) f' hr
  · exact h.still ⟨b, t.refused hr⟩
  · have k := join_book N e
    exact h.after ⟨_, t.join hr hj e⟩ (h.owned.join e) rfl k.1 k.2.1 k.2.2 (fun n x z => (join_eq e).1 ▸ (list_orders _ o).2 n x z) ⟨h.firm, .refl _⟩

theorem kept_start (h : Bond X u f) (j : p.Party) (x : F.Order ⊕ Bytes) : Walk X (fun r f' => After u r.2 f') (common X L opens Z w ν N key (.inr (.inl (.start j x))) u) f := by
  have e : (K.run (.start j x 0)).serve (K.stack X opens Z w) u.2.1 = _ := (serve_call ..).trans (Stack.stack_start K X opens Z w j x 0 u.2.1)
  simp only [common, relay, down, serve_map, Functor.map_map]
  rw [e]
  simp only [serve_seq, serve_call, serve_map, bind_map_left, map_bind, moves, hosting]
  refine Walk.bind (after_start ν N key h j x) ?_
  rintro ⟨_ | y, s'⟩ f' k
  · exact k
  obtain ⟨b', t'⟩ := k.1.tied
  simp only [Option.elim, serve_map, Functor.map_map]
  refine Walk.map (walk_quiet ν N key (Stack.started_quiet K X Z w (fun _ _ => rfl) ..) (P := fun r => r.2.1.1 = u.2.1.1.1 ∧ r.2.1.2.2 = u.2.1.1.2.2)
    (Ends.map _ fun _ => ⟨rfl, rfl⟩) t' s') ?_
  rintro ⟨⟨⟨y', m'⟩, t''⟩, _⟩ f'' ⟨rfl, ⟨e₁, e₂⟩, k'⟩
  have m : Firm m' ∧ Stack.Step u.2.1 m' := by
    dsimp only at e₁ e₂
    exact ⟨fun l z => e₂ ▸ h.firm l (by rwa [Stack.Admitted, e₁] at z), fun l z => by rwa [Stack.Admitted, e₁], fun _ => e₂⟩
  have a := k.1.after (f' := f'') ⟨b', k'⟩ k.1.owned rfl (fun _ _ => .rfl) rfl rfl (fun _ _ z => z) m
  exact ⟨a.1, ⟨k.2.1.results, subset_rfl, h.named m.2, fun n o z => a.2.1.orders n o (k.2.1.orders n o z)⟩, k.2.2⟩
theorem kept_common (c) (hc : ∀ x m, c ≠ .inr (.inl (.late x m))) (h : Bond X u f) :
    Walk X (fun r f' => After u r.2 f') (common X L opens Z w ν N key c u) f := by
  obtain ⟨b, t⟩ := h.tied
  rcases c with z | (z | ⟨a, a'⟩ | j | ⟨j, x⟩ | ⟨j, m⟩ | ⟨j, m⟩ | ⟨x, m⟩ | z) | j
  case inr.inl.start => with_reducible exact kept_start opens ν N key h j x
  case inr.inl.late => exact absurd rfl (hc x m)
  all_goals simp only [common, relay, down, serve_map, serve_call, Functor.map_map, hosting]
  · exact fun _ => h.still ⟨b, t⟩
  · simp only [turnWith, Frame.turn]
    split
    exacts [fun _ => h.still ⟨b, t⟩, h.still ⟨b, t⟩]
  · exact (after_key ν N key h a a').map fun _ _ z => z
  · rw [Stack.stack_draw]
    split
    swap
    · exact h.still ⟨b, t⟩
    simp only [serve_map, serve_call, Functor.map_map, moves, hosting, turnWith, Frame.turn]
    split
    · exact h.still ⟨b, t⟩
    simp only [Functor.map_map]
    refine Walk.map (walk_call (Φ := fun a f' => (a, f') ∈ (entered X _ f).support) fun _ hr => hr) fun a f' hr => ?_
    have k := t.draw hr
    rcases a with _ | a
    · exact h.still ⟨b, k⟩
    · exact h.after ⟨b, k⟩ (h.owned.same rfl rfl rfl rfl rfl rfl) rfl (fun _ _ => .rfl) rfl rfl (fun _ _ z => z) ⟨h.firm, fun _ z => z, fun _ => rfl⟩
  · exact (after_collect ν N key h j m).map fun _ _ z => z
  · exact (after_fail ν N key h j m).map fun _ _ z => z
  · have q := barring_quiet X L opens w z u.2.1
    refine Walk.map (walk_quiet ν N key q (Stack.serve_step K X opens Z w _ h.firm) t u.1) ?_
    rintro ⟨⟨⟨y', m'⟩, t''⟩, _⟩ f'' ⟨rfl, m, k'⟩
    exact h.after ⟨b, k'⟩ h.owned rfl (fun _ _ => .rfl) rfl rfl (fun _ _ z => z) m
  · rw [Stack.derive_eq]
    split
    · next a =>
      refine ⟨⟨⟨b, t⟩, h.owned, h.passed, h.views, h.firm, ?_⟩, ⟨fun _ _ _ z => z, Set.subset_insert _ _, fun _ => rfl, fun _ _ z => z⟩, rfl⟩
      rintro l (rfl | z)
      exacts [a.2, h.keyed l z]
    · exact h.still ⟨b, t⟩

theorem Bond.digest (h : Bond X u f) {j n} (e : u.1.desk.book.status j n = .passed) : digests u.1 j n ≠ none := by
  simpa [digests] using (h.passed j n).1 e
theorem kept_late (x) (hx : Late x) (hk : ∀ j, sender x = some j → j ∈ u.2.2.keyed) (h : Bond X u f) (c : Chal) :
    let r := effect C u.1.desk.book c x; let b := booked L Z w x u r; let u' : St Z := (b.1, u.2.1, u.2.2.step x r.1 (b.2.map (·.1.2)))
    Bond X u' f ∧ Stays Z u u' ∧ b.2.elim (b.1.desk.marks = u.1.desk.marks) fun m => Due L Z w u x b.1 m.2 m.1.1 m.1.2 := by
  intro r b u'
  obtain ⟨g, t⟩ := h.tied
  have book : b.1.desk.book = r.2 := (note_late C u.1.desk _ _ u.1.desk.book c hx r.2).1
  have k := keeps_effect C u.1.desk.book c x
  have st := step_track u.2.2 x r.1 (b.2.map (·.1.2))
  refine ⟨⟨⟨g, st.1 ▸ t.same rfl rfl rfl rfl (book ▸ k.requests)⟩, h.owned.effect c x rfl book, fun j n => book ▸ (k.passed j n).trans (h.passed j n),
    book ▸ views_effect u.1.desk _ _ u.2.2 _ c x h.views, h.firm, st.2 ▸ h.keyed⟩,
    ⟨fun _ _ _ z => z, st.2.ge, fun _ => rfl, fun n o z => (congrArg (·.orders[n]?) st.1).trans z⟩, ?_⟩
  have cases := note_cases u.1.desk (fun _ => default) (named L Z w u.2 x) r.2 x r.1
  rcases e : (u.1.desk.note (fun _ => default) (named L Z w u.2 x) r.2 x r.1).2 with _ | ⟨j, l⟩ <;> rw [e] at cases
  · rw [show b.2 = none by simp only [b, booked, e]; rfl]; exact cases
  obtain ⟨s, v, ph, more⟩ := sends_late C u.1.desk _ _ _ c x e
  have own := h.owned.phase _ _ _ _ ph
  obtain ⟨req, hr, -⟩ := own.1.2
  rw [show b.2 = some ((j, l), req) by simp only [b, booked, e, Option.bind_some, r, k.requests, hr]; rfl]
  obtain ⟨o, ho⟩ : ∃ o, u.1.orders[l.attempt.1]? = some o := ⟨_, List.getElem?_eq_getElem (t.length ▸ (List.getElem?_eq_some_iff.1 hr).1)⟩
  obtain ⟨req', hr', crew⟩ := t.crew _ _ ho
  cases hr.symm.trans hr'
  refine ⟨(mem_sdiff.1 (h.owned.attempt own.1 hr).1).2, hk j cases.1, ⟨j, rfl, h.digest own.1.1, ?_⟩, funext (t.digest j), ⟨o, t.orders ▸ ho, crew.symm⟩, ?_⟩
  · rcases l with _ | ⟨a, n, y⟩ | ⟨a, y⟩
    · trivial
    · dsimp only
      split_ifs with z
      · exact h.digest (h.owned.kit (more z)).1
      · exact congrArg Prod.fst ((views_effect u.1.desk (fun _ => default) (named L Z w u.2 x) u.2.2 _ c x h.views _ _ _ _ cases.2.2).2 z)
    · obtain ⟨rfl, rfl⟩ := more
      exact h.digest (own.2 (.inr rfl)).1
  · rcases l with _ | ⟨a, n, y⟩ | ⟨a, y⟩
    exacts [cases.2, cases.2.1, by
      obtain ⟨rfl, rfl⟩ := more
      have nm : named L Z w u.2 x = marks req.crew (pieces L Z w u.2.1 (L.name (title p (digests b.1 j) (.release a v)))) := by
        refine (congrArg (named L Z w u.2) cases.2.1).trans ?_
        simp only [named, t.orders, show u.1.orders[a.1]? = some o from ho, Option.elim, crew, show (u.2.2.view (a.1, a.2) j).2 = v from h.views _ _ _ _ ph,
          show u.2.2.digest j = digests b.1 j from funext (t.digest j)]
      exact cases.2.2.trans (congrArg (fun y => update u.1.desk.marks a (update (u.1.desk.marks a) v (some ((u.1.desk.marks a v).getD y)))) nm)]

theorem Bond.same_digest (h : Bond X u f) {j j' n} (a : digests u.1 j n ≠ none) (b : digests u.1 j' n ≠ none) : digests u.1 j n = digests u.1 j' n := by
  obtain ⟨_, t⟩ := h.tied
  simp only [digests] at a b ⊢
  rcases e : u.1.results j n with _ | o <;> rcases e' : u.1.results j' n with _ | o' <;> simp only [e, e', ne_eq, Option.map_none, not_true] at a b
  exact congrArg some (t.agree e e')
theorem Bond.same_batch (h : Bond X u f) {j j' n n'} (a : digests u.1 j n ≠ none) (b : digests u.1 j n = digests u.1 j' n') : n = n' := by
  obtain ⟨_, t⟩ := h.tied
  simp only [digests] at a b
  rcases e : u.1.results j n with _ | o <;> rcases e' : u.1.results j' n' with _ | o' <;> simp only [e, e', ne_eq, Option.map_none, not_true, Option.map_some] at a b
  exacts [(nomatch b), t.apart e e' (Option.some.inj b)]
theorem view_ext {v v' : View} (e : ({ v with kit := (0, v.kit.2) } : View) = { v' with kit := (0, v'.kit.2) }) (k : v.kit.1 = v'.kit.1) : v = v' := by
  obtain ⟨_, _, _, _, ⟨_, _⟩, _⟩ := v
  obtain ⟨_, _, _, _, ⟨_, _⟩, _⟩ := v'
  cases e; cases k; rfl

theorem stepKept : StepKept := fun p F C C' K X L N ν B RB opens Z w key => by
  refine ⟨Bond X, fun f hf => ⟨⟨_, tied_start hf⟩, Client.owned_start, fun _ _ => by simp, nofun, Stack.firm_first w, nofun⟩,
    fun c u f hc h => kept_common opens ν N key c hc h, fun x u f hx hk h => ?_, ?_, ?_⟩
  · rw [via_step C N call _ (fun _ => rfl) (fun _ => rfl) hx]
    exact Ends.map _ fun c => kept_late x hx hk h c
  · rintro u f l _ _ h ⟨j, rfl, a, b⟩ ⟨j', rfl, a', b'⟩
    have e := h.same_digest a a'
    rcases l with _ | ⟨_, n, _⟩ | _ <;> simp only [title, Label.attempt] at e b b' ⊢
    · rw [e]
    · split_ifs at b b' ⊢
      exacts [by rw [e, h.same_digest b b'], by rw [e]]
    · rw [e, h.same_digest b b']
  · rintro u f l l' _ h ⟨j, rfl, a, b⟩ ⟨j', e, a', b'⟩
    rcases l with ⟨x, _⟩ | ⟨x, n, v⟩ | ⟨x, v⟩ <;> rcases l' with ⟨x', _⟩ | ⟨x', n', v'⟩ | ⟨x', v'⟩ <;>
      simp only [title, Label.attempt, Prod.mk.injEq, reduceCtorEq, and_false, Label.top.injEq, Label.stage.injEq, Label.release.injEq, true_and] at e a b b' ⊢
    · exact ⟨Prod.ext (h.same_batch a e.1) e.2.1, e.2.2⟩
    · obtain ⟨e₁, e₂, e₃, rfl, e₄⟩ := e
      refine ⟨Prod.ext (h.same_batch a e₁) e₃, rfl, view_ext e₄ ?_⟩
      split_ifs at b b' e₂
      exacts [h.same_batch b e₂, b.trans b'.symm]
    · exact ⟨Prod.ext (h.same_batch a e.1) e.2.2.1, view_ext e.2.2.2 (h.same_batch b e.2.1)⟩

end MoulinCores.Run.Keyed
