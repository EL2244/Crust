import MoulinCores.Proof.Engine.KeyedFirst.KeptBond
import MoulinCores.Proof.Engine.Keyed.Loops

/-! # First kind on keys: moves that take no pass and send nothing -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot look)
open Frame.Supply (Port Post moves)
open Enters Follow
open First.Swap (hosting barePorts conv common_eq conv_port)
open First.Stack (move)
open Run.Keyed (Below)
open Run.Stack (Firm)
open SeedEngine.Keyed.Proof (Ends.map' Ends.map Ends.triv Ends.and)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} {X : F.Rules C C'}
  (L : Later K) {B : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) {Z : K.setup.Simulator B RB} (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key) {u : St Z} {f f' : Below X}
attribute [local instance] anyDraws

/-- Code of the adversary, with no call of an honest party. -/
theorem walk_quiet {β : Type} {x : Prog (F.setting C C').Both (Both.Ans _) β} (hx : x.Calls Run.Stack.isUser 0) {P : β → Prop} (hP : Leaves P x) {s m res t}
    (k : Bound X s m res t f) (h : First.Home F C C') : Walk X (fun r f' => r.2 = h ∧ P r.1.1 ∧ Bound X s m res r.1.2 f' ∧ Onward t r.1.2)
      ((x.serve (fun c t => (fun a => (a, Frame.Track.see t c a)) <$> moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x)))
        (fun c => move (.inr (.engine c))) c) t).serve (hosting panel N ν (barePorts F C C') key) h) f := by
  obtain ⟨b, k, c⟩ := k
  rw [serve_tracked (e := fun c => port (call c)) (fun c h => by rw [serve_call]; rfl) hx]
  refine Walk.map (Φ := fun r f' => P r.1 ∧ Linked X s res r.2 f' b ∧ Onward t r.2) (walk_port fun r hr => ⟨?_, k.tracked hx r hr⟩)
    fun _ _ z => ⟨rfl, z.1, ⟨b, z.2.1, c⟩, z.2.2⟩
  exact lawWith_leaves (Run.Stack.leaves_fst _ hP t) f r hr
/-- Stores keep the link. -/
theorem walk_stores {ι : Type} {s m res t} (l : List ι) (k : ι → Frame.Sort') (a : (i : ι) → F.Las (k i)) (v : (i : ι) → (F.kind (k i)).P)
    (y : (i : ι) → p.Party → (F.kind (k i)).P) (h : Bound X s m res t f) :
    Walk X (fun _ f' => Bound X s m res t f') (l.forM fun i => port (call (R := Both.Ans (F.setting C C')) (.inl (.store (k i) (a i) (v i) (y i))))) f := by
  induction l generalizing f with
  | nil => exact h
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]
    exact Walk.bind (walk_call fun r hr => h.store hr) fun _ _ t => ih t
theorem inner_stores {ι : Type} {s m res t} (l : List ι) (k : ι → Frame.Sort') (a : (i : ι) → F.Las (k i)) (v : (i : ι) → (F.kind (k i)).P)
    (y : (i : ι) → p.Party → (F.kind (k i)).P) (h : Bound X s m res t f) : Run.Keyed.Walk X
    (fun _ f' => Bound X s m res t f') (l.forM fun i => Frame.port (call (R := Both.Ans (F.setting C C')) (.inl (.store (k i) (a i) (v i) (y i))))) f := by
  induction l generalizing f with
  | nil => exact h
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]
    exact inner_bind (inner_call _) fun _ _ t => ih (h.store t)
theorem after_key (h : Bond X u f) (d) : Walk X (fun r f' => After u (r.2, u.2) f') (First.turn panel N ν (barePorts F C C') key (.key d) u.1) f := by
  simp only [First.turn]
  split
  · exact h.still h.bound
  rename_i no
  refine Walk.bind (Φ := fun _ f' => f = f') (fun _ => rfl) fun T f₀ e₀ => ?_
  subst e₀
  have done {f'} (k) (t : Bound X u.1.base.toFront u.1.more (got u.1) u.2.2.toTrack f') : After u ({ u.1 with
      base := { u.1.base with toFront := { u.1.base.book { u.1.base.desk.book with key := k, keyed := True } with named := d.named.holds } }
      more := { u.1.more with key := d.named } }, u.2) f' :=
    h.plain t.same (h.owned.same rfl rfl rfl rfl rfl rfl) (fun _ _ => .rfl) (.refl _) ⟨h.firm, .refl _⟩
  refine Walk.bind (Φ := fun r f' => r.2 = { u.1 with base := { u.1.base with toFront :=
      { u.1.base.book { u.1.base.desk.book with key := r.1, keyed := True } with named := d.named.holds } } } ∧
    Bound X u.1.base.toFront u.1.more (got u.1) u.2.2.toTrack f') ?_ ?_
  · rw [common_eq]
    refine Walk.map (walk_conv (Φ := fun r f' => r.2 = { u.1.base with toFront :=
      { u.1.base.book { u.1.base.desk.book with key := r.1, keyed := True } with named := d.named.holds } } ∧
      Bound X u.1.base.toFront u.1.more (got u.1) u.2.2.toTrack f') ?_) fun r _ z => ⟨by rw [z.1], z.2⟩
    simp only [Frame.turnWith, Frame.turn, if_neg no]
    split
    · exact inner_bind (inner_stores _ (fun _ => .short _) id _ _ h.bound) fun _ _ t => ⟨rfl, t⟩
    · exact ⟨rfl, h.bound⟩
  rintro ⟨k, s⟩ f' ⟨e, t⟩
  dsimp only at e ⊢
  subst e
  split
  · exact Walk.bind (walk_stores _ (fun _ => .low) id _ _ t) fun _ _ t => Walk.bind (walk_stores _ (fun _ => .high) id _ _ t) fun _ _ t => done _ t
  · exact done _ t
theorem after_fail (h : Bond X u f) (j m) : Walk X (fun r f' => After u (r.2, u.2) f') (First.turn panel N ν (barePorts F C C') key (.fail j m) u.1) f := by
  show After u ({ u.1 with base := (u.1.base.runs j m).elim u.1.base _ }, u.2) f
  rcases u.1.base.runs j m with _ | n
  · exact h.still h.bound
  have o := h.owned.fail (N := N) n j
  dsimp only [Option.elim]
  rcases Client.local_fail (N := N) (C := C) u.1.base.toFront n j with e | ⟨hs, e⟩ <;> rw [e] at o ⊢
  · exact h.still h.bound
  refine h.plain h.bound.same o (fun l k => ?_) (.refl _) ⟨h.firm, .refl _⟩
  refine Iff.trans (iff_of_eq (congrArg (· = Status.passed) (Client.status_set ..))) ?_
  split_ifs with z
  · obtain ⟨rfl, rfl⟩ := z; simp [hs]
  · rfl
theorem joined_book {s s' : F.Front} {j o} (e : s.join N C j o = some s') : (∀ l n, s'.desk.book.status l n = .passed ↔ s.desk.book.status l n = .passed) ∧
    s'.desk.book.phase = s.desk.book.phase ∧ s'.desk.book.releases = s.desk.book.releases ∧
    ∀ (n : ℕ) r, s.desk.book.requests[n]? = some r → s'.desk.book.requests[n]? = some r := by
  have q := (join_eq e).2.2.2.2
  simp only [Frame.Front.join] at e
  split_ifs at e with z
  cases e
  obtain ⟨r, -, -, hs, -, e⟩ := Client.local_join _ _ j z.1
  have l : (s.list o).desk.book.status = s.desk.book.status ∧ (s.list o).desk.book.phase = s.desk.book.phase ∧
      (s.list o).desk.book.releases = s.desk.book.releases ∧ ∀ (n : ℕ) r, s.desk.book.requests[n]? = some r → (s.list o).desk.book.requests[n]? = some r := by
    unfold Frame.Front.list; split
    exacts [⟨rfl, rfl, rfl, fun _ _ a => a⟩, ⟨rfl, rfl, rfl, fun _ _ a => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a⟩]
  refine ⟨fun l' n => ?_, (congrArg (·.phase) e).trans l.2.1, (congrArg (·.releases) e).trans l.2.2.1, fun n r a => q ▸ l.2.2.2 n r a⟩
  refine Iff.trans (iff_of_eq (congrArg (· = Status.passed) ((congrArg (·.status l' n) e).trans (Client.status_set ..)))) ?_
  split_ifs with y
  · obtain ⟨rfl, rfl⟩ := y; rw [← l.1, hs]; simp
  · rw [← l.1]; rfl
/-- The notes after a start. -/
def begun (t : Notes F C C') (j : p.Party) (x : F.Order ⊕ Bytes) (a : Option (F.Dg × ℕ)) : Notes F C C' :=
  { t with toTrack := t.see (.inl (.start j x 0)) a, more := if a.isSome then t.more.start t.toFront j x else t.more }
theorem Bond.start_helps (h : Bond X u f) (j x) : (u.2.2.more.start u.2.2.toFront j x).helps = (u.1.more.start u.1.base.toFront j x).helps := by
  obtain ⟨b, k, -⟩ := h.bound
  rcases x with o | x
  · simp only [More.start]
    split
    exacts [h.helps, by simp only [h.helps, show u.2.2.salts = _ from k.salts]]
  · exact h.helps
theorem start_keeps (m : More F) (s : F.Front) (j x) : (m.start s j x).named = m.named ∧ (m.start s j x).taken = m.taken := by
  rcases x with o | x
  · simp only [More.start]; split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
/-- A start in the game, with the notes on it. -/
theorem after_start (h : Bond X u f) (j x) : Walk X (fun r f' => After u (r.2, u.2.1, begun u.2.2 j x r.1) f')
    (First.turn panel N ν (barePorts F C C') key (.start j x) u.1) f := by
  obtain ⟨b, t, hb⟩ := h.bound
  simp only [First.turn]
  split
  swap
  · exact h.still ⟨b, t, hb⟩
  rename_i pooled'
  rw [common_eq, Functor.map_map]
  refine Walk.map (walk_conv (Φ := fun r f' => After u (if Option.isSome r.1 then { u.1 with base := r.2, more := u.1.more.start u.1.base.toFront j x } else
    { u.1 with base := r.2 }, u.2.1, begun u.2.2 j x r.1) f') ?_) fun _ _ z => z
  have plain (hj : ∀ o, x = .inl o → j ∉ p.signers o.crew) : Run.Keyed.Walk X (fun r f' => After u (if Option.isSome r.1 then
      { u.1 with base := r.2, more := u.1.more.start u.1.base.toFront j x } else { u.1 with base := r.2 }, u.2.1, begun u.2.2 j x r.1) f')
      ((·, u.1.base) <$> Frame.port ((barePorts F C C').start j x 0)) f := by
    refine inner_bind (inner_call _) ?_
    rintro (_ | y) f' hr
    · exact h.still ⟨b, t.refused hr, hb⟩
    obtain ⟨k, salt, fresh, ow⟩ := t.helps (v' := 0) hr hj
    have e := start_keeps u.1.more u.1.base.toFront j x
    refine h.after ⟨_, k, fun l n o z => ?_⟩ h.owned rfl rfl rfl (fun _ _ => .rfl) rfl rfl e.1 e.2 (h.start_helps j x) (start_keeps ..).2 rfl (fun _ _ z => z)
      h.pools ow ⟨h.firm, .refl _⟩
    have old (z' : u.1.more.helps l n = some o) : put (G := F.setting C C') b j y.2 (some x) l n = some (.inl o) ∧ l ∉ p.signers o.crew := by
      refine ⟨(put_apply ..).trans ((if_neg fun a => ?_).trans (hb l n o z').1), (hb l n o z').2⟩
      cases (a.1 ▸ a.2 ▸ fresh : b l n = none).symm.trans (hb _ _ o z').1
    rcases x with o' | x
    swap
    · exact old z
    replace z : put (G := F.setting C C') u.1.more.helps j y.2 (some o') l n = some o := by
      simp only [if_true, Option.isSome_some, More.start, if_neg (hj o' rfl)] at z
      rw [salt]; exact z
    rw [put_apply] at z
    split_ifs at z with a
    · cases z; exact ⟨(put_apply ..).trans (if_pos a), a.1 ▸ hj _ rfl⟩
    · exact old z
  rcases x with o | x
  swap
  · exact plain nofun
  simp only [Frame.turnWith]
  split
  swap
  · next hj => exact plain (by rintro _ ⟨⟩; exact hj)
  rename_i hj
  split
  · exact h.still ⟨b, t, hb⟩
  rename_i s' e
  refine inner_bind (Φ := fun _ f' => f' = f) (fun _ _ => rfl) fun y f' e' => ?_
  subst f'
  refine inner_bind (inner_call _) ?_
  rintro (_ | a) f' hr
  · exact h.still ⟨b, t.refused hr, hb⟩
  obtain ⟨k, -, fresh, ow⟩ := t.join (v' := 0) hr hj e
  have q := joined_book N e
  have same (m : More F) (s : F.Front) : m.start s j (.inl o) = m := if_pos hj
  simp only [begun, same]
  refine h.after ⟨_, k, fun l n o z => ⟨(put_apply ..).trans ((if_neg ?_).trans (hb l n o z).1), (hb l n o z).2⟩⟩ (h.owned.join e) rfl rfl rfl q.1 q.2.1 q.2.2.1
    rfl rfl h.helps rfl (join_eq e).2.2.1 q.2.2.2 (fun n x z => ?_) ow ⟨h.firm, .refl _⟩
  · rintro ⟨rfl, rfl⟩
    cases fresh.symm.trans (hb _ _ o z).1
  · rcases list_cases ((join_eq e).1 ▸ z) with z | ⟨-, -, rfl⟩
    · exact h.pools n x z
    · intro g
      obtain ⟨k, r, a, c, -, d, s⟩ := pooled' x rfl g hj
      exact ⟨k, r, a, h.named j k s, c, d⟩
theorem kept_start (h : Bond X u f) (j x) : Walk X (fun r f' => After u r.2 f') (common (RB := RB) panel X L opens Z w ν N key (.inr (.inl (.start j x))) u) f := by
  have e : (K.run (.start j x 0)).serve (K.stack X opens Z w) u.2.1 = _ := (serve_call ..).trans (Run.Stack.stack_start K X opens Z w j x 0 u.2.1)
  simp only [common, relay, down, serve_map, Functor.map_map]
  rw [e]
  simp only [serve_seq, serve_call, bind_map_left, map_bind, moves, hosting]
  refine Walk.bind (after_start panel ν N key h j x) ?_
  rintro ⟨_ | y, s'⟩ f' k
  · exact k
  simp only [Option.elim, serve_map, Functor.map_map]
  refine Walk.map (walk_quiet panel ν N key (Run.Stack.started_quiet K X Z w (fun _ _ => rfl) ..) (P := fun r => r.2.1.1 = u.2.1.1.1 ∧ r.2.1.2.2 = u.2.1.1.2.2)
    (Ends.map _ fun _ => ⟨rfl, rfl⟩) k.1.bound s') ?_
  rintro ⟨⟨⟨y', m'⟩, t''⟩, _⟩ f'' ⟨rfl, ⟨e₁, e₂⟩, k', ow⟩
  have m : Firm m' ∧ Run.Stack.Step u.2.1 m' := by
    dsimp only at e₁ e₂
    exact ⟨fun l z => e₂ ▸ h.firm l (by rwa [Run.Stack.Admitted, e₁] at z), fun l z => by rwa [Run.Stack.Admitted, e₁], fun _ => e₂⟩
  exact k.trans (k.1.plain k' k.1.owned (fun _ _ => .rfl) ow m)
theorem kept_draw (h : Bond X u f) (j) : Walk X (fun r f' => After u r.2 f') (common (RB := RB) panel X L opens Z w ν N key (.inr (.inl (.draw j))) u) f := by
  simp only [common, relay, down, serve_map, serve_call, Functor.map_map]
  rw [Run.Stack.stack_draw]
  split
  swap
  · exact h.still h.bound
  simp only [serve_map, serve_call, Functor.map_map, moves, First.Stack.draw_eq]
  split
  · exact h.still h.bound
  simp only [Functor.map_map]
  refine Walk.map (walk_call (Φ := fun a f' => (a, f') ∈ (entered X _ f).support) fun _ hr => hr) fun a f' hr => ?_
  obtain ⟨b, t, hb⟩ := h.bound
  have k := t.draw hr
  rcases a with _ | a
  · exact h.still ⟨b, k, hb⟩
  · exact h.plain ⟨b, k, hb⟩ (h.owned.same rfl rfl rfl rfl rfl rfl) (fun _ _ => .rfl) ⟨fun _ _ z => z, fun _ _ z => z, fun _ => rfl⟩
      ⟨h.firm, fun _ z => z, fun _ => rfl⟩
theorem kept_engine (h : Bond X u f) (z) : Walk X (fun r f' => After u r.2 f') (common (RB := RB) panel X L opens Z w ν N key (.inr (.inl (.engine z))) u) f := by
  simp only [common, relay, down, serve_map, Functor.map_map]
  refine Walk.map (walk_quiet panel ν N key (Loops.barred_calls X opens Z w _ z u.2.1).1 (Run.Stack.serve_step K X opens Z w _ h.firm) h.bound u.1) ?_
  rintro ⟨⟨⟨y', m'⟩, t''⟩, _⟩ f'' ⟨rfl, m, k', ow⟩
  exact h.plain k' h.owned (fun _ _ => .rfl) ow m
theorem kept_derive (h : Bond X u f) (j) : Walk X (fun r f' => After u r.2 f') (common (RB := RB) panel X L opens Z w ν N key (.inr (.inr j)) u) f := by
  simp only [common, relay, down, serve_map, Functor.map_map]
  rw [Run.Stack.derive_eq]
  split
  · next a =>
    show After u (u.1, u.2.1, { u.2.2 with keyed := insert j u.2.2.keyed }) f
    have k := (h.still h.bound).2.1
    refine ⟨⟨h.bound, h.owned, h.passed, h.helps, h.taken, h.helped, h.helper, h.marked, h.named, h.pools, h.kits,
      fun a j v z => (h.released a j v z).imp_left .inr, h.firm, ?_⟩,
      ⟨k.results, k.helped, Set.subset_insert _ _, k.named, k.orders, k.name, k.known, k.pooled, k.marked, k.requests⟩, rfl, rfl, rfl⟩
    rintro l (rfl | z)
    exacts [a.2, h.keyed l z]
  · exact h.still h.bound
theorem kept_small (h : Bond X u f) : (∀ z, Walk X (fun r f' => After u r.2 f') (common (RB := RB) panel X L opens Z w ν N key (.inl z) u) f) ∧
    (∀ z, Walk X (fun r f' => After u r.2 f') (common (RB := RB) panel X L opens Z w ν N key (.inr (.inl (.hash z))) u) f) ∧
    (∀ d, Walk X (fun r f' => After u r.2 f') (common (RB := RB) panel X L opens Z w ν N key (.inr (.inl (.key d))) u) f) ∧
    ∀ j m, Walk X (fun r f' => After u r.2 f') (common (RB := RB) panel X L opens Z w ν N key (.inr (.inl (.fail j m))) u) f := by
  refine ⟨fun z => ?_, fun z => ?_, fun d => ?_, fun j m => ?_⟩ <;> simp only [common, relay, serve_map, serve_call, Functor.map_map]
  · exact fun _ => h.still h.bound
  · exact fun _ => h.still h.bound
  · exact (after_key panel ν N key h d).map fun _ _ z => z
  · exact (after_fail panel ν N key h j m).map fun _ _ z => z
attribute [local irreducible] Walk common in
theorem kept_plain (h : Bond X u f) : ∀ c, Plain c → Walk X (fun r f' => After u r.2 f') (common (RB := RB) panel X L opens Z w ν N key c u) f
  | .inl z, _ => (kept_small panel L opens w ν N key h).1 z
  | .inr (.inl (.hash z)), _ => (kept_small panel L opens w ν N key h).2.1 z
  | .inr (.inl (.key d)), _ => (kept_small panel L opens w ν N key h).2.2.1 d
  | .inr (.inl (.fail j m)), _ => (kept_small panel L opens w ν N key h).2.2.2 j m
  | .inr (.inl (.start j x)), _ => kept_start panel L opens w ν N key h j x
  | .inr (.inl (.draw j)), _ => kept_draw panel L opens w ν N key h j
  | .inr (.inl (.engine z)), _ => kept_engine panel L opens w ν N key h z
  | .inr (.inr j), _ => kept_derive panel L opens w ν N key h j
  | .inr (.inl (.late ..)), z | .inr (.inl (.answer ..)), z | .inr (.inl (.deposit ..)), z | .inr (.inl (.collect ..)), z => z.elim

end MoulinCores.Run.First.Keyed
