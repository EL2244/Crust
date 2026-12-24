import MoulinCores.Witness.Engine.First.Honest.Plan
import MoulinCores.Witness.Engine.Honest.Passes

/-! # Moves of batches in the first kind, from those of the second -/
noncomputable section
namespace MoulinCores.Run.First.Honest.Batches
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First
open SeedEngine.Setting hiding w B A E K F top deep star θ
open Run.Honest (host Meet order)
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts}
  {H : Bytes → Out} {T : (z : Wire.First.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key} {α β : Type}
  {s : Home F ∅ C'} {f : (F.setting ∅ C').Func}

/-- Any functions for the oracles of the second kind, which these moves do not call. -/
def spare (F : Frame p) : (z : Wire.Table F.rings) → z.Val := fun z => z.law.support_nonempty.some
variable (X N H hash key) in
/-- The host of the second kind. -/
abbrev base := Run.Honest.step X N H (spare F) hash key
abbrev Both (F : Frame p) (C' : Sets p.Party p.f) := (F.setting ∅ C').Both
/-- Code of the second kind, as code of the first. -/
def conv (x : F.Code (Both F C') (Both.Ans _) α) : Code F (Both F C') (Both.Ans _) α := x.via fun | .inl z => outer z | .inr z => sample z.law
theorem plain_bind (m : Code F (Both F C') (Both.Ans _) α) (k : α → Code F (Both F C') (Both.Ans _) β) :
    plain H T (m >>= k) = plain H T m >>= fun a => plain H T (k a) := via_bind ..
theorem plain_map (m : Code F (Both F C') (Both.Ans _) α) (k : α → β) : plain H T (k <$> m) = k <$> plain H T m := via_map ..
theorem plain_port (m : Prog (Both F C') (Both.Ans _) α) : plain H T (port m) = m := by
  rw [plain, port, via_via]; simp only [outer, via_call]; exact via_self m
variable (H T) in
/-- The code reads alike in both games. -/
def Alike (x : F.Code (Both F C') (Both.Ans _) α) : Prop := plain H T (conv x) = Run.Honest.plain H (spare F) x
theorem Alike.port (m : Prog (Both F C') (Both.Ans _) α) : Alike H T (Frame.port m) := by
  have : conv (Frame.port m) = First.port m := by simp only [conv, Frame.port, First.port, via_via, via_call]
  rw [Alike, Run.Honest.plain_port, this, plain_port]
theorem Alike.pure (a : α) : Alike H T (pure a : F.Code (Both F C') (Both.Ans _) α) := rfl
theorem Alike.sample (l : PMF α) : Alike H T (sample l : F.Code (Both F C') (Both.Ans _) α) := rfl
theorem Alike.bind {m : F.Code (Both F C') (Both.Ans _) α} {k : α → F.Code (Both F C') (Both.Ans _) β} (h : Alike H T m) (h' : ∀ a, Alike H T (k a)) :
    Alike H T (m >>= k) := by
  rw [Alike, Run.Honest.plain_bind, conv, via_bind, plain_bind]
  exact congrArg₂ _ h (funext h')
theorem Alike.map {m : F.Code (Both F C') (Both.Ans _) α} (k : α → β) (h : Alike H T m) : Alike H T (k <$> m) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem Alike.forM {ι : Type} {k : ι → F.Code (Both F C') (Both.Ans _) Unit} (h : ∀ i, Alike H T (k i)) (l : List ι) : Alike H T (l.forM k) := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => exact (h i).bind fun _ => ih
/-- The moves that both games share. -/
def Shared : F.Turn (F.setting ∅ C').Adv → Prop | .hash _ | .late .. => False | _ => True
theorem alike_turn {x} (hx : Shared x) (b : F.Home ∅ C') : Alike H T (Frame.turn N (F.runPorts ∅ C') key x b) := by
  rcases x with _ | _ | j | ⟨j, o | x⟩ | ⟨j, m⟩ | _ | _ | z <;> simp only [Frame.turn]
  · exact hx.elim
  · split_ifs
    exacts [.pure _, (Alike.forM (fun _ => .port _) _).bind fun _ => .pure _, .pure _, (Alike.forM (fun _ => .port _) _).bind fun _ => .pure _, .pure _]
  · split_ifs
    exacts [.pure _, (Alike.port _).map _]
  · split_ifs
    · split
      · exact .pure _
      · exact (Alike.sample _).bind fun _ => (Alike.port _).bind fun r => by cases r <;> exact .pure _
    · exact (Alike.port _).map _
  · exact (Alike.port _).map _
  · split
    · split_ifs
      exacts [(Alike.port _).bind fun r => by cases r <;> exact .pure _, .pure _]
    · exact .pure _
  · exact .pure _
  · exact hx.elim
  · exact (Alike.port _).map _
theorem law_common {x} (hx : Shared x) : lawWith (host X.profile X.matching hash) (plain H T (common N (p.noise · 0) (runPorts F ∅ C') key x s)) f =
    (base X N H hash key (.inr x) (s.base, f)).map fun r => ((r.1, { s with base := r.2.1 }), r.2.2) := by
  have e : Frame.turnWith (p.noise · 0) N (runPorts F ∅ C').toPorts key x s.base = Frame.turn N (F.runPorts ∅ C') key x s.base := by
    rcases x with _ | _ | _ | ⟨j, o | x⟩ | _ | _ | _ | _ <;> rfl
  have e' : common N (p.noise · 0) (runPorts F ∅ C') key x s = (fun r => (r.1, { s with base := r.2 })) <$>
      conv (Frame.turnWith (p.noise · 0) N (runPorts F ∅ C').toPorts key x s.base) := by
    rw [common, conv]; congr 2; funext z; cases z <;> rfl
  rw [e', plain_map, e, show plain H T (conv _) = _ from alike_turn hx _, lawWith_map, base, Run.Honest.step_turn, PMF.map_comp]; rfl
theorem step_turn (x) : step panel X N H T hash key (.inr x) (s, f) =
    (lawWith (host X.profile X.matching hash) (plain H T (turn panel N (p.noise · 0) (runPorts F ∅ C') key x s)) f).map fun r => (r.1.1, r.1.2, r.2) := rfl

/-! ## Single moves -/
theorem step_draw (j) : step panel X N H T hash key (.inr (.draw j)) (s, f) =
    (base X N H hash key (.inr (.draw j)) (s.base, f)).map fun r => (r.1, { s with base := r.2.1 }, r.2.2) := by
  rw [step_turn, turn, law_common (by trivial), PMF.map_comp]; rfl
theorem step_engine (z) : step panel X N H T hash key (.inr (.engine z)) (s, f) =
    (base X N H hash key (.inr (.engine z)) (s.base, f)).map fun r => (r.1, { s with base := r.2.1 }, r.2.2) := by
  rw [step_turn, turn, law_common (by trivial), PMF.map_comp]; rfl
theorem step_start {j} {o : F.Order} (h : Pooled s.base.toFront j o) : step panel X N H T hash key (.inr (.start j (.inl o))) (s, f) =
    (base X N H hash key (.inr (.start j (.inl o))) (s.base, f)).map fun r => (r.1,
      { s with base := r.2.1, more := if Option.isSome r.1 then s.more.start s.base.toFront j (.inl o) else s.more }, r.2.2) := by
  rw [step_turn, turn, if_pos (by rintro _ ⟨⟩; exact h), plain_map, lawWith_map, law_common (by trivial), PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [comp_apply]
  split_ifs <;> rfl
theorem step_collect {j m named} (h : s.more.helping s.base.toFront j m = none) : step panel X N H T hash key (.inr (.collect j m named)) (s, f) =
    (base X N H hash key (.inr (.collect j m)) (s.base, f)).map fun r => (r.1,
      { s with base := r.2.1, more := if r.1 then (s.base.runs j m).elim s.more (s.more.name · named) else s.more }, r.2.2) := by
  rw [step_turn, turn]
  simp only [h]
  rw [plain_map, lawWith_map, law_common (by trivial), PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [comp_apply]
  split_ifs <;> rfl
theorem step_help {j m n named out} (h : s.more.helping s.base.toFront j m = some n) (h' : f.stand j m = .passed out) :
    step panel X N H T hash key (.inr (.collect j m named)) (s, f) = .pure (True, { s with
      helped := update s.helped j (update (s.helped j) n (some out)), more := { s.more with taken := insert (j, n) s.more.taken } }, f) := by
  rw [step_turn, turn]
  simp only [h, plain_bind, plain_port]
  rw [lawWith_seq]
  erw [lawWith_call]
  rw [Run.Honest.host, user, h']
  erw [PMF.pure_bind]
  exact PMF.pure_map ..

/-! ## Programs -/
abbrev Ask (F : Frame p) (C' : Sets p.Party p.f) := Bytes ⊕ F.Turn (F.setting ∅ C').Adv
/-- All calls of the program meet `Q`. -/
def Asks (Q : Ask F C' → Prop) : F.RunPlayer ∅ C' α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Asks Q (k b) | .ask x k => Q x ∧ ∀ r, Asks Q (k r)
variable {Q : Ask F C' → Prop}
theorem Asks.bind {m : F.RunPlayer ∅ C' α} {k : α → F.RunPlayer ∅ C' β} (h : Asks Q m) (h' : ∀ a, Asks Q (k a)) : Asks Q (m >>= k) := by
  induction m with
  | ret a => exact h' a
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Asks.foldlM {ι : Type} {k : β → ι → F.RunPlayer ∅ C' β} (l : List ι) (h : ∀ b, ∀ i ∈ l, Asks Q (k b i)) (b : β) : Asks Q (l.foldlM k b) := by
  induction l generalizing b with
  | nil => trivial
  | cons i l ih => rw [List.foldlM_cons]; exact (h b i (by simp)).bind fun _ => ih (fun b j hj => h b j (by simp [hj])) _
theorem Asks.forM {ι : Type} {k : ι → F.RunPlayer ∅ C' Unit} (l : List ι) (h : ∀ i ∈ l, Asks Q (k i)) : Asks Q (l.forM k) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact (h i (by simp)).bind fun _ => ih fun j hj => h j (by simp [hj])
theorem Asks.acts (h : ∀ z, Q (.inr (.engine z))) (m : (F.setting ∅ C').Acts α) : Asks Q (m.via fun z => Run.Honest.ask (.inr (.engine z))) := by
  induction m with
  | ret a => trivial
  | draw l g ih => exact ih
  | ask x g ih => exact ⟨h x, ih⟩
variable (panel X N H T hash key) in
/-- The move runs in the first game as in the second, and keeps the invariant. -/
def Lifts (Inv : F.Home ∅ C' → (F.setting ∅ C').Func → More F → Prop) (x : Ask F C') : Prop := ∀ (s : Home F ∅ C') f, Inv s.base f s.more →
  ∀ r ∈ (base X N H hash key x (s.base, f)).support, ∃ m, Inv r.2.1 r.2.2 m ∧
    (r.1, ({ s with base := r.2.1, more := m } : Home F ∅ C'), r.2.2) ∈ (lawWith (step panel X N H T hash key) (lift x) (s, f)).support
theorem mirror {Inv} {m : F.RunPlayer ∅ C' α} (hm : Asks (Lifts panel X N H T hash key Inv) m) (i : Inv s.base f s.more) {Φ}
    (h : Meet false (lawWith (base X N H hash key) m (s.base, f)) Φ) : Meet false (lawWith (step panel X N H T hash key) (m.via lift) (s, f)) fun r =>
      Φ (r.1, r.2.1.base, r.2.2) ∧ Inv r.2.1.base r.2.2 r.2.1.more ∧ r.2.1.kept = s.kept ∧ r.2.1.helped = s.helped := by
  induction m generalizing s f with
  | ret a => obtain ⟨r, hr, e⟩ := h; rw [mem_lawWith_pure.1 hr] at e; exact .ret ⟨e, i, rfl, rfl⟩
  | draw l k ih =>
    obtain ⟨r, hr, e⟩ := h
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact .bind ⟨b, hb, ih b (hm b) i ⟨r, hr, e⟩⟩
  | ask x k ih =>
    obtain ⟨r, hr, e⟩ := h
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨m, i', mem⟩ := hm.1 s f i b hb
    exact Meet.seq (m := lift x) (Φ := fun u => u = (b.1, { s with base := b.2.1, more := m }, b.2.2)) ⟨_, mem, rfl⟩ fun u hu => by
      subst hu; exact ih b.1 (hm.2 b.1) (s := { s with base := b.2.1, more := m }) i' ⟨r, hr, e⟩

end MoulinCores.Run.First.Honest.Batches
