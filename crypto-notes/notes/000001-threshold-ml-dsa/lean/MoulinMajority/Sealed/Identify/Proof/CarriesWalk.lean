import MoulinMajority.Sealed.Identify.Proof.CarriesMoved
/-! # The books give first replies from their list alone -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Root
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β γ : Type} {D : Form G V} {L : Roots G} {N : ℕ → Prop}

abbrev Free (N : ℕ → Prop) (p : Calls G α) : Prop := Pay (fine N) p 0 fun _ => True
theorem Free.bind {p : Calls G α} {f : α → Calls G β} (h : Free N p) (h' : ∀ a, Free N (f a)) : Free N (p >>= f) := Pay.bind (n := 0) (m := 0) h fun a _ => h' a
theorem Free.map {p : Calls G α} {f : α → β} (h : Free N p) : Free N (f <$> p) := Pay.map _ h
theorem Free.each {k : ℕ} {f : Fin k → Calls G α} (h : ∀ j, Free N (f j)) : Free N (Common.each k f) := (Pay.each h).up (by simp)
theorem Free.mapM {f : γ → Calls G α} (l : List γ) (h : ∀ j, Free N (f j)) : Free N (l.mapM f) := (Pay.mapM l fun j _ => h j).mono (by simp) fun _ _ => trivial
theorem free_aid (x : Aid G) : Free N (aid x) := ⟨le_rfl, fun _ => trivial⟩
theorem free_cell (x : Cell G) : Free N (cell x) := free_aid _
theorem free_online (x : OnlineMove G) : Free N (Sealed.move (.online x)) := ⟨le_rfl, fun _ => trivial⟩
theorem free_late : Free N (lateRuns (G := G)) := Free.map (free_online _)
theorem free_reply {c r p o} (h : N c) : Free N (Sealed.move (G := G) (.reply c r p) o) := ⟨by simp [fine, h], fun _ => trivial⟩
variable {b : Books D} {i j : Party G}
theorem free_mark (l v) : Free N (b.mark l i j v) := by unfold Books.mark; split_ifs <;> exact free_cell _
theorem free_echo (v y) : Free N (b.echo i j v y) := by unfold Books.echo; split_ifs <;> exact free_cell _
theorem free_runKey (rid) : Free N (b.runKey i j rid) := by
  unfold Books.runKey; split_ifs
  exacts [free_cell _, free_aid _, trivial]
theorem free_sum (l v s) : Free N (b.sum l v s i) := Free.map (Free.mapM _ fun _ => free_mark ..)
theorem free_pad (l v s) : Free N (b.pad l v s i) := Free.bind (free_sum ..) fun y => by cases b.pads.lookup (l, y, v, i); exacts [free_cell _, trivial]
theorem free_mock (x : Want G) : Free N (b.mock i x) := by
  cases x with
  | ora z => exact free_online _
  | hash => exact free_cell _
  | nonce => exact free_cell _
  | check => rw [Books.mock]; split_ifs; exacts [Free.map (free_echo ..), trivial]
  | due => rw [Books.mock]; split_ifs; exacts [Free.map (free_sum ..), trivial]
  | expects => rw [Books.mock]; split_ifs; exacts [Free.map (free_mark ..), trivial]
  | pub x => cases x <;> first | exact trivial | exact free_cell _
  | _ => trivial
theorem free_shadow (x) : Free N (shadow b i x) := (Pay.free _).via free_mock
theorem free_ask (x : Point G) : Free N (b.ask x) := by
  cases x with
  | cover l y v i => rw [Books.ask]; cases b.pads.lookup (l, y, v, i); exacts [free_cell _, trivial]
  | markHash => rw [Books.ask]; split_ifs <;> exact free_cell _
  | _ => exact free_aid _

/-- The books hold the list L, and their runs lie in N. -/
def In (L : Roots G) (N : ℕ → Prop) (b : Books D) : Prop := b.roots = L ∧ ∀ x ∈ b.base, N x.2.no
/-- The step keeps this, and replies to runs of N alone. -/
structure Only (L : Roots G) (N : ℕ → Prop) (p : Act D α) : Prop where
  out : ∀ b : Books D, In L N b → Pay (fine N) (p.run b) 0 fun r => In L N r.2
theorem Only.ret {a : α} : Only (D := D) L N (pure a) := ⟨fun _ hb => hb⟩
theorem Only.bind {p : Act D α} {f : α → Act D β} (h : Only L N p) (h' : ∀ a, Only L N (f a)) : Only L N (p >>= f) :=
  ⟨fun b hb => Pay.bind (n := 0) (m := 0) (h.1 b hb) fun r hr => (h' r.1).1 r.2 hr⟩
theorem Only.map {p : Act D α} {f : α → β} (h : Only L N p) : Only L N (f <$> p) := ⟨fun b hb => Pay.bind (n := 0) (m := 0) (h.1 b hb) fun _ hr => .ret hr⟩
theorem Only.lift {p : Calls G α} (h : Free N p) : Only (D := D) L N (liftM p) := ⟨fun _ hb => Pay.bind (n := 0) (m := 0) h fun _ _ => .ret hb⟩
theorem Only.get {f : Books D → Act D β} (h : ∀ b, In L N b → Only L N (f b)) : Only L N (get >>= f) := ⟨fun b hb => (h b hb).1 b hb⟩
theorem Only.set (h : In L N b) : Only L N (set b : Act D PUnit) := ⟨fun _ _ => h⟩
theorem Only.modify {f : Books D → Books D} (h : ∀ b, In L N b → In L N (f b)) : Only L N (modify f : Act D PUnit) := ⟨fun b hb => h b hb⟩
theorem Only.mapM (l : List γ) {f : γ → Calls G β} (h : ∀ j, Free N (f j)) : Only (D := D) L N (l.mapM fun j => liftM (f j)) := by
  induction l with
  | nil => exact .ret
  | cons a l ih => rw [List.mapM_cons]; exact Only.bind (Only.lift (h a)) fun _ => Only.bind ih fun _ => .ret
theorem Only.loop (l : List γ) {f : γ → β → Act D (ForInStep β)} (h : ∀ j s, Only L N (f j s)) (s) : Only L N (forIn l s f) := by
  induction l generalizing s with
  | nil => exact .ret
  | cons a l ih =>
    rw [List.forIn_cons]
    refine Only.bind (h a s) fun y => ?_
    cases y
    exacts [.ret, ih _]
theorem only_base {rid} {p : Base G} (h : N p.no) : Only (D := D) L N (setBase rid j p) :=
  .modify fun _ v => ⟨v.1, fun x m => (List.mem_cons.1 m).elim (fun e => e ▸ h) (v.2 x)⟩
theorem In.no (h : In L N b) {c p} (e : b.base.lookup c = some p) : N p.no := h.2 _ (pair_mem e)
theorem only_tagged (v s y) : Only (D := D) L N (tagged i v s y) := by
  refine Only.get fun b hb => ?_
  split
  · exact Only.bind (Only.lift (.each fun _ => free_echo ..)) fun _ => Only.bind (Only.set (by exact hb)) fun _ => .ret
  · exact Only.bind .ret fun _ => Only.bind (Only.set (by exact hb)) fun _ => .ret
theorem only_marking (l v s last x) : Only (D := D) L N (marking i l v s last x) := by
  have tail (give : List Mark) : Only (D := D) L N (do
      let b ← get
      let hashes ← if last then (others s i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
        cell (.base (.markHash v j i (← b.mark l j i v))) : Calls G _) else pure []
      pure (give, hashes)) := by
    refine Only.get fun b _ => ?_
    split
    swap; · exact .ret
    refine Only.bind (Only.mapM _ fun j => ?_) fun _ => .ret
    split_ifs
    exacts [free_cell _, Free.bind (free_mark ..) fun _ => free_cell _]
  refine Only.get fun b hb => Only.bind (Only.mapM _ fun _ => free_mark ..) fun give => ?_
  dsimp only; split
  exacts [Only.bind (Only.set (by exact hb)) fun _ => tail give, tail give]
theorem only_opening (l v s y) : Only (D := D) L N (opening l v s j y) :=
  Only.get fun _ hb => Only.bind (Only.lift (free_sum ..)) fun _ => Only.bind (Only.lift (free_cell _)) fun _ => .set (by exact hb)
theorem only_message (x : Formed G) : Only (D := D) L N (message j x) := by
  refine Only.get fun b hb => ?_
  dsimp only; split
  · refine Only.bind (Only.lift ?_) fun _ => .ret
    split_ifs
    exacts [Free.map (.each fun _ => Free.map (free_aid _)), trivial]
  · rename_i p _ e
    split
    · exact Only.map (.lift (free_online _))
    · exact Only.bind (Only.lift (free_aid _)) fun _ => Only.bind (Only.lift (Free.bind free_late fun _ => Free.bind (free_reply (hb.no e)) fun _ => Free.bind free_late fun _ => trivial)) fun _ =>
        Only.bind (only_base (by exact hb.no (p := p) e)) fun _ => .ret
  · exact .ret
theorem only_plain (x : Formed G) : Only (D := D) L N (plain j x) := by
  refine Only.bind (only_message x) fun y => Only.bind (only_tagged ..) fun _ => Only.bind (Only.lift (.each fun c => ?_)) fun _ => .ret
  split
  exacts [Free.bind (free_aid _) fun _ => free_aid _, free_aid _, trivial]
theorem only_sealing (x : Formed G) : Only (D := D) L N (sealing i x) := by
  refine Only.get fun _ _ => Only.bind (only_marking ..) fun y => ?_
  dsimp only; split
  swap; · exact Only.get fun _ _ => .ret
  refine Only.get fun b hb => ?_
  have tail (body : Bytes) : Only (D := D) L N (do
      modify fun b => { b with sent := ((x.1.th, i), body) :: b.sent }
      pure (Word.sealed (G := G) (y.1, y.2, ((← get).sent.lookup (x.1.th, i)).getD []))) :=
    Only.bind (Only.modify fun _ v => v) fun _ => Only.get fun _ _ => .ret
  split
  · exact Only.bind (Only.loop _ (fun j _ => Only.bind (only_plain _) fun _ => Only.bind (only_opening ..) fun _ => .ret) _) fun _ =>
      Only.bind (only_plain _) fun _ => Only.get fun _ _ => Only.bind (Only.lift (free_pad ..)) fun _ => tail _
  · exact Only.bind (Only.map (.lift (free_cell _))) fun _ => tail _
theorem only_shownBy (a : Proc G) : Only (D := D) L N (shownBy j a) := by
  refine Only.get fun b _ => Only.bind (Only.mapM _ fun c => ?_) fun _ => Only.bind (Only.mapM _ fun _ => free_runKey _) fun _ => .ret
  split_ifs
  exacts [free_aid _, trivial]
theorem only_ending (rid) : Only (D := D) L N (ending rid j) := by
  refine Only.get fun b _ => ?_
  split
  swap; · exact .ret
  refine Only.bind (.lift ⟨le_rfl, fun _ => trivial⟩) fun y => ?_
  split
  swap; · exact .ret
  refine Only.bind (Only.lift (.each fun _ => Free.bind (free_aid _) fun _ => free_aid _)) fun _ => Only.bind (Only.lift ?_) fun _ => .modify fun _ v => v
  cases Option.filter _ _
  exacts [trivial, .each fun _ => free_aid _]
theorem only_stopping (a : Proc G) : Only (D := D) L N (stopping i a) := by
  refine Only.get fun _ _ => Only.bind (only_marking ..) fun y => Only.get fun b hb => ?_
  have tail : Only (D := D) L N (do
      let m ← shownBy i a
      pure (Word.sealed (G := G) (y.1, y.2, under (← (← get).pad .failed a.rid a.t.parties i) (List.replicate 48 0 ++ m)))) :=
    Only.bind (only_shownBy a) fun _ => Only.get fun _ _ => Only.bind (Only.lift (free_pad ..)) fun _ => .ret
  split
  · split
    swap; · exact tail
    exact Only.bind (Only.loop _ (fun j _ => Only.bind (only_ending _) fun _ => .ret) _) fun _ =>
      Only.bind (Only.loop _ (fun j _ => Only.bind (only_shownBy _) fun _ => Only.bind (only_opening ..) fun _ => .ret) _) fun _ => tail
  · exact Only.bind (Only.mapM _ fun _ => free_aid _) fun _ => Only.bind (Only.lift (free_cell _)) fun _ => .ret
theorem only_beginning (a : Proc G) (v r) : Only (D := D) L N (beginning a v r) := by
  refine Only.bind (Only.loop _ (fun j _ => Only.get fun b hb => ?_) _) fun _ => .ret
  split
  swap; · exact .ret
  rename_i p e
  split
  swap; · exact .ret
  rename_i c _
  have tail : Only (D := D) L N (do
      let n ← (do let n ← lateRuns; let _ ← Sealed.move (.online (.sign c r.1 r.2)); pure n : Calls G _)
      modify fun b => { b with phases := ((v, j), n) :: b.phases }
      pure (ForInStep.yield PUnit.unit)) :=
    Only.bind (Only.lift (Free.bind free_late fun _ => Free.bind (free_online _) fun _ => trivial)) fun _ => Only.bind (Only.modify fun _ v => v) fun _ => .ret
  split
  exacts [Only.bind (Only.lift (free_online _)) fun _ => Only.bind (only_base (by exact hb.no (p := p) e)) fun _ => tail, tail]
theorem only_speaking (a : Proc G) (k x) : Only (D := D) L N (speaking i a k x) := by
  unfold speaking; split
  swap; · exact .ret
  rename_i run _
  have tail : Only (D := D) L N (do
      let b ← get
      let y ← (b.said.lookup ((a.phase k).2, i)).elim (bodyOf <$> (Sealed.move (.online (.next ((b.phases.lookup ((a.phase k).1, i)).getD 0) x.1 ⟨fun _ => none, x.2, ∅⟩)) : Calls G _)) pure
      pure (Word.clear y (← tagged i (a.phase k).2 (run.log.head?.elim ∅ (·.1.echo)) y))) := by
    refine Only.get fun b _ => Only.bind ?_ fun _ => Only.bind (only_tagged ..) fun _ => .ret
    cases b.said.lookup ((a.phase k).2, i)
    exacts [.map (.lift (free_online _)), .ret]
  refine Only.get fun b _ => ?_
  split
  exacts [Only.bind (only_beginning ..) fun _ => tail, tail]

/-! ## Round 2 -/
/-- The invariant at the list and the runs of the books. -/
def Top (b : Books D) (w : World G) : Prop := Held b.roots (fun c => ∃ x ∈ b.base, x.2.no = c) w
structure Keeps (p : Act D α) : Prop where
  out : ∀ b w, Top b w → Wo (p.run b) w fun r w' => Top r.2 w'
theorem In.top {w} (h : In L N b) (u : Held L N w) : Top b w := by
  rw [Top, h.1]; exact u.less fun _ ⟨x, m, e⟩ => e ▸ h.2 x m
theorem Only.keeps {p : Act D α} (h : ∀ L N, Only L N p) : Keeps p :=
  ⟨fun b _ t => (Held.pay t ((h _ _).1 b ⟨rfl, fun x m => ⟨x, m, rfl⟩⟩)).mono fun _ _ v => v.1.top v.2⟩
theorem Keeps.bind {p : Act D α} {f : α → Act D β} (h : Keeps p) (h' : ∀ a, Keeps (f a)) : Keeps (p >>= f) :=
  ⟨fun b w t => Wo.bind ((h.1 b w t).mono fun r w' v => (h' r.1).1 r.2 w' v)⟩
theorem Keeps.map {p : Act D α} {f : α → β} (h : Keeps p) : Keeps (f <$> p) := ⟨fun b w t => Wo.bind (h.1 b w t)⟩
theorem Keeps.get {f : Books D → Act D β} (h : ∀ b w, Top b w → Wo ((f b).run b) w fun r w' => Top r.2 w') : Keeps (get >>= f) := ⟨h⟩
theorem Wo.act {p : Act D α} {f : α → Act D β} {w U} (h : Wo (p.run b) w fun r w' => Wo ((f r.1).run r.2) w' U) : Wo ((p >>= f).run b) w U := Wo.bind h
theorem Wo.lift {p : Calls G α} {f : α → Act D β} {w U} (h : Wo p w fun a w' => Wo ((f a).run b) w' U) : Wo ((liftM p >>= f).run b) w U := Wo.act (Wo.bind h)
theorem starts (t : Task G) (l : List (Party G)) (b : Books D) : ∀ w, Held L N w → Wo ((l.mapM fun j => (liftM (do
      let c ← Sealed.move .look; let _ ← Sealed.move (.start j t); let c' ← Sealed.move .look
      pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0) : Calls G (Party G × (ℕ ⊕ ℕ))) : Act D _)).run b) w
      fun r w' => r.2 = b ∧ Held L N w' ∧ ∀ y ∈ r.1, ∀ c, y.2 = .inl c → Has w' c t := by
  induction l with
  | nil => exact fun w h => ⟨rfl, h, nofun⟩
  | cons j l ih =>
    intro w h
    rw [List.mapM_cons]
    refine Wo.lift fun c w₁ m₁ y w₂ m₂ c' w₃ m₃ => ?_
    have h₃ := ((h.step m₁ nofun).step m₂ nofun).step m₃ nofun
    have new : c.2 < c'.2 → Has w₃ c.2 t := fun lt => by
      refine m₃.has ?_
      rw [m₁.1, m₃.1, ← m₁.2] at *
      rcases m₂ with e | ⟨a, e, e'⟩
      · rw [e] at lt; exact (lt_irrefl _ lt).elim
      · exact ⟨a, by rw [Option.mem_def, e, List.getElem?_concat_length], by rw [e']⟩
    refine Wo.act ((ih w₃ h₃).both (F := fun w => c.2 < c'.2 → Has w c.2 t) (fun _ _ _ _ m f lt => m.has (f lt)) new fun r w' f v => ⟨v.1, v.2.1, fun y m e u => ?_⟩)
    rcases List.mem_cons.1 m with rfl | m
    · dsimp only at u; split_ifs at u with lt
      cases u; exact f lt
    · exact v.2.2 y m e u
theorem keeps_dealing (a : Proc G) : Keeps (D := D) (dealing i a) := by
  have last (b : Books D) : Keeps (D := D) (do
      let y := ((← get).dealt.lookup (a.rid, i)).getD {}
      let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
      let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do cell (.base (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
        else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
      pure (Word.deal y u v)) := by
    refine Only.keeps fun L N => Only.get fun _ _ => Only.bind (Only.mapM _ fun c => free_aid _) fun _ => Only.bind (Only.mapM _ fun j => ?_) fun _ => .ret
    split_ifs
    exacts [Free.bind (free_runKey _) fun _ => free_cell _, free_aid _]
  have mid : Keeps (D := D) (do
      let b ← get; let (t, root) := (b.roots.lookup a.rid).getD (a.t, fun _ => .inr 0)
      match b.dealt.lookup (a.rid, i), root i with
      | none, .inl no => do
        let named ← (each G.n fun j => if j ∈ G.corrupt then do
          let k ← b.runKey i j a.rid; pure (some (← cell (.base (.streams k i j)), ← cell (.base (.streams k j i)))) else pure none : Calls G _)
        let y ← Sealed.move (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩) (some (a.sown i, 0))
        modify fun b => { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders, none, false, none⟩) :: b.base }
      | _, _ => pure ()
      let y := ((← get).dealt.lookup (a.rid, i)).getD {}
      let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
      let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do cell (.base (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
        else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
      pure (Word.deal y u v)) := by
    refine Keeps.get fun b w h => ?_
    dsimp only; split
    swap; · exact (last b).1 b w h
    rename_i no _ e
    obtain ⟨⟨t, root⟩, hl⟩ : ∃ x, b.roots.lookup a.rid = some x := by
      rcases u : b.roots.lookup a.rid with _ | x
      · rw [u] at e; cases e
      · exact ⟨x, rfl⟩
    rw [hl] at e ⊢
    refine Wo.lift ((Held.pay h (P := fun _ => True) (Free.each fun j => ?_)).mono fun named w₁ v => Wo.lift fun y w₂ m => Wo.act ((last b).1 _ w₂ ?_))
    · split_ifs
      exacts [Free.bind (free_runKey _) fun _ => Free.bind (free_cell _) fun _ => Free.bind (free_cell _) fun _ => trivial, trivial]
    have has := v.2.task _ _ _ hl i no e
    have next := v.2.step m fun c r p x u hx _ => by
      cases u
      obtain ⟨x', hx', tk⟩ := has
      cases hx.symm.trans hx'
      rw [tk]; exact hl
    refine ⟨next.root, next.task, fun c ⟨x, mx, u⟩ => ?_⟩
    rcases List.mem_cons.1 mx with rfl | mx
    · exact u ▸ m.settles has
    · exact next.firm c ⟨x, mx, u⟩
  refine Keeps.get fun b w h => ?_
  split
  swap; · exact mid.1 b w h
  rename_i nil
  have nil : b.roots.lookup a.rid = none := Option.isNone_iff_eq_none.1 nil
  refine Wo.act ((starts a.t _ b w h).mono fun r w' ⟨e, v, new⟩ => Wo.act (mid.1 _ w' ?_))
  rw [e]
  refine ⟨fun x m bt r hr => ?_, fun rid t root u j c s => ?_, v.firm⟩
  · have old := v.root x m bt r hr
    have ne : r.sid ≠ a.rid := fun u => by rw [u, nil] at old; cases old
    simpa only [List.lookup_cons, beq_eq_false_iff_ne.2 ne] using old
  · by_cases q : rid = a.rid
    · subst q
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at u
      obtain ⟨rfl, rfl⟩ := u
      rcases z : r.1.lookup j with _ | y
      · simp [z] at s
      · exact new _ (pair_mem z) c (by simpa [z] using s)
    · exact v.task rid t root (by simpa only [List.lookup_cons, beq_eq_false_iff_ne.2 q] using u) j c s
theorem keeps_truly (a a' : Proc G) (x : Input G V) (y) : Keeps (D := D) (truly i a a' x y) := by
  unfold truly; split
  · exact Keeps.bind (keeps_dealing _) fun _ => Only.keeps fun _ _ => Only.bind (Only.modify fun _ v => v) fun _ => .ret
  · exact Only.keeps fun _ _ => only_sealing _
  · exact Only.keeps fun _ _ => only_stopping _
  · exact Only.keeps fun _ _ => Only.map (only_tagged ..)
  · exact Only.keeps fun _ _ => only_speaking ..
  · exact Only.keeps fun _ _ => .ret
theorem top_front (x) {w} (h : Top b w) : Wo (front x b) w fun r w' => Top r.2 w' := by
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact Wo.bind ((Held.pay h (free_online _)).mono fun _ _ v => v.2)
  · exact Wo.bind ((Held.pay h (free_ask _)).mono fun _ _ v => v.2)
  · rw [front]; split_ifs
    swap; · exact h
    rw [stepping_run]
    refine Wo.bind (Wo.bind ((Held.pay h (free_shadow x)).mono fun y w' v => Keeps.out ?_ _ w' v.2))
    unfold afterShadow; split
    swap; · exact Only.keeps fun _ _ => .ret
    split
    exacts [Keeps.map (keeps_truly ..), Only.keeps fun _ _ => .ret]
  · exact h
  · exact x.elim
end MoulinMajority.Sealed.Identify.Root
