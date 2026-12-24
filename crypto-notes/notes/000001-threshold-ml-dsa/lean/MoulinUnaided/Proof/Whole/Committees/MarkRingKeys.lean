import MoulinUnaided.Proof.Whole.Channels.LateRingEnds
import MoulinUnaided.Proof.Whole.Committees.MarkRingInv
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Ring
open Classical Finset Function
variable {G : Setup} {T : Kinds} {N : Hosts G} {I Q₀ Z β ι : Type} {R₀ : Q₀ → Type} {B : Net G T I R₀}

structure Eye (B : Net G T I R₀) (Z : Type) where
  (Good lost : Z → Prop) (see : Z → Look G T) (aim : Z → B.Q → Option (Aim G T)) (head : T.D → T.Sid)
def Aimed (head : T.D → T.Sid) (m : Look G T) (a : Aim G T) : Prop := (a.step ≠ .start → m.born a.run = some (a.seat, a.task)) ∧
  ∀ d y, a.step = .test (.inl .final) d y → ∀ r ∈ m.rid a.run, r = head d
def Grew (v v' : Vault N T) : Prop := More v v' ∧ (v.lost → v'.lost)
def Did : (y : Svc N T) → y.Reply → Vault N T → Vault N T → Prop
  | .pair s .., r, v, v' => Hosted v.host s → Clean v' r
  | .agree h h', _, v, v' => v'.lost ∨ v.key h = v.key h'
  | .lose, _, _, v' => v'.lost
  | _, _, _, _ => True
def bound : Low B N → Vault N T → Vault N T
  | .svc (.bind h), v => { v with host := fun j => (v.host j).or (h j) } | _, v => v
theorem bound_lost (y : Low B N) (v : Vault N T) : (bound y v).lost = v.lost := by unfold bound; split <;> rfl
variable (E : Eye B Z)
def Eye.does : (y : Low B N) → Z × Vault N T → y.Reply → Z × Vault N T → Prop
  | .aim x, w, a, w' => w'.1 = w.1 ∧ a = E.aim w.1 x ∧ (E.Good w.1 → ∀ b ∈ a, Aimed E.head (E.see w.1) b)
  | .go x .., w, r, w' => E.Good w.1 → E.lost w'.1 ∨ E.Good w'.1 ∧ Went (E.see w.1) (E.aim w.1 x) r.2 (E.see w'.1)
  | .ora x, w, _, w' => B.free x → w'.1 = w.1
  | .logged i n d _, w, b, w' => w'.1 = w.1 ∧ (b → E.Good w.1 → n = .inl .final → ∀ c j t, (E.see w.1).Is c j t (E.head d) →
      ∃ c', (E.see w.1).Is c' i t (E.head d))
  | .sealed .., w, _, w' => w'.1 = w.1
  | .refit .., w, _, w' => (E.Good w.1 → E.Good w'.1) ∧ E.see w'.1 = E.see w.1
  | .svc y, w, r, w' => w'.1 = w.1 ∧ Did y r w.2 w'.2
def Eye.step (y : Low B N) (w : Z × Vault N T) (r : y.Reply) (w' : Z × Vault N T) : Prop :=
  (E.lost w.1 → E.lost w'.1) ∧ Grew (bound y w.2) w'.2 ∧ E.does y w r w'
def Eye.Safe (u : Notes N T) (w : Z × Vault N T) : Prop := (w.2.lost ∨ E.lost w.1) ∨ E.Good w.1 ∧ Inv u (E.see w.1) w.2
def Mild (w w' : Z × Vault N T) : Prop := w'.1 = w.1 ∧ Grew w.2 w'.2
theorem Mild.refl (w : Z × Vault N T) : Mild w w := ⟨rfl, .refl _, id⟩
theorem Mild.trans (w w' w'' : Z × Vault N T) (h : Mild w w') (h' : Mild w' w'') : Mild w w'' :=
  ⟨h'.1.trans h.1, h.2.1.trans h'.2.1, h'.2.2 ∘ h.2.2⟩
def Calm (p : Lay B N β) : Prop := ∀ w, Ring.Ends E.step p w fun _ => Mild w
variable {E} {u : Notes N T} {w w' : Z × Vault N T}
theorem Eye.Safe.mild (h : E.Safe u w) (hm : Mild w w') : E.Safe u w' :=
  h.imp (Or.imp hm.2.2 (hm.1 ▸ id)) fun h => hm.1 ▸ ⟨h.1, h.2.more hm.2.1⟩
theorem lost_ends (p : Lay B N (β × Notes N T)) (h : w.2.lost ∨ E.lost w.1) : Ring.Ends E.step p w fun o => E.Safe o.2 :=
  (Ring.Ends.keeps (I := fun w => w.2.lost ∨ E.lost w.1) (fun y _ _ _ hs => Or.imp (fun l => hs.2.1.2 ((bound_lost y _).trans l)) hs.1) p h).mono fun _ _ => .inl
theorem Calm.pure (a : β) : Calm E (Pure.pure a : Lay B N β) := fun w => Mild.refl w
theorem Calm.svc (y : Svc N T) (hy : ∀ v, bound (B := B) (.svc y) v = v := by exact fun _ => rfl) : Calm E (OnHosts.svc (B := B) y) :=
  fun _ _ _ h => ⟨h.2.2.1, (congrArg (Grew · _) (hy _)).mp h.2.1⟩
theorem Calm.sealed (d i j) : Calm E (Coin.call (Low.sealed (B := B) (N := N) d i j)) := fun _ _ _ h => ⟨h.2.2, h.2.1⟩
theorem Calm.bind {γ : Type} {p : Lay B N β} {k : β → Lay B N γ} (h : Calm E p) (h' : ∀ a, Calm E (k a)) : Calm E (p >>= k) :=
  fun w => (h w).bind fun a w' hw => (h' a w').mono fun _ _ => Mild.trans _ _ _ hw
theorem Calm.next {γ : Type} {p : Lay B N β} {k : β → Lay B N γ} {P} (h : Calm E p)
    (h' : ∀ a w', Mild w w' → Ring.Ends E.step (k a) w' P) : Ring.Ends E.step (p >>= k) w P := (h w).bind h'
theorem Calm.ite {c : Prop} [Decidable c] {p p' : Lay B N β} (h : Calm E p) (h' : Calm E p') : Calm E (if c then p else p') :=
  fun w => .ite (fun _ => h w) fun _ => h' w
theorem Calm.family [Fintype ι] {p : ι → Lay B N β} (h : ∀ i, Calm E (p i)) : Calm E (Moulin.Engine.family p) := fun w =>
  (Ring.Ends.family Mild.refl Mild.trans (P := fun _ _ _ => True) w (fun _ _ _ _ _ _ => trivial)
    fun i s _ => (h i s).mono fun _ _ h => ⟨h, trivial⟩).mono fun _ _ h => h.1
theorem Calm.pairs {P d} {p : Party G → Party G → Lay B N β} (h : ∀ a b, Calm E (p a b)) : Calm E (OnHosts.pairs P d p) :=
  .family fun a => .family fun b => .ite (h a b) (.pure d)
variable {K : Kem} {pk : Host N → Bytes} {tab : Slot N → Bytes} {x : B.Q} {a : Aim G T} {e : Given G} {r : B.R x}
theorem refits {t n} {p : Lay B N (Party G → Party G → Streams T n)} (hp : Calm E p) (h : E.Safe u w) : Ring.Ends E.step
    (p >>= fun π => (fun r => (some (r, ({} : Shown G)), u)) <$> Coin.call (Low.refit x t n π r)) w fun o => E.Safe o.2 :=
  (hp w).bind fun _ _ hw => .map (.call fun _ _ hs => (h.mild hw).imp (Or.imp hs.2.1.2 hs.1) fun h =>
    ⟨hs.2.2.1 h.1, hs.2.2.2 ▸ h.2.more hs.2.1.1⟩)
theorem adds_plain {done} (h1 : done ≠ .started) (h2 : ∀ no, done ≠ .gated no) (h : E.Safe u w) :
    Ring.Ends E.step (adds K true tab x a e u r done) w fun o => E.Safe o.2 := by
  unfold adds
  dsimp only
  split
  · exact (h1 rfl).elim
  · refine Calm.next (.family fun _ => .ite ?_ (.pure _)) fun _ w' hw =>
      Calm.next (.family fun _ => .ite (.ite ?_ ?_) (.pure _)) fun _ _ hw' => .pure ((h.mild hw).mild hw')
    exacts [.svc _, .bind (.sealed _ _ _) fun _ => .bind (.svc _) fun _ => .pure _,
      .bind (.pure _) fun _ => .bind (.svc _) fun _ => .pure _]
  · exact (h2 _ rfl).elim
  · exact .ite (fun _ => h) fun _ => refits (n := some _) (.pairs fun _ _ => .svc (.eval _ (.request _ _))) h
  · exact h
theorem goes {y} (hg : E.Good w.1) (h : Inv u (E.see w.1) w.2) (ha : E.aim w.1 x = some a)
    (start : a.step = .start → ∀ i ∉ G.C, Keyed a.task a.seat i → ∃ s ∈ u.slot a.task a.seat i, Hosted u.host s) (first : ∀ r l, a.step ≠ .first r l)
    (gate : ∀ d y, a.step = .test (.inl .final) d y → ∃ r, u.rid a.run = some r ∧ Agreed u w.2 (.inl r) (a.task.new \ G.C)) :
    Ring.Ends E.step (do let (r, done) ← Coin.call (Low.go x y); adds K true tab x a e u r done) w fun o => E.Safe o.2 := by
  refine Ring.Ends.bind (.call fun _ _ => id) fun ⟨r, done⟩ w' hs => ?_
  obtain hl | ⟨hg', hw⟩ := hs.2.2 hg
  · exact lost_ends _ (.inr hl)
  replace h := h.more hs.2.1.1
  rw [ha] at hw
  generalize e' : E.see w'.1 = m' at hw
  cases hw with
  | still h1 h2 => exact adds_plain h1 h2 (.inr ⟨hg', e' ▸ h⟩)
  | started hb hn =>
    refine .inr ⟨hg', e' ▸ h.started hn fun i hi hk => ?_⟩
    obtain ⟨s, hs, ho⟩ := start hb i hi hk
    exact ⟨s, by rw [if_neg (not_not.2 hk), if_neg hi, hs]; rfl, ho⟩
  | first hb => exact (first _ _ hb).elim
  | gated hb hn =>
    obtain ⟨rid, hr, hA⟩ := gate _ _ hb
    have : E.Safe _ w' := .inr ⟨hg', e' ▸ h.gated hn (hA.more hs.2.1.1)⟩
    simp only [adds, hr]
    exact .ite (fun _ => this) fun _ => refits (n := none) (.pairs fun _ _ => .bind (.svc _) fun _ => .bind (.svc _) fun _ => .pure _) this
theorem moves_first (hg : E.Good w.1) (h : Inv u (E.see w.1) w.2) (ha : E.aim w.1 x = some a) (hA : Aimed E.head (E.see w.1) a)
    {rid label} (hs : a.step = .first rid label) : Ring.Ends E.step (moves K true pk tab x a e u) w fun o => E.Safe o.2 := by
  simp only [moves, hs]
  refine .ite (fun _ => .inr ⟨hg, h.dropped _⟩) fun _ => Ring.Ends.bind (.call fun _ _ => id) fun ⟨r, done⟩ w' hs' => ?_
  obtain hl | ⟨hg', hw⟩ := hs'.2.2 hg
  · exact lost_ends _ (.inr hl)
  replace h := h.more hs'.2.1.1
  have hb := hA.1 (by rw [hs]; nofun)
  rw [ha] at hw
  generalize e' : E.see w'.1 = m' at hw
  cases hw with
  | still _ _ h3 =>
    refine .ite (fun _ => .inr ⟨hg', e' ▸ h⟩) fun hc => ?_
    cases done <;> first | exact (h3 a rfl _ _ hs _ _ _ rfl).elim | exact (hc nofun).elim
  | started hb | gated hb => cases hs.symm.trans hb
  | first hb' hn new =>
    cases hs.symm.trans hb'
    refine .ite (fun hc => (hc rfl).elim) fun _ => (Ring.Ends.family Mild.refl Mild.trans
      (P := fun i n s => i ∉ G.C → Keyed a.task a.seat i → Clean s.2 n) w'
      (fun _ _ _ _ hp hm hi hk => ((hp hi hk).more hm.2.1).1) fun i s hm => ?_).bind fun ring w₂ h₂ => adds_plain nofun nofun
        (.inr (h₂.1.1 ▸ ⟨hg', e' ▸ (h.more h₂.1.2.1).first hb hn new fun i => h₂.2 i⟩))
    have own {o} (e : (if Keyed a.task a.seat i then u.own a.run i else none) = o) (ho : ∀ s, o ≠ some (.inl s)) {p : Prop}
        (hi : i ∉ G.C) (hk : Keyed a.task a.seat i) : p :=
      let ⟨s, hs, _⟩ := h.own _ _ _ hb i hi hk; (ho s (e.symm.trans ((if_pos hk).trans hs))).elim
    split
    · next e =>
      refine .call fun _ _ hs => ⟨⟨hs.2.2.1, hs.2.1⟩, fun hi hk => hs.2.2.2 ?_⟩
      obtain ⟨s', hs', ho⟩ := h.own _ _ _ hb i hi hk
      cases ((if_pos hk).symm.trans e).symm.trans hs'
      exact hm.2.1.2 ▸ h.host ▸ ho
    · next e =>
      split
      exacts [(Calm.svc _ (fun _ => rfl) s).mono fun _ _ h => ⟨h, own e nofun⟩, ⟨.refl _, own e nofun⟩]
    · next e => exact ⟨.refl _, own e nofun⟩
theorem agrees {P : Finset (Party G)} {key : Party G → Party G → ℕ} (w : Z × Vault N T) :
    Ring.Ends E.step (pairs (B := B) (N := N) P () fun a b => svc (.agree (key a b) (key b a))) w fun _ s => Mild w s ∧ ∀ a b, a < b →
      a ∈ P \ G.C → b ∈ P \ G.C → s.2.lost ∨ (Clean w.2 (key a b) → Clean w.2 (key b a) → w.2.key (key a b) = w.2.key (key b a)) := by
  refine Ring.Ends.family Mild.refl Mild.trans (P := fun a _ s => ∀ b, a < b → a ∈ P \ G.C → b ∈ P \ G.C → s.2.lost ∨
    (Clean w.2 (key a b) → Clean w.2 (key b a) → w.2.key (key a b) = w.2.key (key b a))) w
    (fun _ _ _ _ h hm b h1 h2 h3 => (h b h1 h2 h3).imp_left hm.2.2) fun a s hs => ?_
  refine Ring.Ends.family Mild.refl Mild.trans (P := fun b _ s => a < b → a ∈ P \ G.C → b ∈ P \ G.C → s.2.lost ∨
    (Clean w.2 (key a b) → Clean w.2 (key b a) → w.2.key (key a b) = w.2.key (key b a))) s
    (fun _ _ _ _ h hm h1 h2 h3 => (h h1 h2 h3).imp_left hm.2.2) fun b s' hs' => ?_
  refine .ite (fun _ => .call fun _ _ h => ⟨⟨h.2.2.1, h.2.1⟩, fun _ _ _ => h.2.2.2.imp_right fun e c c' => ?_⟩)
    fun h => ⟨.refl _, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  have hp := hs.2.1.trans hs'.2.1
  rw [← (c.more hp).2, ← (c'.more hp).2, e]
theorem moves_test (hg : E.Good w.1) (h : Inv u (E.see w.1) w.2) (ha : E.aim w.1 x = some a) (hA : Aimed E.head (E.see w.1) a)
    {n d y} (hs : a.step = .test n d y) : Ring.Ends E.step (moves K true pk tab x a e u) w fun o => E.Safe o.2 := by
  cases hr : u.rid a.run with
  | none => simp only [moves, hs, hr]; exact .inr ⟨hg, h⟩
  | some rid =>
  have hI : (E.see w.1).Is a.run a.seat a.task rid := ⟨hA.1 (by simp [hs]), h.rid ▸ hr⟩
  have rest {p : Lay B N (Party G → Dealt)} (hp : Calm E p) {w'} (hw : Mild w w')
      (ht : w'.2.lost ∨ (n = .inl .final → Agreed u w.2 (.inl rid) (a.task.new \ G.C))) : Ring.Ends E.step (p >>= fun s => do
        let (r, done) ← Coin.call (Low.go x (∑ i, s i)); adds K true tab x a e u r done) w' fun o => E.Safe o.2 := by
    refine hp.next fun s w₂ h₂ => ?_
    obtain hl | ht := ht
    · exact lost_ends _ (.inl (h₂.2.2 hl))
    have hm := hw.trans _ _ _ h₂
    exact goes (hm.1 ▸ hg) (hm.1 ▸ h.more hm.2.1) (hm.1 ▸ ha) (by simp [hs]) (by simp [hs]) fun d' y' e' =>
      ⟨rid, hr, (ht (by cases hs.symm.trans e'; rfl)).more hm.2.1⟩
  have seals : Calm E (family fun i => if n = .inl .one ∧ a.seat ∈ a.task.new ∧ i ∈ (a.task.old \ G.C).erase a.seat then do
      pure (e.seals i - (← svc (B := B) (N := N) (.eval (u.key (.inl rid) a.seat i) (.encryption rid i a.seat))) -
        (← if true then Coin.call (Low.sealed d i a.seat) else pure 0)) else pure (e.opened n a.task a.seat i)) :=
    .family fun _ => .ite (.bind (.svc _) fun _ => .ite (.bind (.sealed _ _ _) fun _ => .pure _) (.bind (.pure _) fun _ => .pure _)) (.pure _)
  simp only [moves, hs, hr]
  refine Calm.next (fun w => Ring.Ends.allM Mild.refl Mild.trans (fun i s => Calm.svc (.test ..) (fun _ => rfl) s) _ w) fun ok w₁ h₁ =>
    .ite (fun _ => Eye.Safe.mild (.inr ⟨hg, h.dropped _⟩) h₁) fun _ => .ite (fun _ => ?_) fun h => (h trivial).elim
  refine Ring.Ends.bind (Ring.Ends.family Mild.refl Mild.trans (P := fun i _ s => i ∈ (senders a.task n).erase a.seat \ G.C → s.2.lost ∨
    (n = .inl .final → ∃ c, (E.see w.1).Is c i a.task rid)) w₁ (fun _ _ _ _ h hm hi => (h hi).imp_left hm.2.2) fun i s hm => ?_)
    fun _ w₂ h₂ => ?_
  · refine .ite (fun _ => Ring.Ends.bind (.call fun _ _ => id) fun b s' hb => ?_) fun hi => ⟨.refl _, fun h => (hi h).elim⟩
    have m : Mild s s' := ⟨hb.2.2.1, hb.2.1⟩
    refine .ite (fun _ => .call fun _ _ h => ⟨m.trans _ _ _ ⟨h.2.2.1, h.2.1⟩, fun _ => .inl h.2.2.2⟩)
      fun hb' => ⟨m, fun _ => .inr fun hn => ?_⟩
    have e : s.1 = w.1 := hm.1.trans h₁.1
    obtain rfl : rid = E.head d := hA.2 d y (hn ▸ hs) rid hI.2
    exact e ▸ hb.2.2.2 (not_not.1 hb') (e ▸ hg) hn _ _ _ (e ▸ hI)
  have m₂ := h₁.trans _ _ _ h₂.1
  refine .ite (fun hn => Ring.Ends.bind (agrees w₂) fun _ w₃ h₃ => rest seals (m₂.trans _ _ _ h₃.1) ?_)
    fun hn => rest seals m₂ (.inr fun e => (hn e).elim)
  refine (Classical.em _).imp_right fun hl _ => h.agreed (fun i hi => ?_) fun i j lt hi hj c c' => ?_
  · by_cases ei : i = a.seat
    · exact ⟨_, ei ▸ hI⟩
    · exact (h₂.2 i (mem_sdiff.2 ⟨mem_erase.2 ⟨ei, hn ▸ mem_union_right _ (mem_sdiff.1 hi).1⟩, (mem_sdiff.1 hi).2⟩)).resolve_left
        (mt h₃.1.2.2 hl) hn
  · have up {i} (hi : i ∈ a.task.new \ G.C) : i ∈ (a.task.old ∪ a.task.new) \ G.C :=
      mem_sdiff.2 ⟨mem_union_right _ (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩
    rw [← (c.more m₂.2.1).2, ← (c'.more m₂.2.1).2]
    exact (h₃.2 i j lt (up hi) (up hj)).resolve_left hl (c.more m₂.2.1).1 (c'.more m₂.2.1).1
theorem layer_keeps (nb : ℕ) (x : Up B N) (h : E.Safe u w) : Ring.Ends E.step (layer K nb true pk tab x u) w fun o => E.Safe o.2 := by
  obtain hl | ⟨hg, h⟩ := id h
  · exact lost_ends _ hl
  have safe : E.Safe u w := .inr ⟨hg, h⟩
  cases x with
  | ora x => exact .ite (fun hx => .map (.call fun _ _ hs => safe.mild ⟨hs.2.2 hx, hs.2.1⟩)) fun _ => safe
  | seat k =>
    exact .map (.call fun _ _ hs => .inr ⟨hs.2.2.1 ▸ hg, hs.2.2.1 ▸ (h.seated k).more hs.2.1.1⟩)
  | outside a ct y => exact .ite (fun _ => .map ((Calm.svc _ (fun _ => rfl) w).mono fun _ _ => safe.mild)) fun _ => safe
  | go x e =>
    refine Ring.Ends.bind (.call fun _ _ => id) fun a w₁ ⟨_, hv, e₁, ha, hA⟩ => ?_
    rw [← e₁] at hg h ha hA
    replace h := h.more hv.1
    cases a with
    | none =>
      refine .map (.call fun r w₂ hs => (hs.2.2 hg).elim (.inl ∘ .inr) fun ⟨hg', hw⟩ => .inr ⟨hg', ?_⟩)
      rw [← ha] at hw
      generalize E.see w₂.1 = m', r.2 = done at hw
      cases hw
      exact h.more hs.2.1.1
    | some a =>
      have hA := hA hg a rfl
      refine .ite (fun _ => .inr ⟨hg, h⟩) fun _ => ?_
      cases hs : a.step with
      | first => exact moves_first hg h ha.symm hA hs
      | test => exact moves_test hg h ha.symm hA hs
      | other => simp only [moves, hs]; exact goes hg h ha.symm (by simp [hs]) (by simp [hs]) (by simp [hs])
      | start =>
        simp only [moves, hs]
        refine .ite (fun hc => goes hg h ha.symm (fun _ i hi hk => ?_) (by simp [hs]) (by simp [hs])) fun _ => .inr ⟨hg, h⟩
        obtain ⟨s, e, -⟩ : ∃ s ∈ u.slot a.task a.seat i, _ := if_neg hi ▸ hc.2.1 i hk
        obtain ⟨b, hb, e'⟩ := Option.bind_eq_some_iff.1 e
        refine ⟨s, e, ?_⟩
        dsimp only at e'
        split at e' <;> cases e'
        exact ⟨hc.1, hb⟩
  | aside =>
    exact .ite (fun _ => Calm.next (.svc _) fun _ w' hw => .map ((Calm.svc _ (fun _ => rfl) w').mono fun _ _ => (safe.mild hw).mild))
      fun _ => safe
  | _ => exact .map ((Calm.svc _ (fun _ => rfl) w).mono fun _ _ => safe.mild)
end MoulinUnaided.Whole.Pairwise.OnHosts.Ring
