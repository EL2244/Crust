import MoulinCores.Proof.Engine.SimLatePoints

/-! # The points in a signer's results are those that the named points and the vault's values fix -/
noncomputable section
namespace MoulinCores.Run.AfterMessage
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {s : F.Home C C'} {f : (F.setting C C').Func} {name : ℕ → Option F.Dg} {T : Tab (ZV F C C')} {s₁ : Vec 5 ℤ}

/-- What a signer has from a pass. -/
structure Took (X : F.Rules C C') (s₁ : Vec 5 ℤ) (s : F.Home C C') (f : (F.setting C C').Func) (name : ℕ → Option F.Dg) (j : p.Party) (n : ℕ)
    (o : F.Order) (rid : F.Dg) (B : (F.setting C C').Record) (y : (F.setting C C').Outs) : Prop where
  named : At s f name n o rid B
  first : ∃ g, B.first = some (g, y)
  result : ∃ g got, s.results j n = some (B.result (fit (f.streams B.req.prog rid) B rid) 0 rid j g got y)
  signer : j ∈ p.signers o.crew ∧ j ∉ C
  req : B.req = o.request (X.layout o)
  size : o.size ≤ F.most
  done : Done (f.streams B.req.prog rid) B o
  fair : Fair (o.program' (X.layout o)) s₁ (B.hand (f.streams B.req.prog rid))
  near : Given X → ∀ g got, (B.result (fit (f.streams B.req.prog rid) B rid) 0 rid j g got y).shown = (B.result (f.streams B.req.prog rid) 0 rid j g got y).shown ∧
    ∀ k m, k ≠ .low → k ≠ .high → B.outputs (fit (f.streams B.req.prog rid) B rid) 0 rid k m = B.outputs (f.streams B.req.prog rid) 0 rid k m
theorem took (hs : Sound X s₁ f T) (hn : Names N s f name) {j n} (h : s.desk.book.status j n = .passed) :
    ∃ o rid B y, Took X s₁ s f name j n o rid B y := by
  obtain ⟨out, e⟩ := Option.isSome_iff_exists.1 ((hn.results j n).1.2 h)
  obtain ⟨-, m, hm, hst⟩ := (hn.results j n).2 out e
  obtain ⟨-, -, o, rid, B, hat, hj, hr⟩ := hn.runs.1 j m n hm
  obtain ⟨rid', B', y, got, e₁, e₂, e₃, e₄⟩ := hs.passed j m out hst
  have hf : ∃ y', B.first = some (out.digest, y') := by
    rcases hr with hr | hr | ⟨r, hr⟩ | ⟨out', B'', y', a, b, c⟩
    iterate 3 rw [hst] at hr; cases hr
    rw [hst] at a; cases a
    obtain rfl := Option.some.inj (b.symm.trans hat.2.2.1)
    exact ⟨y', c⟩
  obtain ⟨y', hf⟩ := hf
  obtain ⟨hd, -, hu⟩ := hs.first rid B o _ y' hat.2.2.1 hat.2.2.2 hf
  obtain rfl := hu rid' B' y e₁ e₂
  obtain rfl := Option.some.inj (e₁.symm.trans hat.2.2.1)
  obtain ⟨o', a, b, c, -, -, d, -, k⟩ := hs.request _ _ e₁
  obtain rfl := Sum.inl.inj (a.symm.trans hat.2.2.2)
  exact ⟨o', rid', B', y, hat, ⟨_, e₂⟩, ⟨_, got, e.trans (congrArg some (e₄ 0))⟩, ⟨hj, (k j e₃).1⟩, c, b, hd, by generalize f.streams B'.req.prog rid' = t; have := d t; rwa [c] at this,
    fun G _ _ => ⟨(hs.result_fit valuesLoose G e₁ ..).1, fun k m a b => hs.outputs_fit valuesLoose G e₁ _ _ m a b⟩⟩

variable {j : p.Party} {n : ℕ} {o : F.Order} {rid : F.Dg} {B : (F.setting C C').Record} {y : (F.setting C C').Outs}
theorem Took.point_fit (h : Took X s₁ s f name j n o rid B y) (a : F.Index) (k : Sort') (m : F.Index → F.Made k) {v : (F.kind k).P}
    (hv : (B.outputs (fit (f.streams B.req.prog rid) B rid) 0 rid k (m a)).map (·.2) = some v) {z}
    (hz : ∀ u, o.out (C := C) (C' := C') k (m a) = some u → u.wire.slot = z) :
    s.point j (n, a) k m = (F.kind k).pts.fill ((F.kind k).slot z) C'.1 v (y k (m a)) j := by
  obtain ⟨g, got, e⟩ := h.result
  simp only [Home.point, a.2, dite_true, e, Option.bind_some, Record.result, Fin.eta]
  simp only [Record.outputs, Option.map_map] at hv
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv
  rw [hu, ← hz u (by rw [h.req] at hu; exact hu)]
  rfl
theorem Took.point (h : Took X s₁ s f name j n o rid B y) (G : Given X) (a : F.Index) (k : Sort') (m : F.Index → F.Made k) {v : (F.kind k).P}
    (hv : (B.outputs (f.streams B.req.prog rid) 0 rid k (m a)).map (·.2) = some v) {z}
    (hz : ∀ u, o.out (C := C) (C' := C') k (m a) = some u → u.wire.slot = z) (a₁ : k ≠ .low := by nofun) (a₂ : k ≠ .high := by nofun) :
    s.point j (n, a) k m = (F.kind k).pts.fill ((F.kind k).slot z) C'.1 v (y k (m a)) j :=
  let ⟨g, got, _⟩ := h.result
  h.point_fit a k m (by rw [(h.near G g got).2 k _ a₁ a₂]; exact hv) hz
theorem Took.value (h : Took X s₁ s f name j n o rid B y) (k : Sort') (m : F.Made k) :
    (B.outputs (f.streams B.req.prog rid) 0 rid k m).map (·.2) = (o.out k m).map fun u => (o.program' (X.layout o)).wire u.wire none (B.hand (f.streams B.req.prog rid))
      ((o.program' (X.layout o)).run (B.hand (f.streams B.req.prog rid)) (B.privs 0) B.named B.stage) := by
  simp only [Record.outputs, Record.run, Option.map_map]
  have e : B.req.prog = o.program' (X.layout o) := by rw [h.req]; rfl
  rw [e]; rfl
theorem Took.lead (G : Given X) (vs : ValuesShown) (h : Took X s₁ s f name j n o rid B y) (a : F.Index) (ha : o.Has .attempts a) (i) :
    s.lead j (n, a) i = (Order.sumOfCells a B.named i / 2 ^ (p.r - 4) : ℕ) := by
  obtain ⟨g, got, e⟩ := h.result
  have e' : B.req.prog = o.program' (X.layout o) := by rw [h.req]; rfl
  have role : ∃ S t w c, (o.program' (X.layout o)).role (.terms a) = .sum S t w c true := ⟨_, _, _, _, if_pos ha⟩
  obtain ⟨S, t, w, c, role⟩ := role
  have run := (vs p F C C' X o s₁ _ (B.privs 0) B.named B.stage G h.size h.fair).2.2.2 (.terms a) (by simp [Program.Formed, role])
  have round : (o.program' (X.layout o)).round (.terms a) = o.sends := by
    have : o.role (X.layout o) (.terms a) = _ := role
    simp only [Order.program', this]; rfl
  have st : o.sends ≤ B.stage := le_trans (show _ ≤ Order.depth _ from (le_max_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (by simp only [Order.depth, ha.1]; exact le_max_right _ _)))) h.done.stage
  rw [round, if_pos ⟨Nat.succ_pos _, st⟩] at run
  have : (B.result (f.streams B.req.prog rid) 0 rid j g got y).shown (.terms a) = B.named (.terms a) := by
    rw [← run]
    simp only [Record.result, Program.showing, Program.pub, Record.run, e', role]
  simp only [Home.lead, a.2, dite_true, e, Option.elim_some, Order.sumOfCells, Order.reply, Fin.eta, (h.near G g got).1, this]

theorem up_embE (b : Bit) : F.embE (F.bits.up b) = (b.val : F.K.Λ) := by
  rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) b with rfl | rfl
  · simp
  · exact (congrArg _ (map_one (ZMod.castHom (dvd_refl 2) F.E))).trans ((map_one _).trans (by simp [show (1 : ZMod 2).val = 1 from rfl]))
theorem fill_bit {a} (v : F.E) (z : p.Party → F.E) :
    F.embE (F.ptsE.fill (F.slotE a) C'.1 v z j) = F.K.pts.fill (F.K.slot a) C'.1 (F.embE v) (fun l => F.embE (z l)) j :=
  map_fill _ _ _ F.pointsE.1 (F.isSlotE a) (F.pointsE.2 a) ..
theorem slot_of_ite {α β : Type} {c : Prop} [Decidable c] {x u : α} {g : α → β} {z} (h : (if c then some x else none) = some u) (e : g x = z) :
    g u = z := by split_ifs at h; cases h; exact e
theorem slot_core (o : F.Order) (a i) : (o.coreWire (C := C) (C' := C') a i).slot = default := by unfold Order.coreWire; split_ifs <;> [cases List.finRange _; skip] <;> rfl

variable {W : Desk F.rings} {V : Vault p} {y' : Name → p.Party → Vec 5 Fq}
theorem New.kit {r : MoulinCores.Request p} {n : ℕ} {κ : Name} (h : r.New n (.kit κ)) : r.program = .kits ∧ κ.2 < r.size := by
  obtain ⟨i, hi, h⟩ := h
  split at h
  · obtain ⟨_, _, h⟩ := h; cases h
  · cases h
  · cases h; exact ⟨‹_›, hi⟩
theorem New.nonce {r : MoulinCores.Request p} {n : ℕ} {κ : Name} (h : r.New n (.nonce κ)) : r.program = .nonces ∧ κ.2 < r.size := by
  obtain ⟨i, hi, h⟩ := h
  split at h
  · obtain ⟨_, _, h⟩ := h; cases h
  · cases h; exact ⟨‹_›, hi⟩
  · cases h
/-- An item of a batch that the signer has passed. -/
theorem took_item (hs : Sound X s₁ f T) (hn : Names N s f name) {a : Name} {r : MoulinCores.Request p} {g}
    (h : s.desk.book.status j a.1 = .passed) (hr : s.desk.book.requests[a.1]? = some r) (hg : r.program = g ∧ a.2 < r.size) :
    ∃ o rid B y, ∃ i : F.Index, Took X s₁ s f name j a.1 o rid B y ∧ a = (a.1, (i : ℕ)) ∧ o.Has g i := by
  obtain ⟨o, rid, B, y, t⟩ := took hs hn h
  obtain ⟨e₁, -, e₃, -⟩ := hn.request _ o r t.named.1 hr
  exact ⟨o, rid, B, y, ⟨a.2, by have := t.size; omega⟩, t, rfl, e₁ ▸ hg.1, e₃ ▸ hg.2⟩

/-- **The message of a signer is that of the game on ideal batches.** -/
theorem send_eq (G : Given X) (vs : ValuesShown) (vo : ValuesOut) (hs : Sound X key.2.1 f T) (hn : Names N s f name) (hd : Desks s f name W)
    (hv : Secrets key s f name W V y') (W' : Desk F.rings) (e₁ : W'.named = W.named) (e₂ : W'.lead = W.lead) (l : Label)
    {r : MoulinCores.Request p} (hr : s.desk.book.requests[l.attempt.1]? = some r) {t v} (hp : s.desk.book.phase j l.attempt = some (t, v))
    (hk : Reads (p := p) l → s.desk.book.status j l.kit.1 = .passed ∧
      ∃ r, s.desk.book.requests[l.kit.1]? = some r ∧ r.New l.kit.1 (.kit l.kit)) (marks) (hm : marks = (W'.setting r l).marks) :
    ownSend C C'.1 ⟨r.crew, s.slots r l.attempt l.kit, marks, s.lead j l.attempt⟩ (s.points key j l.attempt (r.nonce l.attempt.2) l.kit) (s.noise l.attempt j) j l =
      send C C'.1 (W'.setting r l) (values key W' V l.attempt l.kit) (y' l.attempt j) j l := by
  obtain ⟨pa, ro, -⟩ := hn.phase j _ t v hp
  obtain ⟨⟨o₀, ho, hprog, hsize⟩, -⟩ := (hn.rounded _).1 ro
  obtain ⟨e₃, e₄, e₅, e₆⟩ := hn.request _ o₀ r ho hr
  obtain ⟨o, rid, B, y, a, tk, ea, has⟩ := took_item hs hn pa hr ⟨e₃.trans hprog, e₅ ▸ hsize⟩
  generalize hatt : l.attempt = att at *
  obtain ⟨n, i⟩ := att
  obtain rfl : i = a := congrArg Prod.snd ea
  obtain rfl : o₀ = o := Option.some.inj (ho.symm.trans tk.named.1)
  dsimp only at *
  have ro' : (n, (a : ℕ)) ∈ W.book.rounded := by rw [hd.book]; exact ro
  obtain ⟨g, hg⟩ := tk.first
  obtain ⟨hkey, hnamed, -⟩ := (hd.passed n).2 _ _ _ _ _ j tk.named hg pa
  obtain ⟨h₀, hkey⟩ := Option.isSome_iff_exists.1 hkey
  obtain ⟨-, k₁, k₂, k₃⟩ := hd.key h₀ hkey
  -- The nonce.
  obtain ⟨pn, r', hr', new, -⟩ := hn.carried j n r (.nonce (r.nonce a)) hr (by simp [pa]) ⟨e₃.trans hprog, a, e₅ ▸ hsize, .inl rfl⟩
  obtain ⟨o', rid', B', z, b, tn, eb, hasn⟩ := took_item hs hn (a := r.nonce a) pn hr' (New.nonce new)
  obtain ⟨g', hg'⟩ := tn.first
  obtain ⟨-, hnamed', -⟩ := (hd.passed _).2 _ _ _ _ _ j tn.named hg' pn
  have plan := (hv.tries n _ _ _ r a tk.named tk.done.born has hr).1
  have noise : y' (n, a) j = s.noise (n, a) j := by
    rw [hv.noise, if_pos ((hd.entered _ j).2 ⟨_, _, _, tk.named, hprog, hsize, tk.signer.1, tk.done.given j ((G.frame.roles _).1 tk.signer.1)
      tk.signer.2 _ (Nat.succ_pos _) (.sends hprog)⟩)]
  rw [noise]
  have hb : (r.nonce a).2 = b := congrArg Prod.snd eb
  refine ownSend_eq C C'.1 _ _ _ _ _ _ j l _ _ rfl hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext i
    show _ = W'.lead l.attempt i
    rw [tk.lead G vs a has, e₂, hatt, hd.lead _ _ _ _ a tk.named ro']
  · intro e
    have := tk.point G a .bit (fun a => .inr (.inl (a, e))) ((hv.rounded _ _ _ _ a 0 e.1 tk.named ro').2 e.2)
      (z := o₀.bitSlot a e.1) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
    simp only [Home.points, Desk.setting, Desk.holds, values, hatt, e₁, e₂, hnamed, Option.elim_some, holds, a.2, dite_true, Fin.eta]
    rw [this]
    exact (fill_bit _ _).trans (by rw [up_embE]; rfl)
  · intro e
    have := tk.point G a .residue (fun a => (true, a, e)) (hv.rounded _ _ _ _ a 0 e tk.named ro').1
      (z := default) fun u hu => slot_of_ite (g := (·.wire.slot)) hu (slot_core _ _ _)
    simp only [Home.points, Desk.setting, Desk.holds, values, hatt, e₁, hnamed, Option.elim_some, holds, a.2, dite_true, Fin.eta]
    rw [this]
    exact map_fill _ _ _ G.frame.points.1 (F.isSlotQ _) (G.frame.slots.1 _) ..
  · intro e
    simp only [Home.points, Desk.setting, Desk.holds, values, e₁, hkey, Option.elim_some, k₁]
  · intro e
    simp only [Home.points, Desk.setting, Desk.holds, values, e₁, hkey, Option.elim_some, k₂]
  · intro e
    have val := ((vo p F C C' X o' key.2.1 _ (B'.privs 0) B'.named B'.stage G tn.size tn.fair tn.done.stage b).1 hasn).2 e
    have := tn.point G b .wide (fun a => (a, some e)) ((tn.value .wide (b, some e)).trans val)
      (z := default) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
    have hx := hv.nonces _ _ _ _ b tn.named tn.done.born hasn
    rw [← eb] at this hx
    simp only [Home.points, Desk.setting, Desk.holds, values, hatt, e₁, hnamed', Option.elim_some, holds, hb, b.2, dite_true, Fin.eta, plan, hx]
    rw [this]
    exact map_fill _ _ _ G.frame.points.2 (F.isSlotP _) (G.frame.slots.2 _) ..
  · intro e
    simp only [Home.points, Desk.setting, Desk.holds, values, e₁, hkey, Option.elim_some, k₃]
  · intro hl
    obtain ⟨pk, rk, hrk, newk⟩ := hk hl
    obtain ⟨ok, ridk, Bk, zk, c, tc, ec, hasc⟩ := took_item hs hn (a := l.kit) pk hrk (New.kit newk)
    obtain ⟨gk, hgk⟩ := tc.first
    obtain ⟨-, hnamedk, -⟩ := (hd.passed _).2 _ _ _ _ _ j tc.named hgk pk
    obtain ⟨v₁, v₂⟩ := (vo p F C C' X ok key.2.1 _ (Bk.privs 0) Bk.named Bk.stage G tc.size tc.fair tc.done.stage c).2.1 hasc
    have hx := hv.kits _ _ _ _ c tc.named tc.done.born hasc
    have hc : l.kit.2 = c := congrArg Prod.snd ec
    rw [← ec] at hx
    refine ⟨?_, fun e => ?_⟩
    · have := tc.point G c .wide (fun a => (a, none)) ((tc.value .wide (c, none)).trans v₁)
        (z := default) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
      rw [← ec] at this
      simp only [Home.points, Desk.setting, Desk.holds, values, e₁, hnamedk, Option.elim_some, holds, hc, c.2, dite_true, Fin.eta, hx]
      rw [this]
      exact map_fill _ _ _ G.frame.points.2 (F.isSlotP _) (G.frame.slots.2 _) ..
    · have := tc.point G c .bit (fun a => .inr (.inr (a, e))) ((tc.value .bit (.inr (.inr (c, e)))).trans (v₂ e))
        (z := F.kitSlot c) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
      rw [← ec] at this
      simp only [Home.points, Desk.setting, Desk.holds, values, e₁, hnamedk, Option.elim_some, holds, hc, c.2, dite_true, Fin.eta, hx]
      rw [this]
      refine (fill_bit _ _).trans ?_
      rw [apply_ite F.embE, map_one, map_zero]; rfl
  · intro e
    simp only [Home.slots, Desk.setting, Desk.holds, hatt, e₁, hnamed, Option.elim_some, holds, a.2, dite_true, Fin.eta, Order.bitSlot,
      MoulinCores.Request.blockAt]
    rcases hc : o₀.carried a (p.slot e.1) with _ | w
    · rw [((e₆ a has).2 _).1 hc]; rfl
    · obtain ⟨n', -, cr⟩ := ((e₆ a has).2 _).2 w hc
      rw [cr]; rfl
  · intro e
    simp only [Home.slots, Desk.setting, Desk.holds, hatt, e₁, hnamed, Option.elim_some, holds, a.2, dite_true]
  · intro e
    simp only [Home.slots, Desk.setting, Desk.holds, e₁, hkey, Option.elim_some, k₁]
  · intro e
    simp only [Home.slots, Desk.setting, Desk.holds, e₁, hkey, Option.elim_some, k₂]
  · intro e
    simp only [Home.slots, Desk.setting, Desk.holds, hatt, e₁, hnamed', Option.elim_some, holds, hb, b.2, dite_true]
  · intro e
    simp only [Home.slots, Desk.setting, Desk.holds, e₁, hkey, Option.elim_some, k₃]
  · intro hl
    obtain ⟨pk, rk, hrk, newk⟩ := hk hl
    obtain ⟨ok, ridk, Bk, zk, c, tc, ec, -⟩ := took_item hs hn (a := l.kit) pk hrk (New.kit newk)
    obtain ⟨gk, hgk⟩ := tc.first
    obtain ⟨-, hnamedk, -⟩ := (hd.passed _).2 _ _ _ _ _ j tc.named hgk pk
    have hc : l.kit.2 = c := congrArg Prod.snd ec
    simp only [Home.slots, Desk.setting, Desk.holds, e₁, hnamedk, Option.elim_some, holds, hc, c.2, dite_true, implies_true, and_self]

end MoulinCores.Run.AfterMessage
