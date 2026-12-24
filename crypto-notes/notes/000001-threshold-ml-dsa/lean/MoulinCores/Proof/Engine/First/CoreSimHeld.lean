import MoulinCores.Proof.Engine.First.CoreSimValues

/-! # The calls that read what a party holds give one answer on both sides -/
noncomputable section
namespace MoulinCores.Run.CoreSide
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Core AfterMessage
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {s : F.Home C C'} {f : (F.setting C C').Func} {T T' : Tab (ZV F C C')} {c : F.Copy C C'} {W : Desk F.rings} {V : Vault p}
  {y' : Name → p.Party → Vec 5 Fq} {K : p.Party → F.Weights} {j : p.Party}
variable (vs : ValuesShown) (vo : ValuesOut) (vl : ValuesLoose) (G : Given X) (R : Rel N X key ((s, f), T) ((c, W, V, y'), T'))
include R

/-- An item that the signer owns, with its named points. -/
theorem owned {a : Name} {g} (h : Owns s.toFront j a g) : ∃ o rid B y, ∃ i : F.Index, Took X key.2.1 s f c.name j a.1 o rid B y ∧ a = (a.1, (i : ℕ)) ∧
    o.Has g i ∧ c.orders[a.1]? = some o ∧ outs c a.1 = y := by
  obtain ⟨h, r, hr, hg⟩ := h
  obtain ⟨o, rid, B, y, i, t, e, has⟩ := took_item R.sound R.names h hr hg
  obtain ⟨g, fi⟩ := t.first
  exact ⟨o, rid, B, y, i, t, e, has, (congrArg (·.orders[a.1]?) R.front).trans t.named.1, outs_eq R t.named fi⟩
include G vo in
theorem product_eq {a ν κ : Name} (h : Owns s.toFront j ν .nonces) : (s.points key j a ν κ).product = (heldR key c (W, V, y') K j a ν κ).points.product := by
  obtain ⟨o, rid, B, y, b, t, eb, has, ho, hy⟩ := owned R h
  funext e
  have val := ((vo p F C C' X o key.2.1 _ (B.privs 0) B.named B.stage G t.size t.fair t.done.stage b).1 has).2 e
  have := t.point G b .wide (fun a => (a, some e)) ((t.value .wide (b, some e)).trans val)
    (z := default) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
  have hx := R.secrets.nonces _ _ _ _ b t.named t.done.born has
  have hb : ν.2 = b := congrArg Prod.snd eb
  rw [← eb] at this hx
  dsimp only at hx
  simp only [Home.points, heldR, Rings.Outputs.zip, ho, hy, Option.elim_some, holds, hb, b.2, dite_true, Fin.eta, hx]
  rw [this]
  exact map_fill _ _ _ G.frame.points.2 (F.isSlotP _) (G.frame.slots.2 _) ..
include G vo in
theorem kit_eq {a ν κ : Name} (h : Owns s.toFront j κ .kits) : (s.points key j a ν κ).mask = (heldR key c (W, V, y') K j a ν κ).points.mask ∧
    (s.points key j a ν κ).cells = (heldR key c (W, V, y') K j a ν κ).points.cells := by
  obtain ⟨o, rid, B, y, b, t, eb, has, ho, hy⟩ := owned R h
  obtain ⟨v₁, v₂⟩ := (vo p F C C' X o key.2.1 _ (B.privs 0) B.named B.stage G t.size t.fair t.done.stage b).2.1 has
  have hx := R.secrets.kits _ _ _ _ b t.named t.done.born has
  have hb : κ.2 = b := congrArg Prod.snd eb
  rw [← eb] at hx
  dsimp only at hx
  refine ⟨?_, funext fun e => ?_⟩
  · have := t.point G b .wide (fun a => (a, none)) ((t.value .wide (b, none)).trans v₁)
      (z := default) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
    rw [← eb] at this
    simp only [Home.points, heldR, values, Rings.Outputs.zip, ho, hy, Option.elim_some, holds, hb, b.2, dite_true, Fin.eta, hx]
    rw [this]
    exact map_fill _ _ _ G.frame.points.2 (F.isSlotP _) (G.frame.slots.2 _) ..
  · have := t.point G b .bit (fun a => .inr (.inr (a, e))) ((t.value .bit (.inr (.inr (b, e)))).trans (v₂ e))
      (z := F.kitSlot b) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
    rw [← eb] at this
    simp only [Home.points, heldR, values, Rings.Outputs.zip, ho, hy, Option.elim_some, holds, hb, b.2, dite_true, Fin.eta, hx]
    rw [this]
    refine (fill_bit _ _).trans ?_
    rw [apply_ite F.embE, map_one, map_zero]; rfl
include G vs vl in
theorem attempt_eq (hK : Keyed f K) {a ν κ : Name} (h : Owns s.toFront j a .attempts) : let r := heldR key c (W, V, y') K j a ν κ
    (s.points key j a ν κ).top = r.points.top ∧ (s.points key j a ν κ).point = r.points.point ∧ s.noise a j = r.noise ∧ s.lead j a = r.lead ∧
    (fun v => (s.point j a .low (·, v), s.point j a .high (·, v))) = r.masks ∧ (s.results j a.1).elim 0 (·.shown) = r.shown := by
  obtain ⟨o, rid, B, y, b, t, eb, has, ho, hy⟩ := owned R h
  obtain ⟨n, i⟩ := a
  obtain rfl : i = b := congrArg Prod.snd eb
  dsimp only at t ho hy
  have ro : (n, (b : ℕ)) ∈ W.book.rounded := by
    rw [show W.book = _ from R.desks.book]; exact (R.names.rounded _).2 ⟨⟨o, t.named.1, has.1, has.2⟩, j, h.1⟩
  have hv (i) := R.secrets.rounded _ _ _ _ b 0 i t.named ro
  have sh := shown_eq R h.1
  dsimp only at hv sh
  intro r
  refine ⟨funext fun e => ?_, funext fun e => ?_, ?_, funext fun i => ?_, funext fun v => ?_, sh.symm⟩
  · have := t.point G b .bit (fun a => .inr (.inl (a, e))) ((hv e.1).2 e.2)
      (z := o.bitSlot b e.1) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
    simp only [r, Home.points, heldR, values, Rings.Outputs.zip, ho, hy, Option.elim_some, holds, b.2, dite_true, Fin.eta]
    rw [this]
    exact (fill_bit _ _).trans (by rw [up_embE]; rfl)
  · have := t.point G b .residue (fun a => (true, a, e)) (hv e).1
      (z := default) fun u hu => slot_of_ite (g := (·.wire.slot)) hu (slot_core _ _ _)
    simp only [r, Home.points, heldR, values, Rings.Outputs.zip, ho, hy, Option.elim_some, holds, b.2, dite_true, Fin.eta]
    rw [this]
    exact map_fill _ _ _ G.frame.points.1 (F.isSlotQ _) (G.frame.slots.1 _) ..
  · refine Eq.symm ((R.secrets.noise _ j).trans (if_pos ((R.desks.entered _ j).2 ⟨_, _, _, t.named, has.1, has.2, t.signer.1, ?_⟩)))
    exact t.done.given j ((G.frame.roles _).1 t.signer.1) t.signer.2 _ (Nat.succ_pos _) (.sends has.1)
  · exact (t.lead G vs b has i).trans (R.desks.lead _ _ _ _ b t.named ro i).symm
  · have e' : B.req.prog = o.program' (X.layout o) := by rw [t.req]; rfl
    by_cases tg : o.Tags b v
    · obtain ⟨g, got, res⟩ := t.result
      obtain ⟨ru, sw⟩ := run_terms vs G R.sound t.named.2.2.1 t.named.2.2.2 t.done.stage has (f.streams B.req.prog rid) 0
      have mv : First.moved ((s.results j n).elim 0 (·.shown)) b = 16 * p.moved (Order.sumOfCells b (B.run (f.streams B.req.prog rid) 0)) := by
        simp only [First.moved, b.2, dite_true, Fin.eta, res, Option.elim_some, (t.near G g got).1]
        unfold Order.sumOfCells Order.reply
        rw [sw, ru]
      have o₁ (i) : B.req.prog.out .residue (true, b, i) = _ := (congrArg (·.out .residue (true, b, i)) e').trans (if_pos has)
      have o₂ (i k) : B.req.prog.out .bit (.inr (.inl (b, i, k))) = _ := (congrArg (·.out .bit (.inr (.inl (b, i, k)))) e').trans (if_pos has)
      obtain ⟨m₁, m₂⟩ := mask_values vl G R.sound t.named.2.2.1 t.named.2.2.2 t.done.stage hK tg
        (ψ := fun i => F.embQ ((V.tries (n, b)).point i) - F.embQ (First.moved ((s.results j n).elim 0 (·.shown)) b i))
        (W := (values key W V (n, b) κ).top) (fun i => by
          have := (hv i).1
          simp only [Record.outputs, o₁, Option.map_some, Option.some.injEq] at this
          have z : First.moved ((s.results j n).elim 0 (·.shown)) b i = 16 * p.moved (Order.sumOfCells b (B.run (f.streams B.req.prog rid) 0)) i := by
            rw [mv, Pi.mul_apply]; rfl
          have u := (Wired.wire_plus (G := F.setting C C') (k := F.kind .residue) _ _ _ _ _).symm.trans this
          rw [Wired.wire_const] at u
          rw [z, ← map_sub, ← u]
          exact congrArg F.embQ (add_sub_cancel_right _ _).symm) fun e => by
          have := (hv e.1).2 e.2
          simp only [Record.outputs, o₂, Option.map_some, Option.some.injEq] at this
          rw [this, up_embE]; rfl
      have p₁ := t.point_fit b .low (·, v) m₁ (z := default) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
      have p₂ := t.point_fit b .high (·, v) m₂ (z := default) fun u hu => slot_of_ite (g := (·.wire.slot)) hu rfl
      simp only [r, heldR]
      rw [dif_pos ⟨b.2, o, ho, fun _ => tg⟩, p₁, p₂, sh, hy, t.named.2.1]
      rfl
    · obtain ⟨g, got, res⟩ := t.result
      have o₁ : B.req.prog.out .low (b, v) = none := (congrArg (·.out .low (b, v)) e').trans (if_neg tg)
      have o₂ : B.req.prog.out .high (b, v) = none := (congrArg (·.out .high (b, v)) e').trans (if_neg tg)
      simp only [r, heldR]
      rw [dif_neg fun ⟨_, o', ho', z⟩ => tg (by cases ho.symm.trans ho'; exact z b.2)]
      simp only [Home.point, b.2, dite_true, res, Option.bind_some, Record.result, Fin.eta, o₁, o₂, Option.map_none, Option.getD_none]
      rfl
include G vs vo vl in
theorem signer_eq (hK : Keyed f K) (a ν κ : Name) : guard s.toFront j a ν κ ⟨s.points key j a ν κ, s.noise a j, s.lead j a,
    fun v => (s.point j a .low (·, v), s.point j a .high (·, v)), (s.results j a.1).elim 0 (·.shown)⟩ =
    guard c.toFront j a ν κ (heldR key c (W, V, y') K j a ν κ) := by
  have hc : c.toFront = s.toFront := R.front
  have nm : c.named = s.named := congrArg (·.named) hc
  have A := attempt_eq (ν := ν) (κ := κ) (j := j) (a := a) vs vl G R hK
  have P := product_eq (K := K) (j := j) (a := a) (ν := ν) (κ := κ) vo G R
  have Q := kit_eq (K := K) (j := j) (a := a) (ν := ν) (κ := κ) vo G R
  rw [hc]
  simp only [Core.guard, Core.Held.mk.injEq, Rings.Outputs.mk.injEq]
  refine ⟨⟨if_ctx_congr .rfl (fun h => (A h).1) fun _ => rfl, if_ctx_congr .rfl (fun h => (A h).2.1) fun _ => rfl, ?_, ?_,
    if_ctx_congr .rfl P fun _ => rfl, ?_, if_ctx_congr .rfl (fun h => (Q h).1) fun _ => rfl, if_ctx_congr .rfl (fun h => (Q h).2) fun _ => rfl⟩,
    if_ctx_congr .rfl (fun h => (A h).2.2.1) fun _ => rfl, if_ctx_congr .rfl (fun h => (A h).2.2.2.1) fun _ => rfl,
    if_ctx_congr .rfl (fun h => (A h).2.2.2.2.1) fun _ => rfl, if_ctx_congr .rfl (fun h => (A h).2.2.2.2.2) fun _ => rfl⟩
  all_goals simp only [Home.points, heldR, values, Rings.Outputs.zip, nm]

/-- A name with a first pass is listed. -/
theorem listed_of_first (G : Given X) {rid B o g y} (e : f.records rid = some B) (hx : B.x = .inl o) (fi : B.first = some (g, y)) :
    At s f c.name (s.number o) o rid B := by
  refine R.names.at R.sound (by_contra fun n => ?_) e hx
  obtain ⟨o', u, -, q, -⟩ := R.sound.request rid B e
  obtain rfl := Sum.inl.inj (hx.symm.trans u)
  obtain ⟨l, a, b⟩ : ∃ l ∈ p.signers o.crew, l ∉ C := by
    by_contra h
    push Not at h
    have a := card_le_card (show p.signers o.crew ⊆ C'.1 from fun l u => G.setting.within (h l u))
    have := G.profile.sizes.2.2 o.crew; have := G.profile.sizes.1; have := C'.2
    omega
  have := (R.sound.first rid B o g y e hx fi).1.born.1 l (by rw [q]; exact (G.frame.roles _).1 a) b
  simp [R.names.unlisted rid B o e hx n l a] at this
include G vo vl in
theorem helper_eq {m out out'} (a : f.stand j m = .passed out) (b : c.func.stand j m = .passed out') : helped out = helpedR c V j out' := by
  have dg : out.digest = out'.digest := by have := R.twin.stand j m; rw [show _ = _ from a, show _ = _ from b] at this; exact this.1
  obtain ⟨rid, B, y, got, e, fi, -, res⟩ := R.sound.passed j m out a
  obtain ⟨o, hx, sz, q, -, -, fair, -⟩ := R.sound.request rid B e
  have A := listed_of_first R G e hx fi
  have done := (R.sound.first rid B o _ y e hx fi).1
  obtain ⟨B', e', k⟩ := R.twin.record e
  have ord : c.orders = s.orders := congrArg (·.orders) R.front
  have ex : ∃ (n : ℕ) (o : F.Order), c.orders[n]? = some o ∧ ∃ rid B y, c.name n = some rid ∧ c.func.records rid = some B ∧
      B.first = some (out'.digest, y) := ⟨_, o, ord ▸ A.1, rid, B', y, A.2.1, e', by rw [← k.first, ← dg]; exact fi⟩
  funext i
  unfold helpedR
  rw [dif_pos ex]
  obtain ⟨u₁, r₂, B₂, y₂, u₂, u₃, u₄⟩ := ex.choose_spec.choose_spec
  generalize ex.choose_spec.choose = o₂ at u₁ ⊢
  generalize ex.choose = n at u₁ u₂ ⊢
  obtain rfl := (R.copy.first rid B' o _ y e' (k.x ▸ hx) (by rw [← k.first, ← dg]; exact fi)).2.2 r₂ B₂ y₂ u₃ u₄
  obtain ⟨r₃, B₃, A₃⟩ := R.names.named n o₂ (ord ▸ u₁)
  obtain rfl := Option.some.inj (u₂.symm.trans A₃.2.1)
  obtain rfl := At.number R.names A₃ A
  obtain ⟨rfl, -, -⟩ := A₃.unique A
  have pr : B.req.prog = o₂.program' (X.layout o₂) := by rw [q]; rfl
  have fair' (t) : Fair (o₂.program' (X.layout o₂)) key.2.1 (B.hand t) := pr ▸ fair t
  obtain ⟨vn, vk, -⟩ := vo p F C C' X o₂ key.2.1 _ (B.privs 0) B.named B.stage G sz (fair' (f.streams B.req.prog r₂)) done.stage i
  have pt (k : Sort') (x : F.Made k) (h₁ : k ≠ .low) (h₂ : k ≠ .high) : ((out.held k x).map (·.point)).getD 0 =
      ((o₂.out (C := C) (C' := C') k x).map fun u => (F.kind k).pts.fill ((F.kind k).slot u.wire.slot) C'.1
        ((o₂.program' (X.layout o₂)).wire u.wire none (B.hand (f.streams B.req.prog r₂))
          ((o₂.program' (X.layout o₂)).run (B.hand (f.streams B.req.prog r₂)) (B.privs 0) B.named B.stage)) (y k x) j).getD 0 := by
    rw [res 0, (R.sound.result_fit vl G e ..).2 k x h₁ h₂]
    simp only [Record.result, Record.run, pr, Option.map_map]
    rfl
  dsimp only
  rw [outs_eq R A fi]
  refine Prod.ext (funext fun x => (pt .wide _ nofun nofun).trans ?_) (Prod.ext ((pt .wide _ nofun nofun).trans ?_)
    (funext fun x => (pt .bit _ nofun nofun).trans ?_))
  · by_cases h : o₂.Has .nonces i
    · have e₁ : o₂.out (C := C) (C' := C') .wide (i, some x) = _ := if_pos h
      have := (vn h).2 x
      simp only [e₁, Option.map_some, Option.some.injEq, Option.getD_some, if_pos h] at this ⊢
      rw [this, show V.nonces _ = _ from R.secrets.nonces _ _ _ _ i A done.born h]; rfl
    · rw [show o₂.out (C := C) (C' := C') .wide (i, some x) = none from if_neg h]; exact (if_neg h).symm
  · by_cases h : o₂.Has .kits i
    · have e₁ : o₂.out (C := C) (C' := C') .wide (i, none) = _ := if_pos h
      have := (vk h).1
      simp only [e₁, Option.map_some, Option.some.injEq, Option.getD_some, if_pos h] at this ⊢
      rw [this, show V.kits _ = _ from R.secrets.kits _ _ _ _ i A done.born h]; rfl
    · rw [show o₂.out (C := C) (C' := C') .wide (i, none) = none from if_neg h]; exact (if_neg h).symm
  · by_cases h : o₂.Has .kits i
    · have e₁ : o₂.out (C := C) (C' := C') .bit (.inr (.inr (i, x))) = _ := if_pos h
      have := (vk h).2 x
      simp only [e₁, Option.map_some, Option.some.injEq, Option.getD_some, if_pos h] at this ⊢
      rw [this, show V.kits _ = _ from R.secrets.kits _ _ _ _ i A done.born h]; rfl
    · rw [show o₂.out (C := C) (C' := C') .bit (.inr (.inr (i, x))) = none from if_neg h]; exact (if_neg h).symm

end MoulinCores.Run.CoreSide
