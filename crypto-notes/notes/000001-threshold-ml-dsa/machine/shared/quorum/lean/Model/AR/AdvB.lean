import Model.AR.AdvA
import Model.AR.BxLa
import Model.AR.FmE
import Model.AR.JnH
import Model.AR.SlD
/-! Steps of the store under keys that the adversary can know keep the relation. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E E2E.RO
variable {K : Kem1} {c : Cx} {α : Type} {x y : SB K} {z z' : RW K} {s : RWorld K} {σ : Sh K} {Q : α → SB K → RW K → Prop}
attribute [local irreducible] unifT

theorem RInv.heat (R : RInv c s x σ z) (same : Same y z') (g : Grow x y) (so : Sound y) (hw : z'.w = z.w) (hu : z'.used = z.used)
    (k1 : ∀ k ∈ z.known, k ∈ z'.known) (k2 : ∀ k ∈ z'.known, k ∈ z.known ∨ Hot y k.1) (hp : y.1.pend = x.1.pend) (hl : y.1.link = x.1.link)
    (hv : ∀ th i w ids l, .vk th i w ids l ∈ y.1.names → .vk th i w ids l ∈ x.1.names)
    (vo : ∀ th i w ids l, (look y.1.opened (.vk th i w ids l)).isSome → (look x.1.opened (.vk th i w ids l)).isSome)
    (op : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → (look x.1.opened n).isSome ∨ Hot y n)
    (N : NewP x y fun k => Hot y k.1) : RInv c s y σ z' := by
  have I := R.inv.toInv0
  have M : Mono s x σ z s y σ z' :=
    Mono.quiet (.refl s) g σ.w List.prefix_rfl [] (by rw [hw]) (by rw [hw]) (by rw [hw]) (fun _ h => hu ▸ h) k1
  have B' : Base c s y := I.base.grow g so rfl
  have S : Seals c none s y σ :=
    { recs := recs_keep I M rfl
      vk := fun th i ids l h => I.vk th i ids l (hv _ _ _ _ _ h)
      pend := by rw [hp]; exact ⟨I.pend.1, pend_keep I M⟩
      waits := fun n P m hs ρ r o ne => by
        rw [hp]
        refine I.waits n P m hs ρ (reg_back I M B' r r.entry) ?_ ne
        cases e : look x.1.opened n with
        | none => rfl
        | some v => rw [g.opened _ _ e] at o; cases o
      fvk := fun r i ids l h => fvk_keep I M rfl r i ids l (hv _ _ _ _ _ h)
      link := by rw [hl]; exact link_keep I M
      expo := fun n h => by
        by_cases q : n.opens = some .seed ∨ n.opens = some .run
        · exact (op n h q).elim (expo_keep I M n) .inl
        · exact .inr ⟨fun a => absurd (.inr a) q, fun a => absurd (.inl a) q⟩
      src := I.src.grow g hl
      precs := precs_keep I M rfl
      pvk := fun th i ids l h => I.ps.vk th i ids l (hv _ _ _ _ _ h)
      ppend := by rw [hp]; exact ppend_keep I M }
  exact ⟨⟨I.keepH M so same (.refl I g) rfl rfl (by rw [hw]) (by rw [hw]) (by rw [hw]) hu (fun k h => (k2 k h).imp_right .inr)
      (known_same I.ground M (.inl rfl)) (fun _ h => .inl h) S (N.mono fun _ h => h.allowed),
    fun th i ids l => (R.inv.msgs th i ids l).trans ⟨bx_isSome g.opened, vo _ _ _ _ _⟩,
    fun r i ids l h => (R.inv.burns r i ids l (vo _ _ _ _ _ h)).imp_right (·.grow g), R.inv.warm.grow I.sound g⟩,
    R.shadow, fun P h n => M.pinv I.ground (R.procs P h n), R.len⟩

def retab (x : SB K) (t : Table (AK.Slot K) Big) : KL K := { x.2 with L := { x.2.L with t := t } }
theorem lbl_retab (L : Lbl x) {b : ISt K} {t l} (g : Grow x (b, retab x t)) (e2 : b.encs = x.1.encs) (e3 : b.made = x.1.made)
    (ep : b.pend = x.1.pend) (en : b.names = x.1.names ++ l) (nl : ∀ n ∈ l, isVal n = true)
    (ht : ∀ j v, look x.2.L.t j = some v → look t j = some v) : Lbl (b, retab x t) := by
  refine ⟨fun h n q => ?_, fun h p => ?_, fun n h v q => ?_, fun e he => ?_, fun h n q p u => ?_, e3.trans L.made,
    by dsimp only; rw [e2]; exact L.encs, by dsimp only; rw [e2]; exact L.back, by dsimp only; rw [e3]; exact L.log, fun m h => ?_,
    by dsimp only; rw [e2]; exact L.aim, fun k i j e v r => let ⟨u, a, d⟩ := L.tos k i j e v (e2 ▸ r); ⟨u, ht _ _ a, d⟩,
    fun th i w ids r hm v hv => ?_, fun e he => g.mem (L.pend e (ep ▸ he)), fun e he => ?_⟩
  · have := L.fits h n q; exact ⟨g.lt this.1, by rw [g.name this.1]; exact this.2.up g⟩
  · by_cases q : h < x.1.names.length
    · rw [g.name q] at p; exact L.pairs h p
    · have lt := pair_lt p
      have : b.name h ∈ l := by
        dsimp only at lt; rw [en] at lt
        unfold ISt.name; rw [en, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt q),
          List.getElem?_eq_getElem (by rw [List.length_append] at lt; omega)]
        exact List.getElem_mem _
      have v := nl _ this; rw [pair_sec p] at v; cases v
  · have := L.memo n h v q; exact ⟨this.1, this.2.imp_right fun r => ⟨r.1.grow g, r.2⟩⟩
  · obtain ⟨p, q⟩ := L.lab e he
    exact ⟨p.grow g, q.imp_right fun ⟨h, a, q⟩ => ⟨h, g.lt a, by rw [g.name a]; exact q⟩⟩
  · refine L.hot h n q p ?_
    cases n <;> first | exact u | cases p
  · have a := L.opn m h
    exact ⟨g.lt a.1, fun k i j q ct r => (a.2 k i j q ct (e2 ▸ r)).imp_right (·.grow g)⟩
  · have old : .vk th i w ids r ∈ x.1.names := (List.mem_append.1 (en ▸ hm)).resolve_right fun q => nomatch nl _ q
    refine (L.cover th i w ids r old v hv).imp g.known fun ⟨e, he, f, e1, e4⟩ => ⟨e, he, f.up g, e1, ?_⟩
    rw [g.name (f.1 _ (L.cold e he).1).1]; exact e4
  · obtain ⟨p, q, n, r, f⟩ := L.cold e he
    exact ⟨p, by rw [g.name (f.1 _ p).1]; exact q, n, g.mem r, f.up g⟩
/-- Empty handles, opened names and own answers of the labels. -/
theorem RInv.shift (R : RInv c s x σ z) {b : ISt K} {t l} (F : Se.Fr x.1 b) (W : Se.Wk b) (hd : b.due = [])
    (e : b = { x.1 with names := x.1.names ++ l, opened := b.opened }) (nl : ∀ n ∈ l, isVal n = true)
    (ht : ∀ j v, look x.2.L.t j = some v → look t j = some v)
    (op : ∀ n, (look b.opened n).isSome → (look x.1.opened n).isSome ∨ (Hot x n ∧ n.opens ≠ none)) :
    RInv c s (b, retab x t) σ { z with x := (Se.re b z.x.1.τ z.x.1.pend, retab x t) } := by
  have hs := R.inv.same; have so := R.inv.sound
  have r := LGrow.refl x.1.names.length x.2.L
  have g : Grow x (b, retab x t) := F.growL x.2 _ ⟨r.opn, rfl, rfl, r.mk', r.memo, fun _ h => .inl h, r.keep⟩
  have en : b.names = x.1.names ++ l := by rw [e]
  have ep : b.pend = x.1.pend := by rw [e]
  refine R.heat (hs.step (by rw [e]; exact hs.tau) rfl (ep ▸ hs.pend) (ep ▸ hs.fail) rfl F.hidE (by rw [e])) g
    ⟨Se.sound_of so F W hd _, lbl_retab so.lab g (by rw [e]) (by rw [e]) ep en nl ht⟩ rfl rfl (fun _ h => h) (fun _ h => .inl h) ep (by rw [e])
    (fun _ _ _ _ _ h => (List.mem_append.1 (en ▸ h)).resolve_right fun q => nomatch nl _ q)
    (fun _ _ _ _ _ h => (op _ h).resolve_right fun q => q.2 rfl) (fun n h _ => (op n h).imp_right (·.1.grow g)) (.of_eq (by rw [e]) _)
theorem RInv.tab (R : RInv c s x σ z) {t} (ht : ∀ j v, look x.2.L.t j = some v → look t j = some v) :
    RInv c s (setL x { x.2.L with t := t }) σ { z with x := setL z.x { x.2.L with t := t } } := by
  have := R.shift (l := []) (.refl x.1) (Se.wk_of R.inv.sound) R.inv.sound.due (by rw [List.append_nil]) nofun ht fun _ h => .inl h
  rw [Se.same_eq R.inv.same]; exact this
theorem RInv.pad (R : RInv c s x σ z) : RInv c s (x.1.push (.val []), x.2) σ { z with x := (z.x.1.push (.val []), z.x.2) } := by
  have so := R.inv.sound; have W := Se.wk_of so
  have := R.shift (b := x.1.push (.val [])) (t := x.2.L.t) (l := [.val []]) (Se.Fr.shell x.1 _ (fun _ h => h) x.1.link)
    ⟨fun n v h => (W.opened n v h).imp_right fun ⟨th, i, w, ids, l, a1, a2, a3⟩ => ⟨th, i, w, ids, l, a1, List.mem_append_left _ a2, a3⟩,
      W.own, W.cls, W.tagop, W.hsec, W.sent.push (l := [.val []]) rfl rfl (fun _ _ h => h) fun _ _ _ _ _ h => nomatch List.mem_singleton.1 h⟩
    (due_nil.2 fun n ⟨m, th, i, w, ids, l, a⟩ => due_nil.1 so.due n ⟨(List.mem_append.1 m).resolve_right fun q =>
      (by rw [a.1] at q; cases List.mem_singleton.1 q), th, i, w, ids, l, a⟩) rfl (fun n h => by rw [List.mem_singleton.1 h]; rfl) (fun _ _ h => h)
    fun _ h => .inl h
  rw [Se.same_eq R.inv.same]; exact this
theorem Inv0.link_hot (I : Inv0 c none s x σ z) {e} (he : e ∈ x.1.link) : Hot x e.1 ↔ Hot x e.2.1 := by
  have cold : ∀ {Q rid} {n a : Nat}, Two σ Q rid → Q.seeds[n]? = some a → ¬ Hot x (x.1.name a) := fun t q u => by
    obtain ⟨P, _, ρ, sy, _, _, _, eq⟩ := I.ground.two_says t
    obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
    rw [eq] at q
    rw [(sd.2 _ _ q).2] at u
    exact I.base.sv_cold sy.static u
  rcases I.link e he with a | ⟨_, _, _, _, _, _, a1, a2, _, a4, a5, a6, a7⟩
  · exact ⟨fun _ => a.2.1.hot, fun _ => a.1.hot⟩
  · rw [a6, a7]; exact ⟨fun h => absurd h (cold a1 a4), fun h => absurd h (cold a2 a5)⟩
theorem Inv0.root_hot (I : Inv0 c none s x σ z) (n : KN K) : Hot x (x.1.root n).1 ↔ Hot x n := by
  rcases Se.root_cases x.1 n with ⟨_, e⟩ | ⟨e, he, a, q⟩
  · rw [e]
  · rw [q, ← a]; exact (I.link_hot he).symm
noncomputable def openP (u : ISt K) (n : KN K) (h : Nat) : KP K (BA K × ISt K) :=
  u.expose n fun t => .ret (.bytes ((t.bytes (t.name h)).getD []), t)
theorem open_E (bx nk cm) (x : SB K) (h : Nat) (k : RO.KSt K.toKem) (F : AK.BAX K × SB K → Rat) : (kx bx nk cm x (.open h)).E F =
    ((openP x.1 (x.1.name h) h).run (fun _ _ => .zero) k).E fun r => F (.a r.1.1, r.1.2, x.2) := by
  have m : Mute (openP x.1 (x.1.name h) h) := mute_expose (fun _ => by trivial) _ _
  simp only [kx, AK.boxX, E_map]
  exact m.run (AK.kemX K nk cm) (x.2.toKSt, x.2.log) _ k _
theorem open_pc (so : Sound x) {h : Nat} {n : KN K} (sec : Secret n) (t pd) :
    Se.PC (fun r r' => r' = (r.1, Se.re r.2 t pd) ∧ Se.Ex x.1 r.2 (Cls x.1 n)) (openP x.1 n h) (openP (Se.re x.1 t pd) n h) :=
  Se.pc_expose t pd (Se.wk_of so) sec fun b E => .ret ⟨by rw [Se.re_bytes]; rfl, E⟩
theorem RInv.opens (R : RInv c s x σ z) {n : KN K} (ht : Hot x n) {b : ISt K} (E : Se.Ex x.1 b (Cls x.1 n)) :
    RInv c s (b, x.2) σ { z with x := (Se.re b z.x.1.τ z.x.1.pend, x.2) } :=
  R.shift (t := x.2.L.t) (l := []) E.fr E.wk ((Se.due_congr (by rw [E.eq]) E.vk fun _ => by rw [E.eq]).trans R.inv.sound.due)
    (by rw [List.append_nil]; exact E.eq) nofun (fun _ _ q => q) fun m q => (E.new m q).imp_right fun u =>
      ⟨(R.inv.toInv0.root_hot m).1 (by rw [show (x.1.root m).1 = (x.1.root n).1 from u.1]; exact (R.inv.toInv0.root_hot n).2 ht),
        by rcases u.2 with u | u <;> rw [u] <;> nofun⟩
attribute [local irreducible] openP in
theorem tri_open (R : RInv c s x σ z) {h : Nat} (ht : Hot x (x.1.name h)) (sec : Secret (x.1.name h)) :
    TriD c No (c.kx K x (.open h)) (oneX c (.open h)) z fun a y b v => b = a ∧ RInv c s y σ v := fun F g H1 _ H3 _ => by
  have e : (runR c (oneX c (.open h)) z).E g = _ := adv_coin (fun u => kx (boxI c.cd true) c.nk c.cm u (.open h)) g
  have e1 : z.x.1 = Se.re x.1 z.x.1.τ z.x.1.pend := congrArg Prod.fst (Se.same_eq R.inv.same)
  have e2 : z.x.2 = x.2 := by rw [R.inv.same.rest]
  have e3 : z.x.1.name h = x.1.name h := by rw [e1]; rfl
  rw [e, Cx.kx, open_E _ _ _ x h x.2.toKSt, open_E _ _ _ z.x h x.2.toKSt, e3, e2]
  have := open_pc (h := h) R.inv.sound sec z.x.1.τ z.x.1.pend
  rw [← e1] at this
  refine this _ _ _ _ (fun r r' ⟨a, E⟩ => ?_) fun _ => H3 _
  rw [a]
  exact H1 (.a r.1, r.2, x.2) (.a r.1, { z with x := (Se.re r.2 z.x.1.τ z.x.1.pend, x.2) }) ⟨rfl, R.opens ht E⟩
theorem TX.open (R : RInv c s x σ z) {h : Nat} (ht : Hot x (x.1.name h)) (sec : Secret (x.1.name h)) {f : BA K → AK.XP K α}
    (H : ∀ a y v, RInv c s y σ v → TX c (f a) y v Q) : TX c (AK.low (.open h) f) x z Q :=
  TX.ask (tri_open R ht sec) fun a y b v p => ⟨p.1, by
    cases a with
    | a u => exact H u y v p.2
    | _ => exact TX.fail⟩

theorem Fits.sec {n u : KN K} (f : Fits x n u) (nv : isVal n = false) : isVal u = false := by
  cases n <;> first | exact pair_sec f.2.2.2.1 | exact f.2 ▸ nv
theorem namesA_get {L : AK.LSt K} {h : Nat} (lt : h < x.1.names.length) :
    (namesA x L)[h]? = some ((look L.mk' h).getD (if SB.isTree (x.1.name h) then x.1.name h else .val [])) := by
  simp [namesA, ISt.name, List.getElem?_eq_getElem lt]
/-- The handle that a label is led to. -/
theorem Sound.label (so : Sound x) {e} (he : e ∈ x.2.L.n.lab) (nh : ∀ q, e.1 ≠ .hedge q) (nv : isVal e.1 = false) :
    Hot x (x.1.name ((namesA x x.2.L).idxOf e.1)) ∧ isVal (x.1.name ((namesA x x.2.L).idxOf e.1)) = false := by
  obtain ⟨ht, ⟨q, a⟩ | ⟨h, lt, a⟩⟩ := so.lab.lab e he
  · exact absurd a (nh q)
  have m : e.1 ∈ namesA x x.2.L := by
    refine List.mem_of_getElem? (i := h) ((namesA_get lt).trans (congrArg some ?_))
    split at a
    · rw [a]; rfl
    · cases q : look x.2.L.mk' h with
      | some n => exact ((so.lab.fits h n q).2.tree (a.1 ▸ a.2)).elim
      | none => rw [a.1, if_pos a.2]; rfl
  have l := List.idxOf_lt_length_of_mem m
  have g := (List.getElem?_eq_getElem l).trans (congrArg some (List.getElem_idxOf l))
  generalize (namesA x x.2.L).idxOf e.1 = k at l g
  rw [namesA_get (by simpa [namesA] using l)] at g
  replace g := Option.some.inj g
  cases q : look x.2.L.mk' k with
  | some n =>
    rw [q] at g; cases g
    have f := (so.lab.fits k _ q).2
    refine ⟨(f.hot ht).1, ?_⟩
    exact f.sec nv
  | none =>
    rw [q] at g; dsimp only [Option.getD] at g; split at g
    · rw [g]; exact ⟨ht, nv⟩
    · rw [← g] at nv; cases nv

end E2E.AR
