import Glaze.Game.Quantum.Proof.Sessions.TiedHosts
/-! # Frames of the invariant -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (update_off update_on Widens)
variable {F : Ctx Γ} {md md' : Made Γ} {st st' : Stand Γ} {tw tw' : Twins Γ} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v : RSt Γ}

/-! ## The translation only grows -/
structure Ext (md : Made Γ) (st : Stand Γ) (tw : Twins Γ) (md' : Made Γ) (st' : Stand Γ) (tw' : Twins Γ) : Prop where
  made : ∀ a c, md a = some c → md' a = some c
  stand : ∀ a c, Known md st a c → st' (a, c) = st (a, c)
  twin : ∀ a t, tw a = some t → tw' a = some t
theorem Ext.refl (md : Made Γ) (st : Stand Γ) (tw : Twins Γ) : Ext md st tw md st tw := ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ h => h⟩
namespace Ext
variable (E : Ext md st tw md' st' tw')
include E
theorem known {a c} (h : Known md st a c) : Known md' st' a c := h.elim (fun e => .inl (E.made a c e)) fun e => .inr (E.stand a c h ▸ e)
theorem trans {md'' st'' tw''} (E' : Ext md' st' tw' md'' st'' tw'') : Ext md st tw md'' st'' tw'' :=
  ⟨fun a c h => E'.made a c (E.made a c h), fun a c h => (E'.stand a c (E.known h)).trans (E.stand a c h),
    fun a t h => E'.twin a t (E.twin a t h)⟩
theorem cmR {a c} (h : Known md st a c) : cmR st' a c = cmR st a c := by rw [Pairing.cmR, E.stand a c h]; rfl
theorem shift {a c} (h : Known md st a c) : shift F st' a c = shift F st a c := by rw [Pairing.shift, E.stand a c h]; rfl
theorem moved {id tag b mu cms sums} (h : ∀ l c, cms l = some c → Known md st (id, b, l) c) :
    moved F st' id tag b mu cms sums = moved F st id tag b mu cms sums := by
  unfold Pairing.moved
  congr 1
  · funext l; rcases e : cms l with _ | c; exacts [rfl, congrArg some (E.cmR (h l c e))]
  · refine congrArg _ (sum_congr rfl fun l _ => ?_)
    rcases e : cms l with _ | c; exacts [rfl, E.shift (h l c e)]
theorem both {ct ct'} (h : Tw tw ct ct') : Tw tw' ct ct' := h.imp fun a => E.twin a _
theorem busy {a} (h : tw a ≠ none) : tw' a ≠ none := by
  obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.1 h; simp [E.twin a t e]
theorem stage {id b i S s s'} (free : tw (id, b, i) = none → tw' (id, b, i) = none) (h : StageRel F md st tw id b i S s s') :
    StageRel F md' st' tw' id b i S s s' := by
  cases h with
  | fresh e => exact .fresh (free e)
  | committed cm e e' => exact .committed cm (E.made _ _ e) (free e')
  | bound v ct v' ct' e e1 e2 e3 =>
    exact .bound v ct v' ct' (E.twin _ _ e) e1 (fun l hl => ⟨E.known (e2 l hl).1, (e2 l hl).2.trans (E.cmR (e2 l hl).1).symm⟩)
      (e3.trans (congrArg _ (sum_congr rfl fun l hl => (E.shift (e2 l hl).1).symm)))
  | scored ct ct' picks o e => exact .scored ct ct' picks o (E.twin _ _ e)
  | proved ct ct' n c os e => exact .proved ct ct' n c os (E.twin _ _ e)
  | used => exact .used
theorem ledger {i l l'} (free : ∀ id b, tw (id, b, i) = none → tw' (id, b, i) = none) (h : LedgerRel F md st tw i l l') :
    LedgerRel F md' st' tw' i l l' :=
  ⟨h.approved, fun id e => ⟨(h.absent id e).1, fun b => free id b ((h.absent id e).2 b)⟩,
    fun id p e => (h.held id p e).imp fun _ k => ⟨k.1, fun b => E.stage (free id b) (k.2 b)⟩⟩
theorem proofs {spare pr z z'} (h : Proofs F tw spare pr z z') : Proofs F tw' spare pr z z' :=
  ⟨h.level, h.noted, h.holds, fun id n l ct' c o hl e => (h.corrupt id n l ct' c o hl e).imp_right (.imp fun _ k => ⟨E.both k.1, k.2⟩),
    fun id n l ct c o hl e => (h.left id n l ct c o hl e).imp fun _ k => ⟨E.twin _ _ k.1, k.2⟩,
    fun id n l ct c o hl e => (h.right id n l ct c o hl e).imp fun _ k => ⟨E.twin _ _ k.1, k.2⟩⟩
theorem masks {mk T} (h : Masks F tw mk T) : Masks F tw' mk T :=
  ⟨fun i l ct n a h1 h2 h3 e => (h.left i l ct n a h1 h2 h3 e).imp fun _ k => ⟨E.both k.1, k.2⟩,
    fun i l ct n a h1 h2 h3 e => (h.right i l ct n a h1 h2 h3 e).imp fun _ k => ⟨E.both k.1, k.2⟩⟩
end Ext
/-- A table at the point of a content, read through an equality of points. -/
theorem sn_moved {sn : Sess.Table Γ} {id tag b mu cms sums id' tag' b' mu' cms' sums'}
    (e : (Ora.content id tag b mu cms sums : Ora Γ) = .content id' tag' b' mu' cms' sums') :
    sn (.content id tag b mu cms sums) = sn (.content id' tag' b' mu' cms' sums') := by cases e; rfl
theorem Ext.contents {spare looked sn} (E : Ext md st tw md' st' tw) (h : Contents F md st tw spare looked sn) :
    Contents F md' st' tw spare looked sn :=
  ⟨fun id b i ct ct' e => by
    obtain ⟨tag, mu, cms, sums, h1, h2, h3, h4⟩ := h.twin id b i ct ct' e
    exact ⟨tag, mu, cms, sums, h1, h2, (sn_moved (E.moved h4)).trans h3, fun l c e => E.known (h4 l c e)⟩, h.value, h.left, h.right, h.spare⟩

/-! ## The map of contents is one-to-one -/
section
variable {op sl sh listed seed cm view sn T} (S : Seeds F md op st tw sl sh listed seed cm view sn T)
include S
theorem Seeds.free {a c} (h : md a = some c) : st (a, c) = none := by
  rcases e : st (a, c) with _ | x; exacts [rfl, absurd h (S.stand a c x e).2.2.1]
theorem Seeds.cmR_inj {a c c'} (h : Known md st a c) (h' : Known md st a c') (e : cmR st a c = cmR st a c') : c = c' := by
  unfold cmR at e
  rcases e1 : st (a, c) with _ | x <;> rcases e2 : st (a, c') with _ | x' <;> simp only [e1, e2, Option.elim] at e
  · exact e
  · exact absurd ((h.resolve_right fun k => k e1).trans (congrArg some e)) (S.stand a c' x' e2).2.2.2.1
  · exact absurd ((h'.resolve_right fun k => k e2).trans (congrArg some e.symm)) (S.stand a c x e1).2.2.2.1
  · exact S.apart a c x c' x' e1 e2 e
theorem Seeds.moved_inj {id tag b mu cms sums id' tag' b' mu' cms' sums'} (h : ∀ l c, cms l = some c → Known md st (id, b, l) c)
    (h' : ∀ l c, cms' l = some c → Known md st (id', b', l) c) (e : moved F st id tag b mu cms sums = moved F st id' tag' b' mu' cms' sums') :
    (Mine.content id tag b mu cms sums : Mine Γ) = .content id' tag' b' mu' cms' sums' := by
  obtain ⟨rfl, rfl, rfl, rfl, e1, e2⟩ := Ora.content.inj e
  obtain rfl : cms = cms' := funext fun l => by
    have := congrFun e1 l
    rcases k : cms l with _ | c <;> rcases k' : cms' l with _ | c' <;> simp only [k, k', Option.map, reduceCtorEq, Option.some.injEq] at this
    exacts [rfl, congrArg some (S.cmR_inj (h l c k) (h' l c' k') this)]
  rw [add_right_cancel e2]
variable {spare looked} (C : Contents F md st tw spare looked sn)
include C
theorem Contents.tw_right {c₁ c₂ ct'} (h₁ : Tw tw c₁ ct') (h₂ : Tw tw c₂ ct') : c₁ = c₂ := by
  obtain ⟨⟨id, b, i⟩, h₁⟩ := h₁; obtain ⟨⟨id', b', i'⟩, h₂⟩ := h₂
  obtain ⟨tag, mu, cms, sums, -, a1, a2, a3⟩ := C.twin _ _ _ _ _ h₁
  obtain ⟨tag', mu', cms', sums', -, b1, b2, b3⟩ := C.twin _ _ _ _ _ h₂
  have e := S.moved_inj a3 b3 (C.right _ _ _ _ _ _ _ _ _ _ _ _ _ a2 b2)
  cases e; exact (C.value _ _ _ _ _ _ _ a1).trans (C.value _ _ _ _ _ _ _ b1).symm
omit S
theorem Contents.tw_left {ct c₁ c₂} (h₁ : Tw tw ct c₁) (h₂ : Tw tw ct c₂) : c₁ = c₂ := by
  obtain ⟨⟨id, b, i⟩, h₁⟩ := h₁; obtain ⟨⟨id', b', i'⟩, h₂⟩ := h₂
  obtain ⟨tag, mu, cms, sums, -, a1, a2, -⟩ := C.twin _ _ _ _ _ h₁
  obtain ⟨tag', mu', cms', sums', -, b1, b2, -⟩ := C.twin _ _ _ _ _ h₂
  have e := C.left _ _ _ a1 b1
  cases e; exact Option.some.inj (a2.symm.trans b2)
theorem Contents.tw_spare {ct ct'} (h : Tw tw ct ct') : ct' ≠ spare := by
  rintro rfl
  obtain ⟨⟨id, b, i⟩, h⟩ := h
  obtain ⟨tag, mu, cms, sums, a0, -, a2, -⟩ := C.twin _ _ _ _ _ h
  exact a0 (Ora.content.inj (C.right _ _ _ _ _ _ _ _ _ _ _ _ _ a2 C.spare)).2.2.2.1
end

/-! ## Tables that grow -/
/-- Points under no seed, and points of contents. -/
def Seedless : Ora Γ → Prop | .content .. | .mask .. => True | _ => False
def IsContent : Ora Γ → Prop | .content .. => True | _ => False
theorem Has.widen {T T' : Sess.Table Γ} {P a x} (W : Widens (V := Ora.Ans) P T T') (h : Has T a x) : Has T' a x :=
  ⟨(W.keep (by simp [h.1])).trans h.1, fun n => (W.keep (by simp [h.2 n])).trans (h.2 n)⟩
/-- New contents and masks in the table. -/
theorem Seeds.widen {op sl sh listed seed cm view sn T T'} (S : Seeds F md op st tw sl sh listed seed cm view sn T)
    (W : Widens (V := Ora.Ans) Seedless T T') : Seeds F md op st tw sl sh listed seed cm view sn T' :=
  ⟨S.made, S.watch, S.opened, S.shown, fun a y e => ⟨(S.sealed a y e).1, (S.sealed a y e).2.1, (S.sealed a y e).2.2.widen W⟩,
    fun z a e => (W.keep (by simp [S.seen z a e])).trans (S.seen z a e),
    fun a sd h => S.table a sd (h.imp (fun k e => k ((W.off id).trans e)) (.imp fun n k e => k ((W.off id).trans e))),
    fun a c x e => ⟨(S.stand a c x e).1.widen W, (S.stand a c x e).2⟩, S.apart⟩
/-- New points in the table, apart from the masks of hidden pairs. -/
theorem Masks.widen {mk T T'} (M : Masks F tw mk T)
    (W : Widens (V := Ora.Ans) (fun z => ∀ i l ct n, i < l → i ∉ F.U.1 → l ∉ F.U.1 → z ≠ .mask (F.K i l) ct n) T T') : Masks F tw mk T' :=
  ⟨fun i l ct n a h1 h2 h3 e => (M.left i l ct n a h1 h2 h3 e).imp fun _ k => ⟨k.1, (W.keep (by simp [k.2])).trans k.2⟩,
    fun i l ct n a h1 h2 h3 e => M.right i l ct n a h1 h2 h3 ((W.off fun k => k i l ct n h1 h2 h3 rfl).symm.trans e)⟩
/-- The watch notes a value that the table holds. -/
theorem Seeds.note {op sl sh listed seed cm view sn T} (S : Seeds F md op st tw sl sh listed seed cm view sn T) {z a} (h : T z = some a) :
    Seeds F md op st tw sl sh listed seed cm view (update sn z (some a)) T := by
  have keep (y b) (e : sn y = some b) : update sn z (some a) y = some b := by
    by_cases c : y = z
    · subst c; rw [update_self, ← h, S.seen y b e]
    · rwa [update_of_ne c]
  refine ⟨S.made, S.watch, S.opened, S.shown, S.sealed, fun y b e => ?_, S.table,
    fun a c x e => ⟨(S.stand a c x e).1, keep _ _ (S.stand a c x e).2.1, (S.stand a c x e).2.2⟩, S.apart⟩
  by_cases c : y = z
  · subst c; rw [update_self] at e; exact h.trans e
  · exact S.seen y b ((update_of_ne c ..).symm.trans e)
theorem Contents.note {spare looked sn} (C : Contents F md st tw spare looked sn) {z a} (old : ∀ b, sn z = some b → a = b)
    (new : sn z = none → ∀ cm view, ¬ Sess.Clash sn cm view z a ∨ ¬ IsContent z) :
    Contents F md st tw spare looked (update sn z (some a)) := by
  have keep (y b) (e : sn y = some b) : update sn z (some a) y = some b := by
    by_cases c : y = z
    · subst c; rw [update_self, old b e]
    · rwa [update_of_ne c]
  refine ⟨fun id b i ct ct' e => ?_, C.value, C.left, ?_, keep _ _ C.spare⟩
  · obtain ⟨tag, mu, cms, sums, h1, h2, h3, h4⟩ := C.twin id b i ct ct' e
    exact ⟨tag, mu, cms, sums, h1, h2, keep _ _ h3, h4⟩
  intro id tag b mu cms sums id' tag' b' mu' cms' sums' w e e'
  have one {id tag b mu cms sums id' tag' b' mu' cms' sums' w} (c : (Ora.content id tag b mu cms sums : Ora Γ) = z)
      (c' : (Ora.content id' tag' b' mu' cms' sums' : Ora Γ) ≠ z) (e : update sn z (some a) (.content id tag b mu cms sums) = some w)
      (e' : update sn z (some a) (.content id' tag' b' mu' cms' sums') = some w) : False := by
    subst c; rw [update_self] at e; cases e
    replace e' := (update_of_ne c' ..).symm.trans e'
    rcases k : sn (.content id tag b mu cms sums) with _ | x
    · exact (new k (fun _ => none) fun _ => none).elim (fun n => n ⟨_, _, _, _, _, _, e'⟩) fun n => n trivial
    · exact c' (C.right _ _ _ _ _ _ _ _ _ _ _ _ _ e' (old x k ▸ k))
  by_cases c : Ora.content id tag b mu cms sums = z <;> by_cases c' : Ora.content id' tag' b' mu' cms' sums' = z
  · exact c.trans c'.symm
  · exact (one c c' e e').elim
  · exact (one c' c e' e).elim
  · exact C.right _ _ _ _ _ _ _ _ _ _ _ _ _ ((update_of_ne c ..).symm.trans e) ((update_of_ne c' ..).symm.trans e')
/-- A call in the open that does not stop the watch met no secret and no earlier value. -/
theorem asked_calm {w : Sess.Watch Γ} {R z a} (h : ¬ (w.asked F.U R z a).stop ≠ none) :
    w.stop = none ∧ ¬ Sess.Secret F.U R w.cm w.view z ∧ (w.seen z = none → ¬ Sess.Clash w.seen w.cm w.view z a) := by
  simp only [Sess.Watch.asked, Sess.Watch.halt, ne_eq, Option.or_eq_none_iff, not_not] at h
  refine ⟨h.1, fun c => ?_, fun c c' => ?_⟩ <;> have := h.2 <;> split_ifs at this <;> simp_all

namespace Good
variable (H : Good F N led u v)
include H
theorem under_eq : u.2.under = fun a sd => (N.opened a).filter (·.1 = sd) := by
  funext a sd
  rw [Late.under, H.seeds.opened]
  split_ifs with c <;> simp [c]
theorem tw_left {ct c₁ c₂} (h₁ : Tw N.twin ct c₁) (h₂ : Tw N.twin ct c₂) : c₁ = c₂ := H.contents.tw_left h₁ h₂
theorem tw_right {c₁ c₂ ct'} (h₁ : Tw N.twin c₁ ct') (h₂ : Tw N.twin c₂ ct') : c₁ = c₂ := Contents.tw_right H.seeds H.contents h₁ h₂
theorem tw_spare {ct ct'} (h : Tw N.twin ct ct') : ct' ≠ N.spare := H.contents.tw_spare h
/-- A change of the two ledgers of one party. -/
theorem reled {i l l'} (rel : LedgerRel F N.made N.stand N.twin i l l') (back : ∀ id p, l.pools id = some p → i ∉ F.U.1 ∧
    (∃ q ∈ v.1.1.pools id, q.blocks = p.blocks ∧ (p.tag ≠ none → q.tag ≠ none)) ∧ ∀ n < p.blocks * Γ.ρ.K, (v.1.1.vault i).listed (id, n) ≠ none) :
    Good F { N with ledger := update N.ledger i l } (update led i l') u v := by
  refine ⟨H.key, H.pair, H.lone, H.keys, H.vault, fun j => ?_, fun j id p e => ?_, H.proofs, H.seeds, H.contents, H.masks⟩
  · by_cases c : j = i
    · subst c; simpa only [update_self] using rel
    · simpa only [update_of_ne c] using H.ledger j
  · by_cases c : j = i
    · subst c; exact back id p (by simpa only [update_self] using e)
    · exact H.backed j id p (by simpa only [update_of_ne c] using e)
theorem same (i) : Good F { N with ledger := update N.ledger i (N.ledger i) } (update led i (led i)) u v :=
  H.reled (H.ledger i) (H.backed i)
/-- The right side reads a point that its table holds. -/
theorem reread {z a} (h : v.2 z = some a) : (asked F v z (a, v.2)).1.2.stop ≠ none ∨ Good F N led u (asked F v z (a, v.2)) :=
  or_iff_not_imp_left.2 fun c => ⟨H.key, H.pair, H.lone, H.keys, H.vault, H.ledger, H.backed, H.proofs, H.seeds.note h,
    H.contents.note (fun b e => Option.some.inj (h.symm.trans (H.seeds.seen z b e))) fun e _ _ => by
      have := (asked_calm c).2.2 e
      cases z <;> first | exact .inl this | exact .inr id, H.masks⟩
/-- The desk lists more commitments. -/
theorem listed {L : Set (Site Γ × Dig)} (h : u.2.listed ⊆ L) (bad : Prop) : Good F N led (u.1, { u.2 with listed := L, bad := bad }) v :=
  ⟨H.key, H.pair, H.lone, H.keys, H.vault, H.ledger, H.backed, H.proofs, { H.seeds with
    stand := fun a c x e => let k := H.seeds.stand a c x e; ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, fun s => h (k.2.2.2.2.1 s), k.2.2.2.2.2⟩ },
    H.contents, H.masks⟩
/-- An honest party on the left looks up a point other than a content. -/
theorem looked {z : Ora Γ} (hz : ¬ IsContent z) (a) : Good F N led (u.1, u.2.looked z a) v := by
  cases z with
  | content => exact absurd trivial hz
  | padCommit id i b sd =>
    simp only [Late.looked]; split_ifs
    exacts [H, H.listed (Set.subset_insert ..) _]
  | _ => exact H
/-- New points in the table of the right side: contents, and masks that are not those of hidden pairs. -/
theorem widen {T} (W : Widens (V := Ora.Ans) (fun z => Seedless z ∧
    ∀ i l ct n, i < l → i ∉ F.U.1 → l ∉ F.U.1 → z ≠ .mask (F.K i l) ct n) v.2 T) : Good F N led u (v.1, T) :=
  ⟨H.key, H.pair, H.lone, H.keys, H.vault, H.ledger, H.backed, H.proofs, H.seeds.widen (W.mono fun _ k => k.1), H.contents,
    H.masks.widen (W.mono fun _ k => k.2)⟩
/-- The key of a pair with a corrupt party is the key of no hidden pair. -/
theorem apart {i l i' l'} (h : i' < l') (h1 : i' ∉ F.U.1) (h2 : l' ∉ F.U.1) (e : F.K (min i l) (max i l) = F.K i' l') :
    min i l = i' ∧ max i l = l' := (H.lone i' l' _ _ h min_le_max h1 h2 e.symm).imp .symm .symm
end Good
theorem LedgerRel.staged {i l l' id p stage b s s'} (h : LedgerRel F md st tw i l l') (E : Ext md st tw md' st' tw')
    (free : ∀ id' b', (id', b') ≠ (id, b) → tw (id', b', i) = none → tw' (id', b', i) = none) (hp : l.pools id = some p)
    (hp' : l'.pools id = some { p with stage := stage }) (rel : StageRel F md' st' tw' id b i p.set s s') :
    LedgerRel F md' st' tw' i (l.staged id p b s) (l'.staged id { p with stage := stage } b s') := by
  refine ⟨h.approved, fun id' e => ?_, fun id' q e => ?_⟩ <;> by_cases c : id' = id
  · subst c; simp [Ledger.staged] at e
  · have e' : l.pools id' = none := (update_off c).symm.trans e
    exact ⟨(update_off c).trans (h.absent id' e').1, fun b' => free id' b' (fun k => c (Prod.mk.inj k).1) ((h.absent id' e').2 b')⟩
  · subst c
    obtain rfl : _ = q := Option.some.inj (update_on.symm.trans e)
    obtain ⟨stage', e1, e2⟩ := h.held id' p hp
    obtain rfl : stage = stage' := congrArg Held.stage (Option.some.inj (hp'.symm.trans e1))
    refine ⟨update stage b s', update_on, fun b' => ?_⟩
    by_cases k : b' = b
    · subst k; simpa only [update_self] using rel
    · simpa only [update_of_ne k] using E.stage (free id' b' fun j => k (Prod.mk.inj j).2) (e2 b')
  · obtain ⟨stage', e1, e2⟩ := h.held id' q ((update_off c).symm.trans e)
    exact ⟨stage', (update_off c).trans e1, fun b' => E.stage (free id' b' fun k => c (Prod.mk.inj k).1) (e2 b')⟩
theorem Backed.staged {led : Party Γ.ρ → Ledger Γ} {R} (h : Backed F led R) {i id p} (hp : (led i).pools id = some p) (b s) :
    Backed F (update led i ((led i).staged id p b s)) R := fun j id' q e => by
  by_cases c : j = i
  · subst c; rw [update_self] at e
    by_cases k : id' = id
    · subst k; obtain rfl : _ = q := Option.some.inj (update_on.symm.trans e); exact h j id' p hp
    · exact h j id' q ((update_off k).symm.trans e)
  · exact h j id' q (by rwa [update_of_ne c] at e)
/-- One block of one party goes to a new stage on both sides. -/
theorem Good.restage (H : Good F N led u v) {i id p stage b s s'} (hp : (N.ledger i).pools id = some p)
    (hp' : (led i).pools id = some { p with stage := stage }) (rel : StageRel F N.made N.stand N.twin id b i p.set s s') :
    Good F { N with ledger := update N.ledger i ((N.ledger i).staged id p b s) }
      (update led i ((led i).staged id { p with stage := stage } b s')) u v :=
  H.reled ((H.ledger i).staged (.refl ..) (fun _ _ _ h => h) hp hp' rel) fun id' q e =>
    H.backed.staged hp b s i id' q (by rwa [update_self])

end Glaze.Game.Quantum.Sessions.Pairing
