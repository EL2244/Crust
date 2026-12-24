import GyreHelped.Links.Proof.Follow.Face
/-! # Parties, and what a process computes on its own table -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-! ## Parties -/
theorem role_party_inl (a : Fin p.M) : role (party (p := p) (.inl a)) = .inl a := by simp [role, party]
theorem role_party_inr (i : Fin p.N) : role (party (p := p) (.inr i)) = keyDealer i := by simp [role, party]
theorem party_keyDealer (i : Fin p.N) : party (keyDealer i) = party (p := p) (.inr i) := by
  by_cases h : p.settingA = true ∧ i.val < p.M
  · simp only [party, keyDealer, dif_pos h]
  · simp only [keyDealer, dif_neg h]
theorem holderOf_keyDealer (i : Fin p.N) : holderOf (keyDealer (p := p) i) = some i := by
  by_cases h : p.settingA = true ∧ i.val < p.M
  · simp only [keyDealer, dif_pos h, holderOf]; rw [dif_pos ⟨h.1, i.2⟩]
  · simp only [keyDealer, dif_neg h, holderOf]
theorem party_inl_inj {a b : Fin p.M} (h : party (p := p) (.inl a) = party (.inl b)) : a = b := by
  have := congrArg role h; rw [role_party_inl, role_party_inl] at this; exact Sum.inl.inj this
theorem party_inr_inj {a b : Fin p.N} (h : party (p := p) (.inr a) = party (.inr b)) : a = b := by
  have := congrArg (fun x => holderOf (role x)) h
  simp only [role_party_inr, holderOf_keyDealer] at this; exact Option.some.inj this
theorem bad_keyDealer (ok : p.Ok) (i : Fin p.N) : (keyDealer (p := p) i).Bad ↔ i ∈ p.Cs := by
  by_cases h : p.settingA = true ∧ i.val < p.M
  · simp only [keyDealer, dif_pos h, Role.Bad]; exact (ok.2.2.2.2.2.2.2.2.1 h.1).2.2 _ _ rfl
  · simp only [keyDealer, dif_neg h, Role.Bad]
theorem bad_role_party (ok : p.Ok) (x : Role p) : (role (party x)).Bad ↔ x.Bad := by
  cases x with
  | inl a => rw [role_party_inl]
  | inr i => rw [role_party_inr, bad_keyDealer ok]; rfl
theorem party_honest (ok : p.Ok) (x : Role p) : party x ∈ (net p L).honest ↔ ¬ x.Bad := by
  show party x ∈ (univ.filter fun x : Role p => ¬ x.Bad).image party ↔ _
  rw [mem_image]
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨x, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩
  rw [← bad_role_party ok, ← e, bad_role_party ok]; exact (mem_filter.1 hy).2

/-! ## Streams -/
section Streams
variable {k : ℕ} {ω : Table p L} {x : Proc p L k} {d : Dealing p} (ns : Option (Fin p.M → Nonce p))
/-- The ideal process of `x` with the nonces `ns`. -/
abbrev Proc.ideal (x : Proc p L k) (ns : Option (Fin p.M → Nonce p)) : Engine.Proc p k := { x.face.core with nonces := ns }
theorem getD_mask (l : List (Role p → ℕ → Fq)) (i : ℕ) {b : Role p} (hb : b.Bad) :
    (l.map mask).getD i (fun _ _ => 0) b = l.getD i (fun _ _ => 0) b := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [mask, hb]
theorem stream_out (h : TrueStreams ω x d) (hx : ¬ x.core.party.Bad) {i : ℕ} (hi : i < x.core.dealNamed.length) {b : Role p}
    (hb : b.isLeft ∨ x.rid = none ∧ i = 0 ∧ p.settingA = false) :
    x.core.stream x.table (.inr ()) i x.core.party b = (x.ideal ns).stream ω d i x.core.party b := by
  unfold Engine.Proc.stream
  rw [if_neg fun e => hx e.2, if_neg fun e : b = (x.ideal ns).party ∧ _ => hx e.2]
  by_cases bad : b.Bad
  · rw [if_pos ⟨rfl, bad⟩, if_pos ⟨rfl, bad⟩]; exact (getD_mask _ _ bad).symm
  · rw [if_neg fun e => bad e.2, if_neg fun e => bad e.2]
    funext y
    have := congrFun (h.out i hi b bad hb) y
    unfold Table.streams at this ⊢
    split_ifs with c
    · rw [dif_pos c] at this; refine Eq.trans ?_ this; simp [Proc.table]
    · rfl
theorem stream_in (h : TrueStreams ω x d) (hx : ¬ x.core.party.Bad) {i : ℕ} (hi : i < x.core.takeNamed.length) {a : Role p}
    (ne : a ≠ x.core.party) (ha : a.isLeft ∨ x.rid = none ∧ i = 0 ∧ p.settingA = false) :
    x.core.stream x.table (.inr ()) i a x.core.party = (x.ideal ns).stream ω d i a x.core.party := by
  unfold Engine.Proc.stream
  by_cases bad : a.Bad
  · rw [if_pos ⟨rfl, bad⟩, if_pos ⟨rfl, bad⟩]; exact (getD_mask _ _ bad).symm
  · rw [if_neg fun e => bad e.2, if_neg fun e => hx e.2, if_neg fun e => bad e.2, if_neg fun e => hx e.2]
    funext y
    have := congrFun (h.inn i hi a bad ha) y
    unfold Table.streams at this ⊢
    split_ifs with c
    · rw [dif_pos c] at this; refine Eq.trans ?_ this; simp [Proc.table, ne]
    · rfl
end Streams

section Deal
variable {g : Geometry} {st st' : Deal.Streams g.M} {j : Fin g.M}
theorem randomPoly_local (h : ∀ b, st j b = st' j b) : Deal.randomPoly g st j = Deal.randomPoly g st' j := by
  funext u; simp only [Deal.randomPoly, h]
theorem coverPoly_local (h : ∀ b, st j b = st' j b) : Deal.coverPoly g st j = Deal.coverPoly g st' j := by
  funext u; simp only [Deal.coverPoly, h]
theorem sent_local (cnt) (h : ∀ b, st j b = st' j b) : Deal.sent g cnt st j = Deal.sent g cnt st' j := by
  funext b; simp only [Deal.sent, randomPoly_local h, coverPoly_local h, h]
theorem tape_local (got) (h : ∀ b, st j b = st' j b) (h' : ∀ a, a ≠ j → st a j = st' a j) :
    Deal.tape g st got j = Deal.tape g st' got j := by
  unfold Deal.tape; congr 1; funext i u; unfold Deal.takenRandom
  by_cases e : i = j
  · subst e; simp only [if_true, randomPoly_local h]
  · simp only [if_neg e, h' i e]
theorem covers_local (cnt got) (h : ∀ b, st j b = st' j b) (h' : ∀ a, a ≠ j → st a j = st' a j) :
    Deal.covers g cnt st got j = Deal.covers g cnt st' got j := by
  unfold Deal.covers; congr 1; funext i u; unfold Deal.takenCover
  by_cases e : i = j
  · subst e; simp only [if_true, coverPoly_local h]
  · simp only [if_neg e, h' i e]
end Deal

section Held
variable {k : ℕ} {ω : Table p L} {d : Dealing p}
theorem held_tie (x : Proc p L k) (ns) (V i) (h : TrueStreams ω x d) (hl : x.core.party.isLeft) (hx : ¬ x.core.party.Bad)
    (hc : Engine.Counted x.core) (hV : takesIn V ≤ takesIn x.core.view) : x.held V i = (x.ideal ns).held ω d V i := by
  obtain ⟨j, hj⟩ := Sum.isLeft_iff.1 hl
  unfold Proc.held Engine.Proc.held
  rw [show (x.ideal ns).party = x.core.party from rfl, hj]
  dsimp only
  split_ifs with c
  · have c' := c.trans_le hV
    have o (b : Fin p.M) : x.core.streams x.table (.inr ()) i j b = (x.ideal ns).streams ω d i j b := by
      unfold Engine.Proc.streams; rw [← hj]; exact stream_out ns h hx (c'.trans_le hc.dealNamed) (.inl rfl)
    have n (a : Fin p.M) (ne : a ≠ j) : x.core.streams x.table (.inr ()) i a j = (x.ideal ns).streams ω d i a j := by
      unfold Engine.Proc.streams; rw [← hj]
      exact stream_in ns h hx (hc.takeNamed ▸ c') (by rw [hj]; simpa using ne) (.inl rfl)
    exact Prod.ext (tape_local (g := ⟨p.M, p.h, k⟩) _ o n) (covers_local (g := ⟨p.M, p.h, k⟩) _ _ o n)
  · rfl
theorem signAt_tie (E : Rho → Mat) (x : Proc p L p.κ) (ns V) (h : TrueStreams ω x (.inl (x.core.task, ns))) (hl : x.core.party.isLeft)
    (hx : ¬ x.core.party.Bad) (hc : Engine.Counted x.core) (hV : takesIn V ≤ takesIn x.core.view) :
    x.signAt E V = (x.ideal (some ns)).signAt E ω V := by
  have e := fun i => held_tie x (some ns) V i h hl hx hc hV
  obtain ⟨j, hj⟩ := Sum.isLeft_iff.1 hl
  unfold Proc.signAt Engine.Proc.signAt Engine.Proc.signPlan
  rw [show (x.ideal (some ns)).party = x.core.party from rfl, hj]
  simp only [e]
  rfl
variable (sl : Key.Slots L) {x : Proc p L 1}
theorem dealt_tie (hl : x.core.party.isLeft ∨ p.settingA = false) (h1 : ∀ i ∈ holderOf x.core.party, x.key = ω.key x.core.run i)
    (h2 : ∀ a, x.core.party = .inl a → x.blind = ω.blind x.core.run a) :
    dealtValues sl x.table x.core.run x.core.party = dealtValues sl ω x.core.run x.core.party := by
  have key (i : Fin p.N) (e : keyDealer i = x.core.party) : x.table.key x.core.run i = ω.key x.core.run i := by
    rw [← h1 i (by rw [← e, holderOf_keyDealer]; rfl)]; funext c; simp [Table.key, Proc.table, e]
  cases hp : x.core.party with
  | inr i =>
    have : p.settingA = false := hl.resolve_left (by simp [hp])
    simp only [dealtValues]; rw [key i (by simp [keyDealer, this, hp])]
  | inl a =>
    funext c
    simp only [dealtValues]
    have b : x.table.blind x.core.run a = ω.blind x.core.run a := by
      rw [← h2 a hp]; funext e; simp [Table.blind, Proc.table, hp]
    rw [b]
    by_cases A : p.settingA = true
    · by_cases ha : a.val < p.N
      · rw [dif_pos ha, dif_pos ha, key ⟨a, ha⟩ (by simp [keyDealer, A, hp])]
      · rw [dif_neg ha, dif_neg ha]
    · simp [A]
theorem formsSent_tie (h : TrueStreams ω x (.inr ())) (hx : ¬ x.core.party.Bad) (hl : x.core.party.isLeft ∨ p.settingA = false)
    (hd : x.core.dealNamed ≠ []) (h1 : ∀ i ∈ holderOf x.core.party, x.key = ω.key x.core.run i)
    (h2 : ∀ a, x.core.party = .inl a → x.blind = ω.blind x.core.run a) : formsSent sl x.table x.core = formsSent sl ω x.face.core := by
  funext b
  unfold formsSent
  rw [dealt_tie sl hl h1 h2]
  congr 1
  funext b'
  exact stream_out x.core.nonces h hx (List.length_pos_iff.2 hd) (.inl rfl)
theorem toHolders_tie (o) (h : TrueStreams ω x (.inr ())) (hr : x.rid = none) (hx : ¬ x.core.party.Bad) (hd : x.core.dealNamed ≠ [])
    (hB : p.settingA = false) : x.core.toHolders sl x.table o = x.face.core.toHolders sl ω o := by
  have : x.core.maskStreams x.table = x.face.core.maskStreams ω := funext fun j =>
    stream_out x.core.nonces h hx (List.length_pos_iff.2 hd) (.inr ⟨hr, rfl, hB⟩)
  unfold Engine.Proc.toHolders
  rw [this]
  rfl
theorem formTaken_local {levels S self v v' st st'} {b : Fin p.M} {got c f} (h : self = some b → v = v' ∧ st = st')
    (h' : st b = st' b) : Deal.formTaken levels S self v st b got c f = Deal.formTaken levels S self v' st' b got c f := by
  unfold Deal.formTaken
  split_ifs with e
  · rw [(h e).1, (h e).2]
  · rw [h']
  · rw [h']
theorem form_tie (h : TrueStreams ω x (.inr ())) (hr : x.rid = none) (hx : ¬ x.core.party.Bad) {j : Fin p.M}
    (hj : x.core.party = .inl j) (hd : x.core.dealNamed ≠ []) (ht : 0 < x.core.takeNamed.length)
    (own : (∀ i ∈ holderOf x.core.party, x.key = ω.key x.core.run i) ∧ ∀ a, x.core.party = .inl a → x.blind = ω.blind x.core.run a)
    (a : Role p) (ha : a.isLeft ∨ p.settingA = false) (got n f) :
    Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl x.table x.core.run a)
        (fun b' => x.core.stream x.table (.inr ()) 0 a (.inl b')) j got n f =
      Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl ω x.core.run a)
        (fun b' => x.face.core.stream ω (.inr ()) 0 a (.inl b')) j got n f := by
  by_cases e : a = x.core.party
  · have o (b' : Fin p.M) : x.core.stream x.table (.inr ()) 0 a (.inl b') = x.face.core.stream ω (.inr ()) 0 a (.inl b') := by
      rw [e]; exact stream_out x.core.nonces h hx (List.length_pos_iff.2 hd) (b := .inl b') (.inl rfl)
    refine formTaken_local (fun _ => ⟨?_, funext o⟩) (o j)
    rw [e]; exact dealt_tie sl (e ▸ ha) own.1 own.2
  · refine formTaken_local (fun e' => (e ?_).elim) ?_
    · cases a <;> simp [Role.helper] at e'; rw [hj, e']
    · have := stream_in x.core.nonces h hx ht e (ha.imp id fun b => ⟨hr, rfl, b⟩)
      rwa [hj] at this
theorem forms_tie (V) (h : TrueStreams ω x (.inr ())) (hr : x.rid = none) (hx : ¬ x.core.party.Bad) (hc : Engine.Counted x.core)
    (hV : takesIn V ≤ takesIn x.core.view) (hM : p.settingA = true → p.M = p.N)
    (own : x.core.dealNamed ≠ [] → (∀ i ∈ holderOf x.core.party, x.key = ω.key x.core.run i) ∧
      ∀ a, x.core.party = .inl a → x.blind = ω.blind x.core.run a) : x.core.forms sl x.table V = x.face.core.forms sl ω V := by
  cases hj : x.core.party with
  | inr i => simp only [Engine.Proc.forms, show x.face.core.party = x.core.party from rfl, hj]
  | inl j =>
    by_cases c : 0 < takesIn V
    swap; · simp only [Engine.Proc.forms, show x.face.core.party = x.core.party from rfl, hj, if_neg c]
    have c' := c.trans_le hV
    have hd : x.core.dealNamed ≠ [] := List.length_pos_iff.1 (c'.trans_le hc.dealNamed)
    have form := form_tie sl h hr hx hj hd (hc.takeNamed ▸ c') (own hd)
    have dealer (i : Fin p.N) : (keyDealer i).isLeft ∨ p.settingA = false := by
      by_cases A : p.settingA = true
      · left; simp [keyDealer, A, hM A]
      · right; simpa using A
    simp only [Engine.Proc.forms, show x.face.core.party = x.core.party from rfl, hj, if_pos c,
      show x.face.core.run = x.core.run from rfl, show x.face.core.got = x.core.got from rfl,
      fun i => form _ (dealer i), fun a => form (.inl a) (.inl rfl)]
end Held

theorem keyAt_tie (X : Ctx p L κ) (w) (x : Proc p L 1) (V) (h : KeyTie X w x) (hx : ¬ x.core.party.Bad) (hc : Engine.Counted x.core)
    (hV : takesIn V ≤ takesIn x.core.view) : x.keyAt X.E X.sl V = x.face.core.keyAt X.E X.sl X.ω V ∧
      ∀ j, x.core.party = .inl j → keyBatch1 x.table x.core j V = keyBatch1 X.ω x.face.core j V := by
  have e (hl : x.core.party.isLeft) (i) : x.core.held x.table (.inr ()) V i = x.face.core.held X.ω (.inr ()) V i :=
    held_tie x x.core.nonces V i h.streams hl hx hc hV
  refine ⟨?_, fun j hj => by simp only [keyBatch1, e (by simp [hj])]⟩
  unfold Proc.keyAt Engine.Proc.keyAt Engine.Proc.keyPlan
  rw [forms_tie X.sl V h.streams h.rid hx hc hV (fun A => (X.ok.2.2.2.2.2.2.2.2.1 A).1) h.own,
    show x.face.core.party = x.core.party from rfl]
  split
  · rename_i j hj; simp only [e (by simp [hj])]
  · rfl

/-! ## Shapes -/
theorem signAt_shape (E : Rho → Mat) (x : Proc p L p.κ) (V) {j} (hj : x.core.party = .inl j) :
    (x.signAt E V).map Luck.nil (fun o g => (o g).map Luck.nil) = (signOn 0 x.core.task (E x.core.pk.1) 0 0).run V := by
  unfold Proc.signAt
  rw [hj]
  dsimp only
  rw [← Plan.run_map, signOn_map Check.natural Circuit.natural]
  congr 2 <;> exact Subsingleton.elim _ _
theorem sign_shape (E : Rho → Mat) (x : Proc p L p.κ) (V) : (x.face.signAt E V).map Luck.nil (fun o g => (o g).map Luck.nil) =
    (x.signAt E V).map Luck.nil fun o g => (o g).map Luck.nil := by
  cases hj : x.core.party with
  | inl j => rw [signAt_shape E x V hj, signAt_shape E x.face V hj]; rfl
  | inr i => unfold Proc.signAt; rw [show x.face.core.party = x.core.party from rfl, hj]; rfl
theorem key_shape (E : Rho → Mat) (sl : Key.Slots L) (x : Proc p L 1) (V) :
    (x.face.keyAt E sl V).map Luck.nil (Key.Held.map Luck.nil) = (x.keyAt E sl V).map Luck.nil (Key.Held.map Luck.nil) := by
  unfold Proc.keyAt
  cases hj : x.core.party with
  | inl j => rw [Luck.keyAt_skel E sl _ hj, Luck.keyAt_skel E sl _ (x := x.face.core) hj]
  | inr i =>
    unfold Engine.Proc.keyAt Engine.Proc.keyPlan
    rw [show x.face.core.party = x.core.party from rfl, hj]
end GyreHelped.Links
