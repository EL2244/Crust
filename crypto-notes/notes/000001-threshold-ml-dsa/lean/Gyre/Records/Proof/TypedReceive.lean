import Gyre.Records.Proof.TypedTail
import Gyre.Records.Proof.TypedMoveAStart
import Gyre.Reshare.Proof.Pick
/-! # The move receive -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

namespace Receive
/-- A newcomer that takes a share from a fit committee has an honest giver. -/
theorem pick_honest {c : Committee p} {J : Finset (Party p)} {v x} (fit : c.Fit) (hJ : ∀ i ∈ J, i ∈ c.members) (h : pick c J v = some x) :
    ∃ i ∈ J, i ∉ p.C := by
  obtain ⟨G, hG, n, -⟩ := Reshare.pick_some h
  by_contra q
  simp only [not_exists, not_and, not_not] at q
  have : #G ≤ #(p.C ∩ c.members) := card_le_card fun i hi => mem_inter.2 ⟨q i (hG hi), hJ i (hG hi)⟩
  unfold Committee.Fit at fit
  omega
variable (mat Γ H E g z) in
/-- What holds of the result and the record after code, unless the record is bad. -/
def Post (b : Book p.N π) (c : Code p π α) (r : Rec p π) (P : α → Rec p π → Prop) : Prop :=
  ¬ (ev mat Γ H E g z b c r).2.2.bad → P (ev mat Γ H E g z b c r).1 (ev mat Γ H E g z b c r).2
theorem Post.bind (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) {c : Code p π β} {f : β → Code p π α} {P Q}
    (hc : Post mat Γ H E g z b c r Q)
    (next : ∀ a r', Q a r' → Later r r' → Good z.public mat Γ H E g r' → Post mat Γ H E g z b (f a) r' P) : Post mat Γ H E g z b (c >>= f) r P := by
  unfold Post; rw [ev_bind]; intro nb
  obtain ⟨L, G⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps c (r := r)
  have n₁ := fun q => nb ((ev_good b F.keeps (f _)).1.bad q)
  exact next _ _ (hc n₁) L (G h n₁) nb
theorem post_hash (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) (x : Node p π) :
    Post mat Γ H E g z b (hash x) r fun e r => Logged r x e := hash_logged F h x
theorem post_named (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) (c : Record p π) : Post mat Γ H E g z b (named c) r fun y r =>
    Logged r (.purpose c.label c.origin c.parent c.f c.T c.ids) y.1 ∧ Logged r (.record y.1 c.links) y.2 :=
  .bind F h (post_hash F h _) fun _ _ l _ G nb => ⟨l.mono (next_later F.keeps ..), hash_logged F G _ nb⟩
variable (z enc b) in
/-- A signature of a member on the digest of a node passes. -/
def Passes (r : Rec p π) (c : Record p π) (i : Party p) (u : Use) (x : Node p π) : Prop :=
  ∃ e σ, Logged r x e ∧ holds z b c i (enc (u, e)) σ
theorem Passes.mono {c i u x} (h : Passes z enc b r c i u x) (L : Later r r') : Passes z enc b r' c i u x :=
  h.imp fun _ => .imp fun _ q => ⟨q.1.mono L, q.2⟩
theorem post_signedBy (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) (c i u x σ) :
    Post mat Γ H E g z b (signedBy enc c i u x σ) r fun v r => v → Passes z enc b r c i u x := fun nb => by
  rw [ev_signedBy] at nb ⊢
  exact fun ⟨σ, _, v⟩ => ⟨_, σ, hash_logged F h _ nb, v⟩
theorem post_each (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) {n} {f : Fin n → Code p π α} {P : Fin n → α → Rec p π → Prop}
    (hP : ∀ i a r r', P i a r → Later r r' → P i a r') (hf : ∀ i r, Good z.public mat Γ H E g r → Post mat Γ H E g z b (f i) r (P i)) :
    Post mat Γ H E g z b (each n f) r fun v r => ∀ i, P i (v i) r :=
  ev_each_post b F.keeps (I := fun _ => True) (fun _ _ _ _ => trivial) hP (fun i r G _ => hf i r G) h trivial
variable (mat Γ H E g z enc b) in
/-- The check of a record has passed at an earlier time. -/
def Sound (r : Rec p π) (u : Digest) (c : Record p π) (links : Sigs p π) : Prop := ∃ r₀ r₁ ok, Good z.public mat Γ H E g r₀ ∧
  ev mat Γ H E g z b (sound enc u c links) r₀ = (ok, r₁) ∧ ¬ r₁.2.bad ∧ Later r₁ r ∧ ok
variable (mat Γ H E g z enc b) in
/-- What a newcomer has found in public. -/
def Welcomed (σ : Drawn p π) (disk : List (Held p π)) (j : Party p) (who : Record p π) (key : Rho × Vec 6 Fq) (c : Record p π) (links : Sigs p π)
    (sid V : Digest) (a : Arrival p π) (r : Rec p π) : Prop := ∃ u₀ old u new k name,
  (Logged r (.purpose who.label who.origin who.parent who.f who.T who.ids) u₀ ∧ Logged r (.record u₀ who.links) old) ∧
  (Logged r (.purpose c.label c.origin c.parent c.f c.T c.ids) u ∧ Logged r (.record u c.links) new) ∧
  (σ.slot fun x => x.1 = j ∧ x.2.1 = u ∧ x.2.2.2 = c.keys j) = some a.slot ∧ (j ∈ c.com.members ∧ who.com.Ok ∧ who.com.Fit) ∧
  Sound mat Γ H E g z enc b r u c links ∧ Logged r (.key key.1 key.2) k ∧ (∃ n, Logged r (.task (.reshare c.origin n) old (some k) (some new)) a.task) ∧
  (∀ i, ∀ y ∈ a.gifts i, i ∈ who.com.members ∧ Passes z enc b r who i .given (.given a.task sid V y.1) ∧
    ∃ e ∈ y.1[(everyone c.com).idxOf j]?, Logged r (.gift y.2) e) ∧ Logged r (.name sid V k) name ∧
  a.held = ⟨j, name, key.1, key.2, c, u, new, (disk.find? fun h => h.name = c.origin ∧ (h.rho, h.t) = key).elim c.origin (·.root),
    (disk.find? fun h => h.name = c.origin ∧ (h.rho, h.t) = key).elim True (·.fit) ∧ c.com.Fit⟩
theorem calm_welcome {o} (σ : Drawn p π) (disk j who key c links sid V gifts n) : Calm o (welcome enc σ disk j who key c links sid V gifts n) := by
  refine (calm_named _).bind fun _ => (calm_named _).bind fun _ => ?_
  dsimp only
  split
  · refine (calm_sound ..).bind fun _ => .ite trivial ((calm_hash _).bind fun _ => (calm_hash _).bind fun _ => .bind (.each fun _ => ?_) fun _ =>
      (calm_hash _).bind fun _ => trivial)
    exact .elim trivial fun _ => (calm_hash _).bind fun _ => (calm_signedBy ..).bind fun _ => trivial
  · trivial
theorem post_welcome (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) (σ disk j who key c links sid V gifts n) :
    Post mat Γ H E g z b (welcome enc σ disk j who key c links sid V gifts n) r fun a r => ∀ y ∈ a, Welcomed mat Γ H E g z enc b σ disk j who key c links sid V y r := by
  refine .bind F h (post_named F h _) fun ⟨u₀, old⟩ _ q₁ _ G₁ => .bind F G₁ (post_named F G₁ _) fun ⟨u, new⟩ _ q₂ L₂ G₂ => ?_
  dsimp only at q₁ q₂ ⊢
  split
  swap
  · exact fun _ => nofun
  rename_i a ha
  refine .bind F G₂ (Q := fun v r => v → Sound mat Γ H E g z enc b r u c links) (fun nb v => ⟨_, _, _, G₂, rfl, nb, .refl _, v⟩)
    fun ok _ q₃ L₃ G₃ => ?_
  split_ifs with k
  swap
  · exact fun _ => nofun
  refine .bind F G₃ (post_hash F G₃ _) fun e _ q₄ L₄ G₄ => .bind F G₄ (post_hash F G₄ _) fun task _ q₅ L₅ G₅ =>
    .bind F G₅ (post_each F G₅ (P := fun i (v : Option (List Digest × Gift π)) r => ∀ y ∈ v, i ∈ who.com.members ∧ Passes z enc b r who i .given (.given task sid V y.1) ∧
      ∃ e ∈ y.1[(everyone c.com).idxOf j]?, Logged r (.gift y.2) e)
      (fun _ _ _ _ k L y hy => ⟨(k y hy).1, (k y hy).2.1.mono L, (k y hy).2.2.imp fun _ q => ⟨q.1, q.2.mono L⟩⟩) fun i r G => ?_)
    fun good _ q₆ L₆ G₆ => .bind F G₆ (post_hash F G₆ _) fun name _ q₇ L₇ G₇ _ y hy => ?_
  · rcases gifts i with _ | w
    · exact fun _ => nofun
    refine .bind F G (post_hash F G _) fun e _ l _ G' => .bind F G' (post_signedBy F G' _ _ _ _ _) fun ok _ q L _ _ y hy => ?_
    obtain ⟨k, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hy
    exact ⟨k.1, q k.2.1, e, k.2.2, l.mono L⟩
  · cases hy
    have M₆ := L₆.trans L₇; have M₅ := L₅.trans M₆; have M₄ := L₄.trans M₅; have M₃ := L₃.trans M₄; have M₂ := L₂.trans M₃
    obtain ⟨_, _, _, s₁, s₂, s₃, s₄, s₅⟩ := q₃ k.2.2.2.2
    exact ⟨u₀, old, u, new, e, name, ⟨q₁.1.mono M₂, q₁.2.mono M₂⟩, ⟨q₂.1.mono M₃, q₂.2.mono M₃⟩, ha, ⟨k.2.1, k.2.2.1, k.2.2.2.1⟩,
      ⟨_, _, _, s₁, s₂, s₃, s₄.trans M₄, s₅⟩, q₄.mono M₅, ⟨_, q₅.mono M₆⟩,
      fun i y hy => ⟨(q₆ i y hy).1, (q₆ i y hy).2.1.mono L₇, (q₆ i y hy).2.2.imp fun _ q => ⟨q.1, q.2.mono L₇⟩⟩, q₇, rfl⟩
theorem slot_honest (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {i a} {P : Party p × Digest × Option Digest × π.kem.EK → Prop} (e : (s.seeds.slot fun x => x.1 = i ∧ P x) = some a) : i ∉ p.C := by
  obtain ⟨x, hx, rfl, -⟩ := slot_spec e
  obtain ⟨_, -, q⟩ := twin_left h.seeds.flip (List.mem_of_getElem? hx)
  exact q.2.2.2.1
/-- The meaning of the task of a resharing. -/
theorem reshare_of (h : Good z.public mat Γ H E g r) {name c who k new e j₀} (l : Logged r (.task (.reshare name c) who (some k) (some new)) e)
    (ht : r.1.task e = some j₀) : ∃ a u R n, r.1.held name who k = some a ∧ r.1.record new = some (u, R) ∧ u.1 = some a ∧ j₀ = .reshare a R n := by
  obtain ⟨m, _, q⟩ := l.get h
  rw [task_get.1 ht] at q
  obtain ⟨a, ha, q⟩ := Option.bind_eq_some_iff.1 q.symm
  obtain ⟨⟨u, R⟩, hR, q⟩ := Option.bind_eq_some_iff.1 q
  obtain ⟨k, q⟩ := Option.ite_none_right_eq_some.1 q
  cases q
  exact ⟨a, u, R, _, ha, hR, k.1, rfl⟩
/-- A record with a meaning has the committee and the keys of its sheet. -/
theorem record_back (h : Good z.public mat Γ H E g r) {c : Sheet π} {u e u₀ R}
    (l₁ : Logged r (.purpose c.label c.origin c.parent c.f c.T c.ids) u) (l₂ : Logged r (.record u c.links) e)
    (q : r.1.record e = some (u₀, R)) : Names r.1 (c.seated z.public) u e u₀ R ∧ u₀.2 = (R.label, R.com) := by
  obtain ⟨m, hu⟩ := get_purpose h l₁
  obtain ⟨n, _, k⟩ := l₂.get h
  have h₁ : (Core.sized _ n).purpose u = _ := hu
  rw [record_get.1 q] at k
  simp only [Core.meaning, h₁, Option.bind_eq_bind, Option.bind_some] at k
  split_ifs at k
  · cases k
    exact ⟨⟨hu, q, aim_com .., by rw [aim_com]; rfl⟩, rfl⟩
  · cases k
/-- A nonce with a meaning is that of a process. -/
theorem process (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {v n i task ek} (hv : r.1.get v = some (.nonce n i task ek)) :
    ∃ y : Records.Proc p π.bare, r.1.task task = some y.job ∧ (shareOf t y).isSome := by
  have W := h.good.wf
  obtain ⟨m, hm, -⟩ := Option.map_eq_some_iff.1 hv
  obtain ⟨-, x, k, hx⟩ := W.source m (List.mem_of_find?_eq_some hm)
  rw [show m.1 = v by simpa using List.find?_some hm] at hx
  have seen : In.nonce n i task ek ∈ r.1.seen := by
    have := (W.seen x).2 ⟨_, _, hx⟩
    rcases W.spec _ _ _ hx with ⟨γ, q⟩ | ⟨n', i', task', ek', rfl, q⟩
    · rw [hv] at q; exact meaning_nonce q.symm ▸ this
    · cases q _ hv; exact this
  obtain ⟨y, f, -, -, T, q⟩ := h.procs n _ (List.getElem?_eq_getElem (h.asked _ _ _ _ seen))
  rw [W.number _ _ _ _ _ _ _ _ _ hv T.nonce, T.nonce] at hv
  exact ⟨y, (Meaning.nonce.inj (Option.some.inj hv)).2.2.1 ▸ T.duty.task, by rw [q]; rfl⟩
/-- A name that is stored below is on the disk, with its root and its mark. -/
theorem on_disk (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {a i name} (q : (t.stored i a).isSome) (hl : r.1.label name = some a) :
    ∃ k, ((s.disk.map (·.1)).find? fun h => h.name = name ∧ (h.rho, h.t) = a.bare.key) = some k ∧ r.1.label k.root = some a.root ∧
      (k.fit ↔ a.bare.Fit) := by
  simp only [Records.State.stored, Option.isSome_map, List.find?_isSome, decide_eq_true_eq] at q
  obtain ⟨a₀, ha, -, rfl⟩ := q
  obtain ⟨x, hx, k⟩ := twin_left h.disk ha
  have : ((s.disk.map (·.1)).find? fun h => h.name = name ∧ (h.rho, h.t) = a₀.2.1.bare.key).isSome := List.find?_isSome.2
    ⟨x.1, List.mem_map_of_mem hx, decide_eq_true ⟨h.good.wf.inj _ _ (.label a₀.2.1) trivial (label_get.1 k.2.1) (label_get.1 hl), k.2.2.1⟩⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 this
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hy)
  obtain ⟨a₁, -, -, k₁, -, -, -, k₂, k₃, -⟩ := twin_left h.disk.flip hy'
  have e := List.find?_some hy
  rw [(of_decide_eq_true e).1, hl] at k₁
  exact ⟨_, hy, Option.some.inj k₁ ▸ k₂, Option.some.inj k₁ ▸ k₃⟩
variable (g z b) in
/-- What the newcomer reads from each giver. -/
def reading (c : Core p π) (a : Arrival p π) (old : Committee p) (j : ℕ) (sid V : Digest) (i : Party p) : Option (List Fq) :=
  (a.gifts i).map fun y =>
    List.ofFn fun k => y.2.2 k - nth (val g c (.give (peek z b (.decaps a.slot y.2.1)) y.2.1 sid V (num old i) j) : Long) k
/-- The parcels that the extractor passes on for a giver. -/
def parcels (core : Core p π) (c : Record p π) (j i : Party p) (y : List Digest × Gift π) : Parcels p π.bare := fun l =>
  if i ∈ p.C then (if l = j then some y.2 else none) else if l ∈ c.com.members then (y.1[(everyone c.com).idxOf l]?).bind core.gift else none
theorem calm_arrive (σ j sid V links gifts) : Calm true (arrive enc₀ σ j sid V links gifts) := by
  unfold arrive
  split
  · dsimp only
    split
    · refine (calm_checkRecord ..).bind fun _ => .ite (.map _ (.each fun _ => ?_)) trivial
      split
      · refine (calm_signedByR ..).bind fun _ => ?_
        split
        exacts [⟨rfl, fun _ => ⟨trivial, fun _ => trivial⟩⟩, trivial]
      · trivial
    · trivial
  · trivial
theorem evR_gather {a j B W gifts} {v : Party p → Option (Gift π)} (h : ∀ i, (gifts i = none ∧ v i = none) ∨ ∃ w y, gifts i = some (w, ()) ∧
      v i = some y ∧ w j = some y ∧ i ∈ B.1.com.members ∧ peek (lower z) b₀ (.verify i (enc₀ (.gift B W w)) ())) :
    evR g z b₀ (Records.gather enc₀ a j B W gifts) = fun i => (v i).map fun y =>
      List.ofFn fun k => y.2 k - nth (g.1 (.give (peek z b (.decaps a y.1)) y.1 B W i j) : Long) k := by
  unfold Records.gather
  rw [evR_each]
  funext i
  obtain ⟨e, e'⟩ | ⟨w, y, e, e', k₁, k₂, k₃⟩ := h i <;> rw [e, e']
  · rfl
  · dsimp only
    rw [evR_bind, k₁, decide_eq_true (p := _ ∧ _) ⟨k₂, (evR_signedBy i (.gift B W w) (some ())).mpr ⟨rfl, k₃⟩⟩]
    rfl
section Arrival
variable {j who key c links sid V} {a : Arrival p π} (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀)
  (A : Welcomed mat Γ H E g z enc b s.seeds (s.disk.map (·.1)) j who key c links sid V a r)
include F h A
/-- An honest giver has signed its parcels below, in the batch and view that the digests mean. -/
theorem giver {i y} (hi : i ∉ p.C) (hy : a.gifts i = some y) : ∃ B W old R n, r.1.batch sid = some B ∧ r.1.script V = some (B, W) ∧
    r.1.task a.task = some B.1 ∧ B.1 = .reshare old R n ∧ (i, enc₀ (.gift B W (behind r.1 R.com y.1))) ∈ b₀.signed ∧ ∃ l, (t.stored l old).isSome := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, q, -⟩ := A
  obtain ⟨-, ⟨e, σ, l, v⟩, -⟩ := q i y hy
  obtain ⟨_, _, _, _, B, W, old, R, n, l', q₁, q₂, q₃, q₄, -, q₅, _, _, _, q₆⟩ := h.books.honest F.inj hi v
  cases l.eq h.good.wf l'
  obtain ⟨x, k₁, k₂⟩ := process h q₆
  rw [shareOf, ← Option.some.inj (q₃.symm.trans k₁), q₄] at k₂
  exact ⟨B, W, old, R, n, q₁, q₂, q₃, q₄, q₅, _, k₂⟩
/-- A newcomer that takes a share has an honest giver. -/
theorem some_giver {v n} (hv : pick who.com {i | (reading g z b r.1 a who.com n sid V i).isSome}
    (fun i => (reading g z b r.1 a who.com n sid V i).getD []) = some v) :
    ∃ i ∉ p.C, ∃ y, a.gifts i = some y := by
  obtain ⟨_, _, _, _, _, _, -, -, -, ⟨-, -, fit⟩, -, -, -, q, -⟩ := A
  have k (i) (hi : i ∈ ({i | (reading g z b r.1 a who.com n sid V i).isSome} : Finset (Party p))) : ∃ y, a.gifts i = some y := by
    have := (mem_filter.1 hi).2
    rw [reading, Option.isSome_map] at this
    exact Option.isSome_iff_exists.1 this
  obtain ⟨i, hi, hc⟩ := pick_honest fit (fun i hi => (k i hi).elim fun y hy => (q i y hy).1) hv
  exact ⟨i, hc, k i hi⟩
/-- If batch, view and task have fitting meanings, the newcomer below passes its checks and reads the same. -/
theorem arrives {B W} {who₀ c₀ : Sheet π} (hw : who = who₀.seated z.public) (hc : c = c₀.seated z.public) (hb : r.1.batch sid = some B)
    (hV : r.1.script V = some (B, W)) (ht : r.1.task a.task = some B.1) :
    ∃ old R n, B.1 = .reshare old R n ∧ old.record.com = who.com ∧
      evR g z b₀ (arrive enc₀ t.seeds j B W (fun _ => some ()) fun i => (a.gifts i).map fun y => (parcels r.1 c j i y, ())) =
        some (reading g z b r.1 a who.com (num c.com j) sid V) ∧
      ∀ v, (∃ i ∉ p.C, ∃ y, a.gifts i = some y) → Kept z s.seeds r.1 (a.held, v) (j, .moved old R n B.2 W, v) := by
  have G := fun i y => giver F h A (i := i) (y := y)
  obtain ⟨u₀, e₁, u, e, k, name, ⟨l₁, l₂⟩, ⟨l₃, l₄⟩, slot, ⟨hj, ok, fit⟩, ⟨_, _, _, s₁, s₂, s₃, s₄, s₅⟩, l₅, ⟨_, l₆⟩, q, l₇, held⟩ := A
  obtain ⟨old, u₁, R, n, k₁, k₂, k₃, k₄⟩ := reshare_of h.good l₆ ht
  simp only [Core.held, Option.filter_eq_some_iff, decide_eq_true_eq] at k₁
  subst hw hc
  have e₀ := (record_back (c := who₀) h.good l₁ l₂ k₁.2.1).1.2.2.1
  obtain ⟨N, hu⟩ := record_back (c := c₀) h.good l₃ l₄ k₂
  obtain rfl : u₁ = (some old, R.label, R.com) := Prod.ext k₃ hu
  obtain ⟨S, S₀⟩ := sound_post F s₁ s₂ s₃ s₄ h.good h.books N s₅
  obtain ⟨job, M₀⟩ := B
  cases k₄
  refine ⟨old, R, n, rfl, e₀, ?_, fun v ⟨i, hi, y, hy⟩ => ?_⟩
  · have sl : t.seeds.slot (· = (j, (some old, R.label, R.com), R.keys j)) = some a.slot := by rw [h.slot_own N.1, N.2.2.2]; exact slot
    simp only [arrive]
    rw [sl]
    dsimp only
    rw [evR_bind, if_pos ⟨N.2.2.1 ▸ hj, e₀ ▸ ok, e₀ ▸ fit, S₀⟩, evR_map]
    refine congrArg some ((evR_gather (b := b) (v := fun i => (a.gifts i).map (·.2)) fun i => ?_).trans (funext fun i => ?_))
    · rcases hy : a.gifts i with _ | y
      · exact .inl ⟨rfl, rfl⟩
      obtain ⟨mem, -, e', he, lg⟩ := q i y hy
      refine .inr ⟨_, y.2, rfl, rfl, ?_, show i ∈ old.record.com.members from e₀ ▸ mem, h.books.passes fun hi => ?_⟩
      · unfold parcels
        split_ifs <;> first | rfl | contradiction | (rw [Option.mem_def.1 he]; exact get_gift h.good lg)
      · obtain ⟨_, _, _, _, _, q₁, q₂, -, q₄, q₅, -⟩ := G i y hi hy
        cases hV.symm.trans q₂
        cases q₄
        rwa [show parcels r.1 (c₀.seated z.public) j i y = behind r.1 R.com y.1 from funext fun l => by rw [parcels, if_neg hi, behind, N.2.2.1]]
    · unfold reading
      rcases hy : a.gifts i with _ | y
      · rfl
      · have := fun K ct => val_give (g := g) hb rfl hV (e₀ ▸ ok : old.record.com.Ok) (N.2.2.1 ▸ S.1)
          (e₀ ▸ (q i y hy).1 : i ∈ old.record.com.members) (N.2.2.1 ▸ hj) K ct
        rw [show (Records.Job.reshare old R n, M₀).1.com = _ from e₀, N.2.2.1] at this
        simp only [Option.map_some, this]
  · obtain ⟨_, _, _, _, _, q₁, -, -, q₄, -, l, q₆⟩ := G i y hi hy
    cases hb.symm.trans q₁
    cases q₄
    obtain ⟨x, hx, x₁, x₂⟩ := on_disk h q₆ k₁.1
    have hk := Meaning.key.inj (Option.some.inj ((get_key h.good l₅).symm.trans k₁.2.2))
    have hk' : key = old.bare.key := Prod.ext hk.1 hk.2
    rw [held, hk', hx]
    exact ⟨rfl, get_moved h.good hb rfl hV k₁.2.2 l₇, rfl, rfl, N, x₁, and_congr x₂ (by rw [← N.2.2.1]), slot_honest h slot,
      S.1, S.2.1, S.2.2.2, S.2.2.1, (sound_form s₂ s₅).seated⟩
end Arrival
end Receive
open Receive
theorem mirrors_receive (F : Fine Γ z z' enc enc₀) (j who key c links sid V gifts m) :
    Mirrors mat Γ H E g z z' enc enc₀ (.receive j who key c links sid V gifts m) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [drive, h.desk.1, h.desk.2, F.pub]
  refine public_bind F h (calm_welcome ..) fun a r' d' he nb L h' _ => ?_
  rcases a with _ | a
  · exact alike_pure fun _ => ⟨rfl, h'⟩
  have A := post_welcome (b := b) F h.good s.seeds (s.disk.map (·.1)) j (who.seated z.public) key (c.seated z.public) links sid V gifts m
  rw [Post, he] at A
  replace A := A nb a rfl
  clear he h L nb
  dsimp only at A ⊢
  rw [law1_step (o := true) ?calm, ev_each (v := reading g z b r'.1 a (who.seated z.public).com (num (c.seated z.public).com j) sid V) b fun i => by unfold reading; cases a.gifts i <;> rfl,
    law2_bind, law2_get, PMF.pure_bind]
  case calm => exact .each fun _ => .elim trivial fun _ => ⟨rfl, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩
  dsimp only
  rw [show d'.core = r'.1 from h'.core]
  generalize hv : pick _ _ _ = o
  generalize hf : Option.filter _ _ = φ
  rcases φ with _ | ⟨B, W⟩
  · rcases o with _ | v
    · exact alike_pure fun _ => ⟨rfl, h'⟩
    obtain ⟨i, hi, y, hy⟩ := some_giver F h' A hv
    obtain ⟨B, W, _, _, _, q₁, q₂, q₃, -⟩ := giver F h' A hi hy
    simp [q₁, q₂, q₃] at hf
  simp only [Option.filter_eq_some_iff, decide_eq_true_eq] at hf
  obtain ⟨old, R, n, hB, hc, hg, kept⟩ := arrives F h' A rfl rfl hf.2.1 hf.1 hf.2.2
  have hR : lawR g z (Records.drive enc₀ Γ H E (.receive j B W (fun _ => some ()) fun i => (a.gifts i).map fun y => (parcels r'.1 (c.seated z.public) j i y, ())) t) b₀ =
      .pure (o.elim ({}, t) fun v => ({ stored := true }, { t with disk := t.disk ++ [(j, .moved old R n B.2 W, v)] }), b₀) := by
    simp only [Records.drive]
    rw [lawR_then, lawR_calm (o := true) (calm_arrive ..), PMF.pure_bind, hg]
    simp only [hB, hc, hv]
    rfl
  dsimp only
  erw [law2_moved hR]
  rcases o with _ | v
  · exact alike_pure fun _ => ⟨rfl, h'⟩
  have K := kept v (some_giver F h' A hv)
  simp only [if_true]
  rw [law2_bind, law2_modify, PMF.pure_bind, receipt, signOn, _root_.map_bind, _root_.map_bind, own_bind]
  refine hash_bind F (h'.store K) _ fun e r₂ d₂ _ _ h₂ _ => ?_
  rw [map_eq_pure_bind, map_eq_pure_bind, LawfulMonad.bind_assoc, own_bind]
  exact sign_bind F K.2.2.2.2.2.2.2.1 fun σ => alike_pure fun _ => ⟨rfl, h₂.rebook (h₂.books.sign (m := (.stored, e)) (fun _ q => q) trivial)⟩
end Gyre.Records.Typed
