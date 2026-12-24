import Gyre.Records.Proof.TypedRel
import Gyre.Engine.Proof.Safe
/-! # The relation lasts while the record grows, and shared routines give equal values -/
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
  {c c' : Core p π} {ap ap' : Approvals p} {σ σ' : Drawn p π}

theorem Logged.mono {x e} (h : Logged r x e) (L : Later r r') : Logged r' x e := h.imp fun _ q => L.log _ q
/-- Two logged inputs with one digest are equal. -/
theorem Logged.eq {x x' e} (W : Wf z.public mat Γ H E r.1 r.2) (h : Logged r x e) (h' : Logged r x' e) : x = x' := by
  obtain ⟨_, h⟩ := h; obtain ⟨_, h'⟩ := h'
  exact In.hash.inj (W.apart _ _ _ _ _ h h')
theorem prefix_get {γ : Type} {l l' : List γ} (h : l <+: l') {k : ℕ} {a} (e : l[k]? = some a) : l'[k]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem Fairly.mono {a i w} (h : Fairly g z σ c a i w) (G : Grows c c') (hσ : σ <+: σ') : Fairly g z σ' c' a i w := fun l hl x hx => by
  obtain ⟨e, t, s, k, ⟨u, o, h₁, h₂⟩, q⟩ := h l hl x hx
  exact ⟨e, t, s, k, ⟨u, o, prefix_get hσ h₁, G.purpose h₂⟩, q⟩
/-- Parcels that are all known stay as they are. -/
theorem behind_grows (G : Grows c c') {new ds} (h : ∀ l ∈ new.members, (behind c new ds l).isSome) : behind c' new ds = behind c new ds := by
  funext l
  by_cases hl : l ∈ new.members
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h l hl)
    rw [hw]
    simp only [behind, hl, if_true] at hw ⊢
    obtain ⟨e, he, q⟩ := Option.bind_eq_some_iff.1 hw
    rw [he]; exact G.gift q
  · simp only [behind, hl, if_false]
theorem Signed.mono {l l' i m} (h : Signed g z enc₀ σ ap r l i m) (L : Later r r') (hl : ∀ y ∈ l, y ∈ l') (ha : ∀ y ∈ ap, y ∈ ap')
    (hσ : σ <+: σ') : Signed g z enc₀ σ' ap' r' l' i m := by
  obtain ⟨u, e⟩ := m
  have G := L.grows
  cases u with
  | link => obtain ⟨u, ek, u₀, h₁, ⟨o, h₂⟩, h₃, h₄⟩ := h; exact ⟨u, ek, u₀, h₁.mono L, ⟨o, hσ.subset h₂⟩, G.purpose h₃, hl _ h₄⟩
  | hello => obtain ⟨a, q, v, k, n, j, h₁, h₂, h₃, h₄⟩ := h; exact ⟨a, q, v, k, n, j, h₁.mono L, G.get _ _ h₂, G.task h₃, hl _ h₄⟩
  | header =>
    obtain ⟨a, k, b, w, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h; exact ⟨a, k, b, w, h₁.mono L, G.batch h₂, G.wires h₃, h₄.mono G hσ, h₅, hl _ h₆⟩
  | objection => obtain ⟨ek, vk, h₁, h₂⟩ := h; exact ⟨ek, vk, h₁.mono L, h₂⟩
  | statement => obtain ⟨b, y, h₁, h₂⟩ := h; exact ⟨b, y, G.get _ _ h₁, hl _ h₂⟩
  | approval => obtain ⟨a, k, m, u, v, h₁, h₂, h₃⟩ := h; exact ⟨a, k, m, u, v, h₁.mono L, G.get _ _ h₂, ha _ h₃⟩
  | given =>
    obtain ⟨task, sid, V, ds, b, W, a, R, n, h₁, h₂, h₃, h₄, h₅, h₆, h₇, v, m, ek, h₈⟩ := h
    exact ⟨task, sid, V, ds, b, W, a, R, n, h₁.mono L, G.batch h₂, G.script h₃, G.task h₄, h₅, by rw [behind_grows G h₆]; exact h₆,
      by rw [behind_grows G h₆]; exact hl _ h₇, v, m, ek, G.get _ _ h₈⟩
  | certificate => trivial
  | stored => trivial
theorem Books.grow {b'} (B : Books g z enc enc₀ σ ap r b b' b₀) (L : Later r r') (ha : ∀ y ∈ ap, y ∈ ap' := by exact fun _ h => h) :
    Books g z enc enc₀ σ ap' r' b b' b₀ :=
  ⟨B.1, B.2, B.3, B.4, fun y hy => (B.texts y hy).imp fun _ h => ⟨h.1, h.2.mono L (fun _ h => h) ha List.prefix_rfl⟩⟩
/-- More link keys are drawn. -/
theorem Books.drawn {b'} (B : Books g z enc enc₀ σ ap r b b' b₀) (hσ : σ <+: σ') : Books g z enc enc₀ σ' ap r b b' b₀ :=
  ⟨B.1, B.2, B.3, B.4, fun y hy => (B.texts y hy).imp fun _ h => ⟨h.1, h.2.mono (.refl _) (fun _ h => h) (fun _ h => h) hσ⟩⟩
/-- One more digest is signed, and the log below may have grown. -/
theorem Books.sign {b' l₀} (B : Books g z enc enc₀ σ ap r b b' b₀) {i m} (hl : ∀ y ∈ b₀.signed, y ∈ l₀) (h : Signed g z enc₀ σ ap r l₀ i m) :
    Books g z enc enc₀ σ ap r { b with signed := (i, enc m) :: b.signed } { b' with signed := (i, enc m) :: b'.signed }
      { b₀ with signed := l₀ } :=
  ⟨B.1, by show _ :: _ = _ :: _; rw [B.2], B.3, B.4, fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨m, rfl, h⟩
    · exact (B.texts y hy).imp fun _ h => ⟨h.1, h.2.mono (.refl _) hl (fun _ h => h) List.prefix_rfl⟩⟩
/-- The shown slots and the kept encapsulations change alike on both sides. -/
theorem Books.relink {b'} (B : Books g z enc enc₀ σ ap r b b' b₀) (sh w) :
    Books g z enc enc₀ σ ap r { b with shown := sh, wraps := w } b' { b₀ with shown := sh, wraps := w } := ⟨B.1, B.2, ⟨rfl, rfl⟩, B.4, B.5⟩
/-- A signature of member `i` passes under the key that the record gives it. -/
def holds (z : Seeds p.N π) (b : Book p.N π) (c : Record p π) (i : Party p) (m : Bytes) (v : π.sig.Sig) : Prop :=
  if i ∈ p.C then ∃ k ∈ c.vk i, π.checks k m v else peek z b (.verify i m v)
theorem Books.honest {b'} (B : Books g z enc enc₀ σ ap r b b' b₀) (inj : Function.Injective enc) {k i m v} (hi : i ∉ p.C)
    (h : holds z b k i (enc m) v) : Signed g z enc₀ σ ap r b₀.signed i m := by
  simp only [holds, peek, hi, if_false] at h
  obtain ⟨m', e, k⟩ := B.texts _ h.2
  exact inj e ▸ k
/-- Below, a corrupt party's signature always passes. -/
theorem Books.passes {b'} (B : Books g z enc enc₀ σ ap r b b' b₀) {i m₀} (k : i ∉ p.C → (i, m₀) ∈ b₀.signed) :
    peek (lower z) b₀ (.verify i m₀ ()) := by
  simp only [peek]
  split_ifs with hi
  · exact ⟨(), B.below i hi, trivial⟩
  · exact ⟨trivial, k hi⟩
/-- A member is corrupt exactly if its key in the record is no honest party's. -/
theorem Seated.corrupt {pub} {k : Record p π} (S : Seated pub k) {i} (hi : i ∈ k.com.members) : i ∈ p.C ↔ ∀ j ∉ p.C, k.vk i ≠ some (pub j) :=
  ⟨(S i hi).2, fun h => by_contra fun q => h i q ((S i hi).1 q)⟩
/-- A record that passes its check is seated. -/
theorem seated_of {pub} {k : Sheet π} (ok : (k.seated (p := p) pub).com.Ok)
    (h : (everyone (k.seated pub).com).map (k.seated pub).vk = k.ids.map some) : Seated pub (k.seated pub) :=
  fun _ hi => ⟨vk_honest ok h hi, fun hC _ hj => vk_corrupt ok h hi hC hj⟩
theorem Backed.mono {x : Proc p π} {m} (h : Backed ap x m) (ha : ∀ y ∈ ap, y ∈ ap') : Backed ap' x m := fun k =>
  (h k).imp (ha _) fun q => q.trans (Nat.add_le_add_left (card_le_card fun j hj => by
    simp only [mem_filter] at hj ⊢; exact ⟨hj.1, ha _ hj.2⟩) _)
theorem Names.mono {who : Record p π} {a e u R} (h : Names c who a e u R) (G : Grows c c') : Names c' who a e u R :=
  ⟨G.purpose h.1, G.record h.2.1, h.2.2⟩
theorem Means.mono {j j₀} (h : Means c j j₀) (G : Grows c c') : Means c' j j₀ := by
  cases j
  exacts [h, h.imp fun _ q => q.imp fun _ q => ⟨G.label q.1, q.2⟩, h.imp fun _ q => q.imp fun _ q => q.imp fun _ q => ⟨G.label q.1, q.2⟩]
theorem Does.mono {u j} (h : Does c u j) (G : Grows c c') : Does c' u j :=
  ⟨h.job.mono G, G.task h.task, h.who.mono G, h.rows, h.next, fun a ha =>
    ⟨(h.key a ha).1, G.get _ _ (h.key a ha).2.1, G.label (h.key a ha).2.2.1, (h.key a ha).2.2.2⟩⟩
/-- The committee and the keys of a job are those of its task. -/
theorem Does.com {u j} (h : Does c u j) : j.com = u.who.com := h.who.2.2.1
theorem Does.keys {u j} (h : Does c u j) : j.record.keys = u.who.keys := h.who.2.2.2
theorem Joined.mono {x y f B a} (J : Joined g ap c x y f B a) (G : Grows c c') (ha : ∀ y ∈ ap, y ∈ ap' := by exact fun _ h => h) :
    Joined g ap' c' x y f B a :=
  ⟨G.listing J.listing, J.job, J.members, J.listed, J.within,
    by obtain ⟨h, w, w₀, a, b, e, k⟩ := J.own; exact ⟨h, w, w₀, a, b, G.wires e, k⟩,
    J.seen.imp id fun ⟨V, W, a, b, e, k₁, k₂, k₃, k₄⟩ => ⟨V, W, a, b, G.script e, k₁, k₂, k₃, fun W m q => (k₄ W m q).mono ha⟩,
    J.said.imp fun _ _ h => ⟨G.get _ _ h.1, fun W m q => (h.2 W m q).mono ha⟩⟩
theorem Joined.batch {x y f B a} (J : Joined g ap c x y f B a) : c.batch B.sid = some a := listing_batch J.listing
theorem Twins.mono {n x y f} (T : Twins g z σ ap r n x y f) (L : Later r r') (ha : ∀ y ∈ ap, y ∈ ap' := by exact fun _ h => h) :
    Twins g z σ ap' r' n x y f :=
  ⟨T.1, T.2, T.duty.mono L.grows, T.member, L.grows.get _ _ T.nonce, T.face, T.same, T.objected,
    fun e he => (T.approved e he).imp fun _ q => ⟨q.1.mono L, ha _ q.2⟩, T.idle, fun B h => (T.joined B h).imp fun _ J => J.mono L.grows ha,
    T.seated, T.keyed⟩
theorem Twins.drawn {n x y f} (T : Twins g z σ ap r n x y f) (hσ : σ <+: σ') : Twins g z σ' ap r n x y f := by
  obtain ⟨m₁, m₂, m₃, m₄, ⟨o, m₅⟩, m₆⟩ := T.member
  exact ⟨T.1, T.2, T.duty, ⟨m₁, m₂, m₃, m₄, ⟨o, prefix_get hσ m₅⟩, fun l hl hc => (m₆ l hl hc).imp fun _ q => hσ.subset q⟩, T.nonce, T.face,
    T.same, T.objected, T.approved, T.idle, T.joined, T.seated, T.keyed⟩
theorem Twins.com {n x y f} (T : Twins g z σ ap r n x y f) : y.job.com = x.duty.who.com := T.duty.com
theorem Twins.keys {n x y f} (T : Twins g z σ ap r n x y f) : y.job.record.keys = x.duty.who.keys := T.duty.keys
/-- Two members of the process's committee, by their numbers. -/
theorem Twins.pair {n x y f sid a i l} (T : Twins g z σ ap r n x y f) (ha : a.1 = y.job) (hb : c.batch sid = some a)
    (hi : i ∈ x.duty.who.com.members) (hl : l ∈ x.duty.who.com.members) : c.pair sid (x.num i) (x.num l) = some (a, i, l) :=
  pair_num hb (ha ▸ T.com) T.member.2.1 hi hl
/-- A listed party is a member. -/
theorem Twins.listed {n x y f B a i} (T : Twins g z σ ap r n x y f) (J : Joined g ap' c x y f B a) (hi : (B.M i).isSome) :
    i ∈ x.duty.who.com.members := by rw [← T.com, ← J.job]; exact J.within.1 i (J.listed i ▸ hi)
theorem Kept.mono {a a₀} (h : Kept z σ c a a₀) (G : Grows c c') (hσ : σ <+: σ') : Kept z σ' c' a a₀ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, k₁, k₂, k₃⟩ := h
  exact ⟨h₁, G.label h₂, h₃, h₄, h₅.mono G, G.label h₆, h₇, h₈, h₉, k₁, fun l hl hc => (k₂ l hl hc).imp fun _ q => hσ.subset q, k₃⟩
theorem seen_ev {o} {k : Code p π α} (h : Calm o k) {r n i j e} (hn : In.nonce n i j e ∈ (ev mat Γ H E g z b k r).2.1.seen) :
    In.nonce n i j e ∈ r.1.seen := by
  induction k generalizing r with
  | ret a => exact hn
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ (h.2 _) hn
    · exact seen_next h.1 (ih _ (h.2 _) hn)
theorem Rel.grow (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (L : Later r r') (good : Good z.public mat Γ H E g r') (nb : ¬ r'.2.bad)
    (hn : ∀ n i j e, In.nonce n i j e ∈ r'.1.seen → n < s.procs.length) :
    Rel mat Γ H E g z enc enc₀ s (b, r') { d with core := r'.1 } t b₀ :=
  ⟨rfl, good, h.books.grow L, h.length, fun n x hx => by
    obtain ⟨y, f, a, e, T, q⟩ := h.procs n x hx; exact ⟨y, f, a, e, T.mono L, q⟩, hn,
    h.seeds.imp fun a _ k => ⟨k.1, L.grows.purpose k.2.1, k.2.2.1, k.2.2.2.1, fun e he => L.named (k.2.2.2.2.1 e he), by
      rw [← k.2.2.2.2.2]
      rcases ho : a.2.2.1 with _ | e
      · rfl
      · simp only [Option.bind_some, Core.purpose, L.still nb e (k.2.2.2.2.1 e ho)]⟩,
    h.keys, h.once, h.disk.imp fun _ _ k => k.mono L.grows List.prefix_rfl,
    h.first.imp fun _ _ k => ⟨k.1.mono L.grows, L.grows.batch k.2.1, L.grows.script k.2.2.1, k.2.2.2.1, fun o R n q =>
      ⟨L.grows.label (k.2.2.2.2 o R n q).1, (k.2.2.2.2 o R n q).2⟩⟩, h.desk⟩
/-- Calm code keeps the relation. -/
theorem Rel.ev (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {o} {k : Code p π α} (hk : Calm o k)
    (nb : ¬ (ev mat Γ H E g z b k r).2.2.bad) :
    Rel mat Γ H E g z enc enc₀ s (b, (ev mat Γ H E g z b k r).2) { d with core := (ev mat Γ H E g z b k r).2.1 } t b₀ :=
  h.grow (ev_good b F.keeps k).1 ((ev_good b F.keeps k).2 h.good nb) nb fun _ _ _ _ e => h.asked _ _ _ _ (seen_ev hk e)
theorem Rel.rebook (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {a a' a₀} (B : Books g z enc enc₀ s.seeds s.approved r a a' a₀) :
    Rel mat Γ H E g z enc enc₀ s (a, r) { d with book := a' } t a₀ :=
  ⟨h.core, h.good, B, h.length, h.procs, h.asked, h.seeds, h.keys, h.once, h.disk, h.first, h.desk⟩
/-- One process changes on both sides. -/
theorem Rel.set (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {n x y f} (T : Twins g z s.seeds s.approved r n x y f) (q : shareOf t y = some x.s1) :
    Rel mat Γ H E g z enc enc₀ { s with procs := s.procs.set n x } (b, r) { d with faces := d.faces.set n f }
      { t with procs := t.procs.set n y } b₀ :=
  ⟨h.core, h.good, h.books, by simpa using h.length, fun k a ha => by
    by_cases e : n = k
    · subst e
      have hn : n < s.procs.length := by simpa using (List.getElem?_eq_some_iff.1 ha).1
      simp only [List.getElem?_set_self hn, Option.some.injEq] at ha
      exact ⟨y, f, List.getElem?_set_self (h.length.1 ▸ hn), List.getElem?_set_self (h.length.2 ▸ hn), ha ▸ T, ha ▸ q⟩
    · simp only [List.getElem?_set_ne e] at ha ⊢
      exact h.procs k a ha, by simpa using h.asked, h.seeds, h.keys, h.once, h.disk, h.first, h.desk⟩
/-- One more approval. -/
theorem Rel.approve (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (a) :
    Rel mat Γ H E g z enc enc₀ { s with approved := a :: s.approved } (b, r) d t b₀ :=
  ⟨h.core, h.good, h.books.grow (.refl _) fun _ => List.mem_cons_of_mem _, h.length, fun n x hx => by
    obtain ⟨y, f, e₁, e₂, T, q⟩ := h.procs n x hx; exact ⟨y, f, e₁, e₂, T.mono (.refl _) fun _ => List.mem_cons_of_mem _, q⟩,
    h.asked, h.seeds, h.keys, h.once, h.disk, h.first, h.desk⟩
/-- One more link key. -/
theorem Rel.seed (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {i u o ek u₀} (hu : r.1.purpose u = some u₀) (hi : i ∉ p.C)
    (hm : i ∈ u₀.2.2.members) (ho : ∀ e ∈ o, e ∈ r.2.named) (old : o.bind r.1.purpose = u₀.1.map Label.purpose)
    (hk : ∃ q : s.seeds.length < π.slots, (z.kem ⟨_, q⟩).1 = ek) (new : ∀ x ∈ s.seeds, ¬ (x.1 = i ∧ x.2.1 = u)) :
    Rel mat Γ H E g z enc enc₀ { s with seeds := s.seeds ++ [(i, u, o, ek)] } (b, r) { d with seeds := d.seeds ++ [(i, u, o, ek)] }
      { t with seeds := t.seeds ++ ([(i, u₀, ek)] : Records.Drawn p π.bare) } b₀ :=
  ⟨h.core, h.good, h.books.drawn (List.prefix_append _ _), h.length, fun n x hx => by
    obtain ⟨y, f, e₁, e₂, T, q⟩ := h.procs n x hx; exact ⟨y, f, e₁, e₂, T.drawn (List.prefix_append _ _), q⟩, h.asked,
    List.rel_append h.seeds (.cons ⟨rfl, hu, rfl, hi, ho, old⟩ .nil), fun k a ha => by
      rcases lt_or_ge k s.seeds.length with lt | ge
      · exact h.keys k a (by rwa [List.getElem?_append_left lt] at ha)
      · rw [List.getElem?_append_right ge, List.getElem?_singleton] at ha
        split_ifs at ha with e
        obtain rfl : k = s.seeds.length := by omega
        cases ha; exact hk,
    ⟨List.pairwise_append.2 ⟨h.once.1, List.pairwise_singleton .., fun x hx y hy => by cases List.mem_singleton.1 hy; exact new x hx⟩,
      fun a ha => by rcases List.mem_append.1 ha with ha | ha; exacts [h.once.2 a ha, by cases List.mem_singleton.1 ha; exact hm]⟩,
    h.disk.imp fun _ _ k => k.mono (.refl _) (List.prefix_append _ _), h.first, ⟨congrArg (· ++ _) h.desk.1, h.desk.2⟩⟩
theorem stored_more {i a v} (k) (h : t.stored i a = some v) : Records.State.stored { t with disk := t.disk ++ k } i a = some v := by
  simp only [Records.State.stored, Option.map_eq_some_iff, List.find?_append] at h ⊢
  obtain ⟨x, hx, e⟩ := h
  exact ⟨x, by rw [hx]; rfl, e⟩
theorem shareOf_more {y v} (k) (h : shareOf t y = some v) : shareOf { t with disk := t.disk ++ k } y = some v := by
  unfold shareOf at h ⊢
  cases e : y.job.name with
  | none => rwa [e] at h
  | some a => rw [e] at h; exact stored_more k h
/-- One more stored share. -/
theorem Rel.store (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {a a₀} (k : Kept z s.seeds r.1 a a₀) :
    Rel mat Γ H E g z enc enc₀ { s with disk := s.disk ++ [a] } (b, r) { d with names := d.names ++ [a.1] } { t with disk := t.disk ++ [a₀] } b₀ :=
  ⟨h.core, h.good, h.books, h.length, fun n x hx => by
    obtain ⟨y, f, e₁, e₂, T, q⟩ := h.procs n x hx; exact ⟨y, f, e₁, e₂, T, shareOf_more _ q⟩, h.asked, h.seeds, h.keys, h.once,
    List.rel_append h.disk (.cons k .nil), h.first, ⟨h.desk.1, by rw [List.map_append, ← h.desk.2]; rfl⟩⟩
theorem Rel.same (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) : ({ d with core := r.1 } : Desk p π) = d := by cases d; cases h.core; rfl
theorem set_same {γ : Type} {l : List γ} {n a} (h : l[n]? = some a) : l.set n a = l := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hn
theorem law2_status {n y} (hy : t.procs[n]? = some y) (d) : law2 Γ H E g z enc₀ (move (.status n)) d (t, b₀) =
    .pure (({ script := y.script, halted := y.halted, names := (t.disk.filter (·.1 = y.party)).map (·.2.1) }, d), t, b₀) := by
  rw [law2_move]; simp only [Records.drive, Records.Move.proc, hy]; exact PMF.pure_map _ _

/-! ## Values of quiet inputs -/
section Values
variable {sid : Digest} {a : Below p π} {i l : ℕ} {u v : Party p} (hp : c.pair sid i l = some (a, u, v))
include hp
theorem val_mask (f K ct κ) : val g c (.mask f K ct sid i l κ) = g.1 (.mask f K ct a u v κ) := by simp [val, Core.route, Core.turn, hp]
theorem val_kappa (k) : val g c (.kappa k sid i l) = g.1 (.kappa k a u v) := by simp [val, Core.route, Core.turn, hp]
theorem val_stream (k) : val g c (.stream k sid i l) = g.1 (.stream k a u v) := by simp [val, Core.route, Core.turn, hp]
theorem val_half (k) : val g c (.half k sid i l) = g.1 (.half k a u v) := by simp [val, Core.route, Core.turn, hp]
theorem val_tagKey (k) : val g c (.tagKey k sid i l) = g.1 (.tagKey k a u v) := by simp [val, Core.route, Core.turn, hp]
theorem val_tag {y y₀} (hy : c.get y = some (.claim a y₀)) (k) : val g c (.tag k sid i l y) = g.1 (.tag k a u v y₀) := by
  simp [val, Core.route, Core.turn, hp, Core.claim, hy]
/-- A pad changes its sign where the numbers and the order of parties differ. -/
theorem val_pad {e W G} (he : c.get e = some (.group a W G)) (lt : i < l) (k n) : val g c (.pad k sid i l e n) =
    if v < u then -g.1 (.pad k a W G n (min u v) (max u v)) else g.1 (.pad k a W G n (min u v) (max u v)) := by
  simp only [val, Core.route, hp, Option.bind_some]; rw [he]; simp [Core.turn, hp, lt]
end Values
theorem val_give {sid a old R n V W i j} (hb : c.batch sid = some a) (ha : a.1 = .reshare old R n) (hV : c.script V = some (a, W))
    (ok : a.1.com.Ok) (ok' : R.com.Ok) (hi : i ∈ a.1.com.members) (hj : j ∈ R.com.members) (K ct) :
    val g c (.give K ct sid V (num a.1.com i) (num R.com j)) = g.1 (.give K ct a W i j) := by
  have e := both_of ok ok' hi hj
  obtain ⟨_, M⟩ := a
  cases ha
  simp [val, Core.route, Core.turn, hb, within_eq hV, e]
theorem val_coin {V a W} (hV : c.script V = some (a, W)) : val g c (.coin V) = g.1 (.coin a W) := by
  simp only [val, Core.route]; rw [script_get.1 hV]; rfl

/-! ## Calm routines -/
theorem calm_ask {o} {x : In p π} (h : ∀ n i j e, x ≠ .nonce n i j e := by intros; simp) : Calm o (ask x) := ⟨h, fun _ => trivial⟩
theorem calm_hash {o} (x : Node p π) : Calm o (hash x) := calm_ask
theorem calm_askR {o} (x : Records.In p π.bare) : Calm o (Records.ask x) := ⟨trivial, fun _ => trivial⟩
theorem calm_checked {o} (k i u e σ) : Calm o (checked (p := p) (π := π) enc k i u e σ) := by
  cases σ; exacts [trivial, .ite trivial ⟨trivial, fun _ => trivial⟩]
theorem calm_signedBy {o} (k i u) (x : Node p π) (σ) : Calm o (signedBy enc k i u x σ) := (calm_hash x).bind fun _ => calm_checked ..
theorem calm_signedByR {o} (i m σ) : Calm o (Records.signedBy enc₀ i m σ) := by cases σ; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
theorem ev_checked (k i u e σ) : ev mat Γ H E g z b (checked enc k i u e σ) r = (∃ a ∈ σ, holds z b k i (enc (u, e)) a, r) := by
  cases σ with
  | none => simp [checked]
  | some a => by_cases hi : i ∈ p.C <;> simp [checked, holds, hi]; rfl
theorem ev_signedBy (k i u x σ) : ev mat Γ H E g z b (signedBy enc k i u x σ) r =
    (∃ a ∈ σ, holds z b k i (enc (u, g.2 (.hash x))) a, r.next z.public mat Γ H E g (.hash x)) := by
  rw [signedBy, ev_bind, ev_hash, ev_checked]
theorem evR_signedBy (i m σ) : evR g z b₀ (Records.signedBy enc₀ i m σ) = (σ.isSome ∧ peek (lower z) b₀ (.verify i (enc₀ m) ())) := by
  cases σ with
  | none => simp [Records.signedBy]
  | some a => exact propext ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
theorem calm_two {o} {x : In p π} {f : x.Out → In p π} {k : (v : x.Out) → (f v).Out → α} (h : Open.ok x) (hf : ∀ v, Open.ok (f v)) :
    Calm o (do let v ← ask x; k v <$> ask (f v)) := ⟨h, fun v => ⟨hf v, fun _ => trivial⟩⟩
theorem calm_tagsOn {o} (x : Proc p π) (sid y) : Calm o (tagsOn x sid y) :=
  .each fun _ => .elim trivial fun _ => ⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩
theorem calm_tagsOnR {o} (x : Records.Proc p π.bare) (sid y) : Calm o (Records.tagsOn x sid y) :=
  .each fun _ => .elim trivial fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
theorem ev_tag {sid a w w₀ i l u v} (hp : r.1.pair sid i l = some (a, u, v)) (hw : r.1.get w = some (.claim a w₀)) (k) (φ : Key → α) :
    ev mat Γ H E g z b (do φ <$> ask (.tag (← ask (.tagKey k sid i l)) sid i l w)) r = (φ (g.1 (.tag (g.1 (.tagKey k a u v)) a u v w₀)), r) := by
  erw [ev_bind, ev_quiet, ev_map, ev_quiet, val_tagKey hp, val_tag hp hw]
theorem ev_tagsOn {n x y f sid a w w₀ r₀} (T : Twins g z σ ap r₀ n x y f) (hb : r.1.batch sid = some a) (hw : r.1.get w = some (.claim a w₀))
    (ha : a.1 = y.job := by rfl) : ev mat Γ H E g z b (tagsOn x sid w) r = (evR g z b₀ (Records.tagsOn y a w₀), r) := by
  refine ev_each b fun l => ?_
  simp only [Records.tagsOn, evR_each, T.same.2.2.2.2.2.1]
  rcases e : x.keys l with _ | k
  · rfl
  · exact (ev_tag (T.pair ha hb (T.keyed l (by rw [e]; rfl)) T.member.1) hw _ some).trans (T.party.1 ▸ rfl)
theorem calm_valid {o} (x : Proc p π) (B y τ) : Calm o (valid enc x B y τ) := .map _ (.each fun i => .ite trivial (by
  split; exacts [⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩, calm_checked .., trivial]))
theorem calm_validR {o} (x : Records.Proc p π.bare) (sid y τ) : Calm o (Records.valid enc₀ x sid y τ) := .map _ (.each fun i => by
  split; exacts [⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, calm_signedByR .., trivial])
theorem calm_proofs {o} (k y) (τ : Proofs p π) : Calm o (proofs enc k y τ) := .each fun i => by
  split; exacts [trivial, .map _ (calm_checked ..), trivial]
/-- The proofs that the extractor passes on. -/
def passed (z : Seeds p.N π) (enc : Use × Digest → Bytes) (b : Book p.N π) (k : Record p π) (y : Party p → Digest) (τ : Proofs p π) :
    Proofs p π.bare := fun i => match τ i with
  | some (.inl a) => some (.inl a)
  | some (.inr σ) => if holds z b k i (enc (.statement, y i)) σ then some (.inr ()) else none
  | none => none
theorem ev_proofs (k y) (τ : Proofs p π) : ev mat Γ H E g z b (proofs enc k y τ) r = (passed z enc b k y τ, r) :=
  ev_each b fun i => by unfold passed; rcases τ i with _ | _ | _ <;> simp [ev_checked]
theorem ev_valid (F : Fine Γ z z' enc enc₀) {b' n x y f B a w w₀} (Bk : Books g z enc enc₀ σ' ap' r b b' b₀)
    (T : Twins g z σ ap r n x y f) (J : Joined g ap r.1 x y f B a) (hw : ∀ i, r.1.get (w i) = some (.claim a (w₀ i))) (τ) :
    ev mat Γ H E g z b (valid enc x B w τ) r = (evR g z b₀ (Records.valid enc₀ y a w₀ (passed z enc b x.duty.who w τ)), r) := by
  have hp (i) (hi : (B.M i).isSome) := T.pair J.job J.batch T.member.1 (T.listed J hi)
  simp only [valid, Records.valid, ev_map, evR_map, evR_each, J.listed]
  rw [ev_each' b fun i => ?_]
  · refine Prod.ext (filter_congr fun i _ => and_congr_right fun hi => ?_) rfl
    unfold passed
    dsimp only
    rw [if_neg (by rw [← Option.not_isSome, hi]; decide)]
    rcases τ i with _ | k | σ
    · rfl
    · dsimp only; erw [ev_tag (hp i hi) (hw i)]; rw [← T.party.1, ← T.same.2.1]; rfl
    · simp only [ev_checked, Option.mem_def, Option.some.injEq, exists_eq_left']
      split_ifs with h
      · refine ⟨fun _ => ?_, fun _ => h⟩
        refine (evR_signedBy (g := g) i (.claim a (w₀ i)) (some ())).mpr ⟨rfl, Bk.passes fun hi => ?_⟩
        obtain ⟨a', y₀, e₁, k⟩ := Bk.honest F.inj hi h
        rw [hw i] at e₁; cases e₁; exact k
      · exact ⟨h, False.elim⟩
  · split_ifs with hi
    · rfl
    rcases τ i with _ | k | σ
    · rfl
    · dsimp only; erw [ev_tag (hp i (by rwa [← Option.not_isSome, Bool.not_eq_true', Bool.not_eq_false] at hi)) (hw i)]
    · simp only [ev_checked]
/-- A statement was made on one side exactly if its meaning was made on the other. -/
theorem said_iff {G x y f B a w w₀} (W : Wf z.public mat Γ H E c G) (J : Joined g ap c x y f B a) (hw : c.get w = some (.claim a w₀)) :
    w ∈ x.said ↔ w₀ ∈ y.said := by
  have := J.said
  generalize x.said = l, y.said = l₀ at this
  induction this with
  | nil => simp
  | cons h _ ih =>
    simp only [List.mem_cons, ih]
    refine or_congr_left ⟨fun e => ?_, fun e => W.inj _ _ (.claim a w₀) trivial hw (e ▸ h.1)⟩
    rw [e, h.1] at hw; cases hw; rfl
theorem rows_eq (bl : Blind p) {u : Duty p π} {M : Hellos p π} {a : Below p π} (hj : Does c u a.1) (h : ∀ i, (a.2 i).isSome = (M i).isSome) :
    a.rows = u.rows M := by
  unfold Records.Batch.rows Duty.rows Reshare.rowsOf
  rw [← hj.rows, ← bl _ a.1.rows.unpair.2, Nat.pair_unpair]
  simp only [h]; rfl
theorem seeded_same {k : Committee p} {M M' : Members p} (h : ∀ i, (M i).isSome = (M' i).isSome) (i) : seeded k M i = seeded k M' i := by
  simp only [seeded, h]
theorem roll_congr {k : Committee p} {M M' : Members p} (h : ∀ i, (M i).isSome = (M' i).isSome) : roll k M = roll k M' := by simp only [roll, h]
theorem values_congr {k : Committee p} {M M' : Members p} (h : ∀ i, (M i).isSome = (M' i).isSome) : values k M = values k M' := by
  funext i σ k; simp only [values, readers, roll_congr h, seeded_same h]
theorem coefficients_congr {k : Committee p} {M M' : Members p} (h : ∀ i, (M i).isSome = (M' i).isSome) :
    coefficients k M = coefficients k M' := by
  funext i v; simp only [coefficients, values_congr h]
theorem Joined.some {x y f B a} (J : Joined g ap c x y f B a) (i) : (a.2 i).isSome = (Typed.listed B.M i).isSome := by
  rw [J.listed]; simp [Typed.listed]
theorem bare_com (a : Label p π.bare) : a.bare.com = a.record.com := by cases a <;> rfl
theorem task_com (j : Records.Job p π.bare) : j.task.com = j.com := by cases j; exacts [rfl, bare_com _, bare_com _]
/-- The program of a task is that of its job. -/
theorem Does.program {u j} (h : Does c u j) (n s1) (τ : ℕ → Fq) : program Γ H E n s1 τ u.kind = program Γ H E n s1 τ j.task.kind := by
  have hj := h.job
  unfold Duty.kind
  rcases hx : u.job with _ | ⟨name, w, B'⟩ | name <;> rw [hx] at hj
  · obtain ⟨R, k, rfl⟩ := hj; rfl
  · obtain ⟨a, k, -, rfl⟩ := hj
    simp only [Reshare.program, Records.Job.task, ← (h.key a rfl).1]; rfl
  · obtain ⟨a, R, k, -, rfl⟩ := hj
    simp only [Reshare.program, Records.Job.task, (h.next a R _ rfl).1]
/-- The program of a process is that of its twin. -/
theorem plan_eq (bl : Blind p) {n x y f B a} (T : Twins g z σ ap r n x y f) (J : Joined g ap r.1 x y f B a) (V : Seen p) :
    x.plan Γ H E B V = program Γ H E (Reshare.size (y.job.task, a.2) V.D) x.s1 (tape y.job.com V.D x.points) y.job.task.kind := by
  have hr : Reshare.size (y.job.task, a.2) V.D = x.duty.rows B.M * (#V.D - x.duty.who.com.f) := by
    rw [← rows_eq bl (c := r.1) (a := a) (J.job ▸ T.duty) J.listed, ← T.com, ← task_com, ← J.job]; rfl
  rw [Proc.plan, hr, T.duty.program, T.com]
theorem place_eq (bl : Blind p) {n x y f} (T : Twins g z σ ap r n x y f) (q : shareOf t y = some x.s1) :
    Records.place Γ H E t y = place Γ H E x := by
  unfold Records.place place
  rcases hb : x.batch with _ | B
  · obtain ⟨-, -, a, e, -⟩ := T.idle hb; simp [a, e]
  obtain ⟨a, J⟩ := T.joined _ hb
  obtain ⟨sp, hm, -⟩ := J.members
  rcases J.seen with ⟨e, e'⟩ | ⟨V, W, e, e', -, hD, hr, -⟩
  · simp [e, e']
  simp only [e, e', hm, hD, hr, T.same.2.2.2.2.2.2.1, plan_eq bl T J]
  unfold shareOf at q
  rcases hj : y.job.name with _ | l <;> rw [hj] at q
  · rw [← Option.some.inj q]; rfl
  · rw [Option.bind_some, show t.stored y.party l = _ from q]; rfl
/-- The extractor finds the lock and the number of the opening. -/
theorem shape_eq (F : Fine Γ z z' enc enc₀) {n x y f B a V W} (T : Twins g z σ ap r n x y f) (J : Joined g ap r.1 x y f B a) (hb : x.batch = some B)
    (hV : x.seen = some V) (hD : W.D = V.D) (hr : W.rest = V.rest) :
    shape Γ H E a W = ((place Γ H E x).2, opens (x.plan Γ H E B V) V.rest) := by
  simp only [shape, place, hV, hb, plan_eq F.blind T J, hD, hr, J.job]
  exact Prod.ext (F.shaped ..).1.symm (F.shaped ..).2.symm
theorem store_keygen {x : Proc p π} {v note k o rho u s1} (h : (place Γ H E x).1 = .show v note k) (hs : k o = .store rho u s1) :
    ∃ n, x.duty.job = .keygen n := by
  unfold place at h
  split at h
  · rename_i V a _ _
    by_contra hj
    have : (x.plan Γ H E a V).Safe (fun _ => False) false := by
      unfold Proc.plan program Duty.kind
      rcases e : x.duty.job with _ | ⟨name, w, B⟩ | name
      · exact absurd ⟨_, e⟩ hj
      · dsimp only; split
        · exact Engine.safe_sign (S := Fq) ..
        · trivial
      · dsimp only; split <;> trivial
    have := this.run V.rest
    rw [h] at this
    exact ((this o).1 ⟨_, _, _, hs⟩).elim
  · cases h
/-- The moves below that belong to a batch. -/
def joins : Records.Move p π.bare → Prop
  | .enrol .. | .draw .. | .start .. | .receive .. | .deal .. | .status _ => False
  | _ => True
/-- A move below of a process that has joined a batch. -/
theorem drive_joined {mv : Records.Move p π.bare} {y a sp} (hy : t.procs[mv.proc]? = some y) (hm : y.members = some (a, sp))
    (h : joins mv := by trivial) : Records.drive enc₀ Γ H E mv t = Records.step enc₀ Γ H E mv.proc y (y.job, a) sp mv t := by
  cases mv <;> first | exact h.elim | simp only [Records.drive, hy, hm, Option.elim_some]
end Gyre.Records.Typed
