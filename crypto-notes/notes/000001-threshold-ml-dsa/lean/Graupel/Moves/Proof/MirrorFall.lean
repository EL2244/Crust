import Graupel.Moves.Proof.MirrorLiftEarly
import Graupel.Moves.Proof.MirrorTopAsk
/-! # Across resharing: corruptions -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof Aid
open Graupel.Reshare.Moves.Wide (Memory Content Fixed Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {G : World E L kem} {l : List (Hashed E L)} {A : Set (Digest × Attempt)}
  {C : PrfInput → Prop} {m m' : Memory E L} {b : Base L} {α : Type}

attribute [local irreducible] go ask
theorem bare_still (good : Wide.Good G.P m) (j z) : let m' := (G.ask m b (.bare j z)).2.1
    Still m m' ∧ m'.settled = m.settled ∧ ∀ y ∈ m.slot j z, m.falling = some (y.t.c, j) → ∀ h ∈ Wide.handle none y.no, m'.opened h := by
  have g := good.grows (G.ask_step m b (.bare j z))
  revert g; rw [ans_bare]; split
  · rename_i y h e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e1, h, e2, rfl, rfl⟩ := e
    split_ifs with f <;> intro g
    · exact ⟨⟨g, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩, rfl, fun y' a _ h' b => by cases e1.symm.trans a; cases e2.symm.trans b; simp⟩
    · exact ⟨.refl m, rfl, fun y' a c h' b => by cases e1.symm.trans a; cases e2.symm.trans b; exact by_contra fun n => f ⟨c, n⟩⟩
  · rename_i e
    exact fun _ => ⟨.refl m, rfl, fun y a _ h b => by simp [Option.mem_def.1 a, Option.mem_def.1 b] at e⟩
/-- An input in use has a sender that committed on its attempt. -/
theorem sender_of (good : Wide.Good G.P m) {c x} (h : x ∈ (m.book c).seen) : ∃ j, (m.tries j x.batch x.attempt).fixed.isSome ∧
    m.input G.P j x.batch x.attempt x.masked = some x ∧ L.t x.batch.t.c ≤ #x.set := by
  obtain ⟨j, u⟩ := good.pads.used c x h
  have s := good.pads.sent c x j u
  have of {u} (e : m.at' j x.batch x.attempt = some u) : (m.tries j x.batch x.attempt).fixed.isSome ∧ L.t x.batch.t.c ≤ #x.set :=
    ⟨Option.isSome_of_mem (Wide.at'_data e).2.2.2.2, (good.slots.signer (Wide.at'_data e).2.2.2.1).2⟩
  unfold Memory.Sent at s
  split_ifs at s with w
  · cases e : m.settled x.batch x.attempt with
    | none => simp [e] at s
    | some H =>
      obtain ⟨-, -, -, -, W, -, -, t⟩ := good.pads.settled e
      obtain ⟨y, t, -⟩ := Option.map_eq_some_iff.1 (t j (by simpa [e] using s))
      obtain ⟨-, -, -, ⟨u', e', -⟩, -⟩ := good.chain.asked t
      exact ⟨j, (of e').1, (by cases x <;> first | rfl | cases w), (of e').2⟩
  · obtain ⟨y, e⟩ : ∃ y, m.live j x.batch x.attempt = some y := by
      have := s.1
      generalize x.masked = k at this w
      cases k <;> simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at this
      exacts [(w rfl).elim, this.imp fun _ h => h.1, this.imp fun _ h => h.1, this.imp fun _ h => h.1]
    obtain ⟨u', -, -, -, e', -⟩ := Memory.live_eq.1 e
    exact ⟨j, (of e').1, s.1, (of e').2⟩
theorem still_input {m m' : Memory E L} (g : Still m m') (j B a k) : m'.input G.P j B a k = m.input G.P j B a k := by
  cases k <;> simp only [Memory.input, g.live, g.tries]
theorem sync_still (low : G.Low l A C m b) {i : Seat L} (f : m.falling = some i) (j) {B : Fixed E L} (hB : B.t.c = i.1) (a k) :
    let m' := (G.ask m b (.sync j B a k)).2.1
    Still m m' ∧ m'.settled = m.settled ∧ (m'.book i.1).seen = (m.book i.1).seen ∧ ∀ x ∈ m.input G.P j B a k, x ∈ (m.book i.1).seen →
      (k = .lock → ∀ z ∈ m.input G.P j B a .response, i.2 ∉ (m.book i.1).honest Wide.Input.set z) →
      i.2 ∉ (m'.book i.1).honest Wide.Input.set x := by
  obtain ⟨c, i⟩ := i
  have g := low.good.grows (G.ask_step m b (.sync j B a k))
  revert g; rw [ans_sync]; split
  · rename_i c' i' x e e'
    cases f.symm.trans e
    have gone : i ∉ (m.booked c (·.drop Wide.Input.set x i) c).honest Wide.Input.set x := by simp [Book.honest, Book.drop_out]
    dsimp only
    by_cases q : c = B.t.c ∧ x ∈ (m.book c).seen ∧ i ∈ (m.book c).honest Wide.Input.set x ∧ (((m.book c).honest Wide.Input.set x).erase i).Nonempty ∧
      (k = .lock → ∀ z ∈ m.input G.P j B a .response, i ∉ (m.book c).honest Wide.Input.set z)
    all_goals first | rw [if_pos q] | rw [if_neg q]
    all_goals intro g
    · have plain : ∀ fr, let m' : Memory E L := { m with book := m.booked c (·.drop Wide.Input.set x i), freed := fr }; Grows m m' →
          Still m m' ∧ m'.settled = m.settled ∧ (m'.book c).seen = (m.book c).seen ∧ ∀ y ∈ m.input G.P j B a k, y ∈ (m.book c).seen →
          (k = .lock → ∀ z ∈ m.input G.P j B a .response, i ∉ (m.book c).honest Wide.Input.set z) →
          i ∉ (m'.book c).honest Wide.Input.set y :=
        fun fr g => ⟨⟨g, rfl, rfl, rfl, m.booked_marked rfl, rfl, rfl, rfl⟩, rfl, by simp only [Memory.booked_self]; rfl,
          fun y u _ _ => by cases e'.symm.trans u; exact gone⟩
      revert g; dsimp only; split
      · split_ifs
        · obtain ⟨fr, -, q⟩ := Wide.note_eq (flat G.P G.κ) { m with book := m.booked c (·.drop Wide.Input.set _ i) } B a _ _ _
          rw [note, q]; exact plain fr
        · exact plain _
      · exact plain _
    · refine ⟨.refl m, rfl, rfl, fun y u s p w => q ?_⟩
      cases e'.symm.trans u
      obtain ⟨-, -, -, n⟩ := sender_of low.good s
      rw [low.good.pads.home c _ s] at n
      obtain ⟨k', hk⟩ := low.honest n
      refine ⟨hB.symm, s, w, ⟨k', mem_erase.2 ⟨fun e => (mem_sdiff.1 hk).2 (e ▸ low.good.pads.falling _ f), mem_sdiff.2 ⟨(mem_sdiff.1 hk).1,
        fun o => (mem_sdiff.1 hk).2 (mem_inter.1 (low.good.pads.out _ _ o)).1⟩⟩⟩, p⟩
  · rename_i n
    exact fun _ => ⟨.refl m, rfl, rfl, fun x u => (n _ _ _ f u).elim⟩
theorem honest_down (g : Grows m m') {c x i} (s : x ∈ (m.book c).seen) (h : i ∉ (m.book c).honest Wide.Input.set x) :
    i ∉ (m'.book c).honest Wide.Input.set x := fun q => h (sdiff_subset_sdiff Subset.rfl ((g.book c).out x s) q)
theorem go_step {Q σ β : Type} {R : Q → Type} {f : (x : Q) → σ → R x × σ} {p : Prog Q R α} {k : α → Prog Q R β} {s a t}
    (e : go f p s = (a, t)) : go f (p >>= k) s = go f (k a) t := by rw [go_bind, e]
theorem Opens.keep (o : Opens m fun _ _ _ => False) (g : Still m m') (s : m'.settled = m.settled) : Opens m' fun _ _ _ => False :=
  o.step g s fun _ _ _ _ _ _ _ c => c.elim
variable (G l A C m b) in
/-- The state after requests that change no batch, no attempt and no store. -/
structure Along (v : Vault L kem) (t : Vault L kem × Memory E L × Base L) : Prop where
  (vault : t.1 = v) (near : b.Near t.2.2) (low : G.Low l A C t.2.1 t.2.2) (still : Still m t.2.1)
theorem Along.trans {v t u} (h : G.Along l A C m b v t) (h' : G.Along l A C t.2.1 t.2.2 v u) : G.Along l A C m b v u :=
  ⟨h'.1, h.2.trans h'.2, h'.3, h.4.trans h'.4⟩
section
variable (keeps : Keeps) (stays : Stays) (apart : G.Apart l) {i : Seat L} {ek : Seat L → kem.EK} {mark : Bool} {v : Vault L kem}
include keeps stays apart
theorem Along.ask {t} (h : G.Along l A C m b v t) (x : Wide.Call E L) (pre : G.Pre l A C t.2.1 t.2.2 x) (s : Still t.2.1 (G.ask t.2.1 t.2.2 x).2.1)
    (n : ∀ c y u, x ≠ .give c y u := by nofun) (n' : ∀ i, x ≠ .mark i := by nofun) :
    G.Along l A C m b v (go (G.chore i ek mark) (wide x) t).2 := by
  obtain ⟨_, m₁, b₁⟩ := t
  rw [go_wide]
  exact ⟨h.1, h.2.trans (near_ask stays _ _ _ n n'), keeps _ _ _ G l A C _ _ _ apart h.3 pre, h.4.trans s⟩
variable (low : G.Low l A C m b) (f : m.falling = some i)
include low f
/-- The four requests on the inputs of one attempt. -/
theorem sync_four (j) {B : Fixed E L} (hB : B.t.c = i.1) (a) :
    let r := (go (G.chore i ek mark) ([Masked.w, .value, .response, .lock].forM fun k => wide (.sync j B a k)) (v, m, b)).2
    G.Along l A C m b v r ∧ r.2.1.settled = m.settled ∧ (r.2.1.book i.1).seen = (m.book i.1).seen ∧
      ∀ k, ∀ x ∈ m.input G.P j B a k, x ∈ (m.book i.1).seen → i.2 ∉ (r.2.1.book i.1).honest Wide.Input.set x := by
  have := go_forM (G.chore i ek mark) (f := fun k => wide (.sync j B a k)) (fun left t => G.Along l A C m b v t ∧ t.2.1.settled = m.settled ∧
      (t.2.1.book i.1).seen = (m.book i.1).seen ∧ left <:+ [Masked.w, .value, .response, .lock] ∧
      ∀ k ∉ left, ∀ x ∈ m.input G.P j B a k, x ∈ (m.book i.1).seen → i.2 ∉ (t.2.1.book i.1).honest Wide.Input.set x)
    (fun k left ⟨v₁, m₁, b₁⟩ ⟨h1, h3, h4, h5, h6⟩ => by
      obtain ⟨s1, s2, s3, s4⟩ := sync_still h1.low (h1.still.falling.trans f) j hB a k
      refine ⟨h1.ask keeps stays apart _ trivial s1, ?_⟩
      rw [go_wide]
      refine ⟨s2.trans h3, s3.trans h4, (List.suffix_cons ..).trans h5, fun k' n x u s => ?_⟩
      by_cases c : k' = k
      · subst c
        refine s4 x (still_input h1.still .. ▸ u) (h4 ▸ s) fun e z w => ?_
        subst e
        rw [still_input h1.still] at w
        refine h6 .response (fun q => ?_) z w ?_
        · simp only [List.suffix_cons_iff, List.cons.injEq, reduceCtorEq, false_and, false_or, true_and, List.suffix_nil, or_false] at h5
          simp [h5] at q
        · simp only [Memory.input, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at w
          obtain ⟨y, a1, w, a2, rfl⟩ := w
          exact hB ▸ low.good.pads.seen (low.good.pads.closed a2 a1).2
      · exact honest_down s1.grows (h4 ▸ s) (h6 k' (fun q => (List.mem_cons.1 q).elim c n) x u s)) _ (s := (v, m, b))
    ⟨⟨rfl, .refl b, low, .refl m⟩, rfl, rfl, List.suffix_rfl, fun k n => absurd (by cases k <;> simp) n⟩
  exact ⟨this.1, this.2.1, this.2.2.1, fun k => this.2.2.2.2 k nofun⟩
/-- The commitments of the corrupted machine are opened. -/
theorem bare_all (o : Opens m fun _ _ _ => False) {K : Past L kem}
    (all : ∀ z, ∀ y ∈ m.slot i.2 z, y.t.c = i.1 → ∃ e ∈ K, e.2.2.1 = z) :
    ∃ t, go (G.chore i ek mark) (K.forM fun y => wide (.bare i.2 y.2.2.1)) (v, m, b) = ((), t) ∧ G.Along l A C m b v t ∧
      (Opens t.2.1 fun _ _ _ => False) ∧
      ∀ z, ∀ y ∈ m.slot i.2 z, y.t.c = i.1 → ∀ k ∈ Wide.handle none y.no, t.2.1.opened k := by
  have h := go_forM (G.chore i ek mark) (f := fun y : ℕ × Input' L kem × Seed × (Seat L → kem.EK) => wide (.bare i.2 y.2.2.1))
    (fun rest t => G.Along l A C m b v t ∧ (Opens t.2.1 fun _ _ _ => False) ∧
      ∀ z, ∀ y ∈ m.slot i.2 z, y.t.c = i.1 → ∀ k ∈ Wide.handle none y.no, t.2.1.opened k ∨ ∃ e ∈ rest, e.2.2.1 = z)
    (fun e rest ⟨v₂, m₂, b₂⟩ ⟨h1, h3, h4⟩ => by
      obtain ⟨s1, s2, s3⟩ := bare_still (b := b₂) h1.low.good i.2 e.2.2.1
      refine ⟨h1.ask keeps stays apart _ trivial s1, ?_⟩
      rw [go_wide]
      refine ⟨h3.keep s1 s2, fun z y u c k w => ?_⟩
      rcases h4 z y u c k w with q | ⟨e', q, rfl⟩
      · exact .inl (s1.grows.opened _ q)
      rcases List.mem_cons.1 q with rfl | q
      exacts [.inl (s3 y (h1.still.slot ▸ u) (c ▸ h1.still.falling.trans f) k w), .inr ⟨e', q, rfl⟩]) K (s := (v, m, b))
    ⟨⟨rfl, .refl b, low, .refl m⟩, o, fun z y u c _ _ => .inr (all z y u c)⟩
  exact ⟨_, rfl, h.1, h.2.1, fun z y u c k w => (h.2.2 z y u c k w).resolve_right nofun⟩
theorem unseal_all (o : Opens m fun _ _ _ => False) {K : List (Party × Fixed E L × Attempt)}
    (all : ∀ (B : Fixed E L) a, B.t.c = i.1 → (m.tries i.2 B a).fixed.isSome → (i.2, B, a) ∈ K) :
    ∃ t, go (G.chore i ek mark) (K.forM fun y => wide (.unseal i.2 y.2.1 y.2.2)) (v, m, b) = ((), t) ∧ G.Along l A C m b v t ∧
      (Opens t.2.1 fun _ _ _ => False) ∧ ∀ B a, ∀ u ∈ m.at' i.2 B a, B.t.c = i.1 → t.2.1.opened u.2.1 := by
  have h := go_forM (G.chore i ek mark) (f := fun y : Party × Fixed E L × Attempt => wide (.unseal i.2 y.2.1 y.2.2))
    (fun rest t => G.Along l A C m b v t ∧ (Opens t.2.1 fun _ _ _ => False) ∧
      ∀ B a, ∀ u ∈ m.at' i.2 B a, B.t.c = i.1 → t.2.1.opened u.2.1 ∨ (i.2, B, a) ∈ rest)
    (fun e rest ⟨v₃, m₃, b₃⟩ ⟨h1, h3, h4⟩ => by
      obtain ⟨s1, s2, -, -, s3⟩ := unseal_still (b := b₃) h1.low.good i.2 e.2.1 e.2.2
      refine ⟨h1.ask keeps stays apart _ trivial s1, ?_⟩
      rw [go_wide]
      refine ⟨h3.keep s1 s2, fun B a u w c => ?_⟩
      rcases h4 B a u w c with q | q
      · exact .inl (s1.grows.opened _ q)
      rcases List.mem_cons.1 q with rfl | q
      exacts [.inl (s3 u (h1.still.at' .. ▸ w) (.inr (c ▸ h1.still.falling.trans f))), .inr q]) K (s := (v, m, b))
    ⟨⟨rfl, .refl b, low, .refl m⟩, o, fun B a u w c => .inr (all B a c (Option.isSome_of_mem (Wide.at'_data w).2.2.2.2))⟩
  exact ⟨_, rfl, h.1, h.2.1, fun B a u w c => (h.2.2 B a u w c).resolve_right nofun⟩
/-- The views that the corruption closes become tidy. -/
theorem views_all (cap : A.ncard ≤ 2 ^ 60) (o : Opens m fun _ _ _ => False) (bare : m.Bare i) {K : List (Content E L)}
    (all : Fixes m (· ∈ K)) :
    ∃ t, go (G.chore i ek mark) (K.forM Moves.tidy) (v, m, b) = ((), t) ∧ G.Along l A C m b v t ∧ Tidy t.2.1 := by
  have h := go_forM (G.chore i ek mark) (f := Moves.tidy)
    (fun rest t => G.Along l A C m b v t ∧ Fixes t.2.1 (· ∈ rest) ∧ Opens t.2.1 fun _ _ _ => False)
    (fun W rest ⟨v₄, m₄, b₄⟩ ⟨h1, h3, h4⟩ => by
      obtain ⟨m₅, γ, u0, u1, u2, u3, u4⟩ := tidy_run keeps stays apart cap h1.low (fun j w => by
        cases (h1.still.falling.trans f).symm.trans w; exact h1.still.bare bare) h4 W (V := (· ∈ rest))
        (fun W' n => h3 W' fun q => n (List.mem_cons.1 q).symm) i ek mark v₄
      rw [u0]
      exact ⟨⟨h1.1, h1.2.trans ⟨γ, rfl⟩, u1, h1.4.trans u2⟩, u3, u4⟩) K (s := (v, m, b)) ⟨⟨rfl, .refl b, low, .refl m⟩, all, o⟩
  exact ⟨_, rfl, h.1, fun W _ => h.2.1 W nofun, h.2.2⟩
/-- The corrupted machine goes out on each input in use. -/
theorem sync_all {K : List (Party × Fixed E L × Attempt)} (home : ∀ y ∈ K, y.2.1.t.c = i.1)
    (all : ∀ j (B : Fixed E L) a, B.t.c = i.1 → (m.tries j B a).fixed.isSome → (j, B, a) ∈ K) :
    ∃ t, go (G.chore i ek mark) (K.forM fun y => [Masked.w, .value, .response, .lock].forM fun k => wide (.sync y.1 y.2.1 y.2.2 k)) (v, m, b) =
      ((), t) ∧ G.Along l A C m b v t ∧ t.2.1.settled = m.settled ∧ ∀ x ∈ (t.2.1.book i.1).seen, i.2 ∉ (t.2.1.book i.1).honest Wide.Input.set x := by
  have h := go_forM (G.chore i ek mark) (f := fun y : Party × Fixed E L × Attempt => [Masked.w, .value, .response, .lock].forM fun k =>
      wide (.sync y.1 y.2.1 y.2.2 k)) (fun rest t => (∀ y ∈ rest, y.2.1.t.c = i.1) ∧ G.Along l A C m b v t ∧ t.2.1.settled = m.settled ∧
      (t.2.1.book i.1).seen = (m.book i.1).seen ∧ ∀ x ∈ (m.book i.1).seen, i.2 ∉ (t.2.1.book i.1).honest Wide.Input.set x ∨
        ∃ e ∈ rest, ∃ k, x ∈ m.input G.P e.1 e.2.1 e.2.2 k)
    (fun e rest ⟨v₅, m₅, b₅⟩ ⟨h0, h1, h3, h4, h5⟩ => by
      obtain rfl : v₅ = v := h1.vault
      obtain ⟨u1, u3, u4, u5⟩ := sync_four (ek := ek) (mark := mark) (v := v₅) keeps stays apart h1.low (h1.still.falling.trans f) e.1
        (h0 e List.mem_cons_self) e.2.2
      refine ⟨fun y u => h0 y (List.mem_cons_of_mem _ u), h1.trans u1, u3.trans h3, u4.trans h4, fun x w => ?_⟩
      rcases h5 x w with q | ⟨e', q, k, y⟩
      · exact .inl (honest_down u1.still.grows (h4 ▸ w) q)
      rcases List.mem_cons.1 q with rfl | q
      exacts [.inl (u5 k x (still_input h1.still .. ▸ y) (h4 ▸ w)), .inr ⟨e', q, k, y⟩]) K (s := (v, m, b))
    ⟨home, ⟨rfl, .refl b, low, .refl m⟩, rfl, rfl, fun x w => by
      obtain ⟨j, u1, u2, -⟩ := sender_of low.good w
      exact .inr ⟨(j, x.batch, x.attempt), all _ _ _ (low.good.pads.home _ _ w) u1, _, u2⟩⟩
  exact ⟨_, rfl, h.2.1, h.2.2.1, fun x w => (h.2.2.2.2 x (h.2.2.2.1 ▸ w)).resolve_right nofun⟩
end
variable {Γ : Ghost L} {s : Left G.F} {t : G.Right}
/-- What a corruption leaves below: the machines C are marked, and all else is as it was. -/
structure Fell (t : G.Right) (l A C) (K : L.Place → Finset Party) (m : Memory E L) (b : Base L) : Prop where
  (low : G.Low l A C m b) (tidy : Tidy m) (grows : Grows t.m m) (slot : m.slot = t.m.slot) (bound : m.bound = t.m.bound)
  (tries : m.tries = t.m.tries) (next : m.next = t.m.next) (held : m.held = t.m.held) (calm : m.falling = none)
  (marked : ∀ c, (m.book c).marked = K c) (base : ∃ f γ, b = { t.b with r := { t.b.r with fallen := f }, gate := γ })
/-- The requests of a corruption. -/
theorem Rel.falling (r : G.Rel Γ s t) (keeps : Keeps) (stays : Stays) (apart : G.Apart s.g.trace.hashed) {i : Seat L} (ek mark)
    (room : i.2 ∉ (t.m.book i.1).marked ∧ #(t.m.book i.1).marked + 1 < L.t i.1) :
    ∃ m b, go (G.chore i ek mark) (Moves.falling t.h.notes i (t.h.past i)) (t.h.vault, t.m, t.b) = (t.b.s.share i, t.h.vault, m, b) ∧
      Fell t s.g.trace.hashed (attempts s.g.log) t.h.vault.claimed
        (update (fun c => (t.m.book c).marked) i.1 (insert i.2 (t.m.book i.1).marked)) m b := by
  have l₁ := keeps _ _ _ G _ _ _ t.m t.b (.mark i) apart r.low trivial
  have g₁ := r.low.good.grows (G.ask_step t.m t.b (.mark i))
  have e₁ := G.ans_mark t.m t.b i ⟨⟨r.calm, room.1⟩, room.2⟩
  rw [e₁] at l₁ g₁
  have mem {j} {B : Fixed E L} {a} (c : B.t.c = i.1) (u : (t.m.tries j B a).fixed.isSome) :
      (j, B, a) ∈ t.h.notes.tries.filter (·.2.1.t.c = i.1) := List.mem_filter.2 ⟨r.signs.tries j B a u, decide_eq_true c⟩
  obtain ⟨⟨_, m₂, b₂⟩, e₂, a₂, o₂, c₂⟩ := bare_all (ek := ek) (mark := mark) (v := t.h.vault) (K := t.h.past i) keeps stays apart l₁ rfl r.tidy.2
    fun z y u c => by rw [r.alike.past, ← show (y.t.c, i.2) = i from c ▸ rfl]; exact (r.signs.strings _ z y u).2
  obtain rfl := a₂.vault
  obtain ⟨⟨_, m₃, b₃⟩, e₃, a₃', o₃, c₃⟩ := unseal_all (ek := ek) (mark := mark) (v := t.h.vault) keeps stays apart a₂.low a₂.still.falling o₂
    fun B a c u => mem c (by rwa [a₂.still.tries] at u)
  obtain rfl := a₃'.vault
  have a₃ := a₂.trans a₃'
  have bare : m₃.Bare i := ⟨fun z y u c k v => a₃'.still.grows.opened _ (c₂ z y (a₃.still.slot ▸ u) c k v),
    fun B a u v c => c₃ B a u (a₃'.still.at' .. ▸ v) c⟩
  obtain ⟨⟨_, m₄, b₄⟩, e₄, a₄', tidy₄⟩ := views_all (ek := ek) (mark := mark) (v := t.h.vault) (K := t.h.notes.views.filter (·.t.c = i.1))
    keeps stays apart a₃.low a₃.still.falling r.alike.caps.1 o₃ bare (Fixes.still (m := { t.m with
      book := t.m.booked i.1 (·.mark i.2), falling := some i }) (fun W n ⟨j, a, e⟩ d => r.tidy.1 W id ⟨j, a, e⟩ fun k q => d k (by
        dsimp only; rwa [Memory.booked_of_ne _ fun c => n (List.mem_filter.2 ⟨r.signs.views j _ a W e, decide_eq_true c⟩)])) a₃.still)
  obtain rfl := a₄'.vault
  have a₄ := a₃.trans a₄'
  obtain ⟨⟨_, m₅, b₅⟩, e₅, a₅', c₅, c₅'⟩ := sync_all (ek := ek) (mark := mark) (v := t.h.vault) keeps stays apart a₄.low a₄.still.falling
    (fun y u => of_decide_eq_true (List.mem_filter.1 u).2) fun j B a c u => mem c (by rwa [a₄.still.tries] at u)
  obtain rfl := a₅'.vault
  have a₅ := a₄.trans a₅'
  have tidy₅ : Tidy m₅ := ⟨tidy₄.1.still a₅'.still, tidy₄.2.keep a₅'.still c₅⟩
  have e₆ := G.ans_finish m₅ b₅
  rw [if_pos fun j u => by cases a₅.still.falling.symm.trans u; exact ⟨(a₄'.trans a₅').still.bare bare, c₅'⟩] at e₆
  have l₆ := keeps _ _ _ G _ _ _ m₅ b₅ .finish apart a₅.low trivial
  have g₆ := a₅.low.good.grows (G.ask_step m₅ b₅ .finish)
  rw [e₆] at l₆ g₆
  obtain ⟨γ, near⟩ := a₅.near
  refine ⟨_, _, ?_, l₆, tidy₅.keep a₅.low.good g₆ (fun _ => rfl) rfl fun _ _ _ => rfl, grows_trans (grows_trans g₁ a₅.still.grows) g₆,
    a₅.still.slot, a₅.still.bound, a₅.still.tries, a₅.still.next, a₅.still.held, rfl, fun c => (a₅.still.marked c).trans ?_, _, γ, near⟩
  · refine (go_step (a := t.b.s.share i) ((go_map ..).trans ?_)).trans ((go_step e₂).trans ((go_step e₃).trans ((go_step e₄).trans
      ((go_step e₅).trans ((go_step (a := ()) ?_).trans (go_pure ..))))))
    · rw [go_wide]; erw [e₁]; rfl
    · rw [go_wide, e₆]
  · simp only [Memory.booked_apply, update_apply]; split_ifs <;> rfl
theorem corrupt_add {F : Prims E L kem.CT} (w : Log (scheme F)) (i j) : (w.add (.corrupt i)).Corrupt j ↔ j = i ∨ w.Corrupt j := by
  simp [Log.Corrupt, Log.add]
theorem attempts_fall {F : Prims E L kem.CT} (w : Log (scheme F)) (i) : attempts (w.add (.corrupt i)) = attempts w :=
  Set.Subset.antisymm (fun _ ⟨j, n, q, I, ⟨_, _, e⟩, a⟩ => ⟨j, n, q, I, ⟨_, _, (List.mem_cons.1 e).resolve_left nofun⟩, a⟩)
    (attempts_mono (List.subset_cons_self ..))
/-- The stores after the corruption of i with this share. -/
def felled (F : Prims E L kem.CT) (v : Vault L kem) (i : Seat L) (x : RQ) : Vault L kem :=
  { (v.origin i).elim v fun o => v.note (.used (.hk i) (v.ring i).hk (.coinKey o.2.1 (record F i.2 x o.2.2 (v.ring i).held)) true) with
    fallen := insert i v.fallen }
theorem felled_cases (F : Prims E L kem.CT) (v : Vault L kem) (i x) : ∃ k : List (Event L kem.CT),
    felled F v i x = { v with fallen := insert i v.fallen, log := k ++ v.log } ∧ (∀ e ∈ k, ∃ y a c, e = .used (.hk i) y (.coinKey a c) true) ∧
    ∀ v' : Vault L kem, v.Twin v' → felled F v' i x = { v' with fallen := insert i v'.fallen, log := k ++ v'.log } := by
  unfold felled
  cases e : v.origin i with
  | none => exact ⟨[], rfl, nofun, fun v' t => by rw [show v'.origin i = none from t.origin ▸ e]; rfl⟩
  | some o => exact ⟨[_], rfl, fun _ u => ⟨_, _, _, List.mem_singleton.1 u⟩, fun v' t => by
      rw [show v'.origin i = some o from t.origin ▸ e, show v'.ring i = v.ring i by rw [t.ring]]; rfl⟩
/-- The relation after the fall in the stores, before the history is formed. -/
theorem Rel.felled (r : G.Rel Γ s t) (sane : Sane Γ s) {i : Seat L} (fit : Fit (s.g.log.add (.corrupt i))) {K m b}
    (h : Fell t s.g.trace.hashed (attempts s.g.log) t.h.vault.claimed K m b) (under : G.Under (s.g.log.add (.corrupt i)) K) (x) {led}
    (sub : s.l ⊆ led) :
    G.Rel Γ ⟨{ s.g with log := s.g.log.add (.corrupt i) }, felled G.F s.v i x, led⟩
      ⟨{ t.h with log := t.h.log.add (.corrupt i), vault := felled G.F t.h.vault i x }, m, b⟩ := by
  obtain ⟨k, e, form, e'⟩ := felled_cases G.F s.v i x
  obtain ⟨f, γ, rfl⟩ := h.base
  rw [e, e' _ r.same.toTwin]
  have more : s.g.log.events ⊆ (s.g.log.add (.corrupt i)).events := List.subset_cons_self ..
  have old {j} (n : ¬ (s.g.log.add (.corrupt i)).Corrupt j) : j ≠ i ∧ ¬ s.g.log.Corrupt j := not_or.1 (mt (corrupt_add ..).2 n)
  have got (v : Vault L kem) (j c) : Vault.label { v with fallen := insert i v.fallen, log := k ++ v.log } j (.got c) = v.label j (.got c) := by
    simp only [Vault.label, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 fun y u => by obtain ⟨_, _, _, rfl⟩ := form y u; rfl]; rfl
  have back {v : Vault L kem} {a c y} (u : Event.used a c y true ∈ k ++ v.log) (n : (∀ j, a ≠ .hk j) ∨ ∀ p q, y ≠ .coinKey p q) :
      .used a c y true ∈ v.log := (List.mem_append.1 u).resolve_left fun u => by
    obtain ⟨_, _, _, q⟩ := form _ u; cases q; exact n.elim (· _ rfl) (· _ _ rfl)
  have shown {a : Label L kem.CT} (n : ¬ t.h.vault.Hidden a) :
      ¬ Vault.Hidden { t.h.vault with fallen := insert i t.h.vault.fallen, log := k ++ t.h.vault.log } a :=
    fun q => n ⟨fun u => q.1 (mem_insert_of_mem u), fun u => q.2 (mem_insert_of_mem u)⟩
  have tie := r.tie.frame (m' := m) (b' := { t.b with r := { t.b.r with fallen := f }, gate := γ }) (Cov' := fun _ => False ∨ _)
    (fun c => .inr) sub (List.Subset.refl _) (fun j a c => (h.grows.book _).marked (r.tie.full j a (c.resolve_left id))) rfl rfl rfl rfl
  have cov {c} (u : False ∨ Covered s.g.log c) : Covered (s.g.log.add (.corrupt i)) c := covered_mono (w := s.g.log) more rfl (u.resolve_left id)
  have a := r.alike; have same := r.same
  refine ⟨⟨congrArg (Log.add · _) a.log, a.roll, a.past, a.marks, a.keys, a.start, (attempts_fall ..).symm ▸ a.caps.1,
      (Nat.zero_add _).trans_le a.caps.2⟩, fun j n => r.core j (old n).2,
    ⟨⟨same.keys, same.ring, same.start, congrArg (insert i) same.fallen, same.dest, same.link, same.origin, same.inner,
      fun j c => (got ..).trans ((same.got j c).trans (got ..).symm)⟩, fun p c y u => ?_, fun p c y u => ?_⟩,
    ⟨fun j o c y n u => (tie.coin j o c y n (back u (.inl nofun))).imp_right (.imp_left cov),
      fun c o p q z y u => (tie.pair c o p q z y (back u (.inl nofun))).imp_right (.imp_left cov),
      fun p c rid lo hi pad u => (tie.point p c rid lo hi pad (back u (.inr nofun))).imp_right
        (.imp (·.1.elim) fun ⟨y, a1, a2, a3, a4, a5⟩ => ⟨y, a1, a2, a3, cov a4, cov a5⟩),
      fun c p q z y u => let ⟨n, o, u1, u2⟩ := tie.pads c p q z y u; ⟨n, o, u1, shown u2⟩,
      fun p q d z u => let ⟨n, o, u1, u2⟩ := tie.values p q d z u; ⟨n, o, u1, shown u2⟩, fun j u c => ?_, tie.stock⟩,
    h.low.mono (List.Subset.refl _) (attempts_mono more) (Vault.claimed_mono (List.subset_append_right ..)), h.tidy, h.calm,
    by simpa only [h.marked] using under,
    ⟨h.next ▸ r.signs.next.trans (Nat.zero_add _).ge, h.slot ▸ r.signs.strings, fun j z y u n c d p q => ?_, h.tries ▸ r.signs.tries,
      fun j B c W u => r.signs.views j B c W (by rw [took, ← h.tries]; exact u),
      fun j n p q u => (r.signs.link j (old n).2 p q u).frame more (List.Subset.refl _) h.grows (fun _ _ _ => h.slot ▸ id)
        (fun _ _ => by rw [h.bound, h.tries]; exact ⟨rfl, rfl⟩) _,
      r.signs.logged.frame r.low.good h.grows h.tries more (List.Subset.refl _)⟩,
    { r.deals with
      name := h.held ▸ r.deals.name
      weights := fun rid y u w q => (r.deals.weights rid y u w q).imp fun _ z => ⟨z.1, z.2.1, fun j c n => z.2.2 j c (old n).2⟩ }⟩
  · exact (List.mem_append.1 u).elim (fun u => .of (List.mem_append_left _ u)) fun u => (same.covers p c y u).mono (List.subset_append_right ..)
  · exact (List.mem_append.1 u).elim (List.mem_append_left _) fun u => List.mem_append_right _ (same.back p c y u)
  · rw [h.marked]
    exact (under j.1).2.2 (fit _ c) _ ((corrupt_add ..).2 ((mem_insert.1 u).imp_right fun u => (sane.fallen j).1 (same.fallen ▸ u)))
  · obtain ⟨q1, q2⟩ := Option.filter_eq_some_iff.1 q
    have q2 := of_decide_eq_true q2
    exact (r.signs.coins j z y (h.slot ▸ u) (old n).2 c d p (Option.filter_eq_some_iff.2 ⟨q1, decide_eq_true
      ⟨fun u => q2.1 (mem_insert_of_mem u), fun u => q2.2 (mem_insert_of_mem u)⟩⟩)).mono (List.subset_append_right ..)
/-- A corruption shows the same history on both sides, and the relation holds again. -/
theorem Rel.fall (r : G.Rel Γ s t) (T : Tools) (sane : Sane Γ s) (apart : G.Apart s.g.trace.hashed) {i : Seat L} (new : ¬ s.g.log.Corrupt i)
    (fit : Fit (s.g.log.add (.corrupt i))) :
    let y := go (beneath G.F G.D.spot G.D.oracles) (playing G.F Tamper.Release.Opens (.corrupt i) s.g) (s.v, s.l)
    let y' := go G.reply (fronting G.F id (.corrupt i) t.h) (t.m, t.b)
    Clean y.2.2 → y'.1.1 = y.1.1 ∧ G.Rel Γ ⟨y.1.2, y.2.1, y.2.2⟩ ⟨y'.1.2, y'.2.1, y'.2.2⟩ := by
  obtain ⟨few, many⟩ := under_fall r.under new
  obtain ⟨x, K, m, b, run, fell, under, start, share⟩ : ∃ x K m b, go G.reply (if #{j | t.h.log.Corrupt (i.1, j)} + 1 < L.t i.1 then
      (Moves.falling t.h.notes i (t.h.past i)).serve (doing G.F i t.h.roll.1 false) t.h.vault else pure (0, t.h.vault)) (t.m, t.b) =
      ((x, t.h.vault), m, b) ∧ Fell t s.g.trace.hashed (attempts s.g.log) t.h.vault.claimed K m b ∧ G.Under (s.g.log.add (.corrupt i)) K ∧
      withShare (t.h.start i) x = s.g.start i ∧ (t.h.marks.holds i → x = t.b.s.share i) := by
    rw [r.alike.log]
    split_ifs with c
    · obtain ⟨m, b, e, fell⟩ := r.falling T.keeps T.stays apart t.h.roll.1 false (few c).1
      exact ⟨_, _, m, b, (go_serve ..).trans (by erw [e]), fell, (few c).2, (r.alike.start i).1.symm, fun _ => rfl⟩
    · have out (u : Covered s.g.log i.1) : False :=
        (fit _ (covered_mono (w := s.g.log) (w' := s.g.log.add (.corrupt i)) (List.subset_cons_self ..) rfl u)).not_ge (many c).1
      refine ⟨0, _, t.m, t.b, go_pure .., ⟨r.low, r.tidy, .refl _, rfl, rfl, rfl, rfl, rfl, r.calm, fun _ => rfl, _, _, rfl⟩, (many c).2, ?_,
        fun u => (out (sane.holder i (r.alike.marks ▸ u)).2).elim⟩
      rw [(r.alike.start i).1]
      simp only [withShare, (r.alike.start i).2 fun e => out (.inl e), Option.map_none]
  have equal : (if t.h.marks.holds i then x else shareOf (t.h.core i)) = shareOf (s.g.core i) := by
    rw [r.core i new]
    by_cases c : t.h.marks.holds i
    · have := mt (sane.bare i) fun u => u.1 (r.alike.marks ▸ c)
      rw [r.core i new] at this
      simp only [Right.core, shareOf, if_pos c, share c] at this ⊢
      cases e : (t.h.core i).held
      exacts [(this (by rw [e]; rfl)).elim, rfl]
    · simp only [Right.core, shareOf, if_neg c]
  let led := ledger G.F s.l s.v (World.felled G.F s.v i (shareOf (s.g.core i))) (.fall i (shareOf (s.g.core i))) (s.v.start i)
  have mid := r.felled sane fit fell under (shareOf (s.g.core i)) (led := led) (List.suffix_append ..).subset
  have events : ∀ e ∈ (World.felled G.F s.v i (shareOf (s.g.core i))).log, .event e ∈ led :=
    ledger_events (fun e => (sane.events e).2) (by obtain ⟨k, e, -⟩ := felled_cases G.F s.v i (shareOf (s.g.core i)); rw [e]; exact List.suffix_append ..) _ _
  have last := Level.run T apart mid.tidy mid.calm (noDraw_history G.F (s.g.start i, s.v.start i) (s.g.past i)) ⟨mid.same, events, mid.tie, mid.low⟩
  let r₀ := go (beneath G.F G.D.spot G.D.oracles) ((history G.F (s.g.start i, s.v.start i) (s.g.past i)).via oracles)
    (World.felled G.F s.v i (shareOf (s.g.core i)), led)
  intro y y' clean
  have left : y = ((some r₀.1, { s.g with log := s.g.log.add (.corrupt i) }), r₀.2) := by
    simp only [y, playing, if_pos new]
    exact (go_step (a := s.v.start i) (t := (World.felled G.F s.v i (shareOf (s.g.core i)), led)) (go_call ..)).trans (go_map ..)
  rw [left] at clean ⊢
  obtain ⟨u, b', e, near, level, twin, sub⟩ := last clean
  have right : y' = ((some r₀.1, { t.h with log := t.h.log.add (.corrupt i), vault := u }), m, b') := by
    simp only [y', fronting, if_pos (r.alike.log ▸ new : ¬ t.h.log.Corrupt i)]
    have split {c : Prop} [Decidable c] {β γ : Type} (p q : Lower E L kem β) (k : β → Lower E L kem γ) :
        (if c then p >>= k else q >>= k) = (if c then p else q) >>= k := by split_ifs <;> rfl
    erw [split, go_step run, go_step (a := (s.v.start i, World.felled G.F t.h.vault i (shareOf (s.g.core i)))) (t := (m, b))
      (by dsimp only; rw [equal, ← r.same.start]; exact go_pure ..), go_step (a := (r₀.1, u)) (t := (m, b'))
      (by dsimp only; rw [start, r.alike.past]; exact e)]
    exact go_pure ..
  rw [right]
  exact ⟨rfl, mid.reads level near twin sub⟩
end Graupel.Reshare.Moves.Mirror.World
