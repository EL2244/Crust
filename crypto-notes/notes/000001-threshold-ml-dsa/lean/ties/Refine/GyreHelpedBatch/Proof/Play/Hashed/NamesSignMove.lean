import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesSignBase
/-! # Each spot is used once: pads, seeds and values of `G` -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

variable {t₁ t₂ : Trace c} {w : Where c} {a : Engine.Name c.p} {n : GyreHelped.Name} {S : List (Fin c.N)} {msg : Bytes} {l : List (List Fq)}

theorem osign_pair {p p' : Vec 5 Fq} {u u' : Vec 6 Fq} (h : ofFn p ++ ofFn u = ofFn p' ++ ofFn u') : p = p' ∧ u = u' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [List.length_ofFn, List.length_ofFn])
  exact ⟨List.ofFn_injective h1, List.ofFn_injective h2⟩
theorem PadIs.unique {x x' : Oracle c.p lock} (h : PadIs x a msg l) (h' : PadIs x' a msg l) : x = x' := by
  rcases h with ⟨rfl, e⟩ | ⟨e₁, rfl, e⟩ | ⟨e₁, p, u, rfl, e⟩ <;> rcases h' with ⟨rfl, e'⟩ | ⟨e₂, rfl, e'⟩ | ⟨e₂, p', u', rfl, e'⟩ <;>
    have q := e.symm.trans e'
  · rfl
  · exact absurd (congrArg List.length q) (by rw [List.length_cons]; exact Nat.zero_ne_add_one _)
  · exact absurd (congrArg List.length q) (by rw [List.length_cons]; exact Nat.zero_ne_add_one _)
  · exact absurd (congrArg List.length q) (by rw [List.length_cons]; exact Nat.add_one_ne_zero _)
  · rw [List.ofFn_injective (List.cons.inj q).1]
  · exact absurd (List.cons.inj q).2 (List.cons_ne_nil _ _).symm
  · exact absurd (congrArg List.length q) (by rw [List.length_cons]; exact Nat.add_one_ne_zero _)
  · exact absurd (List.cons.inj q).2 (List.cons_ne_nil _ _)
  · obtain ⟨rfl, rfl⟩ := osign_pair (List.cons.inj q).1
    rw [List.ofFn_injective (List.cons.inj (List.cons.inj q).2).1]
theorem osign_ne {x y : String} {p p' : List Bytes} (h : label x ≠ label y) : ((label x, p) : Inp) ≠ (label y, p') := fun e => h (congrArg Prod.fst e)
variable [Wide] (m' : Mirror D ω k' t' B') (st : Stable k k') (o : Once D k t B) (gr : t.read ⊆ t'.read) (nm : NameOf D k' a n S) (ch : Chained D t' n msg l)
include m' st o gr nm ch
/-- An old chain with the same end is this chain. -/
theorem osign_same {a' n' S' msg' l'} (h : NameOf D k a' n' S') (h' : Chained D t n' msg' l') (e : linkOf D n msg l = linkOf D n' msg' l') :
    a' = a ∧ msg' = msg ∧ l' = l := by
  obtain ⟨rfl, rfl, rfl⟩ := ch.unique m'.numbered.apart (h'.mono gr) e
  exact ⟨NameOf.back m' (h.mono st) nm, rfl, rfl⟩
theorem osign_oldPad {x r} {i j : Fin c.N} (p : PadIs x a msg l) (no : B.T x = none) :
    Spot.hid r (.val (padInp zeroKey i j (linkOf D n msg l))) ∉ t.fresh := fun f => by
  rcases o.fresh _ f with ⟨_, _, _, -, -, e, -⟩ | ⟨_, -, _, -, _, _, -, e, -⟩ | ⟨x', a', n', S', msg', l', h1, h2, h3, -, h4, _, _, e⟩ |
    ⟨_, _, _, _, _, _, -, -, -, -, e⟩
  · exact osign_ne (by decide) e
  · exact osign_ne (by decide) e
  · obtain ⟨rfl, rfl, rfl⟩ := osign_same m' st o gr nm ch h1 h2 (padInp_inj c.valid.1.2.2 e).2.2.2
    rw [h3.unique p, no] at h4; cases h4
  · exact osign_ne (by decide) e
theorem osign_oldSeed {r} {j : Fin c.N} (no : B.s.v3 a j = none) :
    Spot.hid r (.val (label "draw", [zeroKey, linkOf D n msg l, le 4 j])) ∉ t.fresh := fun f => by
  rcases o.fresh _ f with ⟨_, _, _, -, -, e, -⟩ | ⟨_, -, _, -, _, _, -, e, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, _, _, e⟩ |
    ⟨a', n', S', msg', l', j', h1, h2, -, h4, e⟩
  · exact osign_ne (by decide) e
  · exact osign_ne (by decide) e
  · exact osign_ne (by decide) e
  · simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at e
    obtain ⟨rfl, -, -⟩ := osign_same m' st o gr nm ch h1 h2 e.1
    obtain rfl : j = j' := GyreHelped.le4_inj c.valid.1.2.2 e.2
    rw [no] at h4; cases h4
omit m' st o gr nm ch [Wide] in
theorem olock_cut {d} {j : Fin c.N} {g} : cut (lockInp d j g) = 640 := by
  unfold cut lockInp; rw [if_neg (by dsimp only; decide), if_pos rfl]
/-- The replies that the input of `G` hashes. -/
abbrev repliesOf (y : GIn c.p lock) : List (List Fq) := [ofFn y.1.2.2.2.1 ++ ofFn y.1.2.2.2.2, ofFn y.1.2.2.1]
theorem osign_oldLock {y : GIn c.p lock} (e : y.1.1 = a ∧ y.1.2.1 = msg ∧ l = repliesOf y) (no : B.T (.g y) = none) :
    Spot.front (lockInp (linkOf D n msg l) y.2.1 y.2.2) ∉ t.fresh := fun f => by
  rcases o.fresh _ f with ⟨_, _, _, h, -⟩ | ⟨y', n', S', h1, -, ⟨l', e', h2, h3⟩, h4, -⟩
  · have := h.cut; rw [olock_cut] at this; cases this
  · obtain ⟨q1, q2, q3⟩ := lockInp_inj c.valid.1.2.2 h3
    obtain ⟨r1, r2, r3⟩ := osign_same m' st o gr nm ch h1 h2 q1
    obtain ⟨⟨a₁, m₁, e₁, p₁, u₁⟩, j₁, g₁⟩ := y
    obtain ⟨⟨a₂, m₂, e₂, p₂, u₂⟩, j₂, g₂⟩ := y'
    have q := (e'.symm.trans r3).trans e.2.2
    obtain ⟨rfl, rfl⟩ : p₂ = p₁ ∧ u₂ = u₁ := osign_pair (List.cons.inj q).1
    obtain rfl : e₂ = e₁ := List.ofFn_injective (List.cons.inj (List.cons.inj q).2).1
    obtain rfl : a₂ = a₁ := r1.trans e.1.symm
    obtain rfl : m₂ = m₁ := r2.trans e.2.1.symm
    obtain rfl : j₁ = j₂ := q2
    obtain rfl : g₁ = g₂ := q3
    rw [no] at h4; cases h4
/-- The pads of one round. -/
theorem osign_pairs {Γ : Type} [Fintype Γ] [Nonempty Γ] {x f v} (p : PadIs x a msg l) (fill : (B'.T x).isSome)
    (new : ∀ i j : Fin c.N, Spot.hid a.1.rid.run (.val (padInp zeroKey i j (linkOf D n msg l))) ∉ t₁.fresh) (u : Upto D k' t' B' t₁)
    (g : Go D.u false (pairsAt (Γ := Γ) (some a.1.rid.run) (a.1.req.signers \ c.Cs) (linkOf D n msg l) f) t₁ v t₂) :
    Upto D k' t' B' t₂ ∧ t₂.read = t₁.read ∧ ∀ s ∈ t₂.fresh, s ∈ t₁.fresh ∨ ∃ i j : Fin c.N, s = .hid a.1.rid.run (.val (padInp zeroKey i j (linkOf D n msg l))) := by
  let sp (i j : Fin c.N) : Spot c := .hid a.1.rid.run (.val (padInp zeroKey i j (linkOf D n msg l)))
  let I (x y : ℕ) (t : Trace c) : Prop := Upto D k' t' B' t ∧ t.read = t₁.read ∧
    ∀ s ∈ t.fresh, s ∈ t₁.fresh ∨ ∃ i j : Fin c.N, i < j ∧ (i.val < x ∨ i.val = x ∧ j.val < y) ∧ s = sp i j
  have all : I c.N 0 t₂ := osign_each (fun x => I x 0) (fun i t v t' h g => by
    have row : I i c.N t' := osign_each (I i) (fun j t v t' h g => by
      rcases go_ite.1 g with ⟨cond, g⟩ | ⟨-, g⟩
      · obtain ⟨y, g', -⟩ := go_map.1 g
        obtain ⟨-, rfl⟩ := go_fresh.1 g'
        refine ⟨h.1.takenHid m' ⟨shaped_pad (mem_sdiff.1 cond.2.1).2 (mem_sdiff.1 cond.2.2).2, rfl⟩ (fun f => ?_)
          (.inr (.inr (.inl ⟨x, a, n, S, msg, l, nm, ch, p, rfl, fill, i, j, rfl⟩))), h.2.1, fun s hs => ?_⟩
        · rcases h.2.2 _ f with f | ⟨i', j', lt, pos, e⟩
          · exact new i j f
          · obtain ⟨-, e1, e2, -⟩ := padInp_inj c.valid.1.2.2 (Point.val.inj (Spot.hid.inj e).2)
            rw [min_eq_left cond.1.le, min_eq_left lt.le] at e1
            rw [max_eq_right cond.1.le, max_eq_right lt.le] at e2
            subst e1 e2; omega
        · rcases List.mem_cons.1 hs with rfl | hs
          · exact .inr ⟨i, j, cond.1, .inr ⟨rfl, by omega⟩, rfl⟩
          · exact (h.2.2 s hs).imp_right fun ⟨i', j', lt, pos, e⟩ => ⟨i', j', lt, by omega, e⟩
      · obtain rfl := go_draw.1 g
        exact ⟨h.1, h.2.1, fun s hs => (h.2.2 s hs).imp_right fun ⟨i', j', lt, pos, e⟩ => ⟨i', j', lt, by omega, e⟩⟩) h g
    exact ⟨row.1, row.2.1, fun s hs => (row.2.2 s hs).imp_right fun ⟨i', j', lt, pos, e⟩ => ⟨i', j', lt, by omega, e⟩⟩)
    ⟨u, rfl, fun _ hs => .inl hs⟩ g
  exact ⟨all.1, all.2.1, fun s hs => (all.2.2 s hs).imp_right fun ⟨i, j, _, _, e⟩ => ⟨i, j, e⟩⟩
omit gr ch in
/-- The oracles that a round asks: masks, its pad `x`, and in round 3 the value `lk` of `G`. -/
theorem osign_asks {α : Type} {x : Oracle c.p lock} {lk : Option (GIn c.p lock)} {P : Host c α} {r T₂} (p : PadIs x a msg l)
    (hw : w.link = linkAt n msg l ∧ w.run = some a.1.rid.run ∧ w.labelIn = pure none ∧ ∀ y ∈ lk, w.lockIn y = (lockInp · y.2.1 y.2.2) <$> linkAt n msg l)
    (W : Steady.Places D.u false (Later D.u) w)
    (hl : ∀ y ∈ lk, (y.1.1 = a ∧ y.1.2.1 = msg ∧ l = repliesOf y) ∧ k'.attempt y.2.1 a.1.rid.run n = some a ∧
      Spot.front (lockInp (linkOf D n msg l) y.2.1 y.2.2) ∉ t₁.read)
    (ask : k'.asked = k.asked) (l0 : Later D.u t t₁)
    (al : AsksOnly (fun z => z = x ∨ (∃ lab g b j, z = .stream lab g b j) ∨ ∃ y ∈ lk, z = .g y) P)
    (seed : ∀ s ∈ t₁.fresh, s ∈ t.fresh ∨ ∃ r z, s = .hid r (.val (label "draw", z))) (u : Upto D k' t' B' t₁)
    (g : Go D.u false (serveT (cached w) P B.T) t₁ (r, T₂) t₂) (le : T₂.Le B'.T) (l2 : Later D.u t₂ t') : Upto D k' t' B' t₂ := by
  let d := linkOf D n msg l
  let I (T : Tab c) (t₃ : Trace c) : Prop := B.T.Le T ∧ Later D.u t t₃ ∧ (T.Le B'.T → Later D.u t₃ t' → Upto D k' t' B' t₃ ∧
    (∀ y ∈ lk, Spot.front (lockInp d y.2.1 y.2.2) ∉ t₃.read) ∧ ∀ s ∈ t₃.fresh, s ∈ t.fresh ∨ (∃ r z, s = .hid r (.val (label "draw", z))) ∨
      (∃ y ∈ lk, s = .front (lockInp d y.2.1 y.2.2) ∧ (T (.g y)).isSome) ∨
      ((T x).isSome ∧ ∃ i j : Fin c.N, s = .hid a.1.rid.run (.val (padInp zeroKey i j d))))
  refine ((cached_keep I (fun z T t₃ v t₄ ok no ⟨b1, b2, h⟩ g => ?_) al
    ⟨.refl _, l0, fun _ _ => ⟨u, fun y hy => (hl y hy).2.2, fun s hs => (seed s hs).imp_right .inl⟩⟩ g).2.2 le l2).1
  have up : T.Le (update T z (some v)) := fun q y hq => by
    by_cases e : q = z
    · subst e; rw [no] at hq; cases hq
    · rwa [update_of_ne e]
  have l3 : Later D.u t₃ t₄ := steady_later.raw W z _ _ _ g
  refine ⟨b1.trans up, b2.trans l3, fun le l4 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h (up.trans le) (l3.trans l4)
  have gr : t.read ⊆ t'.read := (b2.trans (l3.trans l4)).read.subset
  have old : B.T z = none := by
    rcases e : B.T z with _ | y
    · rfl
    · rw [b1 _ _ e] at no; cases no
  have fill : (B'.T z).isSome := by rw [le z v (update_self ..)]; rfl
  have keep {s : Spot c} (f : s ∈ t₃.fresh) := (h3 s f).imp_right (Or.imp_right (Or.imp (fun ⟨y, hy, e, f⟩ => (⟨y, hy, e, up.isSome f⟩ :
    ∃ y ∈ lk, s = Spot.front (lockInp d y.2.1 y.2.2) ∧ (update T z (some v) (.g y)).isSome)) fun ⟨f, e⟩ => And.intro (up.isSome f) e))
  rcases ok with rfl | ⟨lab, gg, b, j, rfl⟩ | ⟨y, hy, rfl⟩
  · have pads {Γ : Type} [Fintype Γ] [Nonempty Γ] {f : Stream → Γ} {v'} (g : Go D.u false
        (w.link >>= fun e => pairsAt w.run (a.1.req.signers \ c.Cs) e f) t₃ v' t₄) : Upto D k' t' B' t₄ ∧
        (∀ y, Spot.front y ∈ t₄.read → Spot.front y ∈ t₃.read) ∧
        ∀ s ∈ t₄.fresh, s ∈ t₃.fresh ∨ ∃ i j : Fin c.N, s = .hid a.1.rid.run (.val (padInp zeroKey i j d)) := by
      rw [hw.1, hw.2.1] at g
      obtain ⟨e, t₅, g1, g2⟩ := go_bind.1 g
      obtain ⟨rfl, ch, pl⟩ := osign_linkAt g1
      have l5 : Later D.u t₅ t₄ := steady_later.pairsAt _ _ _ _ _ _ _ g2
      have ch' := ch.mono (l5.trans l4).read.subset
      obtain ⟨a1, a2, a3⟩ := osign_pairs m' st o gr nm ch' p fill (fun i j f => by
        rcases h3 _ (pl.fresh ▸ f) with f | ⟨_, _, e⟩ | ⟨_, -, e, -⟩ | ⟨f, -⟩
        · exact osign_oldPad m' st o gr nm ch' p old f
        · exact osign_ne (by decide) (Point.val.inj (Spot.hid.inj e).2)
        · cases e
        · rw [no] at f; cases f) (pl.upto _ _ _ h1) g2
      exact ⟨a1, fun y hy => pl.front y (a2 ▸ hy), fun s hs => pl.fresh ▸ a3 s hs⟩
    obtain ⟨a1, a2, a3⟩ : Upto D k' t' B' t₄ ∧ (∀ y, Spot.front y ∈ t₄.read → Spot.front y ∈ t₃.read) ∧
        ∀ s ∈ t₄.fresh, s ∈ t₃.fresh ∨ ∃ i j : Fin c.N, s = .hid a.1.rid.run (.val (padInp zeroKey i j d)) := by
      rcases p with ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ <;> exact pads g
    exact ⟨a1, fun y hy f => h2 y hy (a2 _ f), fun s hs => (a3 s hs).elim keep fun e => .inr (.inr (.inr ⟨by rw [update_self]; rfl, e⟩))⟩
  · obtain ⟨e, t₅, g1, g2⟩ := go_bind.1 g
    rw [hw.2.2.1] at g1
    obtain ⟨rfl, rfl⟩ := go_pure.1 g1
    obtain rfl := go_draw.1 g2
    exact ⟨h1, h2, fun s => keep⟩
  · obtain ⟨e, t₅, g1, g2⟩ := go_bind.1 g
    rw [hw.2.2.2 y hy] at g1
    obtain ⟨e', g3, rfl⟩ := go_map.1 g1
    obtain ⟨rfl, ch, pl⟩ := osign_linkAt g3
    rw [frontAt, dif_pos olock_cut] at g2
    obtain ⟨f, g4, -⟩ := go_map.1 g2
    obtain ⟨-, rfl⟩ := go_fresh.1 g4
    have ch' := ch.mono ((grows_taken _).trans l4.toGrows).read.subset
    obtain ⟨q1, q2, -⟩ := hl y hy
    have unread := fun f => h2 y hy (pl.front _ f)
    refine ⟨(pl.upto _ _ _ h1).takenFront (fun f => ?_) unread (.inr ⟨y, n, S, q1.1 ▸ nm, by rw [q1.1]; exact q2,
      ⟨l, q1.2.2, q1.2.1 ▸ ch', by rw [q1.2.1]⟩, fill, fun f => h2 y hy (b2.read.subset (o.asked _ (ask ▸ f)).1)⟩),
      fun y' hy' f => h2 y' hy' (pl.front _ f), fun s hs => ?_⟩
    · rcases h3 _ (pl.fresh ▸ f) with f | ⟨_, _, e⟩ | ⟨y', hy', -, f⟩ | ⟨-, _, _, e⟩
      · exact osign_oldLock m' st o gr nm ch' q1 old f
      · cases e
      · obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
        rw [no] at f; cases f
      · cases e
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact .inr (.inr (.inl ⟨y, hy, rfl, by rw [update_self]; rfl⟩))
      · exact keep (pl.fresh ▸ hs)
end Refine.GyreHelpedBatch.Play.Hashed
