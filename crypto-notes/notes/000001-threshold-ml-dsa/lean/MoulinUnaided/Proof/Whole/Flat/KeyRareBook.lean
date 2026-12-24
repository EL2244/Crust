import MoulinUnaided.Proof.Shared.RareBook
import MoulinUnaided.Proof.Shared.RareBookBase
import MoulinUnaided.Proof.Shared.RarePart
import MoulinUnaided.Proof.Whole.Crs.ChainKeep
import MoulinUnaided.Proof.Whole.Flat.KeyPlan
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth.Patterned
open Classical
open Finset hiding val
open scoped ENNReal
open MoulinUnaided.Whole.LatticeCommit (Reply piece)
open MoulinUnaided.Whole.SeedLayer (Taking place)
open MoulinUnaided.Whole.KeyStore (Ring Source Store place_inj)
open MoulinUnaided.Whole.KeyStore.Chain (Sure sure_pure sure_bind sure_call sure_sample look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf Tame Level Began Head Inv Keyed Plain head_seen at_old at_to at_ok under_two rest_eq)
open MoulinUnaided.Whole.Lines.Key (pattern)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type}

abbrev Led := Option (Finset (Fin 256))
structure Sole (o : Led) (u : Book G (Slot G)) (w : Moulin.Engine.World G) : Prop where
  make : ∀ c j n, Head w c j ⟨.make n⟩ → (Moulin.Engine.honest (G.on n)).head? = some j → o = some (pattern G n)
  fixed : ∀ c r b j t, u.rings.lookup c = some r → r.source = .fixed b → Head w c j t → b = false ∧ ∃ n, t = ⟨.make n⟩
  sent : ∀ y ∈ u.notes.sent, y.1.2.1 = .four → y.1.1 ∈ y.1.2.2.1.new ∧ ∃ c, Head w c y.1.1 y.1.2.2.1
variable {o : Led} {u v : Book G (Slot G)} {w w' : Moulin.Engine.World G} {c : ℕ} {j : Moulin.Engine.Party G} {t : Moulin.Engine.Task G} {d : Moulin.Engine.Digest G}
theorem sole_empty : Sole none (Book.empty : Book G (Slot G)) .empty :=
  ⟨fun _ _ _ h => (nomatch h.lt), fun _ _ _ _ _ h => (nomatch h), fun _ h => nomatch h⟩
theorem Sole.level (h : Sole o u w) (l : Level w w') : Sole o u w' :=
  ⟨by simpa only [l.head] using h.make, by simpa only [l.head] using h.fixed, by simpa only [l.head] using h.sent⟩
theorem Sole.book (h : Sole o u w) (e1 : v.rings = u.rings) (e2 : v.notes.sent = u.notes.sent) : Sole o v w :=
  ⟨h.make, e1 ▸ h.fixed, e2 ▸ h.sent⟩
theorem Sole.opened (h : Sole o u w) {e l} (hs : (seenOf w)[c]? = some (j, d, some e)) (hj : j ∈ e.pieces (d.under e).1)
    (e1 : v.rings = u.rings) (e2 : v.notes.sent = ((j, e, d.under e), l) :: u.notes.sent) : Sole o v w := by
  refine ⟨h.make, e1 ▸ h.fixed, fun y hy q => ?_⟩
  rw [e2] at hy
  rcases List.mem_cons.1 hy with rfl | hy
  · obtain rfl : e = .four := q
    exact ⟨hj, c, (Moulin.Engine.Digest.under_fst d .four).symm ▸ Chain.head_seen hs⟩
  · exact h.sent y hy q
theorem Sole.start (h : Sole o u w) {D gate s n y m r} (hs : u.source D gate t = some s) (b : Began w w' j (t.at n))
    (one : ∀ n, t = ⟨.make n⟩ → (Moulin.Engine.honest (G.on n)).head? = some j → ∀ s ∈ o, s = pattern G n) (e0 : r.source = s)
    (e1 : v.rings = (w.runs.length, r) :: u.rings) (e2 : v.notes.sent = u.notes.sent) :
    Sole (led (F := F) (.move (.start j t)) (some y, m) o) v w' := by
  have fixed : ∀ c r b j t, v.rings.lookup c = some r → r.source = .fixed b → Head w' c j t → b = false ∧ ∃ n, t = ⟨.make n⟩ := by
    intro c r' x j' t' q1 q2 a
    rw [e1, look_cons] at q1
    rcases (b.head ..).1 a with a | ⟨rfl, rfl, rfl⟩
    · rw [if_neg a.lt.ne] at q1; exact h.fixed c r' x j' t' q1 q2 a
    rw [if_pos rfl] at q1
    cases q1
    rw [e0] at q2
    subst q2
    obtain ⟨_ | _ | _⟩ := t <;> simp only [Book.source] at hs
    · split_ifs at hs; cases hs; exact ⟨rfl, _, rfl⟩
    · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hs; cases e
    · split_ifs at hs; obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hs; cases e
  have sent : ∀ y ∈ v.notes.sent, y.1.2.1 = .four → y.1.1 ∈ y.1.2.2.1.new ∧ ∃ c, Head w' c y.1.1 y.1.2.2.1 := fun y hy q =>
    let ⟨a, c, e⟩ := h.sent y (e2 ▸ hy) q; ⟨a, c, (b.head ..).2 (.inl e)⟩
  obtain ⟨x | _ | _⟩ := t
  · refine ⟨fun c j' n' a hl => ?_, fixed, sent⟩
    simp only [led]
    rcases (b.head ..).1 a with a | ⟨-, rfl, e⟩
    · have q := h.make _ _ _ a hl
      split_ifs with k
      · exact congrArg some (one x rfl k _ (q ▸ rfl)).symm
      · exact q
    · cases e; rw [if_pos hl]
  all_goals
    refine ⟨fun c j' n' a hl => ?_, fixed, sent⟩
    rcases (b.head ..).1 a with a | ⟨-, -, e⟩
    exacts [h.make _ _ _ a hl, nomatch e]
def Taken (x : Fin 256) (o : Led) : Prop := ∃ s ∈ o, x ∈ s ∧ x.val < 128
theorem Taken.led {x} (h : Taken x o) {y : Moulin.Engine.Act (upper F)}
    (one : ∀ j n, y = .move (.start j ⟨.make n⟩) → (Moulin.Engine.honest (G.on n)).head? = some j → ∀ s ∈ o, s = pattern G n) (r) :
    Taken x (CrsLayer.led y r o) := by
  unfold CrsLayer.led
  split
  · split_ifs with q
    · obtain ⟨s, hs, a, b⟩ := h
      exact ⟨_, rfl, one _ _ rfl q s hs ▸ a, b⟩
    · exact h
  · exact h
theorem Sole.miss (hG : G.Ok) {ρ : Moulin.Engine.Rules G} (h : Sole o u w) (ti : Close.Tied ρ u w) {x} (q : Taken x o) {bad S} :
    ¬ HitAt ρ bad x u S w := by
  rintro ⟨d, ⟨r, hr, g, hg, -⟩, hc⟩
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hc
  have e1 : y.1.2 = (.four, d) := by simpa using List.find?_some hy
  obtain ⟨a, c, b⟩ := h.sent y (List.mem_of_find?_eq_some hy) (by rw [e1])
  rw [e1] at a b
  have hon := (mem_sdiff.1 (ti.tame.ok b).2).2
  obtain ⟨s, hs, k, lt⟩ := q
  obtain ⟨full1, full⟩ := ti.fours d g hg
  obtain ⟨⟨n | _ | _⟩, l⟩ := d
  · obtain ⟨i, hi⟩ := Moulin.Engine.exists_head_honest full1
    have hm := Moulin.Engine.mem_of_head_honest hi
    have f := full i hm
    rw [LatticeCommit.Notes.opened, Moulin.Engine.Maj.Com.lookup_map, Option.isSome_map] at f
    obtain ⟨z, hz, qz⟩ := List.lookup_isSome_iff.1 f
    have ez : z.1 = (i, .four, (⟨.make n⟩, l)) := (eq_of_beq qz).symm
    obtain ⟨-, c', b'⟩ := h.sent z hz (by rw [ez])
    rw [ez] at b'
    rw [h.make _ _ _ b' hi] at hs
    cases hs
    obtain ⟨i', hi', rfl⟩ := mem_image.1 k
    exact hon (place_inj hG false n a (mem_inter.1 hi').1 e ▸ (mem_inter.1 hi').2)
  · cases hr
  · have := congrArg Fin.val e
    have h2 := hG.1 y.1.1
    simp only [place, Fin.val_ofNat] at this
    simp at this
    omega

variable {D : Finset (Fin 256)} {K : Taking F α} {ρ : Moulin.Engine.Rules G} {k : Supply D G} {π : Moulin.Engine.Trapdoor (naming D G).N} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece}
  {gate : ℕ → ℕ} {nb : ℕ}
def Safe (o : Led) (m : Lead G) : Prop :=
  (∃ s n, m.source = .string s n ∧ n < G.R) ∨ m.source = .fixed false ∧ ∃ n, m.d.1 = ⟨.make n⟩ ∧ pattern G n ∈ o
variable (name K ρ k π) in
structure Twin (o : Led) (h' : (x : Land.Call F D) → Spot K → PMF (x.Reply × Spot K)) : Prop where
  other : ∀ x z, (∀ m, x ≠ .lead m) → plainH name K ρ k π x z = h' x z
  lead : ∀ m z, Safe o m → plainH name K ρ k π (.lead m) z = h' (.lead m) z
variable (ρ k) in
def Held (o : Led) (u : Book G (Slot G)) (z : Spot K) : Prop := Chain.Inv ρ 0 k u z.1.1.1 z.1.2.1.1 ∧ Sole o u z.1.1.1
variable {h' : (x : Land.Call F D) → Spot K → PMF (x.Reply × Spot K)} {z : Spot K}
theorem Held.level {z' : Spot K} (i : Held ρ k o u z) (l : Tame ρ z'.1.1.1 ∧ Level z.1.1.1 z'.1.1.1) (e : z'.1.2.1.1 = z.1.2.1.1) :
    Held ρ k o u z' := ⟨e ▸ i.1.level l.1 l.2, i.2.level l.2⟩
variable (H : Twin K ρ k π name o h')
include H
theorem Twin.look {P} (e : P (seenOf z.1.1.1) z) : Both (plainH name K ρ k π) h' CrsLayer.look z P :=
  both_call (x := Tell.move .look) (H.other _ _ nofun) fun r hr => by
    rw [plainH, host_look, PMF.mem_support_pure_iff] at hr
    subst hr; exact e
theorem Twin.moved (x : Moulin.Engine.Move (Named F D)) (hx : ∀ j t, x ≠ .start j t) (i : Held ρ k o u z) :
    Both (β := x.Reply) (plainH name K ρ k π) h' (call (Tell.move x)) z fun _ z => Held ρ k o u z :=
  both_call (x := Tell.move x) (H.other _ _ nofun) fun r hr => i.level (step_level hx i.1.tame (host_move hr).1) (wr_eq hr)
theorem Twin.kept (x : Land.Call F D) (hx : ∀ y, x ≠ .move y) (hm : ∀ m, x ≠ .lead m) (i : Held ρ k o u z)
    (hs : ∀ j a s, x ≠ .start j a s := by nofun) : Both (plainH name K ρ k π) h' (call x) z fun _ z => Held ρ k o u z :=
  both_call (H.other _ _ hm) fun _ hr => i.level (calm hr i.1.tame hx hs) (wr_eq hr fun m e => absurd e (hm m))
theorem Twin.opens (hk : Keyed 0 k) (hG : G.Ok) (c : ℕ) (i : Held ρ k o u z) :
    Both (plainH name K ρ k π) h' (CrsLayer.opens c u) z fun r z => Held ρ k o r.2 z := by
  refine both_bind (H.look ?_)
  split
  swap
  · exact both_pure i
  next j d e hs =>
  dsimp only
  split
  · exact both_pure i
  next hj =>
  replace hj := not_not.1 (not_or.1 hj).1
  split
  swap
  · exact both_pure i
  next y hy =>
  have last (v : Book G (Slot G)) (l : List ℕ) (p : Prop) [Decidable p] (d' s) {z} (i : Held ρ k o v z) : Both (plainH name K ρ k π) h'
      ((fun _ => (l, v)) <$> if p then call (Tell.last d' s) else pure ()) z fun r z => Held ρ k o r.2 z := by
    refine both_map ?_
    split
    exacts [H.kept (.last ..) nofun nofun i, both_pure i]
  obtain ⟨-, ⟨v, hd, -⟩, hr⟩ := i.1.kept c _ y hy
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hr
  have e1 : (d.under e).1 = d.1 := Moulin.Engine.Digest.under_fst d e
  have safe (n a b x) (hj : (Moulin.Engine.honest (d.under e).1.old).head? = some j) : Safe o ⟨n, e, d.under e, a, r.source, b, x, y⟩ := by
    rcases q : r.source with b | ⟨s, n⟩
    · obtain ⟨rfl, n, t⟩ := i.2.fixed c r b j d.1 hr q (head_seen hs)
      rw [e1, t] at hj
      exact .inr ⟨rfl, n, e1.trans t, by rw [i.2.make c j n (t ▸ head_seen hs) hj]; rfl⟩
    · exact .inl ⟨s, n, rfl, (((i.1.rings c r hr).1 s n q).trans_le List.idxOf_le_length).trans_le (i.1.moments_le.trans i.1.cap)⟩
  simp only [hd, hr]
  by_cases key : (e ≠ .four ∧ (Moulin.Engine.honest (d.under e).1.old).head? = some j) ∧ e = .two ∧ (d.under e).1.to.isSome
  swap
  · have key' : ¬ (e = .two ∧ (Moulin.Engine.honest d.1.old).head? = some j ∧ d.1.to.isSome) := fun q =>
      key ⟨⟨by rw [q.1]; nofun, e1 ▸ q.2.1⟩, q.1, e1 ▸ q.2.2⟩
    simp only [if_neg key]
    split
    · next now =>
      refine both_bind (both_call (H.lead _ _ (safe _ _ _ _ now.2)) fun a ha => last _ _ _ _ _ ?_)
      refine Held.level (z := z) ⟨i.1.opened hs hy hj key' fun q => absurd (e1 ▸ now.2) q, i.2.opened hs hj rfl rfl⟩
        (calm ha i.1.tame) (wr_eq ha fun m q => by cases q; exact fun z => key ⟨now, z⟩)
    · exact both_bind (both_pure (last _ _ _ _ _ ⟨i.1.opened hs hy hj key' fun _ => rfl, i.2.opened hs hj rfl rfl⟩))
  simp only [if_pos key, if_pos key.1]
  refine both_bind (both_call (H.lead _ _ (safe _ _ _ _ key.1.2)) fun a ha => last _ _ _ _ _ ?_)
  have l := calm ha i.1.tame
  refine ⟨?_, Sole.level (w := z.1.1.1) ?_ l.2⟩
  swap
  · exact i.2.opened hs hj rfl rfl
  obtain ⟨⟨-, hh⟩, rfl, ht⟩ := key
  rw [under_two] at hh ht ⊢
  exact (i.1.lead (y' := a.1) (x := (v 1).2) hG hk hs hy hh ht hr (lead_grows ha).1 (lead_grows ha).2
    fun q => absurd q (Nat.not_lt_zero _)).level l.1 l.2
theorem Twin.step (hk : Keyed 0 k) (hG : G.Ok) (draw) (x : Moulin.Engine.Act (upper F)) (i : Held ρ k o u z)
    (one : ∀ j n, x = .move (.start j ⟨.make n⟩) → (Moulin.Engine.honest (G.on n)).head? = some j → ∀ s ∈ o, s = pattern G n) :
    Both (plainH name K ρ k π) h' (CrsLayer.layer D name gate nb draw x u) z fun r z => Held ρ k (led x r.1 o) r.2 z ∧ True := by
  rcases x with ((y | s) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, q, off⟩ | _) | p
  · exact both_map ((H.moved (.base (y, none)) nofun i).mono fun _ _ i => ⟨i, trivial⟩)
  · exact both_map ((H.kept (.block s) nofun nofun i).mono fun _ _ i => ⟨i, trivial⟩)
  · have same (m) : led (F := F) (.move (.start j t)) (none, m) o = o := by obtain ⟨_ | _ | _⟩ := t <;> rfl
    simp only [CrsLayer.layer]
    split
    · exact both_pure ⟨by rwa [same], trivial⟩
    next h0 =>
    split
    swap
    · exact both_pure ⟨by rwa [same], trivial⟩
    next s hs =>
    refine both_bind (H.look (both_bind (both_call (x := Tell.start j _ s) (H.other _ _ nofun) fun a ha => ?_)))
    have e3 := wr_eq ha
    obtain e | ⟨hy, tame, b⟩ := step_start i.1.tame (host_start ha).1
    · rw [show a.1 = none from e.1]
      exact both_pure ⟨by rw [same]; exact i.level (by rw [show a.2.1.1.1 = _ from e.2]; exact ⟨i.1.tame, .refl _⟩) e3, trivial⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
    rw [show a.1 = some y from hy]
    refine both_bind (both_call (x := Tell.ring s) (H.other _ _ nofun) fun a₂ h2 => both_bind (both_call (x := Tell.ring _)
      (H.other _ _ nofun) fun a₃ h3 => both_bind (both_sample fun o => both_pure ⟨?_, trivial⟩)))
    cases (PMF.mem_support_pure_iff _ _).1 h2
    cases (PMF.mem_support_pure_iff _ _).1 h3
    rw [show (seenOf z.1.1.1).length = z.1.1.1.runs.length from List.length_map _]
    refine ⟨?_, i.2.start hs b (fun n e => one j n (e ▸ rfl)) rfl rfl rfl⟩
    dsimp only
    rw [e3]
    exact i.1.start (r := ⟨s, _, _, _⟩) tame b (by rw [at_old, at_to]) (fun q => h0 (.inr (.inr q)))
      (i.1.source hk hs (at_ok b.task.1)).1 (fun _ _ _ _ => rfl) o _
  · exact both_map ((H.moved (.audit c) nofun i).mono fun _ _ i => ⟨i, trivial⟩)
  · exact both_pure ⟨i, trivial⟩
  · refine both_bind (H.look ?_)
    split
    swap
    · exact both_pure ⟨i, trivial⟩
    next j d e hs =>
    split
    swap
    · exact both_pure ⟨i, trivial⟩
    refine both_bind (both_call (x := Tell.move (.pass c _)) (H.other _ _ nofun) fun a ha => both_pure ⟨?_, trivial⟩)
    refine Held.level (z := z) ?_ (step_level (y := .pass c _) nofun i.1.tame (host_move ha).1) (wr_eq ha)
    dsimp only
    split
    exacts [⟨i.1.passed hs (step_gate (host_move ha).1 ‹_› hs), i.2.book rfl rfl⟩, i]
  · have go {u : Book G (Slot G)} {z} (i : Held ρ k o u z) : Both (plainH name K ρ k π) h' (call (Tell.move (.reply c r q off)) >>=
        fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> CrsLayer.opens c u) z fun r z => Held ρ k o r.2 z ∧ True :=
      both_bind ((H.moved (.reply c r q off) nofun i).mono fun _ _ i => both_map ((H.opens hk hG c i).mono fun _ _ i => ⟨i, trivial⟩))
    refine both_bind (H.look ?_)
    have drop := both_map (P := fun (r : (Moulin.Engine.Seen G × List ℕ) × Book G (Slot G)) z => Held ρ k o r.2 z ∧ True)
      (f := fun _ => ((none, []), u)) ((H.moved (.audit c) nofun i).mono fun _ _ i => ⟨i, trivial⟩)
    split
    swap
    · exact go i
    next j d e hs =>
    split
    · exact drop
    split
    swap
    · exact go i
    split
    swap
    · exact drop
    next e _ x hx =>
    by_cases hp : u.notes.Passes (if e = .four then x.four else x.two) j e d r
    swap
    · rw [if_neg hp]; exact drop
    rw [if_pos hp]
    split
    swap
    · exact go i
    next uses =>
    have i' : Held ρ k o (if e = .two then { u with totals := (c, ∑ i ∈ e.pieces d.1, piece (r.aux i)) :: u.totals } else u) z := by
      split
      · next h2 => subst h2; exact ⟨i.1.total hk hs hx (by simpa using hp) (uses.resolve_left nofun), i.2.book rfl rfl⟩
      · exact i
    refine both_bind ((H.kept (.ask _) nofun nofun i').mono fun g _ i => ?_)
    exact both_bind ((H.kept (.fix e d g) nofun nofun i).mono fun _ _ i => go i)
  · exact both_map (H.look ⟨i, trivial⟩)
  · exact both_map ((H.kept (.ask p) nofun nofun i).mono fun _ _ i => ⟨i, trivial⟩)
end MoulinUnaided.Whole.CrsLayer.Fourth.Patterned
