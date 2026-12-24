import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesHand
/-! # Each spot is used once: a take -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

variable {t₁ t₂ : Trace c}
theorem ntake_mapM {α β : Type} {f : α → Traced c β} (I : Trace c → Prop) {τ} : ∀ {l : List α} {t v t'},
    (∀ a ∈ l, ∀ t v t', I t → Go D.u τ (f a) t v t' → I t') → I t → Go D.u τ (l.mapM f) t v t' → I t'
  | [], _, _, _, _, i, g => (go_pure.1 g).2 ▸ i
  | a :: l, _, _, _, h, i, g => by
    rw [List.mapM_cons (m := StateT (Trace c) (Reads c))] at g
    obtain ⟨_, _, g1, g⟩ := go_bind.1 g
    obtain ⟨_, _, g2, g⟩ := go_bind.1 g
    exact (go_pure.1 g).2 ▸ ntake_mapM I (fun b hb => h b (List.mem_cons_of_mem _ hb)) (h a List.mem_cons_self _ _ _ i g1) g2
theorem ntake_accept {w i lab named v B₁ B₂} (g : Go D.u false (serveT (serve ω w) (play (.accept i lab named)) B₁) t₁ (v, B₂) t₂) : t₂ = t₁ := by
  obtain ⟨-, g⟩ := (go_back rfl rfl).1 (serves_play.1 g)
  simp only [answer, answerWith] at g
  split at g <;> exact (serves_pure.1 g).2.2.symm
theorem ntake_mac {a a' : Fin c.M} {i i' : Fin c.N} {l l' : Dig} (e : macAt zeroKey a i l = macAt zeroKey a' i' l') :
    a = a' ∧ i = i' ∧ ofFn l = ofFn l' := by
  simp only [macAt, Point.mac.injEq, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at e
  exact ⟨Fin.ext (le4_inj (helper_lt _) (helper_lt _) e.1), Fin.ext (le4_inj (Play.holder_lt _) (Play.holder_lt _) e.2.1), e.2.2⟩

section Past
variable {i : Fin c.N} {r : Run c.p} {z : Holder c} {q : GyreHelped.Request} {rid shown : Bytes} (m : Mirror D ω k t B) (m' : Mirror D ω k' t' B')
  (hz : k.signers i r = some z) (fits : q.Fits) (live : q.nonces.getD ((q.S (c.setting r 0)).idxOf i) [] ∈ z.live)
  (rd : Spot.dig (label "label", [ofFn (dig r), rid, q.bytes, shown]) ∈ t'.read) (sk : Struck k' [ofFn (dig r), rid, q.bytes, shown] i r)
include m hz in
theorem ntake_honest : i ∉ c.Cs := ((m.good _ (.refl _)).signers.ok i r z hz).1
include rd sk in
theorem ntake_used (a : Fin c.M) : Used D k' t' B'.T r (macAt zeroKey a i (D.u (.dig (label "label", [ofFn (dig r), rid, q.bytes, shown])))) :=
  .inr (.inr (.inr ⟨_, a, i, rd, rfl, rfl, .inr sk⟩))
include m m' hz fits live rd in
/-- No one has read the MAC of a sender that has not sent the hand-off. -/
theorem ntake_unread (o : Once D k t B) (gr : Grows t t') {a : Fin c.M}
    (lack : ∀ x ∈ k.labels.find? (·.1 = [ofFn (dig r), rid, q.bytes, shown]), (a, x) ∉ k.spoken) :
    Spot.hid r (macAt zeroKey a i (D.u (.dig (label "label", [ofFn (dig r), rid, q.bytes, shown])))) ∉ t.read := fun h => by
  have L := (m.good _ (.refl _)).labels
  rcases o.read _ _ h with ⟨_, _, -, e⟩ | ⟨_, _, _, _, -, e⟩ | ⟨_, _, _, _, _, _, -, -, e, -⟩ | ⟨input, a', i', rd', -, e, why⟩
  · cases e
  · cases e
  · exact absurd (congrArg Prod.fst (Point.mac.inj e)) (show label "mac" ≠ label "echo" by decide)
  obtain ⟨rfl, rfl, e'⟩ := ntake_mac e
  obtain rfl := (Prod.mk.inj (m'.numbered.apart.dig_inj rd (gr.read.subset rd') e')).2
  rcases why with ⟨y, hy, e1⟩ | ⟨q', rid', shown', fits', e1, -, no⟩
  · have hl := (L.spoken _ y hy).1
    obtain ⟨y', f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x : Spoken c => x.1 = [ofFn (dig r), rid, q.bytes, shown]).2 ⟨y, hl, decide_eq_true e1⟩)
    obtain rfl : y' = y := List.inj_on_of_nodup_map L.nodup (List.mem_of_find?_eq_some f) hl ((of_decide_eq_true (List.find?_some (a := y') f)).trans e1.symm)
    exact lack y' f hy
  · have e2 := (List.cons.inj (List.cons.inj (List.cons.inj e1).2).2).1
    obtain rfl := (Request.bytes_inj (a := []) (b := []) fits fits' (by rw [List.append_nil, List.append_nil]; exact e2)).1
    exact no z hz live
end Past

theorem once_take (i r b h) : OnceStep D (.inl ⟨.take i r b, h⟩) := by
  intro ω k B t v k' B' t' m m' st o g₀ nb
  have lt := steady_later.step _ _ _ _ _ _ _ g₀
  obtain ⟨t₁, t₂, nm, bd, g1, g, rfl⟩ := nhand_step g₀
  clear g₀
  have le := nhand_le m g
  have skip {a} (e : t = t₁) (g : Go D.u false (serveT (serve ω (whereOf D.zero k (.inl ⟨.take i r b, h⟩))) (pure (a, k)) B) t₁ ((v, k'), B') t₂) :
      Once D k' { t₂ with named := nm, bad := bd } B' := by
    obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g
    cases e'; subst e
    exact ((o.upto st nhand_firm_refl lt.toGrows le).flags _ _).once o st lt le.1 rfl o.echoes
  change Go D.u false (serveT _ (toParty k (k.signers i r) (Small b) (fun z => Small z.held) fun z => take D.zero i r z k b) B) t₁ _ t₂ at g
  unfold toParty at g
  simp only [probes] at g1
  rcases hz : k.signers i r with _ | z <;> rw [hz] at g g1
  · exact skip (go_pure.1 g1).2 g
  dsimp only at g
  unfold take at g
  rcases rd : read (takeBytes c.k) b with _ | ⟨⟨q, rid, shown, given⟩, fits⟩ <;> rw [rd] at g g1
  · split_ifs at g <;> exact skip (go_pure.1 g1).2 g
  dsimp only at g g1
  by_cases past : Small b ∧ Small z.held ∧ q.Rules (c.setting r 0) ∧ i ∈ q.S (c.setting r 0) ∧
      (read (shownBytes (g := q.groups.length) (k := c.k)) shown).isSome ∧ q.nonces.getD ((q.S (c.setting r 0)).idxOf i) [] ∈ z.live
  swap
  · rw [if_neg past] at g1
    have e := (go_pure.1 g1).2
    by_cases h1 : Small b
    swap; · rw [if_pos h1] at g; exact skip e g
    rw [if_neg (not_not.2 h1)] at g
    by_cases h2 : Small z.held
    swap; · rw [if_neg h2] at g; exact skip e g
    rw [if_pos h2] at g
    by_cases h3 : q.Rules (c.setting r 0) ∧ i ∈ q.S (c.setting r 0)
    swap; · rw [if_pos h3] at g; exact skip e g
    rw [if_neg (not_not.2 h3)] at g
    rcases sh : read (shownBytes (g := q.groups.length) (k := c.k)) shown with _ | lane <;> rw [sh] at g
    · exact skip e g
    dsimp only at g
    rw [if_pos fun h4 => past ⟨h1, h2, h3.1, h3.2, by rw [sh]; rfl, h4⟩] at g
    exact skip e g
  rw [if_pos past] at g1
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := past
  obtain ⟨lane, sh⟩ := Option.isSome_iff_exists.1 p5
  rw [if_neg (not_not.2 p1), if_pos p2, if_neg (not_not.2 ⟨p3, p4⟩), sh] at g
  dsimp only at g
  rw [if_neg (not_not.2 p6)] at g
  obtain ⟨⟨l, k₁⟩, B₁, t₃, g2, g⟩ := serves_bind.1 g
  obtain ⟨rfl, rfl, rfl, rfl⟩ := nhand_hashed g2
  dsimp only at g
  have hi := ntake_honest m hz
  obtain ⟨-, -, ⟨nd, gv⟩, -⟩ := (m.good _ (.refl _)).signers.ok i r z hz
  have rd' : Spot.dig (label "label", [ofFn (dig r), rid, q.bytes, shown]) ∈ t₂.read :=
    (steady_grows.serve (steady_grows.serve' (steady_grows.whereOf _ _ _) ω) _ _ _ _ _ g).read.subset List.mem_cons_self
  -- the notes at the end
  have fin (z' : Holder c) (e1 : z'.live = z.live.erase (q.nonces.getD ((q.S (c.setting r 0)).idxOf i) []))
      (e2 : k'.signers = update k.signers i (update (k.signers i) r (some z'))) (e3 : k'.procs = k.procs) (e4 : k'.echoes = k.echoes) (e5 : k'.asked = k.asked)
      (rest : Struck k' [ofFn (dig r), rid, q.bytes, shown] i r → ∀ t₄, Upto D k' { t₂ with named := nm, bad := bd } B' t₄ →
        t₄ = t₁.used D.u (.dig (label "label", [ofFn (dig r), rid, q.bytes, shown])) → Upto D k' { t₂ with named := nm, bad := bd } B' t₂) :
      Once D k' { t₂ with named := nm, bad := bd } B' := by
    have at' : k'.signers i r = some z' := by rw [e2, update_self, update_self]
    have sk : Struck k' [ofFn (dig r), rid, q.bytes, shown] i r := by
      obtain ⟨n, hn, -⟩ := gv _ p6
      refine ⟨q, rid, shown, fits.1, rfl, ⟨n, st.lists.2.2.2.2.subset hn⟩, fun y hy s => ?_⟩
      obtain rfl : z' = y := Option.some.inj (at'.symm.trans hy)
      exact (nd.mem_erase_iff.1 (e1 ▸ s)).1 rfl
    have firm : Firm k t k' := by
      refine nhand_firm (fun n e he => ⟨e, e3 ▸ he, rfl, rfl, rfl, rfl⟩) (fun i' r' y hy => ?_) e4 e5
      by_cases c1 : i' = i
      · subst c1
        by_cases c2 : r' = r
        · subst c2
          obtain rfl : z' = y := Option.some.inj (at'.symm.trans hy)
          exact ⟨z, hz, e1 ▸ List.erase_subset⟩
        · rw [e2, update_self, update_of_ne c2] at hy; exact ⟨y, hy, fun _ h => h⟩
      · rw [e2, update_of_ne c1] at hy; exact ⟨y, hy, fun _ h => h⟩
    have u0 := o.upto st firm lt.toGrows le
    have u1 : Upto D k' { t₂ with named := nm, bad := bd } B' t₁ := by
      split at g1
      swap; · exact (go_pure.1 g1).2 ▸ u0
      rename_i a₀ f
      obtain ⟨ha, lack⟩ := @of_decide_eq_true _ (_) (List.find?_some (a := a₀) f)
      obtain ⟨l, t₅, g3, g1⟩ := go_bind.1 g1
      obtain ⟨rfl, rfl⟩ := go_use.1 g3
      obtain ⟨_, t₆, g4, g1⟩ := go_bind.1 g1
      have un := ntake_unread m m' hz fits.1 p6 rd' o lt.toGrows lack
      obtain ⟨u2, un2⟩ := ntake_mapM (fun x => Upto D k' { t₂ with named := nm, bad := bd } B' x ∧ Spot.hid r (macAt zeroKey a₀ i
          (D.u (.dig (label "label", [ofFn (dig r), rid, q.bytes, shown])))) ∉ x.read) (fun a ha' x y x' ⟨u, n⟩ gg => by
        have ne : a ≠ a₀ := (p3.facts.2.2.2.2.2.mem_erase_iff.1 ha').1
        by_cases hc : a ∈ c.Ch
        · rw [decide_eq_false (not_not.2 hc)] at gg
          obtain ⟨_, gg, -⟩ := go_map.1 gg
          obtain ⟨-, rfl⟩ := go_use.1 gg
          exact ⟨u.usedPub nofun nofun, fun s => n ((List.mem_cons.1 s).resolve_left nofun)⟩
        · rw [decide_eq_true hc, hand_zero (x := .inr i) (y := .inl a) hi hc] at gg
          obtain ⟨_, gg, -⟩ := go_map.1 gg
          obtain ⟨-, rfl⟩ := go_use.1 gg
          exact ⟨u.usedHid m' ⟨(shaped_hand (g := 0) hc hi).2, rfl⟩ (ntake_used rd' sk a),
            fun s => n ((List.mem_cons.1 s).resolve_left fun e => ne (ntake_mac (Spot.hid.inj e).2).1.symm)⟩)
        ⟨u0.usedPub (s := .dig _) nofun nofun, fun s => un ((List.mem_cons.1 s).resolve_left nofun)⟩ g4
      unfold Go probe at g1
      erw [if_neg un2] at g1
      obtain ⟨_, t₇, g5, g1⟩ := go_bind.1 g1
      obtain ⟨-, rfl⟩ := go_use.1 g5
      obtain rfl := go_flag.1 g1
      exact (u2.usedHid m' ⟨(shaped_hand (g := 0) ha hi).2, rfl⟩ (ntake_used rd' sk a₀)).flags _ _
    exact ((rest sk _ (u1.usedPub (s := .dig _) nofun nofun) rfl).flags _ _).once o st lt le.1 e5 (e4 ▸ o.echoes)
  split at g
  · obtain ⟨_, B₂, t₄, g3, g⟩ := serves_bind.1 g
    obtain rfl := ntake_accept g3
    obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact fin _ rfl rfl rfl rfl rfl fun _ _ u e => e ▸ u
  obtain ⟨T, B₂, t₄, g3, g⟩ := serves_bind.1 g
  have mid (sk : Struck k' [ofFn (dig r), rid, q.bytes, shown] i r) (t₅) (u : Upto D k' { t₂ with named := nm, bad := bd } B' t₅)
      (e : t₅ = t₁.used D.u (.dig (label "label", [ofFn (dig r), rid, q.bytes, shown]))) : Upto D k' { t₂ with named := nm, bad := bd } B' t₄ := by
    subst e
    refine (u.fetch m' (fun y hy => ?_) g3).1
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨g, -, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact .inl ⟨_, rfl, nhand_cut⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
      by_cases hc : a ∈ c.Ch
      · exact .inr (.inl ⟨_, by rw [decide_eq_false (not_not.2 hc)]; rfl⟩)
      · rw [hand_zero (x := .inr i) (y := .inl a) hi hc, decide_eq_true hc]
        exact .inr (.inr ⟨_, rfl, ⟨(shaped_hand (g := 0) hc hi).2, rfl⟩, ntake_used rd' sk a⟩)
  split_ifs at g
  all_goals
    obtain ⟨_, B₃, t₅, g4, g5⟩ := serves_bind.1 g
    obtain rfl := ntake_accept g4
    obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g5
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact fin _ rfl rfl rfl rfl rfl mid
end Refine.GyreHelpedBatch.Play.Hashed
