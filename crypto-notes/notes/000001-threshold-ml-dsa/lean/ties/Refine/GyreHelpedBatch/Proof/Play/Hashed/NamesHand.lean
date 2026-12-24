import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesFrame
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeHandMove
/-! # Each spot is used once: a hand-off -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

variable {t₁ t₂ : Trace c}
theorem nhand_step {key q v τ} (g : Go D.u τ (step ω key q (k, B)) t (v, k', B') t') : ∃ t₁ t₂ nm bd, Go D.u τ (probes key k q) t () t₁ ∧
    Go D.u τ (served ω key k q B) t₁ ((v, k'), B') t₂ ∧ t' = { t₂ with named := nm, bad := bd } := by
  obtain ⟨_, t₁, g1, g⟩ := go_bind.1 g
  obtain ⟨y, t₂, g2, g⟩ := go_bind.1 g
  obtain ⟨_, t₃, g3, g⟩ := go_bind.1 g
  obtain ⟨_, t₄, g4, g⟩ := go_bind.1 g
  obtain ⟨e, rfl⟩ := go_pure.1 g
  obtain rfl := go_flag.1 g4
  obtain rfl := go_note.1 g3
  cases e
  exact ⟨t₁, t₂, _, _, g1, g2, rfl⟩
theorem nhand_le (m : Mirror D ω k t B) {key q v τ} (g : Go D.u τ (served ω key k (.inl q) B) t₁ ((v, k'), B') t₂) : B.Le B' :=
  (serves_keep (fun B₁ _ => Solid ω B₁ ∧ B.Le B₁) (fun x B₁ _ _ _ _ i g => by
    rcases x with mv | x
    · obtain ⟨a, b⟩ := i.1.back g
      obtain ⟨c1, c2, -⟩ := back_under g
      exact ⟨a, i.2.1.trans c1, i.2.2.1.trans c2, i.2.2.2.trans b⟩
    · obtain ⟨_, -, e⟩ := go_map.1 g; cases e; exact i) ⟨m.solid, .refl _, .refl _, .refl _⟩ g).2
/-- The notes keep their signers, echoes and streams read, and each helper its stage. -/
theorem nhand_firm (e1 : ∀ n, ∀ e ∈ k.procs n, ∃ e' ∈ k'.procs n, e'.j = e.j ∧ e'.r = e.r ∧ e'.given = e.given ∧ e'.y = e.y)
    (e2 : ∀ i r, ∀ z' ∈ k'.signers i r, ∃ z ∈ k.signers i r, z'.live ⊆ z.live) (e3 : k'.echoes = k.echoes) (e4 : k'.asked = k.asked) : Firm k t k' := by
  refine ⟨fun n e he st => ?_, fun n e he => ?_, fun s i r m _ no z' hz hs => ?_, e3 ▸ fun _ h => h, e4 ▸ fun _ h => h, fun x hx => .inl (e4 ▸ hx)⟩
  · obtain ⟨e', a, b, -, -, d⟩ := e1 n e he; exact ⟨e', a, b, d ▸ st⟩
  · obtain ⟨e', a, b1, b2, b3, -⟩ := e1 n e he; exact ⟨e', a, by rw [nonceSpot, nonceSpot, b1, b2, b3]⟩
  · obtain ⟨z, a, b⟩ := e2 i r z' hz; exact no z a (b hs)
theorem nhand_firm_refl : Firm k t k := nhand_firm (fun _ e h => ⟨e, h, rfl, rfl, rfl, rfl⟩) (fun _ _ z h => ⟨z, h, fun _ h => h⟩) rfl rfl
theorem nhand_hashed {w z d k₁ k₂ B₁ B₂ τ} (g : Go D.u τ (serveT (serve ω w) (hashed k₁ z) B₁) t₁ ((d, k₂), B₂) t₂) :
    d = D.u (.dig z) ∧ k₂ = { k₁ with seen := (z, d) :: k₁.seen } ∧ B₂ = B₁ ∧ t₂ = t₁.used D.u (.dig z) := by
  obtain ⟨v, B₃, t₃, g1, g2⟩ := serves_bind.1 g
  obtain ⟨rfl, g3⟩ := serves_own.1 g1
  obtain ⟨rfl, rfl⟩ := (go_use (s := .dig z)).1 g3
  obtain ⟨e, rfl, rfl⟩ := serves_pure.1 g2
  cases e
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem nhand_group {y S} (f : Formed D k y S) {g} (h : g ∈ y.2.req.groups) : ((g : ℕ) : Fq).val = g := by
  obtain ⟨q, _, _, -, -, -, -, -, -, e, -⟩ := f
  rw [e] at h
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
  rw [ZMod.natCast_zmod_val]
/-- Two hand-offs with one label in bytes are one. -/
theorem nhand_label (m : Mirror D ω k t B) {y y'} (h : y ∈ k.labels) (h' : y' ∈ k.labels) (e : ofFn (labelAt D y) = ofFn (labelAt D y')) : y = y' := by
  have L := (m.good _ (.refl _)).labels
  exact List.inj_on_of_nodup_map L.nodup h h' (Prod.mk.inj (m.numbered.apart.dig_inj (L.formed y h).2 (L.formed y' h').2 e)).2
theorem nhand_mask {a a' : Fin c.M} {j j' : Fin c.N} {l l' : Dig} {g g' : Fq} (e : (maskAt zeroKey a j l g).inp = (maskAt zeroKey a' j' l' g').inp) :
    a = a' ∧ j = j' ∧ ofFn l = ofFn l' ∧ g.val = g'.val := by
  simp only [maskAt, Point.inp, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at e
  exact ⟨Fin.ext (le4_inj (helper_lt _) (helper_lt _) e.1), Fin.ext (le4_inj (Play.holder_lt _) (Play.holder_lt _) e.2.1), e.2.2.1,
    le4_inj (value_lt _) (value_lt _) e.2.2.2⟩
theorem nhand_asks {s : Rec c} {n rq named} : AsksOnly (fun z => ∃ lab g a j, z = .stream lab g a j ∧ j ∈ lab.req.signers ∧ j ∉ c.Cs)
    (answer H GyreHelped.expand slots ω (.handoff n rq named) s : Host c _) := by
  simp only [answer, answerWith]
  split
  swap; · trivial
  split
  swap; · trivial
  split
  swap; · trivial
  split_ifs
  swap; · trivial
  refine AsksOnly.bind (hand_mapM fun g _ => ?_) fun _ => trivial
  refine AsksOnly.bind (hand_each fun j => ?_) fun _ => trivial
  split_ifs with hs hc
  exacts [trivial, ⟨⟨_, g, _, j, rfl, hs, hc⟩, fun _ => trivial⟩, trivial]
theorem nhand_honest (m : Mirror D ω k t B) {n e} (he : k.procs n = some e) : e.j ∉ c.Ch := by
  have G := m.good _ (.refl _)
  obtain ⟨x, o, h1, -, h3, -⟩ := G.procs.ok n e he
  obtain ⟨j, e1, good, -⟩ := (Reached.basic G.reach).batches n x h1
  exact Sum.inl.inj (h3.1.symm.trans e1) ▸ good

/-- The masks of a hand-off are taken once. -/
theorem nhand_masks (m : Mirror D ω k t B) (m' : Mirror D ω k' t' B') (o : Once D k t B) (st : Stable k k') {x : Spoken c} {a : Fin c.M} (ha : a ∉ c.Ch)
    (sp : k'.spoken = (a, x) :: k.spoken) {w : Where c} (w1 : w.labelIn = some <$> use (.dig (label "label", x.1))) (w3 : w.run = some x.2.rid.run)
    {α : Type} {P : Host c α} (al : AsksOnly (fun z => ∃ lab g a j, z = .stream lab g a j ∧ j ∈ lab.req.signers ∧ j ∉ c.Cs) P) {v}
    (fr : t₁.fresh = t.fresh) (up : Upto D k' t' B' t₁) (g : Go D.u false (serveT (cached w) P B.T) t₁ (v, B'.T) t₂) : Upto D k' t' B' t₂ := by
  have L := (m.good _ (.refl _)).labels
  have L' := (m'.good _ (.refl _)).labels
  have hx : x ∈ k'.labels := (L'.spoken a x (sp ▸ List.mem_cons_self)).1
  obtain ⟨S, fx⟩ := (L'.formed x hx).1
  let spot (g : ℕ) (j : Fin c.N) : Spot c := .hid x.2.rid.run (.val (maskAt zeroKey a j (labelAt D x) g).inp)
  refine (cached_keep (fun T₁ t₁ => T₁.Le B'.T → Upto D k' t' B' t₁ ∧ B.T.Le T₁ ∧
    ∀ g ∈ x.2.req.groups, ∀ j, spot g j ∈ t₁.fresh → (T₁ (.stream x.2 g a j)).isSome) ?_ al (fun _ => ⟨up, .refl _, fun g hg j hs => ?_⟩) g (.refl _)).1
  · rintro _ T₁ t₃ y t₄ ⟨lab, g, b, j, rfl, hj, hc⟩ no i go le
    have le₁ : T₁.Le (update T₁ (.stream lab g b j) (some y)) := fun z v hz => by
      by_cases e : z = .stream lab g b j
      · subst e; rw [no] at hz; cases hz
      · rwa [update_of_ne e]
    obtain ⟨u, l0, old⟩ := i (le₁.trans le)
    have full : (B'.T (.stream lab g b j)).isSome := by rw [le _ _ (update_self ..)]; rfl
    obtain ⟨z, hz, rfl, hg⟩ := L'.streams lab g b j full
    obtain ⟨rfl, rfl⟩ : b = a ∧ z = x := by
      rcases List.mem_cons.1 (sp ▸ hz) with e | e
      · exact Prod.mk.inj e
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((L.spoken b z e).2.2 g hg j hj hc)
        rw [l0 _ _ hv] at no; cases no
    simp only [Where.raw, w1, w3] at go
    obtain ⟨l, t₅, g1, g2⟩ := go_bind.1 go
    obtain ⟨l', g0, rfl⟩ := (go_map (p := use (.dig (label "label", z.1)))).1 g1
    obtain ⟨rfl, rfl⟩ := go_use.1 g0
    obtain ⟨_, g3, -⟩ := go_map.1 g2
    obtain rfl := (go_fresh.1 g3).2
    refine ⟨(u.usedPub (s := .dig _) nofun nofun).takenHid m' ⟨(shaped_hand ha hc).1, rfl⟩ (fun h => ?_)
      (.inr (.inl ⟨z, hx, g, hg, b, j, rfl, rfl, full⟩)), l0.trans le₁, fun g' hg' j' hs => ?_⟩
    · have := old g hg j h
      rw [no] at this; cases this
    · rcases List.mem_cons.1 hs with e | hs
      · obtain ⟨-, rfl, -, e⟩ := nhand_mask (Point.val.inj (Spot.hid.inj e).2)
        rw [nhand_group fx hg', nhand_group fx hg] at e
        subst e; rw [update_self]; rfl
      · exact le₁.isSome (old g' hg' j' hs)
  · rcases o.fresh _ (fr ▸ hs) with ⟨_, _, _, -, -, e, -⟩ | ⟨y, hy, g', hg', b, j', -, e, full⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, _, _, e⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, e⟩
    · exact absurd (congrArg Prod.fst e) (show label "hand-off" ≠ label "deal" by decide)
    · obtain ⟨rfl, rfl, e1, e2⟩ := nhand_mask e
      obtain rfl := nhand_label m' hx (st.lists.1.subset hy) e1
      rw [nhand_group fx hg, nhand_group fx hg'] at e2
      exact e2 ▸ full
    · exact absurd (congrArg Prod.fst e) (show label "hand-off" ≠ label "pad" by decide)
    · exact absurd (congrArg Prod.fst e) (show label "hand-off" ≠ label "draw" by decide)
theorem nhand_cut {s a j l g} : cut (maskAt s a j l g).inp = 0 := by
  unfold cut maskAt Point.inp; rw [if_neg (by dsimp only; decide), if_neg (by dsimp only; decide)]

theorem once_handOff (n b h) : OnceStep D (.inl ⟨.handOff n b, h⟩) := by
  intro ω k B t v k' B' t' m m' st o g nb
  have lt := steady_later.step _ _ _ _ _ _ _ g
  obtain ⟨t₁, t₂, nm, bd, g1, g, rfl⟩ := nhand_step g
  obtain ⟨-, rfl⟩ := go_pure.1 g1
  have le := nhand_le m g
  have skip {a} (g : Go D.u false (serveT (serve ω (whereOf D.zero k (.inl ⟨.handOff n b, h⟩))) (pure (a, k)) B) t ((v, k'), B') t₂) :
      Once D k' { t₂ with named := nm, bad := bd } B' := by
    obtain ⟨e, rfl, rfl⟩ := serves_pure.1 g
    cases e
    exact ((o.upto st nhand_firm_refl lt.toGrows le).flags _ _).once o st lt le.1 rfl o.echoes
  change Go D.u false (serveT _ (toParty k (k.procs n) (Small b) (fun _ => True) fun e => handOff D.zero n e k b) B) t _ t₂ at g
  unfold toParty at g
  rcases he : k.procs n with _ | e <;> rw [he] at g
  · exact skip g
  dsimp only at g
  split_ifs at g
  swap; · exact skip g
  unfold handOff at g
  dsimp only at g
  split at g
  · exact skip g
  swap; · exact skip g
  rename_i outs q hs bl hq
  split_ifs at g with t1
  swap; · exact skip g
  have hi : handInput D.zero e q = [ofFn (dig e.r), e.y.rid, q.bytes, (q.groups.filterMap fun g => if h : g.val < e.t.val then some (outs ⟨_, h⟩) else none).flatMap
      fun z => (readyOf z).shown] := by unfold handInput; rw [bl]
  rw [← hi] at g
  obtain ⟨⟨l, k₁⟩, B₁, t₃, g1, g⟩ := serves_bind.1 g
  obtain ⟨rfl, rfl, rfl, rfl⟩ := nhand_hashed g1
  dsimp only at g
  generalize hx : (List.find? _ k.labels).getD _ = x at g
  have x1 : x.1 = handInput D.zero e q := by
    subst hx
    generalize f : List.find? _ k.labels = o
    rcases o with _ | y
    · rfl
    · exact @of_decide_eq_true _ (_) (List.find?_some (a := y) f)
  obtain ⟨T, B₂, t₄, g2, g⟩ := serves_bind.1 g
  obtain ⟨out, B₃, t₅, g3, g⟩ := serves_bind.1 g
  obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g
  have firm : Firm k t k' := by
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    refine nhand_firm (fun n' e₀ h' => ?_) (fun _ _ z h => ⟨z, h, fun _ h => h⟩) rfl rfl
    by_cases c : n' = n
    · subst c
      have := Option.some.inj (h'.symm.trans he)
      exact ⟨_, update_self .., by rw [this], by rw [this], by rw [this], by rw [this]⟩
    · exact ⟨e₀, (update_of_ne c _ _).trans h', rfl, rfl, rfl, rfl⟩
  obtain ⟨-, rfl⟩ := Prod.mk.inj e'
  have hj := nhand_honest m he
  have L' := (m'.good _ (.refl _)).labels
  have hx' := (L'.spoken e.j x List.mem_cons_self).1
  obtain ⟨S, q', rid, lane, -, -, f3, -⟩ := (L'.formed x hx').1
  have run : x.2.rid.run = e.r := by
    rw [x1, hi] at f3
    exact Fin.ext (dig_inj (run_lt _) (run_lt _) (List.cons.inj f3).1.symm)
  have u1 := (o.upto st firm lt.toGrows le).usedPub (s := .dig (label "label", handInput D.zero e q)) nofun nofun
  obtain ⟨u2, rfl, fr⟩ := u1.fetch m' (fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨g, -, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact .inl ⟨_, rfl, nhand_cut⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      by_cases hc : j ∈ c.Cs
      · exact .inr (.inl ⟨_, by rw [decide_eq_false (not_not.2 hc)]; rfl⟩)
      · rw [hand_zero (x := .inl e.j) (y := .inr j) hj hc, decide_eq_true hc]
        exact .inr (.inr ⟨_, rfl, ⟨(shaped_hand (g := 0) hj hc).2, rfl⟩, .inr (.inr (.inr ⟨handInput D.zero e q, e.j, j, x1 ▸ (L'.formed x hx').2,
          by rw [hi]; rfl, rfl, .inl ⟨x, List.mem_cons_self, x1⟩⟩))⟩)) g2
  obtain ⟨-, g3⟩ := (go_back rfl rfl).1 (serves_play.1 g3)
  have u3 := nhand_masks m m' o st hj rfl (by simp only [whereOf, he, hq]; exact congrArg (fun z => (some <$> use (.dig (label "label", z)) : Traced c (Option Dig))) x1.symm) (by simp only [whereOf, he, hq, run]) nhand_asks fr u2 g3
  exact (u3.flags _ _).once o st lt le.1 rfl o.echoes
end Refine.GyreHelpedBatch.Play.Hashed
