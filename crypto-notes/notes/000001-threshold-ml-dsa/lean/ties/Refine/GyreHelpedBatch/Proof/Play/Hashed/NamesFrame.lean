import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesChain
/-! # Each spot is used once: frames -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

/-- What a request must not undo: failed helpers stay so, struck nonces stay out, and an input of `G` that the model took is not read alone. -/
structure Firm (k : Notes c) (t : Trace c) (k' : Notes c) : Prop where
  failed : ∀ n, ∀ e ∈ k.procs n, e.y.stage = .failed → ∃ e' ∈ k'.procs n, e'.j = e.j ∧ e'.y.stage = .failed
  ids : ∀ n, ∀ e ∈ k.procs n, ∃ e' ∈ k'.procs n, nonceSpot e' = nonceSpot e
  struck : ∀ s i r m, (s, i, r, m) ∈ k.given → (∀ z ∈ k.signers i r, s ∉ z.live) → ∀ z ∈ k'.signers i r, s ∉ z.live
  echoes : k.echoes ⊆ k'.echoes
  asked : k.asked ⊆ k'.asked ∧ ∀ x ∈ k'.asked, x ∈ k.asked ∨ Spot.front x ∉ t.fresh
/-- The model's side grows. -/
def Back.Le (B B' : Back c) : Prop := B.T.Le B'.T ∧ B.C.Le B'.C ∧ Extends B.s B'.s
theorem Chained.mono {n msg l} (h : Chained D t n msg l) (g : t.read ⊆ t'.read) : Chained D t' n msg l := by
  induction l with
  | nil => exact g h
  | cons x l ih => exact ⟨ih h.1, g h.2⟩
theorem isSome_le {x} (le : T.Le T') (h : (T x).isSome) : (T' x).isSome := le.isSome h
theorem Took.mono {s} (h : Took D k t B s) (hs : s ∈ t.fresh) (st : Stable k k') (f : Firm k t k') (g : Grows t t') (le : B.Le B') : Took D k' t' B' s := by
  rcases s with _ | _ | x | _ | ⟨r, _ | _ | z⟩ <;> try exact h.elim
  · rcases h with ⟨ρ, V, tag, h1, h2⟩ | ⟨y, n, S, h1, h2, ⟨l, h3, h4, h5⟩, h6, h7⟩
    · exact .inl ⟨ρ, V, tag, h1.mono st le.1, isSome_le le.1 h2⟩
    · exact .inr ⟨y, n, S, h1.mono st, Notes.attempt_mono st h2, ⟨l, h3, h4.mono g.read.subset, h5⟩, isSome_le le.1 h6,
        fun m => (f.asked.2 x m).elim h7 fun a => a hs⟩
  · rcases h with ⟨ρ, rid, x, h1, h2, h3, h4⟩ | ⟨y, hy, gr, hg, a, j, h1, h2, h3⟩ | ⟨x, a, n, S, msg, l, h1, h2, h3, h4, h5, h6⟩ |
      ⟨a, n, S, msg, l, j, h1, h2, h3, h4, h5⟩
    · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h4
      exact .inl ⟨ρ, rid, x, h1.mono st, h2, h3, by rw [le.2.1 _ _ _ _ _ _ e]; rfl⟩
    · exact .inr (.inl ⟨y, st.lists.1.subset hy, gr, hg, a, j, h1, h2, isSome_le le.1 h3⟩)
    · exact .inr (.inr (.inl ⟨x, a, n, S, msg, l, h1.mono st, h2.mono g.read.subset, h3, h4, isSome_le le.1 h5, h6⟩))
    · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h4
      exact .inr (.inr (.inr ⟨a, n, S, msg, l, j, h1.mono st, h2.mono g.read.subset, h3, by rw [le.2.2.v3 _ _ _ e]; rfl, h5⟩))
theorem Used.mono {r z} (h : Used D k t T r z) (st : Stable k k') (f : Firm k t k') (g : Grows t t') (le : T.Le T') : Used D k' t' T' r z := by
  rcases h with ⟨n, e, he, h⟩ | ⟨s, i, m, n, h1, h2⟩ | ⟨ρ, rid, σ, d, a, j, h1, h2, h3, h4⟩ | ⟨input, a, i, h1, h2, h3, h4⟩
  · obtain ⟨e', he', q⟩ := f.ids n e he; exact .inl ⟨n, e', he', h.trans q.symm⟩
  · exact .inr (.inl ⟨s, i, m, n, st.lists.2.2.2.2.subset h1, h2⟩)
  · refine .inr (.inr (.inl ⟨ρ, rid, σ, d, a, j, h1.mono st, h2, h3, h4.imp (fun ⟨V, a1, a2⟩ => ⟨V, a1.mono st le, f.echoes a2⟩) ?_⟩))
    rintro ⟨e, he, a1, a2⟩
    obtain ⟨e', he', b1, b2⟩ := f.failed _ e he a2
    exact ⟨e', he', b1.trans a1, b2⟩
  · refine .inr (.inr (.inr ⟨input, a, i, g.read.subset h1, h2, h3, h4.imp (fun ⟨y, a1, a2⟩ => ⟨y, st.lists.2.1 a1, a2⟩) ?_⟩))
    rintro ⟨q, rid, shown, a1, a2, ⟨m, a3⟩, a4⟩
    exact ⟨q, rid, shown, a1, a2, ⟨m, st.lists.2.2.2.2.subset a3⟩, f.struck _ _ _ m a3 a4⟩
theorem three_one {x y : List Fq} (h : three x = three y) : x = y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons b y => have := congrArg List.length h; simp [three, le] at this
  | cons a x ih => cases y with
    | nil => have := congrArg List.length h; simp [three, le] at this
    | cons b y =>
      obtain ⟨e1, e2⟩ := List.append_inj (show le 3 a.val ++ three x = le 3 b.val ++ three y from h) (by simp [le])
      rw [ih e2, ZMod.val_injective _ (le_inj (a.val_lt.trans (by decide)) (b.val_lt.trans (by decide)) e1)]
/-- Equal digests at the end of two chains come from one attempt, message and list of replies. -/
theorem Chained.unique (a : Apart D.u t) {n msg l n' msg' l'} (h : Chained D t n msg l) (h' : Chained D t n' msg' l')
    (e : linkOf D n msg l = linkOf D n' msg' l') : n = n' ∧ msg = msg' ∧ l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil =>
      have := a.dig_inj h h' e
      simp only [firstInp, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at this
      obtain ⟨e1, e2, e3, e4⟩ := this
      exact ⟨Prod.ext (List.ofFn_injective e1) (Prod.ext (Fin.ext (le_inj n.2.1.2 n'.2.1.2 e2)) (Fin.ext (le_inj n.2.2.2 n'.2.2.2 e3))), e4, rfl⟩
    | cons x l' => exact absurd (congrArg Prod.fst (a.dig_inj h h'.2 e)) (show label "attempt" ≠ label "reply" by decide)
  | cons x l ih => cases l' with
    | nil => exact absurd (congrArg Prod.fst (a.dig_inj h.2 h' e)) (show label "reply" ≠ label "attempt" by decide)
    | cons x' l' =>
      have := a.dig_inj h.2 h'.2 e
      simp only [nextInp, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at this
      obtain ⟨e1, e2, e3⟩ := ih h.1 h'.1 this.1
      exact ⟨e1, e2, by rw [e3, three_one this.2]⟩
theorem Mirror.said (m : Mirror D ω k t B) : Labels D k B.s B.T t := (m.good _ (.refl _)).labels
/-- Hand-offs with one label are one. -/
theorem Mirror.label_one (m : Mirror D ω k t B) {y y'} (h : y ∈ k.labels) (h' : y' ∈ k.labels) (e : labelAt D y = labelAt D y') : y = y' :=
  List.inj_on_of_nodup_map m.said.nodup h h'
    (Prod.mk.inj (m.numbered.apart.dig_inj (m.said.formed y h).2 (m.said.formed y' h').2 (congrArg ofFn e))).2
theorem Formed.group_lt {y S} (h : Formed D k y S) {g} (hg : g ∈ y.2.req.groups) : g < q := by
  obtain ⟨r, _, _, -, -, -, -, -, -, e, -⟩ := h
  rw [e] at hg
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 (show g ∈ r.groups.map (·.val) from hg)
  exact x.val_lt
/-- One name in bytes stands for one attempt. -/
theorem NameOf.back (m : Mirror D ω k t B) {a a' n S S'} (h : NameOf D k a n S) (h' : NameOf D k a' n S') : a = a' := by
  obtain ⟨y, h1, h2, h3, rfl, h5⟩ := h
  obtain ⟨y', g1, g2, g3, g4, g5⟩ := h'
  simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at g4
  obtain rfl := m.label_one h1.1 g1.1 g4.1
  have l1 := h2.group_lt (h3 ▸ h5)
  have l2 := g2.group_lt (g3 ▸ g5)
  have k1 := a.2.2.2; have k2 := a'.2.2.2
  have kk : c.p.κ ≤ 128 := by have := c.valid.2.1; have := c.valid.2.2.1; show c.k ≤ 128; omega
  have qq : q < 256 ^ 4 := by decide
  refine Prod.ext (h3.symm.trans g3) (Prod.ext ?_ (Fin.ext ?_))
  · have := g4.2.1; rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · have := g4.2.2; rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
/-- The trace `t₁` on the way to `t'`: no spot was used twice, and each used spot has its reason in the state at the end. -/
structure Upto (D : Lot c) (k' : Notes c) (t' : Trace c) (B' : Back c) (t₁ : Trace c) : Prop where
  clean : ¬ t₁.twice
  fresh : ∀ s ∈ t₁.fresh, Took D k' t' B' s
  read : ∀ r z, Spot.hid r z ∈ t₁.read → Used D k' t' B'.T r z
  fronts : ∀ x, Spot.front x ∈ t₁.read → cut x = 0 ∨ x ∈ k'.asked
variable {t₁ : Trace c}
theorem Once.upto (h : Once D k t B) (st : Stable k k') (f : Firm k t k') (g : Grows t t') (le : B.Le B') : Upto D k' t' B' t :=
  ⟨h.clean, fun s hs => (h.fresh s hs).mono hs st f g le, fun r z hz => (h.read r z hz).mono st f g le.1,
    fun x hx => (h.fronts x hx).imp_right fun m => f.asked.1 m⟩
/-- At the end of a request that reads no new stream alone and logs only honest echoes. -/
theorem Upto.once (h : Upto D k' t' B' t') (o : Once D k t B) (st : Stable k k') (l : Later D.u t t') (le : B.T.Le B'.T) (e : k'.asked = k.asked)
    (ec : ∀ a ρ V, (a, ρ, V) ∈ k'.echoes → a ∉ c.Ch) : Once D k' t' B' :=
  ⟨h.clean, h.fresh, h.read, h.fronts, fun x hx => let ⟨a, b⟩ := o.asked x (e ▸ hx); ⟨l.read.subset a, b.mono st l le⟩, ec⟩
/-- What in a hidden input names its run. -/
def RunOf (D : Lot c) (k : Notes c) (t : Trace c) (r : Run c.p) (z : Inp) : Prop :=
  ((z.1 = label "deal" ∨ z.1 = label "echo") ∧ ∃ ρ, RidIs D k ρ (z.2.getD 1 []) ∧ r = ρ.run) ∨
  ((z.1 = label "hand-off" ∨ z.1 = label "mac") ∧ ∃ input, Spot.dig (label "label", input) ∈ t.read ∧ input.head? = some (ofFn (dig r)) ∧
    z.2.getD 3 [] = ofFn (D.u (.dig (label "label", input)) : Dig)) ∨
  ((z.1 = label "pad" ∨ z.1 = label "draw") ∧ ∃ a n S msg l, NameOf D k a n S ∧ Chained D t n msg l ∧ r = a.1.rid.run ∧
    z.2.getD (if z.1 = label "pad" then 3 else 1) [] = linkOf D n msg l) ∨
  (z.1 = label "nonce" ∧ ∃ n, ∃ e ∈ k.procs n, r = e.r ∧ z.2.getD 2 [] = ofFn (c.seed (.inl e.given.1))) ∨
  (z.1 = label "signer-nonce" ∧ ∃ s i m, (s, i, r, m) ∈ k.given ∧ z.2.getD 2 [] = ofFn (c.seed (.inr m)))
theorem runOf (m : Mirror D ω k' t' B') {r z} (h : Took D k' t' B' (.hid r z) ∨ Used D k' t' B'.T r z) : RunOf D k' t' r z.inp := by
  rcases h with h | h
  · rcases z with _ | _ | z <;> try exact h.elim
    rcases h with ⟨ρ, rid, x, h1, h2, rfl, -⟩ | ⟨y, hy, gr, -, a, j, h1, rfl, -⟩ | ⟨x, a, n, S, msg, l, h1, h2, -, h4, -, i, j, rfl⟩ |
      ⟨a, n, S, msg, l, j, h1, h2, h3, -, rfl⟩
    · exact .inl ⟨.inl rfl, ρ, h1, h2⟩
    · obtain ⟨⟨S, _, _, _, -, -, e, -⟩, rd⟩ := m.said.formed y hy
      exact .inr (.inl ⟨.inl rfl, y.1, rd, by rw [e, h1]; rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨.inl rfl, a, n, S, msg, l, h1, h2, h4, rfl⟩))
    · exact .inr (.inr (.inl ⟨.inr rfl, a, n, S, msg, l, h1, h2, h3, by erw [if_neg (show label "draw" ≠ label "pad" by decide)]; rfl⟩))
  · rcases h with ⟨n, e, he, h⟩ | ⟨s, i, mm, n, h1, h⟩ | ⟨ρ, rid, σ, d, a, j, h1, h2, rfl, -⟩ | ⟨input, a, i, h1, h2, rfl, -⟩
    · cases h; exact .inr (.inr (.inr (.inl ⟨rfl, n, e, he, rfl, rfl⟩)))
    · cases h; exact .inr (.inr (.inr (.inr ⟨rfl, s, i, mm, h1, rfl⟩)))
    · exact .inl ⟨.inr rfl, ρ, h1, h2⟩
    · exact .inr (.inl ⟨.inr rfl, input, h1, h2, rfl⟩)
/-- A hidden input belongs to one run. -/
theorem run_one (m : Mirror D ω k' t' B') {r r' z} (h : Took D k' t' B' (.hid r z) ∨ Used D k' t' B'.T r z)
    (h' : Took D k' t' B' (.hid r' z) ∨ Used D k' t' B'.T r' z) : r = r' := by
  have N := m.numbered
  rcases runOf m h with ⟨a, ρ, h1, rfl⟩ | ⟨a, i, h1, h2, h3⟩ | ⟨a, x, n, S, msg, l, h1, h2, rfl, h4⟩ | ⟨a, n, e, he, rfl, h2⟩ | ⟨a, s, i, mm, h1, h2⟩ <;>
    rcases runOf m h' with ⟨b, ρ', g1, rfl⟩ | ⟨b, i', g1, g2, g3⟩ | ⟨b, x', n', S', msg', l', g1, g2, rfl, g4⟩ | ⟨b, n', e', he', rfl, g2⟩ |
      ⟨b, s', i', mm', g1, g2⟩ <;>
    try (exfalso; revert b; (first | (rcases a with a | a <;> rw [a] <;> decide) | (rw [a]; decide)); done)
  · rw [rid_back N m.seen h1 g1]
  · obtain rfl := (Prod.mk.inj (N.apart.dig_inj h1 g1 (h3.symm.trans g3))).2
    exact Fin.ext (dig_inj (run_lt _) (run_lt _) (Option.some.inj (h2.symm.trans g2)))
  · obtain ⟨rfl, -⟩ := h2.unique N.apart g2 (h4.symm.trans g4)
    rw [h1.back m g1]
  · have lt (n e) (he : k'.procs n = some e) : e.given.1 = n ∧ n < 2 ^ 255 := by
      obtain ⟨-, a, b⟩ := N.procs n e he
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 b
      exact ⟨a, (N.made y.1 y.2 hy).1⟩
    obtain ⟨a1, a2⟩ := lt n e he
    obtain ⟨b1, b2⟩ := lt n' e' he'
    rw [a1] at h2; rw [b1] at g2
    obtain rfl := Sum.inl.inj (seed_inj (x := .inl n) (y := .inl n') a2 b2 (h2.symm.trans g2))
    rw [Option.some.inj (Eq.trans (Eq.symm he) he')]
  · obtain rfl := Sum.inr.inj (seed_inj (x := .inr mm) (y := .inr mm') (N.given _ _ _ _ h1).2.1 (N.given _ _ _ _ g1).2.1 (h2.symm.trans g2))
    exact congrArg (·.2.2.1) (num_one N h1 g1 (.inr rfl))
theorem Upto.placed (h : Upto D k' t' B' t₁) (m : Mirror D ω k' t' B') {r z} (sh : Shaped c z.inp ∧ z.inp.2.head? = some zeroKey)
    (why : Took D k' t' B' (.hid r z) ∨ Used D k' t' B'.T r z) : ¬ t₁.astray (.hid r z) := by
  rintro (a | ⟨r', ne, a⟩)
  · exact a sh
  · exact ne (run_one m ((List.mem_append.1 a).elim (fun a => .inr (h.read _ _ a)) fun a => .inl (h.fresh _ a)) why)
theorem Used.not_val {r z} : ¬ Used D k t T r (.val z) := by
  rintro (⟨_, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩) <;> cases e
/-- A read of a nonce or a MAC under a hidden key. -/
theorem Upto.usedHid (h : Upto D k' t' B' t₁) (m : Mirror D ω k' t' B') {r z} (sh : Shaped c z.inp ∧ z.inp.2.head? = some zeroKey)
    (why : Used D k' t' B'.T r z) : Upto D k' t' B' (t₁.used D.u (.hid r z)) := by
  refine ⟨?_, h.fresh, fun r' z' hz => ?_, fun x hx => h.fronts x ((List.mem_cons.1 hx).resolve_left nofun)⟩
  · rintro (a | a | a)
    · exact h.clean a
    · have := h.fresh _ a
      cases z with
      | val z => exact Used.not_val why
      | _ => exact this
    · exact h.placed m sh (.inr why) a
  · rcases List.mem_cons.1 hz with e | hz
    · cases e; exact why
    · exact h.read _ _ hz
/-- A read of the function: a digest, a MAC, the back of a stream, or a front that the model does not take. -/
theorem Upto.usedPub (h : Upto D k' t' B' t₁) {s} (pub : ∀ r z, s ≠ .hid r z) (fr : ∀ x, s = .front x → s ∉ t₁.fresh ∧ (cut x = 0 ∨ x ∈ k'.asked)) :
    Upto D k' t' B' (t₁.used D.u s) := by
  refine ⟨?_, h.fresh, fun r z hz => h.read _ _ ((List.mem_cons.1 hz).resolve_left (pub r z).symm), fun x hx => ?_⟩
  · rintro (a | a | a)
    · exact h.clean a
    · have := h.fresh _ a
      cases s with
      | front x => exact (fr x rfl).1 a
      | hid r z => exact pub r z rfl
      | _ => exact this
    · cases s with
      | hid r z => exact pub r z rfl
      | _ => exact a
  · rcases List.mem_cons.1 hx with e | hx
    exacts [(fr x e.symm).2, h.fronts x hx]
/-- A front that holds no value of the model was not taken. -/
theorem Upto.plain (h : Upto D k' t' B' t₁) {x} (e : cut x = 0) : Spot.front x ∉ t₁.fresh := fun a => by
  rcases h.fresh _ a with ⟨_, _, _, c, -⟩ | ⟨_, _, _, -, -, ⟨_, -, -, rfl⟩, -⟩
  · rw [c.cut] at e; cases e
  · revert e; unfold cut lockInp; rw [if_neg (by dsimp only; decide), if_pos rfl]; decide
theorem Upto.takenHid (h : Upto D k' t' B' t₁) (m : Mirror D ω k' t' B') {r z} (sh : Shaped c z ∧ z.2.head? = some zeroKey)
    (new : Spot.hid r (.val z) ∉ t₁.fresh) (why : Took D k' t' B' (.hid r (.val z))) : Upto D k' t' B' (t₁.taken (.hid r (.val z))) := by
  refine ⟨?_, fun s hs => (List.mem_cons.1 hs).elim (· ▸ why) (h.fresh s), h.read, h.fronts⟩
  rintro (a | a | a | a)
  exacts [h.clean a, new a, Used.not_val (h.read _ _ a), h.placed m (z := .val z) sh (.inl why) a]
theorem Upto.takenFront (h : Upto D k' t' B' t₁) {x} (new : Spot.front x ∉ t₁.fresh) (unread : Spot.front x ∉ t₁.read)
    (why : Took D k' t' B' (.front x)) : Upto D k' t' B' (t₁.taken (.front x)) := by
  refine ⟨?_, fun s hs => (List.mem_cons.1 hs).elim (· ▸ why) (h.fresh s), h.read, h.fronts⟩
  rintro (a | a | a | a)
  exacts [h.clean a, new a, unread a, a]
theorem Upto.flags (h : Upto D k' t' B' t₁) (nm bd) : Upto D k' t' B' { t₁ with named := nm, bad := bd } := ⟨h.clean, h.fresh, h.read, h.fronts⟩
/-- What `fetch` reads: streams with no value of the model, and MACs. -/
theorem Upto.fetch {w} (m : Mirror D ω k' t' B') {r l} (ok : ∀ x ∈ l, (∃ z, x = (.val z, false) ∧ cut z = 0) ∨ (∃ z, x = (.mac z, false)) ∨
    ∃ z, x = (.mac z, true) ∧ (Shaped c z ∧ z.2.head? = some zeroKey) ∧ Used D k' t' B'.T r (.mac z)) {B₁ B₂ v t₂}
    (h : Upto D k' t' B' t₁) (g : Go D.u false (serveT (serve ω w) (fetch r l) B₁) t₁ (v, B₂) t₂) :
    Upto D k' t' B' t₂ ∧ B₂ = B₁ ∧ t₂.fresh = t₁.fresh := by
  induction l generalizing t₁ v B₁ with
  | nil => obtain ⟨-, rfl, rfl⟩ := serves_pure.1 g; exact ⟨h, rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨z, o⟩ := x
    obtain ⟨a, B₃, t₃, g1, g2⟩ := serves_bind.1 g
    obtain ⟨_, g2, -⟩ := serves_map.1 g2
    have one : Upto D k' t' B' t₃ ∧ B₃ = B₁ ∧ t₃.fresh = t₁.fresh := by
      rcases ok _ List.mem_cons_self with ⟨y, e, cu⟩ | ⟨y, e⟩ | ⟨y, e, sh, why⟩ <;> cases e
      · obtain ⟨e, g1⟩ := serves_own.1 g1
        obtain ⟨_, _, g3, g4⟩ := go_bind.1 g1
        obtain ⟨_, g4, -⟩ := go_map.1 g4
        obtain ⟨-, rfl⟩ := go_use.1 g3
        obtain ⟨-, rfl⟩ := go_use.1 g4
        have h1 := h.usedPub (s := .back y) nofun nofun
        exact ⟨h1.usedPub nofun fun x e => by cases e; exact ⟨h1.plain cu, .inl cu⟩, e, rfl⟩
      · obtain ⟨e, g1⟩ := serves_own.1 g1
        obtain ⟨-, rfl⟩ := go_use.1 g1
        exact ⟨h.usedPub nofun nofun, e, rfl⟩
      · obtain ⟨e, g1⟩ := serves_own.1 g1
        obtain ⟨-, rfl⟩ := go_use.1 g1
        exact ⟨h.usedHid m sh why, e, rfl⟩
    obtain ⟨a1, a2, a3⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) one.1 g2
    exact ⟨a1, a2.trans one.2.1, a3.trans one.2.2⟩
theorem num_helper (a : Fin c.M) : number (le 4 a.val) = a := by rw [number_le, Nat.mod_eq_of_lt (by have := helper_lt a; omega)]
theorem num_holder (a : Fin c.N) : number (le 4 a.val) = a := by rw [number_le, Nat.mod_eq_of_lt (by have := holder_lt a; omega)]
/-- The inputs under hidden keys of honest parties have their shape. -/
theorem shaped_cell {rid} {x : Fin 2 × Fin 3 × Fin c.M × Fin c.M} (h : x.2.2.1 ∉ c.Ch ∧ x.2.2.2 ∉ c.Ch) :
    Shaped c (cellInp rid x) ∧ (cellInp rid x).2.head? = some zeroKey := ⟨by
  unfold Shaped pairOf
  dsimp only [cellInp, maskAt, macAt, Point.inp, padInp]
  simp only [if_true, if_false, true_or, or_true, or_self]
  simp [num_helper, num_holder, Role.Bad, h.1, h.2], rfl⟩
theorem shaped_echo {rid σ d} {a j : Fin c.M} (ha : a ∉ c.Ch) (hj : j ∉ c.Ch) :
    Shaped c (label "echo", [zeroKey, rid, le 4 a, le 4 j, σ, d]) := by
  unfold Shaped pairOf
  dsimp only [cellInp, maskAt, macAt, Point.inp, padInp]
  simp only [eq_false (show label "echo" ≠ label "deal" by decide), if_true, if_false, true_or, or_true, or_self]
  simp [num_helper, num_holder, Role.Bad, ha, hj]
theorem shaped_hand {l g} {a : Fin c.M} {j : Fin c.N} (ha : a ∉ c.Ch) (hj : j ∉ c.Cs) :
    Shaped c (maskAt zeroKey a j l g).inp ∧ Shaped c (macAt zeroKey a j l).inp := ⟨by
  unfold Shaped pairOf
  dsimp only [cellInp, maskAt, macAt, Point.inp, padInp]
  simp only [eq_false (show label "hand-off" ≠ label "deal" by decide), eq_false (show label "hand-off" ≠ label "echo" by decide), eq_false (show label "hand-off" ≠ label "nonce" by decide), if_true, if_false, true_or, or_true, or_self]
  simp [num_helper, num_holder, Role.Bad, ha, hj], by
  unfold Shaped pairOf
  dsimp only [cellInp, maskAt, macAt, Point.inp, padInp]
  simp only [eq_false (show label "mac" ≠ label "deal" by decide), eq_false (show label "mac" ≠ label "echo" by decide), eq_false (show label "mac" ≠ label "nonce" by decide), eq_false (show label "mac" ≠ label "hand-off" by decide), if_true, if_false, true_or, or_true, or_self]
  simp [num_helper, num_holder, Role.Bad, ha, hj]⟩
theorem shaped_pad {d} {i j : Fin c.N} (hi : i ∉ c.Cs) (hj : j ∉ c.Cs) : Shaped c (padInp zeroKey i j d) := by
  have a : min i j ∉ c.Cs := by rcases min_choice i j with e | e <;> rwa [e]
  have b : max i j ∉ c.Cs := by rcases max_choice i j with e | e <;> rwa [e]
  unfold padInp
  generalize min i j = x at a ⊢; generalize max i j = y at b ⊢
  exact by
    unfold Shaped pairOf
    dsimp only [cellInp, maskAt, macAt, Point.inp, padInp]
    simp only [eq_false (show label "pad" ≠ label "deal" by decide), eq_false (show label "pad" ≠ label "echo" by decide), eq_false (show label "pad" ≠ label "nonce" by decide), eq_false (show label "pad" ≠ label "hand-off" by decide), eq_false (show label "pad" ≠ label "mac" by decide), if_true, if_false, true_or, or_true, or_self]
    simp [num_helper, num_holder, Role.Bad, a, b]
theorem shaped_own {x y} {j : Fin c.N} {a : Fin c.M} : (j ∉ c.Cs → Shaped c (label "draw", [zeroKey, x, le 4 j]) ∧
    Shaped c (label "signer-nonce", [zeroKey, le 4 j, x, y])) ∧ (a ∉ c.Ch → Shaped c (label "nonce", [zeroKey, le 4 a, x, y])) := ⟨fun h => ⟨by
  unfold Shaped pairOf
  dsimp only [cellInp, maskAt, macAt, Point.inp, padInp]
  simp only [eq_false (show label "draw" ≠ label "deal" by decide), eq_false (show label "draw" ≠ label "echo" by decide), eq_false (show label "draw" ≠ label "nonce" by decide), eq_false (show label "draw" ≠ label "hand-off" by decide), eq_false (show label "draw" ≠ label "mac" by decide), eq_false (show label "draw" ≠ label "pad" by decide), if_true, if_false, true_or, or_true, or_self]
  simp [num_helper, num_holder, Role.Bad, h], by
  unfold Shaped pairOf
  dsimp only [cellInp, maskAt, macAt, Point.inp, padInp]
  simp only [eq_false (show label "signer-nonce" ≠ label "deal" by decide), eq_false (show label "signer-nonce" ≠ label "echo" by decide), eq_false (show label "signer-nonce" ≠ label "nonce" by decide), eq_false (show label "signer-nonce" ≠ label "hand-off" by decide), eq_false (show label "signer-nonce" ≠ label "mac" by decide), eq_false (show label "signer-nonce" ≠ label "pad" by decide), eq_false (show label "signer-nonce" ≠ label "draw" by decide), if_true, if_false, true_or, or_true, or_self]
  simp [num_helper, num_holder, Role.Bad, h]⟩, fun h => by
  unfold Shaped pairOf
  dsimp only [cellInp, maskAt, macAt, Point.inp, padInp]
  simp only [eq_false (show label "nonce" ≠ label "deal" by decide), eq_false (show label "nonce" ≠ label "echo" by decide), if_true, if_false, true_or, or_true, or_self]
  simp [num_helper, num_holder, Role.Bad, h]⟩
theorem zero_key {r} {x y : Role c.p} (hx : ¬ x.Bad) (hy : ¬ y.Bad) : ofFn (D.zero r x y) = zeroKey := by
  rw [Lot.zero, keysOf, if_neg (not_or.2 ⟨hx, hy⟩)]; rfl
end Refine.GyreHelpedBatch.Play.Hashed
