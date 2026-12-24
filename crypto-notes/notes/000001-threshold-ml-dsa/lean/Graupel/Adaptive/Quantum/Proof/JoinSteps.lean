import Graupel.Adaptive.Quantum.Proof.Tools
/-! # The join under the rules with steady oracle calls, request by request -/
noncomputable section
namespace Graupel.Falls.Wide.Steady.Join
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Scene
open scoped ENNReal
variable {E : Evaluator} {α β γ ρ : Type}

theorem sim_trans {R₁ : α → β → Prop} {R₂ : β → γ → Prop} {p q r} (h : Sim R₁ p q) (h' : Sim R₂ q r) :
    Sim (fun a c => ∃ b, R₁ a b ∧ R₂ b c) p r := fun F F' l =>
  (h F (fun b => ⨅ c, ⨅ _ : R₂ b c, F' c) fun a b u => le_iInf₂ fun c v => l a c ⟨b, u, v⟩).trans
    (h' _ F' fun _ c v => iInf₂_le c v)
theorem sim_exists {R₁ : α → β → Prop} {p q} (h : Sim R₁ p q) {a} (u : a ∈ p.support) : ∃ b ∈ q.support, R₁ a b := by
  by_contra n
  have := (h (fun x => if x = a then 1 else 0) (fun b => if R₁ a b then 1 else 0) fun x b r => by
    split_ifs with c d
    exacts [le_rfl, absurd (c ▸ r) d, zero_le, le_rfl]).trans
    ((avg_le_avg fun b v => (if_neg fun r => n ⟨b, v, r⟩).le).trans (avg_const q 0).le)
  refine u (nonpos_iff_eq_zero.1 (le_trans ?_ this))
  exact (by simp : p a ≤ p a * if a = a then 1 else 0).trans (ENNReal.le_tsum (f := fun x => p x * if x = a then 1 else 0) a)

/-! ## The two codes -/
/-- The state of the left code, and the same state with a record on coins. -/
abbrev Bare (E : Evaluator) := Waiting (Ideal E) Unit
def noted (w : Bare E) (r : Toss.Record Wide.coins := .start _) : Scene.Left E := ⟨w.seals, w.body, w.stream, w.gate, w.kept, w.pads, r⟩
variable (G : Scene E)
def code : Code (Two Nothing Table'.Ans) E (Bare E) := waiting G.P G.κ (padding G.P) fresh
def extra : Extra (Two Nothing Table'.Ans) E (Bare E) := waitingExtra G.P fresh (fun p _ => table (.coin p))
  (fun z s => if Readable G.P s.1 z then (s.2.1 z).elim (table (.pad z)) pure else pure 0) (fun _ _ => pure) fun _ => pure
/-- The left game has lost. -/
def Dead (m : Memory E) (w : Bare E) : Prop := m.bad ∨ m.book.bad ∨ w.seals.clash
theorem dead_iff {m : Memory E} {w : Bare E} {r : Toss.Record Wide.coins} (n : ¬ r.bad) : Scene.Dead m (noted w r) ↔ Dead m w :=
  or_congr_right (or_congr_right (or_iff_left n))
/-- One request reads the coin's oracle at most once, so a record that starts empty sets no flag. -/
theorem bridge {x : Call E} (hx : ¬ x.isOra) (m : Memory E) (w : Bare E) :
    Sim (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ ∃ r : Toss.Record Wide.coins, ¬ r.bad ∧ b.2.2 = noted a.2.2 r)
      (fixed G.left ((code G).serve G.P x (m, w))) (fixed G.left (G.codeL.serve G.P x (m, noted w))) := by
  let j := simJudge (flat G.left) (flat G.left)
  have same {α : Type} (p : Prog _ (Two Nothing Table'.Ans) α) (T : Prop) (t : T) (u) : j.J u p p fun a b _ => a = b ∧ T :=
    fun F F' l => avg_le_avg fun a _ => l a a ⟨rfl, t⟩
  have f := waiting_follows (j := j) (P := G.P) G.κ (o := 1) (pad := padding G.P) (pad' := padding G.P) (toss := fresh)
    (toss' := Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))
    (Low := fun k a a' _ => a.1 = a'.1 ∧ ¬ a'.2.bad ∧ a'.2.plain.length + a'.2.due.length + k ≤ 1)
    (fun _ _ _ _ _ l ⟨a, b, c⟩ => ⟨a, b, by omega⟩) (fun _ _ _ _ _ u r => same _ _ r u)
    (fun x k p c p' c' u r => by
      obtain ⟨rfl, r⟩ := r
      exact j.mono (same _ _ r u) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩) ?_
  · have := f.serve (P := G.P) x m 0 w (noted w) ((), ()) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, Bool.false_ne_true, by simp [Rates.of, hx, noted, Toss.Record.start]⟩
    intro F F' l
    have := this (fun a => F a.1) (fun b => F' b.1) fun a b r => l _ _ ⟨r.1, r.2.1, b.1.2.2.coins, r.2.2.2.2.1, by
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, -⟩ := r.2.2
      simp only [noted, a1, a2, a3, a4, a5, show a.1.2.2.pads = b.1.2.2.pads from a6]⟩
    rwa [lawWith_flat, lawWith_flat, avg_map, avg_map] at this
  rintro (⟨p, _ | _⟩ | _) k a c a' c' u ⟨e, n, r⟩
  · have r : c'.plain.length + c'.due.length + (k + 1) ≤ 1 := r
    have d : c'.due = [] := List.length_eq_zero_iff.1 (by omega)
    exact j.map (same _ _ trivial u) fun _ _ _ v => ⟨v.1, e, by simpa [Toss.Record.ask, d] using n, by
      simp only [Toss.Record.ask, List.length_cons]; omega⟩
  · have r : c'.plain.length + c'.due.length + (k + 1) ≤ 1 := r
    have d : c'.due = [] := List.length_eq_zero_iff.1 (by omega)
    have d' : c'.plain = [] := List.length_eq_zero_iff.1 (by omega)
    exact j.map (same _ _ trivial u) fun _ _ _ v => ⟨v.1, e, by simpa [Toss.Record.ask, d, d'] using n, by
      simp only [Toss.Record.ask, List.length_cons]; omega⟩
  · exact j.map (same _ _ trivial u) fun _ _ _ v => ⟨v.1, e, n, r⟩
variable {G} {m : Memory E} {w : Bare E} {s : Store E} {t : Low} {l : List Bytes}
theorem unnoted {r} (z : G.Inv m (noted w r) s t) : G.Inv m (noted w) s t := { z with tied := { z.tied with } }
/-- The results of the rules' own step. -/
def Mid (G : Scene E) (a : ρ × Memory E × Bare E) (b : ρ × Memory E × Store E) (t : Low) : Prop :=
  Dead a.2.1 a.2.2 ∨ a.1 = b.1 ∧ (∃ f, b.2.1 = { a.2.1 with freed := f }) ∧ G.Inv a.2.1 (noted a.2.2) b.2.2 t
theorem serve_step' {x : Call E} (hx : ¬ x.isOra) (goal : G.Goal x) (z : G.Inv m (noted w) s t) (d : ¬ Dead m w) :
    G.J t ((code G).serve G.P x (m, w)) (G.codeR.serve G.P x ({ m with freed := l }, s)) (Mid G) := by
  refine (sim_trans (bridge G hx m w) (goal m _ s t l z fun c => d ((dead_iff Bool.false_ne_true).1 c))).mono ?_
  rintro ⟨y, m', w'⟩ c ⟨⟨_, _, _⟩, ⟨rfl, rfl, r, n, rfl⟩, h⟩
  exact h.imp (dead_iff n).1 fun h => ⟨h.1, h.2.1, unnoted h.2.2⟩
theorem dead_serve {x : Call E} (hx : ¬ x.isOra) (d : Dead m w) :
    ∀ r ∈ (fixed G.left ((code G).serve G.P x (m, w))).support, Dead r.2.1 r.2.2 := fun a u => by
  obtain ⟨b, v, -, e, r, n, e'⟩ := sim_exists (bridge G hx m w) u
  have := G.dead_stays x ((dead_iff Bool.false_ne_true).2 d) b v
  rw [e', ← e] at this
  exact (dead_iff n).1 this

/-! ## Coins that are due -/
theorem run_pieces {Z : Type} {R : Z → Type} {r : Runs R} {g : (z : Commit.Own (Wide.seals caps engine)) → z.Ans}
    {ρ : (z : Commit.Own (Wide.seals caps engine)) → Prog Z R z.Ans} (h : ∀ z, r.run (ρ z) (g z)) (P : Setting E) (s : Seals') (y) :
    r.run (pieces P s y fun z => ρ (.inr z)) (y.1.signers.sort.map fun k => (back (streamsOf g) s (.coin (P.tid y.1) k) ((y.2 k).getD 0)).1) :=
  r.same (r.map _ (r.each fun _ => r.ite (fun _ => run_behind h ..) fun _ => r.ret 0))
    (List.map_congr_left fun k l => by rw [if_pos ((mem_sort _).1 l)])
theorem claim_step (z : G.Inv m (noted w) s t) (y) : G.J t (claim G.P fresh m y w) (toss G.P { m with freed := l } y s)
    fun w' s' t' => G.Inv m (noted w') s' t' := by
  have kept (y) : w.kept y = (s.tossed y).map fun r => (r.1, r.2.1) := congrFun z.tied.kept y
  have e : s.seals = w.seals := z.tied.seals
  refine J.ite (by rw [kept, e, Option.map_eq_none_iff]; rfl) (fun c => ?_) fun _ => .ret z
  have u := List.mem_of_find?_eq_some c.1.1
  have n : s.tossed y = none := by simpa [kept] using c.2
  refine .left (run_pieces left_seal ..) (.right (run_pieces (r := G.R t) (right_seal t) ..) ?_)
  rw [e]
  generalize q : (y.1.signers.sort.map fun k => (back G.gs w.seals (.coin (G.P.tid y.1) k) ((y.2 k).getD 0)).1) = p
  refine J.bind (mid := fun (x : Digest × Unit) (v : Option Digest) t' => v = some x.1 ∧ t' = ({ t.1 with
    blocks := t.1.blocks ++ List.ofFn fun b : Fin (y.1.extra + 1) => streamsV G.top x.1 (b.castLE y.1.extra.2) }, t.2)) ?_ ?_
  · unfold J
    rw [G.below_law, show G.sums _ t = _ from law_more (z.room u n)]
    exact Sim.draw _ fun p _ => Sim.pure ⟨rfl, rfl⟩
  rintro x _ _ ⟨rfl, rfl⟩
  have fl := z.flags.grows (c' := update s.tossed y (some (p, x.1, s.made))) (.refl m) (fun y' r e => ?_) rfl rfl fun _ _ => id
  refine .ret ⟨z.good, z.sealed.keep (r := (p, x.1)) u ⟨c.1.2, q.symm⟩, { z.tied with seals := rfl, kept := ?_ }, z.blocks.more u n .., z.picks,
    { fl with }⟩
  · funext y'; by_cases c : y' = y
    · subst c; simp only [noted, update_self]; rfl
    · simp only [noted, update_of_ne c, kept]
  · rw [update_of_ne fun c => by simp [c, n] at e]; exact e
theorem claims_step : ∀ (L : List (Task × ByParty Digest)) {w : Bare E} {s t}, G.Inv m (noted w) s t →
    G.J t (L.foldlM (fun s y => claim G.P fresh m y s) w) (L.foldlM (fun s y => toss G.P { m with freed := l } y s) s)
      fun w' s' t' => G.Inv m (noted w') s' t'
  | [], _, _, _, z => .ret z
  | y :: L, _, _, _, z => (claim_step z y).bind fun _ _ _ z => claims_step L z
theorem after_step (z : G.Inv m (noted w) s t) (x : Call E) :
    G.J t ((extra G).after x m w) ((eagerExtra G.P).after x { m with freed := l } s) fun w' s' t' => G.Inv m (noted w') s' t' := by
  have all := claims_step (l := l) m.listed z
  cases x
  case reveal | bare => exact Sim.congr all (congrArg (fixed G.left) (bind_pure _)) rfl
  all_goals exact .ret z
theorem after_keeps (x : Call E) (m : Memory E) (w : Bare E) : Leaves (·.seals = w.seals) ((extra G).after x m w) := by
  have all (L : List (Task × ByParty Digest)) : ∀ w : Bare E, Leaves (·.seals = w.seals) (L.foldlM (fun s y => claim (R := Nothing) G.P fresh m y s) w) := by
    induction L with
    | nil => exact fun _ => rfl
    | cons y L ih =>
      refine fun w => leaves_bind (P := (·.seals = w.seals)) ?_ fun w' e => e ▸ ih w'
      show Leaves _ (claim G.P fresh m y w)
      unfold claim; split_ifs
      exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl, rfl]
  cases x
  case reveal | bare => exact leaves_bind (all _ w) fun _ => id
  all_goals rfl

/-! ## Gate values -/
theorem gather_step (L : List Gate.Edge) : ∀ {w : Bare E} {s : Store E} (v : Cache), G.Inv m (noted w) s t →
    G.J t (gather (code G) m L (w, v)) (gather G.codeR { m with freed := l } L (s, v))
      fun a b t' => a.2 = b.2 ∧ G.Inv m (noted a.1) b.1 t' := by
  induction L with
  | nil => exact fun _ z => .ret ⟨rfl, z⟩
  | cons e L ih =>
    intro w s v z
    refine J.bind (mid := fun a b t' => t' = t ∧ a.2 = b.2 ∧ G.Inv m (noted a.1) b.1 t) (J.ite .rfl (fun _ => ?_) fun _ => .ret ⟨rfl, rfl, z⟩) ?_
    · have q : s.gate = w.gate := z.tied.gate
      simp only [code, codeR, waiting, imitating, Gate.lateHost, q, Functor.map_map]
      refine (J.sample _).map ?_
      rintro a _ _ ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, { z with tied := { z.tied with gate := rfl } }⟩
    · rintro ⟨w', u⟩ ⟨s', _⟩ _ ⟨rfl, rfl, z⟩
      exact ih u z
theorem gather_keeps (m : Memory E) : ∀ (L : List Gate.Edge) (a : Bare E × Cache), Leaves (·.1.seals = a.1.seals) (gather (code G) m L a)
  | [], _ => rfl
  | e :: L, a => by
    refine leaves_bind (P := (·.1.seals = a.1.seals)) ?_ fun b e => e ▸ gather_keeps m L b
    split_ifs
    exacts [leaves_bind (P := (·.2.seals = a.1.seals)) (leaves_map _ fun _ => rfl) fun _ => id, rfl]

/-! ## Oracle calls -/
theorem readable (g : Good G.P m) {k i j n} (e : m.keys (i, j) = some k) : Readable G.P m.book (n, i, j) := by
  have := g.seals.keys _ (Option.isSome_of_mem e)
  exact ⟨this.imp (·.1) (·.1), fun x u _ a b => this.elim (fun c => absurd (g.pads.synced x u i c.1 a) c.2)
    fun c => absurd (g.pads.synced x u j c.1 b) c.2⟩
theorem oracle_step (z : G.Inv m (noted w) s t) (v : Cache) (q : Query) : G.J t (((extra G).reads m w v).oracle G.P m q)
    (((eagerExtra G.P).reads { m with freed := l } s v).oracle G.P { m with freed := l } q) fun a b t' => a = b ∧ t' = t := by
  have both {α : Type} {p p'} {a : α} (h : G.L.run p a) (h' : (G.R t).run p' a) : G.J t p p' fun a b t' => a = b ∧ t' = t := .both h h' ⟨rfl, rfl⟩
  rcases q with (_ | _ | _ | _ | _ | ⟨tid, L, p⟩ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _) | ⟨k, x⟩
  any_goals exact both (G.left_top _ trivial) (G.right_top ..)
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact both (G.L.map _ h) ((G.R t).map _ h')
  · have e : keptAt G.P { m with freed := l } (fun y => (s.tossed y).map fun r => (r.1, r.2.1)) (tid, L, p) = keptAt G.P m w.kept (tid, L, p) := by
      rw [show w.kept = _ from z.tied.kept]; rfl
    show G.J t (Option.elim _ _ _) (Option.elim _ _ _) _
    rw [e]
    cases keptAt G.P m w.kept (tid, L, p)
    exacts [both (a := G.g (.coin (tid, L, p))) rfl (G.right_cell t (.coin _)), .ret ⟨rfl, rfl⟩]
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact both (G.L.map _ h) ((G.R t).map _ h')
  · refine both (a := eval (fun c => G.g (.gate c)) (w.gate.ask call d i κ a)) ?_ ?_
    · show G.L.run (w.gate.ask (fun z => table (.gate z)) ..) _
      rw [gate_route fun z => table (.gate z), ← Gate.ask_route]
      exact G.L.via (e := fun c => G.g (.gate c)) (k := fun z => table (.gate z)) (fun _ => rfl) (noDraw_ask ..)
    · show (G.R t).run (s.gate.ask (fun z => cell (.gate z)) ..) _
      rw [gate_route fun z => cell (.gate z), ← Gate.ask_route, show s.gate = w.gate from z.tied.gate]
      exact (G.R t).via (fun _ => G.right_cell ..) (noDraw_ask ..)
  simp only [Reads.oracle]
  split_ifs with e
  swap; · exact both (a := G.g (.prf k x)) rfl (G.right_cell ..)
  rcases x with ⟨i, j, d, x⟩ | ⟨i, j, d, x⟩ | ⟨i, string, u, x⟩
  · refine both (G.L.map (a := G.padV s.edge ((d, x), i, j)) _ ?_) ((G.R t).map _ (right_pad _))
    have b : w.pads.1 = m.book := z.tied.book
    beta_reduce
    rw [if_pos (b ▸ readable z.good e), show s.edge = w.pads.2.1 from z.tied.edge, padV]
    cases w.pads.2.1 ((d, x), i, j); exacts [rfl, G.L.ret _]
  · exact .ret ⟨rfl, rfl⟩
  · have look := z.look e string u x
    cases u
    case coinOpener | wOpener =>
      simp only [freed_owner]
      cases m.owner G.P _
      exacts [both (G.left_read _) look, .ret ⟨rfl, rfl⟩]
    all_goals exact both (G.left_read _) look

/-! ## All requests -/
/-- The results of one request. -/
def Post (G : Scene E) (a : ρ × Memory E × Bare E × Cache) (b : ρ × Memory E × Store E × Cache) (t : Low) : Prop :=
  Dead a.2.1 a.2.2.1 ∨ a.1 = b.1 ∧ (∃ f, b.2.1 = { a.2.1 with freed := f }) ∧ a.2.2.2 = b.2.2.2 ∧ G.Inv a.2.1 (noted a.2.2.1) b.2.2.1 t
/-- The steps after the rules' own step keep the commitments. -/
theorem rest_keeps (x : Call E) (r : x.Reply × Memory E × Bare E) (v : Cache) :
    Leaves (fun a => a.2.1 = r.2.1 ∧ a.2.2.1.seals = r.2.2.seals) ((extra G).after x r.2.1 r.2.2 >>= fun b =>
      (r.1, r.2.1, ·) <$> if x = .finish then gather (code G) r.2.1 points (b, v) else pure (b, v)) := by
  refine leaves_bind (after_keeps x _ _) fun b e => leaves_bind (P := (·.1.seals = b.seals)) ?_ fun _ u => ⟨rfl, u.trans e⟩
  split_ifs
  exacts [gather_keeps _ _ (b, v), rfl]
theorem step (goal : ∀ x, G.Goal x) (x : Call E) (z : G.Inv m (noted w) s t) (d : ¬ Dead m w) (v : Cache) :
    G.J t (serve G.P (code G) (extra G) x (m, w, v)) (serve G.P G.codeR (eagerExtra G.P) x ({ m with freed := l }, s, v)) (Post G) := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    refine (oracle_step z v _).map ?_
    rintro a _ _ ⟨rfl, rfl⟩
    exact .inr ⟨rfl, ⟨l, rfl⟩, rfl, z⟩
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  refine J.bind (p := (code G).serve G.P x (m, w)) (p' := G.codeR.serve G.P x ({ m with freed := l }, s)) (serve_step' hx (goal x) z d) ?_
  rintro ⟨y, m', w'⟩ ⟨_, _, s'⟩ t' (c | ⟨rfl, ⟨f, rfl⟩, z'⟩)
  · exact .lost (rest_keeps x (y, m', w') v) fun a e _ _ => .inl (by unfold Dead; rw [e.1, e.2]; exact c)
  refine (after_step z' x).bind fun w'' s'' t'' z'' => J.map (mid := fun a b t' => a.2 = b.2 ∧ G.Inv m' (noted a.1) b.1 t') ?_
    fun _ _ _ e => .inr ⟨rfl, ⟨f, rfl⟩, e.1, e.2⟩
  exact J.ite .rfl (fun _ => gather_step _ v z'') fun _ => .ret ⟨rfl, z''⟩
theorem dead_stays (x : Call E) (d : Dead m w) (v : Cache) :
    ∀ r ∈ (fixed G.left (serve G.P (code G) (extra G) x (m, w, v))).support, Dead r.2.1 r.2.2.1 := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact fixed_leaves (leaves_map _ fun _ => d)
  rw [serve_message _ _ _ hx]
  intro r u
  obtain ⟨a, u, u'⟩ := (PMF.mem_support_bind_iff ..).1 ((congrArg (r ∈ PMF.support ·) (fixed_bind G.left ((code G).serve G.P x (m, w)) _)).mp u)
  have e := fixed_leaves (rest_keeps x a v) r u'
  have c := dead_serve hx d a u
  unfold Dead; rw [e.1, e.2]; exact c
end Graupel.Falls.Wide.Steady.Join
