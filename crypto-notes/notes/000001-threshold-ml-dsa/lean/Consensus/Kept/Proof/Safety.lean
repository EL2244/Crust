import Consensus.Proof.Start
import Consensus.Proof.Cost
import Consensus.Kept.Statement
/-! A duty only refuses more. For validity, the test on two headers is narrowed to the links on which a vote was cast. -/
noncomputable section
namespace Consensus.Kept
open Common Classical Finset
open scoped ENNReal

variable {α : Type} (D : Duty α) (G : Setting) (n : ℕ)
def front : Front (Call × α) where
  allowed := Allows D G
  shows m := m.1.shows G
  act m := m.1.key G
  shown m := (Consensus.front G).shown m.1
theorem answer_eq : answer D G = (front D G).answer := by
  funext ⟨c, a⟩ log
  cases c <;> rfl
theorem keys_eq (log : Moves α) : (front D G).keys log = keys (view log) := by
  unfold Front.keys keys view
  rw [List.filterMap_map]
  congr 2
  funext ⟨⟨c, a⟩, r⟩
  cases c <;> simp [front, Call.key]

theorem of_view {log : Moves α} {c r early} (h : (c, r) :: early <:+ view log) :
    ∃ a early', ((c, a), r) :: early' <:+ log ∧ view early' = early := by
  induction log with
  | nil => simp [view] at h
  | cons x log ih =>
    obtain ⟨⟨c', a⟩, r'⟩ := x
    rcases List.suffix_cons_iff.1 (show (c, r) :: early <:+ (c', r') :: view log from h) with e | e
    · cases e; exact ⟨a, log, List.suffix_rfl, rfl⟩
    · obtain ⟨a, l, b, e⟩ := ih e; exact ⟨a, l, b.trans (List.suffix_cons _ _), e⟩
theorem did_view {log : Moves α} {c : Call} {a r} (h : ((c, a), r) ∈ log) : Did (view log) c :=
  ⟨r, List.mem_map.2 ⟨_, h, rfl⟩⟩

variable {D G n}
theorem sound_of_inv {log st} (h : (front D G).Inv n log st) : Sound G (view log) := by
  intro c r early he
  obtain ⟨a, early', hm, rfl⟩ := of_view he
  exact (h.sound _ _ _ hm).1
theorem clean_of_inv {log st} (h : (front D G).Inv n log st) (hf : ∀ i < n, ¬ Forged (S G) i st) :
    Clean G (view log) := by
  intro c r early he pk m sig hs hv i hi hc
  obtain ⟨a, early', hm, rfl⟩ := of_view he
  rcases h.clean hf hm hs hv ((keys_eq D G log).symm ▸ hi) with ⟨⟨⟨c', a'⟩, r'⟩, hx, e⟩ | ⟨⟨⟨c', a'⟩, r'⟩, hx, e⟩
  · cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.sign.injEq] at e
    · obtain ⟨rfl, rfl⟩ := e; exact .inl ⟨_, _, _, _, rfl, did_view hx⟩
    · obtain ⟨rfl, rfl⟩ := e; exact .inr (did_view hx)
  · cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.leak.injEq] at e
    subst e; exact absurd (did_view hx) hc
theorem hashed_sub {log : Moves α} {x} (h : x ∈ hashed (view log)) : x ∈ inputs D log := by
  obtain ⟨⟨c, r⟩, a, b⟩ := List.mem_flatMap.1 h
  obtain ⟨y, a', e⟩ := List.mem_map.1 a
  cases e
  exact List.mem_flatMap.2 ⟨_, a', List.mem_append_left _ b⟩

/-- An event that no run without forgery and collision shows. -/
theorem bound_of (A : Adversary α) (E : Moves α → Prop)
    (core : ∀ log, (∀ m r early, (m, r) :: early <:+ log → D.keeps early m) → Sound G (view log) → Clean G (view log) →
      Apart G (view log) → ¬ Collides D G log → ¬ E log) : chance (E <$> play D G n A) ≤ bound D G n A := by
  let B (log : Moves α) : Prop :=
    ¬ ∀ x ∈ inputs D log, ∀ y ∈ inputs D log, (S G).hash x.1 x.2 = (S G).hash y.1 y.2 → x = y
  have inv : Leaves (fun r => (front D G).Inv n r.1 r.2) ((run D G A).serve (store (S G) n) ([], [])) := by
    unfold run
    rw [map_eq, serve_bind, answer_eq]
    exact leaves_bind ((front D G).inv_run (S G) n A) fun r hr => hr
  have h := union_bound (S G) n (run D G A) E B (leaves_mono inv fun r hr e => by
    by_contra hn
    push Not at hn
    have apart : ∀ x ∈ inputs D r.1, ∀ y ∈ inputs D r.1, (S G).hash x.1 x.2 = (S G).hash y.1 y.2 → x = y := hn.2
    exact core r.1 (fun m q early hm => (hr.sound _ _ _ hm).2) (sound_of_inv hr) (clean_of_inv hr hn.1)
      (fun x hx y hy => apart x (hashed_sub hx) y (hashed_sub hy))
      (fun ⟨x, hx, y, hy, ne, e⟩ => ne (apart x hx y hy e)) e)
  have h2 := coll_ge (S G) (play D G n A) (inputs D)
  have e1 : ∀ P : Moves α → Prop, (ex (play D G n A) fun a => ind (P a)) =
      ex ((run D G A).serve (store (S G) n) ([], [])) fun r => ind (P r.1) := fun P => ex_bind _ _ _
  rw [chance_map, e1]
  refine (real_of_le h (fun _ => wins_ne_top _ _) (ex_ind_ne_top _ _)).trans (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun i _ => (euf_eq _ _).ge
  · rw [← e1 B]
    exact h2

/-- A notarize vote was cast on x as a new block on y. -/
def Voted (G : Setting) (L : Log) (y x : Header) : Prop :=
  ∃ i T j p g, Did L (.vote i T j (.notarize p) g) ∧ g.parent = y ∧ g.block = x ∧ Link G y x
/-- The setting whose test passes the links on which a vote of the log was cast. -/
def narrow (G : Setting) (L : Log) : Setting := { G with valid := fun y x => decide (Voted G L y x) }

theorem sound_narrow {L : Log} (hS : Sound G L) : Sound (narrow G L) L := by
  intro c r early he
  have h := hS c r early he
  cases c with
  | vote i T j s g =>
    cases s with
    | notarize p =>
      obtain ⟨a, b, c, d, e1, e2, e3, e4, e5, e6⟩ := h
      refine ⟨a, b, c, d, e1, e2, e3, e4, e5, e6.imp_left fun l => ⟨l.1, ?_, l.2.2⟩⟩
      exact decide_eq_true ⟨i, T, j, p, g, ⟨r, he.subset (by simp)⟩, rfl, rfl, l⟩
    | _ => exact h
  | accept T x why => cases why <;> exact h
  | _ => exact h

theorem launched {L : Log} {h : Header} (t : Trusted L h) : ∃ g, Did L (.launch g) := by
  induction t with
  | genesis d => exact ⟨_, d⟩
  | few _ _ _ ih => exact ih
  | settled _ _ _ _ ih => exact ih
  | parent _ _ ih => exact ih

/-- Each trusted header other than genesis has a notarize vote as a new block on its parent. -/
theorem voted {L : Log} (hL : 2 ≤ G.length) (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) {h : Header}
    (t : Trusted L h) (hg : ¬ Did L (.launch h)) : ∃ y, Voted G L y h := by
  obtain ⟨g, d⟩ := launched t
  have hC' : Clean (narrow G L) L := fun c r early he pk m sig hs => hC c r early he pk m sig (by
    cases c with
    | accept T x why => cases why <;> exact hs
    | _ => exact hs)
  have nf := (core (narrow G L) L hL (sound_narrow hS) hC' hA).1
  by_cases up : Above (narrow G L) L g h
  · rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 up with e | ⟨y, -, l⟩
    · exact absurd (e ▸ d) hg
    · exact ⟨y, of_decide_eq_true l.1.2.1⟩
  by_cases down : Above (narrow G L) L h g
  · rcases down.height with e | e
    · exact absurd (e ▸ d) hg
    · have := launch_height hS d
      have := Fin.lt_def.1 e
      omega
  exact absurd ⟨g, h, .genesis d, t, up, down⟩ nf

theorem safety_kept : SafeAndValid := fun _ D G n A hL => bound_of A _ fun log kept hS hC hA nc e => by
  rcases e with e | e | ⟨h, t, hg, nt⟩ | e
  · exact (core G _ hL hS hC hA).1 e
  · exact not_framed hS hC hA e
  · obtain ⟨y, i, T, j, p, g, d, rfl, rfl, l⟩ := voted hL hS hC hA t hg
    obtain ⟨r, early, he⟩ := did_iff.1 d
    obtain ⟨a, early', hm, -⟩ := of_view he
    exact nt ⟨i, T, j, p, g, a, r, early', hm, rfl, l, kept _ _ _ hm⟩
  · exact nc e

theorem conflict_symm {e : U64} {s s' : Subject} (h : Conflict e s s') : Conflict e s' s := by
  cases s <;> cases s' <;> simp only [Conflict] at h ⊢
  all_goals first | exact h | exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
theorem conflict_ne {e : U64} {s : Subject} : ¬ Conflict e s s := by
  cases s <;> simp [Conflict]

/-- Under a journal no key votes twice. -/
theorem not_twice (J : D.Journal) {log : Moves α} (kept : ∀ m r early, (m, r) :: early <:+ log → D.keeps early m)
    {T e j i} : ¬ Twice (view log) T e j i := by
  rintro ⟨s, s', g, g', hx, d, d'⟩
  obtain ⟨r, t, ht⟩ := did_iff.1 d
  obtain ⟨r', t', ht'⟩ := did_iff.1 d'
  have later : ∀ {s s' g g' r r' t t'}, Conflict e s s' → (Call.vote i T j s' g', r') :: t' <:+ view log →
      (Call.vote i T j s g, r) :: t <:+ t' → False := by
    intro s s' g g' r r' t t' hx h' h
    obtain ⟨a, early, hm, rfl⟩ := of_view h'
    exact J _ _ _ _ _ _ _ (kept _ _ _ hm) s g e ⟨r, h.subset (by simp)⟩ hx
  rcases List.suffix_or_suffix_of_suffix ht ht' with h | h <;> rcases List.suffix_cons_iff.1 h with h | h
  · cases h; exact conflict_ne hx
  · exact later hx ht' h
  · cases h; exact conflict_ne hx
  · exact later (conflict_symm hx) ht h

theorem usual_kept : Usual := fun _ D G n A J hL => bound_of A _ fun log kept hS hC hA _ e => by
  rcases e with ⟨few, T, x, T', y, hx, hy, a, b⟩ | ⟨T, j, s, sig, s', sig', i, d, hi, nc⟩
  · have few' : ∀ T h, Accepted (view log) T h → Few (view log) T := fun T h acc e =>
      le_trans (card_le_card fun j hj => by
        simp only [mem_filter] at hj ⊢
        exact ⟨hj.1, fun ⟨i, u, v⟩ => hj.2 ⟨i, u, v, not_twice J kept⟩⟩) (few T h acc)
    have tr := trusted_of_sound hS few' _ List.suffix_rfl
    exact (core G _ hL hS hC hA).1 ⟨x, y, tr T x hx, tr T' y hy, a, b⟩
  · obtain ⟨r, t, ht⟩ := did_iff.1 d
    obtain ⟨e, hx⟩ := (hS _ _ _ ht).2.1
    exact not_framed hS hC hA ⟨T, j, s, sig, s', sig', i, e, d, hx, hi, nc, not_twice J kept⟩

theorem queries_kept : Queries := fun _ D G n i _ _ pk hA =>
  forger_calls _ n i (calls_map (calls_serve (o' := KeyCall.signs) (fun ⟨c, a⟩ log => by
    unfold answer
    split
    · refine calls_mono (calls_bind (shows_calls _ ((Consensus.front G).shown c)) fun _ =>
        calls_bind (a := c.signs.toNat) (b := 0) ?_ fun _ => trivial) (by simp)
      cases c <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
    · trivial) hA _) _) pk

end Consensus.Kept
