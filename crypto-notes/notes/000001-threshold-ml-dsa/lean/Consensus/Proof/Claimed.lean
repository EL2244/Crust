import Consensus.Proof.Safety
import Consensus.Proof.Core
import Consensus.Statement.Claimed
/-! A claim is a list under a verifier that also takes the empty signature, so the statement on logs applies as it is. -/
noncomputable section
namespace Consensus.Claimed
open Common Classical
open scoped ENNReal

variable (G : Setting) (n : ℕ)

/-- The same chain under a verifier that also takes the empty signature. -/
def lenient : Setting := { G with verify := fun pk m sig => G.verify pk m sig || sig == [] }

def front : Front Move where
  allowed := Allowed G
  shows | .inl c => c.shows G | .inr _ => []
  act | .inl c => c.key G | .inr _ => none
  shown
    | .inl c => (Consensus.front G).shown c
    | .inr _ => by simp
theorem answer_eq : answer G = (front G).answer := by
  funext m log
  rcases m with c | c
  · cases c <;> rfl
  · rfl
theorem keys_eq (log : Moves) : (front G).keys log = keys (view log) := by
  unfold Front.keys keys view
  rw [List.filterMap_map]
  congr 2
  funext ⟨m, r⟩
  rcases m with c | c
  · cases c <;> simp [front, Call.key, Move.read]
  · simp [front, Move.read]

variable {G}
theorem signs_lenient {T : Term} {j s sig} (h : Signs (S G) T j s sig) : Signs (S (lenient G)) T j s sig := by
  obtain ⟨m, a, b⟩ := h
  exact ⟨m, a, by
    show (G.verify m.key (message (S G) T j s) sig || sig == []) = true
    rw [show G.verify m.key (message (S G) T j s) sig = true from b]; rfl⟩
theorem passes_lenient {T : Term} {s c} (h : Passes (S G) T s c) : Passes (S (lenient G)) T s c :=
  ⟨h.1, fun x hx => signs_lenient (h.2 x hx)⟩
theorem allowed_lenient {log : Log} {c : Call} (h : Consensus.Allowed G log c) : Consensus.Allowed (lenient G) log c := by
  cases c with
  | vote i T j s g =>
    obtain ⟨a, b, c, d, e⟩ := h
    refine ⟨a, b, c, fun l hl => ⟨passes_lenient (d l hl).1, (d l hl).2⟩, ?_⟩
    cases s <;> exact e
  | accept T h' why =>
    obtain ⟨a, b, d, e⟩ := h
    refine ⟨a, b, fun l hl => passes_lenient (d l ?_), ?_⟩
    · cases why <;> exact hl
    · cases why <;> exact e
  | accuse T j s sig s' sig' => exact ⟨h.1, h.2.1, signs_lenient h.2.2.1, signs_lenient h.2.2.2⟩
  | _ => exact h
theorem shows_lenient (c : Call) : c.shows (lenient G) = c.shows G := by
  cases c with
  | accept T h why => cases why <;> rfl
  | _ => rfl

theorem lists_claim (c : Claim) : c.reason.lists G c.header = [(c.subject G, c.members.map (·, []))] := by
  obtain ⟨T, h, v, l⟩ := c
  rcases v with _ | ⟨e, v, u⟩ <;> rfl
theorem lists_lenient (h : Header) (why : Reason) : why.lists (lenient G) h = why.lists G h := by cases why <;> rfl

theorem allowed_claim {log : Moves} {c : Claim} (h : Allowed G log (.inr c)) :
    Consensus.Allowed (lenient G) (view log) (Move.read (.inr c)) := by
  obtain ⟨a, b, e, f, g⟩ := h
  refine ⟨a, b, fun l hl => ?_, ?_⟩
  · rw [lists_lenient, lists_claim, List.mem_singleton] at hl
    subst hl
    refine ⟨List.pairwise_map.2 e, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact ⟨c.term.seats[j]'(f j hj), List.getElem?_eq_getElem (f j hj), Bool.or_true _⟩
  · generalize c.reason = why at g ⊢
    cases why <;> exact g

/-- The signatures of a call that passed verify. -/
theorem shown_verifies {log : Log} {c : Call} (h : Consensus.Allowed G log c) {pk m sig}
    (hs : KeyCall.shown pk m sig ∈ c.shows G) : G.verify pk m sig := by
  have one : ∀ {T : Term} {j s sg}, Signs (S G) T j s sg →
      KeyCall.shown ((T.seats[j]?.map (·.key)).getD []) (message (S G) T j s) sg = .shown pk m sig →
      G.verify pk m sig := by
    rintro T j s sg ⟨x, a, b⟩ e
    cases e
    simpa [a] using b
  cases c <;> simp only [Call.shows, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
  · obtain ⟨l, hl, x, hx, e⟩ := hs; exact one ((h.2.2.2.1 l hl).1.2 x hx) e
  · obtain ⟨l, hl, x, hx, e⟩ := hs; exact one ((h.2.2.1 l hl).2 x hx) e
  · rcases hs with e | e
    · exact one h.2.2.1 e.symm
    · exact one h.2.2.2 e.symm

theorem of_view {log : Moves} {c r early} (h : (c, r) :: early <:+ view log) :
    ∃ m early', (m, r) :: early' <:+ log ∧ m.read = c ∧ view early' = early := by
  obtain ⟨l, hl, e⟩ := List.suffix_map_iff.1 h
  rcases l with _ | ⟨⟨m, r'⟩, l⟩
  · cases e
  · simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact ⟨m, l, hl, rfl, rfl⟩
theorem did_view {log : Moves} {c : Call} {r} (h : (Sum.inl c, r) ∈ log) : Did (view log) c :=
  ⟨r, List.mem_map.2 ⟨_, h, rfl⟩⟩

variable {n}
theorem sound_of_inv {log st} (h : (front G).Inv n log st) : Sound (lenient G) (view log) := by
  intro c r early he
  obtain ⟨m, early', hm, rfl, rfl⟩ := of_view he
  have := h.sound _ _ _ hm
  rcases m with c | c
  · exact allowed_lenient this
  · exact allowed_claim this

theorem clean_of_inv {log st} (h : (front G).Inv n log st) (hf : ∀ i < n, ¬ Forged (S G) i st) (hb : ¬ Broken G log) :
    Clean (lenient G) (view log) := by
  intro c r early he pk m sig hs _ i hi hc
  obtain ⟨mv, early', hm, rfl, rfl⟩ := of_view he
  rw [shows_lenient] at hs
  have ok := h.sound _ _ _ hm
  rcases mv with c | c
  · rcases h.clean hf hm hs (shown_verifies ok hs) ((keys_eq G log).symm ▸ hi) with
      ⟨⟨c', r'⟩, hx, e⟩ | ⟨⟨c', r'⟩, hx, e⟩
    · rcases c' with c' | c'
      · cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.sign.injEq] at e
        · obtain ⟨rfl, rfl⟩ := e; exact .inl ⟨_, _, _, _, rfl, did_view hx⟩
        · obtain ⟨rfl, rfl⟩ := e; exact .inr (did_view hx)
      · cases e
    · rcases c' with c' | c'
      · cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.leak.injEq] at e
        subst e; exact absurd (did_view hx) hc
      · cases e
  · simp only [Move.read, Call.shows, lists_claim, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
      List.mem_map, Function.comp] at hs
    obtain ⟨j, hj, e⟩ := hs
    cases e
    have lt := ok.2.2.2.1 j hj
    by_contra hn
    refine hb ⟨c, r, early', hm, j, hj, i, ⟨c.term.seats[j], List.getElem?_eq_getElem lt, ?_⟩, hc, fun T k s g d e => ?_⟩
    · simpa [List.getElem?_eq_getElem lt] using hi
    · exact hn (.inl ⟨T, k, s, g, e.symm, d⟩)

variable (G n)
theorem run_leaves (A : Adversary) :
    Leaves (fun r => Sound (lenient G) (view r.1) ∧
        ((∀ i < n, ¬ Forged (S G) i r.2) → ¬ Broken G r.1 → Clean (lenient G) (view r.1)))
      ((run G A).serve (store (S G) n) ([], [])) := by
  unfold run
  rw [map_eq, serve_bind, answer_eq]
  exact leaves_bind ((front G).inv_run (S G) n A) fun r hr => ⟨sound_of_inv hr, clean_of_inv hr⟩

/-- An event that no sound run shows without a forgery, a collision or a false claim. -/
theorem bound_claimed (A : Adversary) (E : Log → Prop)
    (none : ∀ log, Sound (lenient G) log → Clean (lenient G) log → Apart (lenient G) log → ¬ E log) :
    chance ((fun log => E (view log)) <$> play G n A) ≤ ∑ i ∈ Finset.range n, (S G).euf (forger (S G) n i (run G A)) +
      (S G).coll (finder G n A) + chance (Broken G <$> play G n A) := by
  have h := union_bound (S G) n (run G A) (fun log => E (view log))
    (fun log => ¬ Apart G (view log) ∨ Broken G log)
    (leaves_mono (run_leaves G n A) fun r hr e => by
      by_contra hn
      push Not at hn
      exact none _ hr.1 (hr.2 hn.1 hn.2.2) hn.2.1 e)
  have h2 := coll_ge (S G) (play G n A) (fun log => hashed (view log))
  have e1 : ∀ P : Moves → Prop, (ex (play G n A) fun a => ind (P a)) =
      ex ((run G A).serve (store (S G) n) ([], [])) fun r => ind (P r.1) := fun P => ex_bind _ _ _
  have split : (ex ((run G A).serve (store (S G) n) ([], [])) fun r => ind (¬ Apart G (view r.1) ∨ Broken G r.1)) ≤
      (ex (play G n A) fun a => ind (¬ Apart G (view a))) + ex (play G n A) fun a => ind (Broken G a) := by
    rw [e1, e1, ← ex_add]
    refine ex_mono _ fun r => ?_
    by_cases a : ¬ Apart G (view r.1) ∨ Broken G r.1
    · rcases a with a | a
      · exact (ind_le_one _).trans (le_add_right (ind_true a).ge)
      · exact (ind_le_one _).trans (le_add_left (ind_true a).ge)
    · exact (ind_false a).le.trans (by simp)
  rw [chance_map, chance_map, e1, add_assoc]
  refine (real_of_le (h.trans (add_le_add le_rfl split)) (fun _ => wins_ne_top _ _)
    (ENNReal.add_ne_top.2 ⟨ex_ind_ne_top _ _, ex_ind_ne_top _ _⟩)).trans (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun i _ => (euf_eq _ _).ge
  · rw [ENNReal.toReal_add (ex_ind_ne_top _ _) (ex_ind_ne_top _ _)]
    exact add_le_add h2 le_rfl

theorem safety_claimed : Safety := fun G n A hL =>
  bound_claimed G n A (fun log => Forked G log ∨ Framed log) fun log hS hC hA e => by
    obtain ⟨a, b⟩ := core (lenient G) log hL hS hC hA
    rcases e with ⟨x, y, hx, hy, p, q⟩ | e
    · exact a ⟨x, y, hx, hy, p, q⟩
    · exact b e

theorem all_trusted : AllTrusted := fun G n A _ hl few T h a =>
  have hs : Leaves (fun log => Sound (lenient G) (view log)) (play G n A) :=
    leaves_bind (run_leaves G n A) fun _ hr => hr.1
  trusted_of_sound (of_support hs hl) few _ List.suffix_rfl T h a

end Consensus.Claimed
