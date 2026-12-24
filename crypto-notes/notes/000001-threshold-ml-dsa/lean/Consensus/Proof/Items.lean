import Consensus.Proof.Start
import Consensus.Proof.Standard
import Consensus.Proof.Cost
import Consensus.Statement.Items
/-! The checks of items show more signatures to the store and hash more inputs, and change no rule. -/
noncomputable section
namespace Consensus.Items
open Common Classical Finset
open scoped ENNReal

variable (G : Setting) (n : ℕ)
def front : Front Move where
  allowed := Allowed G
  shows | .inl c => c.shows G | .inr c => [.shown c.key (c.message G) c.sig]
  act | .inl c => c.key G | .inr _ => none
  shown
    | .inl c => (Consensus.front G).shown c
    | .inr c => by simp
theorem answer_eq : answer G = (front G).answer := by
  funext m log
  rcases m with c | c
  · cases c <;> rfl
  · rfl
theorem keys_eq (log : Moves) : (front G).keys log = keys (view log) := by
  unfold Front.keys keys view
  rw [List.filterMap_filterMap]
  congr 2
  funext ⟨m, r⟩
  rcases m with c | c
  · cases c <;> simp [front, Call.key]
  · simp [front]

theorem view_mono {a b : Moves} (h : a <:+ b) : view a <:+ view b := h.filterMap _
theorem of_view {log : Moves} {c r early} (h : (c, r) :: early <:+ view log) :
    ∃ early', (.inl c, r) :: early' <:+ log ∧ view early' = early := by
  induction log with
  | nil => simp [view] at h
  | cons x log ih =>
    obtain ⟨m, r'⟩ := x
    rcases m with c' | c'
    · rcases List.suffix_cons_iff.1 (show (c, r) :: early <:+ (c', r') :: view log from h) with e | e
      · cases e; exact ⟨log, List.suffix_rfl, rfl⟩
      · obtain ⟨l, a, b⟩ := ih e; exact ⟨l, a.trans (List.suffix_cons _ _), b⟩
    · obtain ⟨l, a, b⟩ := ih h; exact ⟨l, a.trans (List.suffix_cons _ _), b⟩
theorem did_view {log : Moves} {c : Call} {r} (h : (Sum.inl c, r) ∈ log) : Did (view log) c :=
  ⟨r, List.mem_filterMap.2 ⟨_, h, rfl⟩⟩

variable {G n}
theorem sound_of_inv {log st} (h : (front G).Inv n log st) : Sound G (view log) := by
  intro c r early he
  obtain ⟨early', hm, rfl⟩ := of_view he
  exact h.sound _ _ _ hm
/-- A signature that a move shows was asked of the key by a vote or by the call other, unless the key had leaked. -/
theorem asked {log st} (h : (front G).Inv n log st) (hf : ∀ i < n, ¬ Forged (S G) i st) {m r early}
    (hm : (m, r) :: early <:+ log) {pk msg sig} (hs : .shown pk msg sig ∈ (front G).shows m) (hv : G.verify pk msg sig)
    {i} (hi : (keys (view log))[i]? = some pk) (hc : ¬ Did (view early) (.corrupt i)) :
    (∃ T j s g, msg = message (S G) T j s ∧ Did (view early) (.vote i T j s g)) ∨ Did (view early) (.other i msg) := by
  rcases h.clean hf hm hs hv ((keys_eq G log).symm ▸ hi) with ⟨⟨c', r'⟩, hx, e⟩ | ⟨⟨c', r'⟩, hx, e⟩
  · rcases c' with c' | c'
    · cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.sign.injEq] at e
      · obtain ⟨rfl, rfl⟩ := e; exact .inl ⟨_, _, _, _, rfl, did_view hx⟩
      · obtain ⟨rfl, rfl⟩ := e; exact .inr (did_view hx)
    · cases e
  · rcases c' with c' | c'
    · cases c' <;> simp only [front, Call.key, Option.some.injEq, reduceCtorEq, KeyCall.leak.injEq] at e
      subst e; exact absurd (did_view hx) hc
    · cases e
theorem clean_of_inv {log st} (h : (front G).Inv n log st) (hf : ∀ i < n, ¬ Forged (S G) i st) : Clean G (view log) := by
  intro c r early he pk m sig hs hv i hi hc
  obtain ⟨early', hm, rfl⟩ := of_view he
  exact asked h hf hm hs hv hi hc
theorem true_items {log st} (h : (front G).Inv n log st) (hf : ∀ i < n, ¬ Forged (S G) i st) : ¬ FalseItem G log := by
  rintro ⟨c, r, early, i, hm, ⟨m, m1, m2⟩, hc, ho⟩
  obtain ⟨-, hk, -, hv⟩ := h.sound _ _ _ hm
  have e : c.key = m.key := by simp [Check.key, m1]
  rcases asked h hf hm (List.mem_singleton.2 rfl) hv (e ▸ m2) hc with ⟨T, j, s, g, x, -⟩ | d
  · exact other_uses (S G) _ _ _ _ hk T j s x
  · exact ho d
theorem hashed_sub {log : Moves} {x} (h : x ∈ hashed (view log)) : x ∈ inputs log := by
  obtain ⟨⟨c, r⟩, a, b⟩ := List.mem_flatMap.1 h
  obtain ⟨⟨m, r'⟩, a', e⟩ := List.mem_filterMap.1 a
  rcases m with c' | c'
  · cases e; exact List.mem_flatMap.2 ⟨_, a', b⟩
  · cases e

theorem safety_items : Safety := fun G n A hL => by
  let B (log : Moves) : Prop := ¬ ∀ x ∈ inputs log, ∀ y ∈ inputs log, (S G).hash x.1 x.2 = (S G).hash y.1 y.2 → x = y
  have inv : Leaves (fun r => (front G).Inv n r.1 r.2) ((run G A).serve (store (S G) n) ([], [])) := by
    unfold run
    rw [map_eq, serve_bind, answer_eq]
    exact leaves_bind ((front G).inv_run (S G) n A) fun r hr => hr
  have h := union_bound (S G) n (run G A)
    (fun log => Forked G (view log) ∨ (∃ z x y, From (view log) z x ∧ From (view log) z y ∧ ¬ Above G (view log) x y ∧
        ¬ Above G (view log) y x) ∨
      (∃ z h, From (view log) z h ∧ ¬ FinalFrom G (view log) z h) ∨ Framed (view log) ∨ FalseItem G log ∨
      Collides G log) B
    (leaves_mono inv fun r hr e => by
      by_contra hn
      push Not at hn
      have apart : ∀ x ∈ inputs r.1, ∀ y ∈ inputs r.1, (S G).hash x.1 x.2 = (S G).hash y.1 y.2 → x = y :=
        hn.2
      have hS := sound_of_inv hr
      have hC := clean_of_inv hr hn.1
      have hA : Apart G (view r.1) := fun x hx y hy => apart x (hashed_sub hx) y (hashed_sub hy)
      rcases e with e | ⟨_, _, _, hx, hy, a, b⟩ | ⟨_, _, hx, a⟩ | e | e | ⟨x, hx, y, hy, ne, e⟩
      · exact (core G _ hL hS hC hA).1 e
      · exact (LineZ.cmp hS hC hA hL (hx.line hS hC hA hL) (hy.line hS hC hA hL)).elim a b
      · exact a ((hx.line hS hC hA hL).final hL)
      · exact not_framed hS hC hA e
      · exact true_items hr hn.1 e
      · exact ne (apart x hx y hy e))
  have h2 := coll_ge (S G) (play G n A) inputs
  have e1 : ∀ P : Moves → Prop, (ex (play G n A) fun a => ind (P a)) =
      ex ((run G A).serve (store (S G) n) ([], [])) fun r => ind (P r.1) := fun P => ex_bind _ _ _
  rw [chance_map, e1]
  refine (real_of_le h (fun _ => wins_ne_top _ _) (ex_ind_ne_top _ _)).trans (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun i _ => (euf_eq _ _).ge
  · rw [← e1 B]
    exact h2

theorem few_queries : FewQueries := fun G n i _ _ pk hA =>
  forger_calls _ n i (calls_map (calls_serve (o' := KeyCall.signs) (fun m log => by
    unfold answer
    split
    · rcases m with c | c
      · refine calls_mono (calls_bind (shows_calls _ ((Consensus.front G).shown c)) fun _ =>
          calls_bind (a := c.signs.toNat) (b := 0) ?_ fun _ => trivial) (by simp)
        cases c <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial) hA _) _) pk

theorem posted_keys : PostedKeys := by
  intro G log duty true c r early i hm hk hi hc
  have d : Did (view early) (.other i (c.message G)) := by
    by_contra ho
    exact true ⟨c, r, early, i, hm, hi, hc, ho⟩
  obtain ⟨r', t, ht⟩ := did_iff.1 d
  rw [Check.message, hk] at ht
  exact (keys_prefix (suffix_of_cons ht)).subset
    (duty _ _ _ _ _ _ (ht.trans (view_mono ((List.suffix_cons _ _).trans hm))))

theorem approvals : Approvals := by
  intro G log T kind rest A true few hA hc
  set bad := {j ∈ range T.size | ¬ ∃ i, Holds (view log) T j i ∧ ¬ Did (view log) (.corrupt i) ∧
    ¬ Twice (view log) T 0 j i}
  have sub : A \ bad ⊆ {j ∈ A | ∃ i, Holds (view log) T j i ∧ ¬ Did (view log) (.corrupt i) ∧
      Did (view log) (.other i (0 :: 0 :: plain (T.domain (S G)) j (kind :: rest)))} := by
    intro j hj
    obtain ⟨a, b⟩ := mem_sdiff.1 hj
    obtain ⟨i, h1, h2, -⟩ : ∃ i, Holds (view log) T j i ∧ ¬ Did (view log) (.corrupt i) ∧ ¬ Twice (view log) T 0 j i := by
      by_contra no
      exact b (mem_filter.2 ⟨mem_range.2 (hA j a), no⟩)
    obtain ⟨sig, data, r, m⟩ := hc j a
    obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 m
    have hm : (Sum.inr (⟨T, j, kind, rest, sig, data⟩ : Check), r) :: t <:+ s ++ (Sum.inr ⟨T, j, kind, rest, sig, data⟩, r) :: t :=
      List.suffix_append _ _
    have ht := view_mono ((List.suffix_cons _ _).trans hm)
    refine mem_filter.2 ⟨a, i, h1, h2, ?_⟩
    by_contra no
    exact true ⟨_, r, t, i, hm, h1, fun d => h2 (d.mono ht), fun d => no (d.mono ht)⟩
  have c1 := card_le_card sub
  have c2 := le_card_sdiff bad A
  have c3 : bad.card ≤ faults T.size := few 0
  omega

end Consensus.Items
