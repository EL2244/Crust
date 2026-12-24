import Seed.Proof.SessionKemPath
import Seed.Proof.SessionKemTree
/-! # Guesses of a long-term secret and of a planted key -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Uq Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn]

variable {W W' : World w} {z : Draws w Dg Y} {σ : State w Dg} {xs ys : List (KCall w Dg)} {real : Bool}
  {a : Dg → V → F → F → K → K} {b : Dg → F → F → K → Point p w.τ} {N : ℕ}

theorem ops_congr (h : ∀ x, W'.fr.ek x = W.fr.ek x) (x : KCall w Dg) : ops W' (z.re a b) σ x = ops W z σ x := by
  rcases x with x | _ | _ | _ | _
  · cases x with
    | round π x =>
      have e : Acts W' (z.re a b) σ π x ↔ Acts W z σ π x := by
        refine and_congr Iff.rfl ?_
        unfold Uses
        rw [show ((kplan W' (z.re a b)).kem.keygen (kenv W' (z.re a b) π (listOf (z.re a b) σ π x)).seed).1 =
          ((kplan W z).kem.keygen (kenv W z π (listOf z σ π x)).seed).1 from h (.inl π)]
        rfl
      simp only [ops, e, roundOps, h]
      rfl
    | _ => rfl
  all_goals rfl
theorem slot_mem {x : KCall w Dg} {ek r i j t} (h : Op.slot ek r i j t ∈ ops W z σ x) :
    ∃ π y, x = .game (.round π y) ∧ Acts W z σ π y ∧ r = (w.attempt π, listOf z σ π y) ∧ i = w.point π ∧
      j ∈ p.committee r.1 ∧ (t = false ∧ (∃ vk, r.2 j = some (ek, vk)) ∨
        t = true ∧ ek = W.fr.ek (.inr (p.party r.1 j))) := by
  rcases x with x | _ | _ | _ | _
  · cases x with
    | round π y =>
      simp only [ops] at h
      split_ifs at h with hA
      swap
      · cases h
      refine ⟨π, y, rfl, hA, ?_⟩
      simp only [roundOps, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_union, Option.mem_toFinset,
        Option.mem_def, Option.map_eq_some_iff, and_false, exists_false, or_false] at h
      obtain ⟨l, hl, h | ⟨v, hv, h⟩ | ⟨l', -, h⟩⟩ := h
      · cases h; exact ⟨rfl, rfl, hl, .inr ⟨rfl, rfl⟩⟩
      · cases h; exact ⟨rfl, rfl, hl, .inl ⟨rfl, v.2, hv⟩⟩
      · split at h
        · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
          cases h
        · cases h
    | vote => simp only [ops, mem_singleton] at h; split_ifs at h
    | _ => simp [ops] at h
  all_goals simp [ops] at h
theorem dec_mem {x : KCall w Dg} {c t} (h : Op.dec c t ∈ ops W z σ x) : t ∈ x.ciphertexts := by
  rcases x with x | _ | _ | _ | _
  · cases x with
    | round π y =>
      simp only [ops] at h
      split_ifs at h with hA
      swap
      · cases h
      simp only [roundOps, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_union, Option.mem_toFinset,
        Option.mem_def, Option.map_eq_some_iff, and_false, exists_false] at h
      obtain ⟨l, hl, ⟨v, hv, h⟩ | ⟨l', -, h⟩⟩ := h
      · cases h
        exact List.mem_filterMap.2 ⟨l, mem_toList.2 hl, by rw [hv]; rfl⟩
      · split at h
        · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
          cases h
        · cases h
    | vote =>
      simp only [ops, mem_singleton] at h
      split_ifs at h
      cases h
      exact List.mem_singleton_self _
    | _ => simp [ops] at h
  all_goals simp [ops] at h
theorem val_mem {x : KCall w Dg} {κ : K} (h : x.key = some κ) : Op.val κ ∈ ops W z σ x := by
  rcases x with x | _ | _ | _ | _
  · cases x <;> cases h <;> exact mem_singleton_self _
  all_goals cases h
/-- A round that acts leaves its process in the run of its join list. -/
theorem acts_run {π y} (h : Acts W z σ π y) : 2 ≤ ((kstep W z σ (.game (.round π y))).mem π).rank ∧
    ((kstep W z σ (.game (.round π y))).mem π).joins = listOf z σ π y := by
  obtain ⟨hA, hU⟩ := h
  rw [kstep_round]
  unfold Uses at hU
  split_ifs at hU with hl
  · have e : listOf z σ π y = listIn (τ := τ w Dg) (w.attempt π) (inbox z σ π y) := if_pos hl
    have : ∃ t, kout W z σ π y = some ({ σ.mem π with last := some .deal, joins := listOf z σ π y }, t) := by
      rw [kout_eq, if_pos hA]
      simp only [round, hl]
      rw [e] at hU ⊢
      exact ⟨_, if_pos hU.2⟩
    obtain ⟨t, ht⟩ := this
    simp only [ht, Function.update_self]
    exact ⟨le_rfl, trivial⟩
  · have h2 : 2 ≤ (σ.mem π).rank := by
      have := hU.1
      unfold Member.rank
      rcases e : (σ.mem π).last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Step.rank]
    rcases ho : kout W z σ π y with _ | ⟨m, t⟩
    · exact ⟨h2, hU.2.symm⟩
    · have ext := (round_ext (kout_round ho).2).1
      simp only [Function.update_self]
      exact ⟨h2.trans ext.rank, (ext.joins h2).trans hU.2.symm⟩

/-- The draws with the slices of both tables at the keys u and g swapped. -/
abbrev Draws.swap (z : Draws w Dg Y) (u g : K) : Draws w Dg Y :=
  z.re (fun δ v j h κ => z.key δ v j h (Equiv.swap u g κ)) fun δ i j κ => z.stream δ i j (Equiv.swap u g κ)
theorem swap_back (u g : K) : (z.swap u g).swap g u = z := by
  cases z
  simp only [Draws.swap, Draws.re, Equiv.swap_comm g u, Equiv.swap_apply_self]
theorem agree_swap {o : Op w} {u g : K} (h1 : o.ct W' = o.ct W)
    (h2 : o.key W' = g ∧ o.key W = u ∨ o.key W' = o.key W ∧ o.key W ≠ u ∧ o.key W ≠ g) :
    Agree W W' z (z.swap u g).key (z.swap u g).stream o := by
  have : Equiv.swap u g (o.key W') = o.key W := by
    rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
    · rw [e1, e2, Equiv.swap_apply_right]
    · rw [e1, Equiv.swap_apply_of_ne_of_ne e2 e3]
  exact ⟨h1, fun δ i j => congrArg (z.stream δ i j) this, fun δ v j h => congrArg (z.key δ v j h) this⟩

/-- The answers of a family of worlds. -/
abbrev repOf {Ω : Type} (real : Bool) (f : Ω → World w) (g : Ω → Draws w Dg Y) :
    Tree.Rep Ω (KCall w Dg) (KCall.Reply Y) := fun ω => answerOf (f ω).fr real (g ω)
/-- A family of worlds in which the places that Own names hold the key get ω, and no other place reads it. -/
theorem owned_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (hN : ∀ s, #(p.committee s) ≤ N) (f : Ω → World w)
    (g : Ω → Draws w Dg Y) (get : Ω → K) (set : Ω → K → Ω) (Own : Ω → Op w → Prop) (live : Ω → State w Dg → Prop)
    (get_set : ∀ ω u, get (set ω u) = u) (back : ∀ ω u, set (set ω u) (get ω) = ω)
    (hg : ∀ ω u, g (set ω u) = (g ω).swap (get ω) u) (hek : ∀ ω u x, (f (set ω u)).fr.ek x = (f ω).fr.ek x)
    (ho : ∀ ω u o, (Own (set ω u) o ↔ Own ω o) ∧ o.ct (f (set ω u)) = o.ct (f ω) ∧
      (Own ω o → o.key (f ω) = get ω) ∧ (¬ Own ω o → o.key (f (set ω u)) = o.key (f ω)))
    (hl : ∀ ω σ σ', Later σ σ' → live ω σ' → live ω σ)
    (hs : ∀ ω u σ x, live ω σ → Shows (f ω) (f (set ω u)) (g ω) σ x)
    (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (q c : ℕ) (hq : 𝒜.Calls (fun _ => true) q) (hc : 𝒜.Calls isRound c) :
    (Tree.prob (repOf real f g) 𝒜 fun _ ω xs => ∃ x ys, x :: ys <:+ xs ∧ live ω (kst (f ω) (g ω) ys) ∧
      x.key = some (get ω) ∧ ¬ Own ω (.val (get ω))).toReal ≤ 2 * (q + (N + 2) ^ 2 * c) / Fintype.card K := by
  have main := Tree.guess_le (repOf real f g) get set
    (fun ω xs x => ((ops (f ω) (g ω) (kst (f ω) (g ω) xs) x).filter (¬ Own ω ·)).image (·.key (f ω)))
    (fun ω xs => live ω (kst (f ω) (g ω) xs)) isRound ((N + 2) ^ 2) get_set back
    (fun ω xs x => card_image_le.trans ((card_filter_le _ _).trans (card_ops hN x)))
    (fun ω xs ys h => hl ω _ _ (later_kst h)) (fun ω u xs h0 h1 h2 => ?_) 𝒜 q c hq hc
  · refine (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ fun _ ω xs ⟨x, ys, a, b, c, d⟩ =>
      ⟨x, ys, a, b, mem_image.2 ⟨_, mem_filter.2 ⟨val_mem c, d⟩, rfl⟩⟩)).trans (main.trans (le_of_eq ?_))
    push_cast
    rfl
  have al : ∀ x ys, x :: ys <:+ xs →
      Alike (f ω) (f (set ω u)) (g ω) ((g ω).swap (get ω) u).key ((g ω).swap (get ω) u).stream ys x := fun x ys hx => by
    refine ⟨fun o hm => agree_swap (ho ω u o).2.1 ?_,
      hs ω u _ x (hl ω _ _ (later_kst ((List.suffix_cons _ _).trans hx)) h0)⟩
    by_cases e : Own ω o
    · exact .inl ⟨((ho (set ω u) u o).2.2.1 ((ho ω u o).1.2 e)).trans (get_set ω u), (ho ω u o).2.2.1 e⟩
    · have : o.key (f ω) ∈ Tree.seen (fun xs x => ((ops (f ω) (g ω) (kst (f ω) (g ω) xs) x).filter
          (¬ Own ω ·)).image (·.key (f ω))) xs := Tree.mem_seen.2 ⟨x, ys, hx, mem_image.2 ⟨o,
              mem_filter.2 ⟨hm, e⟩, rfl⟩⟩
      exact .inr ⟨(ho ω u o).2.2.2 e, fun e' => h1 (e' ▸ this), fun e' => h2 (e' ▸ this)⟩
  refine ⟨fun x ys hx => ?_, fun x => ?_⟩
  · simp only [repOf, hg]
    exact answer_congr (hek ω u) fun y zs hy => al y zs (hy.trans hx)
  · simp only [hg]
    rw [show kst (f (set ω u)) ((g ω).swap (get ω) u) xs = _ from kst_congr (hek ω u) al, ops_congr (hek ω u),
      filter_congr fun o _ => not_congr (ho ω u o).1]
    exact image_congr fun o h => (ho ω u o).2.2.2 (mem_filter.1 h).2

variable (kem : Kem Sd Cn EK DK Ct K)
/-- The world of the game. -/
abbrev RW (x : Secrets w) : World w := (x, onSeeds kem)
/-- The call hands H the secret of an uncorrupted party. -/
theorem lasting_le (hN : ∀ s, #(p.committee s) ≤ N) (a : P) (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (q c : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hc : 𝒜.Calls isRound c) :
    (Tree.prob (repOf real (fun y : Secrets w × Draws w Dg Y => RW kem y.1) (·.2)) 𝒜 fun _ y xs =>
      ∃ x ys, x :: ys <:+ xs ∧ a ∉ (kst (RW kem y.1) y.2 ys).book.corrupt ∧ x.key = some (y.1.2.1 a)).toReal ≤
      2 * (q + (N + 2) ^ 2 * c) / Fintype.card K := by
  refine le_trans (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ fun _ y xs ⟨x, ys, h1, h2, h3⟩ =>
    ⟨x, ys, h1, h2, h3, by simp⟩)) (owned_le hN (fun y : Secrets w × Draws w Dg Y => RW kem y.1) (·.2)
    (fun y => y.1.2.1 a) (fun y u => ((y.1.1, Function.update y.1.2.1 a u, y.1.2.2), y.2.swap (y.1.2.1 a) u))
    (fun _ o => o = .own a) (fun _ σ => a ∉ σ.book.corrupt) (fun _ _ => by simp) (fun y u => ?_)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun y u o => ⟨Iff.rfl, by cases o <;> rfl, fun e => by rw [e]; rfl, fun e => ?_⟩)
    (fun _ _ _ h h' e => h' (h.corrupt e)) (fun y u σ x h => ?_) 𝒜 q c hq hc)
  · simp only [Function.update_self, Function.update_idem, Function.update_eq_self, swap_back]
  · cases o with
    | own a' => exact Function.update_of_ne (fun e' : a' = a => e (by rw [e'])) ..
    | _ => rfl
  · rcases x with x | _ | _ | a' | _
    · cases x <;> first | trivial | exact fun _ _ _ _ _ _ _ => rfl
    · trivial
    · exact fun _ => rfl
    · exact fun e => Function.update_of_ne (fun e' : a' = a => h (e' ▸ e)) ..
    · exact fun _ => rfl
end Seed.Session.Real
