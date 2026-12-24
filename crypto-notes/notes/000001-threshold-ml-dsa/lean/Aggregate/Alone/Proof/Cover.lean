import Aggregate.Circuit.Proof.Fidelity.TranscriptRound
import Aggregate.Circuit.Proof.Fidelity.WalkMain
import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
import Aggregate.Inner.Proof.GameBase.Ctl

/-! # From a tree that is not doomed to an accepted transcript on words -/

noncomputable section
namespace Aggregate.Alone.Cover
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown
open Aggregate.Iop.Fields (K)
variable {Row S A : Type} {nm : ℕ → Row → Row}

/-- The check follows its steps, words reach each of its messages, it reads rows in normal form alone, and it reads
at most `c` rows. -/
inductive Cov (nm : ℕ → Row → Row) : Iop Row S → List (Step K) → ℕ → Prop
  | refuse (ss c) : Cov nm (.done none) ss c
  | ret (s c) : Cov nm (.done (some s)) [] c
  | skip {p ss c} (ops) : Cov nm p ss c → Cov nm p (.skip ops :: ss) c
  | more {p ss c} (n) : Cov nm p ss c → Cov nm p (.more n :: ss) c
  | msg {M k ss c} (ops) (dec : List K → M) : (∀ a, ∃ ws, ws.length = lens ops ∧ k (dec ws) = k a) →
      (∀ a, Cov nm (k a) ss c) → Cov nm (.send M k) (.msg ops dec :: ss) c
  | cap {i k ss c} (n) : Cov nm (k ()) ss c → Cov nm (.commit i Unit k) (.cap i n :: ss) c
  | draw {C μ k ss c} (now later) (dec : List K → C) : Law (now ++ later).sum dec μ →
      (∀ x, Cov nm (k x) ss c) → Cov nm (.chal C μ k) (.draw now later dec :: ss) c
  | read {i t xs k ss c c'} : (∀ rows, k (fun h => nm i (rows h)) = k rows) → (∀ rows, Cov nm (k rows) ss c) →
      t + c ≤ c' → Cov nm (.read i t xs k) ss c'

theorem Cov.follows {p : Iop Row S} {ss c} (h : Cov nm p ss c) : FollowsQ p ss := by
  induction h with
  | refuse => exact .refuse _
  | ret s => exact .ret s
  | skip o _ ih => exact .skip o ih
  | more n _ ih => exact .more n ih
  | msg o dec _ _ ih => exact .msg o dec ih
  | cap n _ ih => exact .cap n ih
  | draw a b dec hl _ ih => exact .draw a b dec hl ih
  | read _ _ _ ih => exact .read ih

/-- Words reach each message of these steps. -/
def Onto (ss : List (Step K)) : Prop := ∀ s ∈ ss, match s with
  | .msg ops dec => ∀ a, ∃ ws, ws.length = lens ops ∧ dec ws = a
  | _ => True
theorem onto_nil : Onto [] := fun _ h => nomatch h
theorem onto_append {a b : List (Step K)} : Onto (a ++ b) ↔ Onto a ∧ Onto b := List.forall_mem_append
theorem onto_cons {a : Step K} {b} : Onto (a :: b) ↔ Onto [a] ∧ Onto b := onto_append (a := [a])
theorem onto_flatMap {ι} {l : List ι} {f : ι → List (Step K)} (h : ∀ i, Onto (f i)) : Onto (l.flatMap f) := fun s hs =>
  let ⟨i, _, hi⟩ := List.mem_flatMap.1 hs; h i s hi

/-- The same for a tree that reads no row, before any check. -/
structure CovP (p : Prot A) (ss : List (Step K)) : Prop where
  go : ∀ {Row S : Type} {nm : ℕ → Row → Row} {f : A → Iop Row S} {ts c},
    (∀ a, Cov nm (f a) ts c) → Cov nm (.after p f) (ss ++ ts) c
theorem CovP.of {p : Prot A} {ss} (h : Follows p ss) (ho : Onto ss) : CovP p ss := by
  refine ⟨fun hf => ?_⟩
  induction h with
  | refuse => exact .refuse _ _
  | ret s => exact hf s
  | skip o _ ih => exact .skip o (ih (onto_cons.1 ho).2)
  | more n _ ih => exact .more n (ih (onto_cons.1 ho).2)
  | msg o dec _ ih =>
    exact .msg o dec (fun a => let ⟨ws, l, e⟩ := ho _ List.mem_cons_self a; ⟨ws, l, by rw [e]⟩) fun a => ih a (onto_cons.1 ho).2
  | draw a b dec hl _ ih => exact .draw a b dec hl fun x => ih x (onto_cons.1 ho).2
theorem after_bind {B : Type} (q : A → Prot B) (f : B → Iop Row S) :
    ∀ p : Prot A, Iop.after (p.bind q) f = .after p fun a => .after (q a) f
  | .done none => rfl
  | .done (some _) => rfl
  | .send M k => congrArg (Iop.send M) (funext fun m => after_bind q f (k m))
  | .chal C μ k => congrArg (Iop.chal C μ) (funext fun m => after_bind q f (k m))
theorem CovP.bind {B : Type} {p : Prot A} {q : A → Prot B} {ss ts} (h : CovP p ss) (hq : ∀ a, CovP (q a) ts) :
    CovP (p.bind q) (ss ++ ts) := ⟨fun hf => by
  rw [after_bind, List.append_assoc]; exact h.go fun a => (hq a).go hf⟩
theorem CovP.check {p : Prot A} {ss} {b : Prop} {_ : Decidable b} (h : CovP p ss) : CovP (Prot.check b p) ss := ⟨fun hf => by
  unfold Prot.check; split
  exacts [h.go hf, .refuse _ _]⟩
theorem CovP.map {B : Type} {p : Prot A} {ss} (g : A → B) (h : CovP p ss) : CovP (p.map g) ss :=
  ⟨fun hf => by rw [Prot.map, after_bind]; exact h.go fun a => hf (g a)⟩

/-- The counts of words in the rounds that end. -/
def widths : ℕ → List (Step K) → List ℕ
  | _, [] => []
  | off, .skip ops :: ss => widths (off + lens ops) ss
  | off, .msg ops _ :: ss => widths (off + lens ops) ss
  | off, .cap _ n :: ss => widths (off + 7 * n) ss
  | off, .draw _ _ _ :: ss => off :: widths 0 ss
  | off, .more _ :: ss => widths off ss

/-- An accepted transcript that starts with the words `w`, whose caps are zero. -/
structure Play (nm : ℕ → Row → Row) (ds : List ℕ) (good : S → Prop) (p : Iop Row S) (ss : List (Step K)) (c n : ℕ)
    (ws : ℕ → ℕ → Row) (w : List K) (tr : List (List K × (Fin 224 → K))) (z : List K) (ws' : ℕ → ℕ → Row) (s : S)
    (L : List (ℕ × ℕ)) : Prop where
  kept : ∀ j < n, ws' j = ws j
  good : good s
  sizes : tr.map (·.1.length) = widths w.length ss
  first : w <+: (tr.map Prod.fst ++ [z]).headD []
  caps : ∀ x ∈ sites 0 w.length ss,
    (((tr.map Prod.fst ++ [z]).getD x.2.1 []).drop x.2.2.1).take x.2.2.2 = List.replicate x.2.2.2 0
  few : L.length ≤ c ∧ ∀ a ∈ L, a.2 < 2 ^ ds.getD a.1 0 ∧ a.1 < n + (sites 0 w.length ss).length
  takes : ∀ e : Trees K Row, (∀ a ∈ L, e.seen a.1 a.2 ∧ e.row a.1 a.2 = nm a.1 (ws' a.1 a.2)) →
    Takes e tr z s (readQ p ss w.length)

theorem play {ds : List ℕ} {good : S → Prop} {δ : ENNReal} {p : Iop Row S} {ss c} (h : Cov nm p ss c) :
    ∀ n ws (w : List K), Sound w.length ss → p.Ordered n → InnerGame.Within ds p → ¬ Doomed δ good (p.tree ws) →
      ∃ tr z ws' s L, Play nm ds good p ss c n ws w tr z ws' s L := by
  have hfol := h.follows
  induction h with
  | refuse => exact fun _ _ _ _ _ _ h => absurd trivial h
  | ret s c => exact fun n ws w _ _ _ h => ⟨[], w, ws, s, [], fun _ _ => rfl, not_not.1 h, rfl, List.prefix_rfl,
      fun _ h => (nomatch h), ⟨Nat.zero_le _, fun _ h => (nomatch h)⟩, fun _ _ => ⟨rfl, fun _ h => h.elim⟩⟩
  | @skip p ss c ops h ih =>
    intro n ws w hs ho hw hd
    have len : (w ++ List.replicate (lens ops) 0).length = w.length + lens ops := by simp
    obtain ⟨tr, z, ws', s, L, P⟩ := ih h.follows n ws (w ++ List.replicate (lens ops) 0) (len ▸ hs) ho hw hd
    exact ⟨tr, z, ws', s, L, P.kept, P.good, by have := P.sizes; rwa [len] at this, (List.prefix_append _ _).trans P.first, by have := P.caps; rwa [len] at this,
      by have := P.few; rwa [len] at this,
      fun e he => by rw [readQ_skip, ← len]; exact P.takes e he⟩
  | @more p ss c k h ih =>
    intro n ws w hs ho hw hd
    obtain ⟨tr, z, ws', s, L, P⟩ := ih h.follows n ws w (hs.1 ▸ hs.2) ho hw hd
    exact ⟨tr, z, ws', s, L, P.kept, P.good, P.sizes, P.first, P.caps, P.few,
      fun e he => by rw [readQ_more]; exact P.takes e he⟩
  | @msg M k ss c ops dec on h ih =>
    intro n ws w hs ho hw hd
    obtain ⟨a, ha⟩ := not_forall.1 hd
    obtain ⟨v, hv, e⟩ := on a
    have len : (w ++ v).length = w.length + lens ops := by simp [hv]
    obtain ⟨tr, z, ws', s, L, P⟩ := ih a (h a).follows n ws (w ++ v) (len ▸ hs) (ho a) (hw a) ha
    refine ⟨tr, z, ws', s, L, P.kept, P.good, by have := P.sizes; rwa [len] at this, (List.prefix_append _ _).trans P.first, by have := P.caps; rwa [len] at this,
      by have := P.few; rwa [len] at this,
      fun t ht => ?_⟩
    rw [readQ_msg]
    refine .send ?_
    rw [← len, ← hv, cut_of_prefix P.first, e]
    exact P.takes t ht
  | @cap i k ss c m h ih =>
    rintro n ws w hs ⟨rfl, ho⟩ hw hd
    obtain ⟨⟨u, _⟩, hu⟩ := not_forall.1 hd
    have len : (w ++ List.replicate (7 * m) 0).length = w.length + 7 * m := by simp
    obtain ⟨tr, z, ws', s, L, P⟩ := ih h.follows (i + 1) (Function.update ws i u) (w ++ List.replicate (7 * m) 0) (len ▸ hs)
      (ho _) (hw _) hu
    refine ⟨tr, z, ws', s, L, fun j hj => by rw [P.kept j (by omega), Function.update_of_ne hj.ne], P.good, by have := P.sizes; rwa [len] at this,
      (List.prefix_append _ _).trans P.first, fun x hx => ?_, ⟨P.few.1, fun a ha => ⟨(P.few.2 a ha).1, by
        have := (P.few.2 a ha).2; rw [len] at this; rw [sites, List.length_cons]; omega⟩⟩,
      fun e he => by rw [readQ_cap]; exact .commit (len ▸ P.takes e he)⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · have := cut_of_prefix P.first
      rwa [List.length_replicate, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD] at this
    · exact P.caps x (len ▸ hx)
  | @draw C μ k ss c now later dec _ h ih =>
    intro n ws w hs ho hw hd
    have fair := (walk_fair K Row S _ _ _ hfol hs).1
    rw [readQ_draw] at fair
    obtain ⟨y, hy⟩ : ∃ y : Fin 224 → K, ¬ Doomed δ good ((k (dec ((spots 0 0 (now ++ later)).map fun p =>
        if hp : p < 224 then y ⟨p, hp⟩ else 0))).tree ws) := by
      by_contra hn
      apply hd
      show Pr μ _ ≤ δ
      rw [← fair.1, Pr, PMF.toOuterMeasure_map_apply]
      refine le_of_eq_of_le (congrArg _ (Set.eq_empty_of_forall_notMem fun y hy => hn ⟨y, hy⟩)) (by simp)
    obtain ⟨tr, z, ws', s, L, P⟩ := ih _ (h _).follows n ws [] hs.2.2.2.2 (ho _) (hw _) hy
    refine ⟨(w, y) :: tr, z, ws', s, L, P.kept, P.good, congrArg (w.length :: ·) P.sizes, List.prefix_rfl,
      fun x hx => ?_, by rw [sites, sites_succ, List.length_map]; exact P.few, fun e he => by rw [readQ_draw]; exact .chal (P.takes e he)⟩
    rw [sites, sites_succ] at hx
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    exact P.caps x hx'
  | @read i t xs k ss c c' bl h hc ih =>
    intro n ws w hs ho hw hd
    obtain ⟨tr, z, ws', s, L, P⟩ := ih _ (h _).follows n ws w hs (ho.2 _) (hw.2 _) hd
    refine ⟨tr, z, ws', s, List.ofFn (fun a => (i, xs a)) ++ L, P.kept, P.good, P.sizes, P.first, P.caps,
      ⟨by have := P.few.1; simp; omega, fun a ha => ?_⟩, fun e he => ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 ha; exact ⟨hw.1 a, ho.1.trans_le (Nat.le_add_right _ _)⟩
      · exact P.few.2 a ha
    · have one := fun a => he (i, xs a) (List.mem_append_left _ (List.mem_ofFn.2 ⟨a, rfl⟩))
      rw [readQ_read]
      refine .read (fun a => (one a).1) ?_
      rw [show (fun a => e.row i (xs a)) = fun a => nm i (ws i (xs a)) from funext fun a => by
        rw [(one a).2, P.kept i ho.1], bl]
      exact P.takes e fun a ha => he a (List.mem_append_right _ ha)

/-! ## The calls of each round -/

theorem few {m : Mach K} (h : Reach limbs 0 0 m) :
    (m.called = false → m.log = []) ∧ ∀ r ∈ m.log, r.length ≤ r.flatten.length + 1 := by
  have call : ∀ m : Mach K, (m.pend ≠ [] ∨ m.log = []) → (∀ r ∈ m.log, r.length ≤ r.flatten.length + 1) →
      ∀ r ∈ (m.call limbs).log, r.length ≤ r.flatten.length + 1 := fun m a b r hr => by
    simp only [Mach.call] at hr
    split_ifs at hr
    · rcases List.mem_cons.1 hr with rfl | hr
      exacts [by simp, b r hr]
    · rcases List.mem_cons.1 hr with rfl | hr
      · cases e : m.log with
        | nil => simp
        | cons x l =>
          have := b x (e ▸ List.mem_cons_self)
          have := List.length_pos_iff.2 (a.resolve_right (by simp [e]))
          simp only [List.headD_cons, List.length_cons, List.flatten_cons, List.length_append]; omega
      · exact b r (List.mem_of_mem_tail hr)
  induction h with
  | init => exact ⟨fun _ => rfl, fun _ h => nomatch h⟩
  | @absorb m w _ ih =>
    unfold Mach.absorb
    split
    · exact ⟨fun h => by simp [Mach.call] at h, call m (.inl (List.ne_nil_of_length_pos (by omega))) ih.2⟩
    · exact ih
  | call _ hp ih => exact ⟨fun h => by simp [Mach.call] at h, call _ (.inl hp) ih.2⟩
  | @squeeze m n ws m' _ h ih =>
    unfold Mach.squeeze at h
    dsimp only at h
    split_ifs at h with a b <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    · exact ⟨fun h => by simp [Mach.call] at h, call m (b.imp List.length_pos_iff.1 ih.1) ih.2⟩
    all_goals exact ih

theorem dry_rounds : ∀ (ss : List (Step K)) {m : Mach K}, Reach limbs 0 0 m → (m.since = [] → m.called = true) →
    Sound m.since.length ss → ∃ rs, (dry ss m).ended = rs ++ m.ended ∧
      rs.reverse.map (·.flatten.length) = widths m.since.length ss ∧
      ∀ r ∈ rs, (∀ b ∈ r, b.length ≤ 16) ∧ r.length ≤ r.flatten.length + 1
  | [], _, _, _, _ => ⟨[], rfl, rfl, fun _ h => nomatch h⟩
  | .skip ops :: ss, m, r, c, s | .msg ops _ :: ss, m, r, c, s => by
    obtain ⟨a1, a2, a3, a4⟩ := fed_absorbs (X := limbs) (salt := 0) (tag := 0) rounds_chain ops m
      (ws := List.replicate (lens ops) 0) (by simp) r
    have := dry_rounds ss a1 (fun e => a4 (c (List.append_eq_nil_iff.1 (a3 ▸ e)).1)) (by rw [a3, List.length_append, List.length_replicate]; exact s)
    rw [a2, a3, List.length_append, List.length_replicate] at this
    exact this
  | .cap _ n :: ss, m, r, c, s => by
    obtain ⟨a1, a2, a3, a4⟩ := fed_digests (X := limbs) (salt := 0) (tag := 0) rounds_chain m (n := n)
      (ws := List.replicate (7 * n) 0) (by simp) r
    have := dry_rounds ss a1 (fun e => a4 (c (List.append_eq_nil_iff.1 (a3 ▸ e)).1)) (by rw [a3, List.length_append, List.length_replicate]; exact s)
    rw [a2, a3, List.length_append, List.length_replicate] at this
    exact this
  | .more n :: ss, m, r, c, s => by
    have h0 : m.since = [] := List.length_eq_zero_iff.1 s.1
    rw [dry]
    cases h : m.squeeze limbs n with
    | none => exact dry_rounds ss (m := m) r c (by rw [h0]; exact s.2)
    | some a =>
      obtain ⟨r₁, c₁, s₁, e₁⟩ := squeezes_keep rounds_chain (l := [n]) (m' := a.2) (ws := a.1) r (c h0) h0
        (by simp [squeezes, h])
      have := dry_rounds ss r₁ (fun _ => c₁) (by rw [s₁]; exact s.2)
      rw [e₁, s₁.trans h0.symm] at this
      exact this
  | .draw now later _ :: ss, m, r, c, ⟨h0, hn, hs, hp, s⟩ => by
    have ne : m.since ≠ [] := List.length_pos_iff.1 h0
    obtain ⟨n, l, rfl⟩ := List.exists_cons_of_ne_nil hn
    have n7 := hs n (by simp)
    obtain ⟨⟨v, m₁⟩, ha⟩ : ∃ a, m.squeeze limbs n = some a := by
      unfold Mach.squeeze
      dsimp only
      rw [if_neg (not_not.2 n7)]
      split_ifs with b c d
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · have p : m.pend = [] := List.length_eq_zero_iff.1 (by have := (not_or.1 b).1; omega)
        have := (fresh_place r p ne).2
        omega
      · exact ⟨_, rfl⟩
    obtain ⟨a, older, p, ec, -, -, -, -, -, b16, f⟩ := ((rounds_chain K Q limbs 0 0).1 m r).2.2.2.2.2.2 n v m₁ ha
    rw [if_neg fun x => ne x.1] at f
    obtain ⟨rfl, fc, -⟩ := f
    have r₁ : Reach limbs 0 0 m₁ := .squeeze r ha
    have nw := squeeze_new r ne ha
    have af := squeeze_after ha
    obtain ⟨m₂, h₂⟩ := squeezes_on rounds_chain (l := l ++ later) r₁ af.1 af.2 ec
      (fun k hk => hs k (List.mem_cons_of_mem _ hk)) (fun q hq => hp q (by
        rw [nw.1, nw.2] at hq
        rw [List.cons_append, spots, if_neg (by omega), Nat.zero_add n]
        exact List.mem_append_right _ hq))
    rw [squeezes_two] at h₂
    obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.1 h₂
    obtain ⟨k1, k2, k3, k4⟩ := squeezes_keep rounds_chain (ws := b.1) (m' := b.2) r₁ af.1 af.2 hb
    have sq : squeezes limbs (n :: l) m = some (v ++ b.1, b.2) := by rw [squeezes, ha, Option.bind_some, hb]; rfl
    obtain ⟨rs, e1, e2, e3⟩ := dry_rounds ss k1 (fun _ => k2) (by rw [k3]; exact s)
    rw [k3] at e2
    refine ⟨rs ++ [a], by rw [dry, sq, Option.map_some, Option.getD_some, e1, k4, ec]; simp, ?_, fun x hx => ?_⟩
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, e2, widths, ← fc]
      simp [List.length_flatten, List.map_reverse, List.sum_reverse]
    · rcases List.mem_append.1 hx with hx | hx
      · exact e3 x hx
      · obtain rfl := List.mem_singleton.1 hx
        refine ⟨b16, (few r₁).2 x ?_⟩
        have : x ∈ m₁.ended := ec ▸ List.mem_cons_self
        unfold Mach.ended at this
        split_ifs at this
        exacts [this, List.mem_of_mem_tail this]

end Aggregate.Alone.Cover
