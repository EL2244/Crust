import Twins.ExtractionStep
/-! An accepting run of TV: visited links, the unfolding (deterministic part of the unfolding theorem). -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D D' E : L T} {B : T.C → Option T.V}

theorem ask_iff {k e v} : run B (S.ask k e) = some v ↔ ∃ c, S.enc k e = some c ∧ B c = some v := by
  unfold ask; split <;> simp_all [Option.bind_eq_some_iff]
theorem cls_of_parse {c e} (h : S.parse c = some e) : S.cls c = e.cls := by simp [cls, h]
theorem Ev.noClash (h : Free S.Ev D) : Free S.Clash D := h.mono fun _ _ _ => .inl
theorem Ev.noLate (h : Free S.Ev D) : Free S.LatePair D := h.mono fun _ _ _ e => .inr (.inr (.inl e))

/-- (i, R) hashes to g -/
def Hashed (S : Sys T) (B : T.C → Option T.V) (i : T.Id) (R : T.Rec) (g : T.G) : Prop :=
  ∃ v, run B (S.ask none (.rcd i R)) = some v ∧ S.dg v = g
/-- all pairs of (i, R) are called and true -/
def Opened (S : Sys T) (B : T.C → Option T.V) (i : T.Id) (R : T.Rec) : Prop :=
  ∀ q ∈ S.pairs i R, ∃ w ∈ B q.1, S.ok q.2 w
/-- each link of X has a record that hashes to it, with true v0, true pairs and links in X -/
def Closed (S : Sys T) (B : T.C → Option T.V) (X : Link T → Prop) : Prop :=
  ∀ l, X l → ∃ R, S.Hashed B l.id R l.lam ∧ l.v0 = S.ev R l.xi ∧ S.Opened B l.id R ∧ ∀ k ∈ S.links l.id R, X k
def Seen (S : Sys T) (B : T.C → Option T.V) (l : Link T) : Prop := ∃ X, S.Closed B X ∧ X l
/-- a record under the digest g was visited in full -/
def Done (S : Sys T) (B : T.C → Option T.V) (g : T.G) : Prop :=
  ∃ i R, S.Hashed B i R g ∧ S.Opened B i R ∧ ∀ k ∈ S.links i R, S.Seen B k

theorem seen_closed : S.Closed B (S.Seen B) := fun l ⟨X, c, x⟩ =>
  let ⟨R, a, b, o, k⟩ := c l x; ⟨R, a, b, o, fun j m => ⟨X, c, k j m⟩⟩

theorem Hashed.uniq (k : S.Keys D) (h : Free S.Clash D) {i i' R R' g} (a : S.Hashed (get D) i R g)
    (b : S.Hashed (get D) i' R' g) : i = i' ∧ R = R' := by
  obtain ⟨v, a, rfl⟩ := a
  obtain ⟨v', b, e⟩ := b
  obtain ⟨c, a1, a2⟩ := ask_iff.1 a
  obtain ⟨c', b1, b2⟩ := ask_iff.1 b
  have p := cls_of_parse (parse_cell k (e := .rcd i R) a1)
  have p' := cls_of_parse (parse_cell k (e := .rcd i' R') b1)
  have := Sys.uniq h (get_mem a2) (get_mem b2) (by rw [p]; simp [Ent.cls]) (p.trans p'.symm) e.symm
  cases this
  have := k.inj (.rcd i R) (.rcd i' R') c a1 b1
  cases this; exact ⟨rfl, rfl⟩

theorem visit_ind (S : Sys T) (Rs : T.G → Option T.Rec) {mo : Finset T.G → List (Link T) → Prop} (nil : ∀ A, mo A [])
    (cons : ∀ A l ls, (∀ R, l.lam ∈ A → mo (A.erase l.lam) (S.links l.id R ++ ls)) → mo A ls → mo A (l :: ls))
    (A ls) : mo A ls := by
  induction A using Finset.strongInductionOn generalizing ls with
  | _ A ih =>
    induction ls with
    | nil => exact nil A
    | cons l ls ih' => exact cons A l ls (fun R m => ih _ (Finset.erase_ssubset m) _) ih'

theorem each_pairs {l : List (T.C × T.Tst)} {x} :
    run B (each (fun q => .call q.1 fun w => test (S.ok q.2 w)) l) = some x ↔ ∀ q ∈ l, ∃ w ∈ B q.1, S.ok q.2 w := by
  simp [Option.bind_eq_some_iff]

theorem visit_cons {Rs A l ls} : run B (S.visit Rs A (l :: ls)) = some () ↔
    ∃ R, Rs l.lam = some R ∧ S.Hashed B l.id R l.lam ∧ l.v0 = S.ev R l.xi ∧
      if l.lam ∈ A then S.Opened B l.id R ∧ run B (S.visit Rs (A.erase l.lam) (S.links l.id R ++ ls)) = some ()
      else run B (S.visit Rs A ls) = some () := by
  rw [visit]
  split
  · simp_all
  · rename_i R e
    simp only [e, Option.some.injEq, exists_eq_left', run_bind_some, run_test, Hashed, Opened]
    split_ifs with m
    · simp only [run_bind_some, each_pairs]
      exact ⟨fun ⟨v, a, _, b, _, c, d⟩ => ⟨⟨v, a, b.1⟩, b.2, c, d⟩,
        fun ⟨⟨v, a, b⟩, c, d, e⟩ => ⟨v, a, (), ⟨b, c⟩, (), d, e⟩⟩
    · exact ⟨fun ⟨v, a, _, b, d⟩ => ⟨⟨v, a, b.1⟩, b.2, d⟩, fun ⟨⟨v, a, b⟩, c, e⟩ => ⟨v, a, (), ⟨b, c⟩, e⟩⟩

theorem visit_raw {Rs A ls} (r : run B (S.visit Rs A ls) = some ()) : ∃ X : Link T → Prop, (∀ l ∈ ls, X l) ∧
    ∀ l, X l → ∃ R, Rs l.lam = some R ∧ S.Hashed B l.id R l.lam ∧ l.v0 = S.ev R l.xi ∧
      (l.lam ∈ A → ∃ i, S.Hashed B i R l.lam ∧ S.Opened B i R ∧ ∀ k ∈ S.links i R, X k) := by
  induction A, ls using S.visit_ind Rs with
  | nil A => exact ⟨fun _ => False, by simp, by simp⟩
  | cons A l ls ih1 ih2 =>
    obtain ⟨R, e, a, b, c⟩ := visit_cons.1 r
    split_ifs at c with m
    · obtain ⟨X, x1, x2⟩ := ih1 R m c.2
      have o : ∃ i, S.Hashed B i R l.lam ∧ S.Opened B i R ∧ ∀ k ∈ S.links i R, k = l ∨ X k :=
        ⟨_, a, c.1, fun k n => .inr (x1 k (List.mem_append_left _ n))⟩
      refine ⟨fun k => k = l ∨ X k, fun k n => (List.mem_cons.1 n).imp_right fun n =>
        x1 k (List.mem_append_right _ n), ?_⟩
      rintro k (rfl | x)
      · exact ⟨R, e, a, b, fun _ => o⟩
      · obtain ⟨R', e', a', b', c'⟩ := x2 k x
        refine ⟨R', e', a', b', fun n => ?_⟩
        by_cases q : k.lam = l.lam
        · rw [q] at e' ⊢; cases e.symm.trans e'; exact o
        · obtain ⟨i, j1, j2, j3⟩ := c' (Finset.mem_erase.2 ⟨q, n⟩)
          exact ⟨i, j1, j2, fun k n => .inr (j3 k n)⟩
    · obtain ⟨X, x1, x2⟩ := ih2 c
      refine ⟨fun k => k = l ∨ X k, fun k n => (List.mem_cons.1 n).imp_right (x1 k), ?_⟩
      rintro k (rfl | x)
      · exact ⟨R, e, a, b, fun n => absurd n m⟩
      · obtain ⟨R', e', a', b', c'⟩ := x2 k x
        exact ⟨R', e', a', b', fun n => let ⟨i, j1, j2, j3⟩ := c' n; ⟨i, j1, j2, fun k n => .inr (j3 k n)⟩⟩

/-- **Visit soundness.** Digests outside A were visited before. -/
theorem visit_sound (k : S.Keys D) (h : Free S.Clash D) {Rs A ls} (r : run (get D) (S.visit Rs A ls) = some ())
    (d : ∀ g R, Rs g = some R → g ∉ A → S.Done (get D) g) : ∀ l ∈ ls, S.Seen (get D) l := by
  obtain ⟨X, x1, x2⟩ := visit_raw r
  refine fun l m => ⟨fun k => X k ∨ S.Seen (get D) k, ?_, .inl (x1 l m)⟩
  rintro l (x | x)
  · obtain ⟨R, e, a, b, c⟩ := x2 l x
    by_cases n : l.lam ∈ A
    · obtain ⟨i, j1, j2, j3⟩ := c n
      cases (a.uniq k h j1).1
      exact ⟨R, a, b, j2, fun k n => .inl (j3 k n)⟩
    · obtain ⟨i, R', j1, j2, j3⟩ := d _ R e n
      obtain ⟨rfl, rfl⟩ := a.uniq k h j1
      exact ⟨R, a, b, j2, fun k n => .inr (j3 k n)⟩
  · obtain ⟨R, a, b, c, d⟩ := seen_closed l x
    exact ⟨R, a, b, c, fun k n => .inr (d k n)⟩

/-- settled: the conditions that the unfolding proof keeps at each node -/
def Settled (S : Sys T) (D : L T) (u : Node T) : Prop := ∃ o, S.Semi D u o ∧ S.Seen (get D) (S.link u o.2)

theorem Settled.of_TV (k : S.Keys D) (h : Free S.Clash D) {u Rs} (r : run (get D) (S.TV u Rs) = some ()) :
    S.Settled D u := by
  simp only [TV, run_bind_some, run_test] at r
  obtain ⟨o, a, _, b, c⟩ := r
  refine ⟨o, ⟨a, b⟩, visit_sound k h c (fun g R e n => absurd ?_ n) _ List.mem_cons_self⟩
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, get_mem e, rfl⟩)

theorem Settled.step (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u} (s : S.Settled D u) :
    ∃ W z, S.Fine D u W z ∧ ∀ c ∈ (S.frame u.id W).kids, S.Settled D c ∧ S.time D c < S.time D u := by
  obtain ⟨o, a, b⟩ := s
  obtain ⟨R, ⟨v, r, g⟩, v0, t, n⟩ := seen_closed _ b
  obtain ⟨W, z, f, -, out, e, c⟩ := Sys.step H k h a r g v0 t
  refine ⟨W, z, f, fun x m => ⟨⟨out x, (c x m).1, n _ ?_⟩, (c x m).2⟩⟩
  exact e ▸ List.mem_map.2 ⟨x, m, rfl⟩

theorem Settled.unf (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u} (s : S.Settled D u) : S.Unf D u := by
  induction e : S.time D u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    obtain ⟨W, z, f, c⟩ := s.step H k h
    exact .mk f fun x m => ih _ (e ▸ (c x m).2) (c x m).1 rfl

theorem Settled.child (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u c} (s : S.Settled D u) (x : S.Child D u c) :
    S.Settled D c ∧ S.time D c < S.time D u := by
  obtain ⟨W, z, f, n⟩ := s.step H k h
  obtain ⟨W', a, b⟩ := x
  cases f.tab.symm.trans a
  exact n c b

theorem Settled.reach (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u a} (s : S.Settled D u)
    (r : Relation.ReflTransGen (S.Child D) u a) : S.Settled D a := by
  induction r with
  | refl => exact s
  | tail _ x ih => exact (ih.child H k h x).1

/-- An accepted twin proof unfolds. -/
theorem unf (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u Rs} (r : run (get D) (S.TV u Rs) = some ()) :
    S.Unf D u := (Settled.of_TV k (Ev.noClash h) r).unf H k h

theorem chn_below {A} {f : Look T} {d} {side : ℕ → T.G → T.M → A} {n j g t} (lt : j < n)
    (e : chn f d side n g = some t) : t ≠ [] ∧ ∃ g' x t', f (.step d j, g') = some x ∧
      chn f d side (j + 1) g' = some t' ∧ t'.getLast? = t.getLast? := by
  induction n generalizing g t with
  | zero => cases lt
  | succ n ih =>
    have e0 := e
    unfold chn at e
    split at e
    · rename_i p m v q
      obtain ⟨t0, a, rfl⟩ := Option.map_eq_some_iff.1 e
      refine ⟨by simp, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with l | rfl
      · obtain ⟨ne, g', x, t', b, c, d⟩ := ih l a
        exact ⟨g', x, t', b, c, by rw [d, List.getLast?_cons_of_ne_nil ne]⟩
      · exact ⟨g, _, _, q, e0, rfl⟩
    · cases e

/-- the step-1 cell below a step, and the step's number -/
noncomputable def origin (S : Sys T) (D : L T) (p : T.C × T.V) : Option T.C × ℕ := match S.cls p.1 with
  | .step d n => (((chn (S.find D) d (fun _ _ _ => ()) (n + 1) (S.dg p.2)).bind (·.getLast?)).bind
      fun r => S.cell (.step d 0 S.zero r.1), n)
  | _ => (none, 0)

/-- Distinct nodes have disjoint chains: all accepted proofs on D have at most size D / s step-1 entries. -/
theorem count (k : S.Keys D) (h : Free S.Clash D) {s} (hs : ∀ i, s ≤ S.len i + 1) (Z : Finset T.C)
    (hZ : ∀ z ∈ Z, ∃ a o, run (get D) (S.ver S.reg a) = some o ∧ S.one a = some z) : Z.card * s ≤ S.size D := by
  have sub : (Z.image some) ×ˢ Finset.range s ⊆
      ((D.filter fun p => decide (S.cls p.1 ≠ .free)).toFinset).image (S.origin D) := by
    rintro ⟨z', j⟩ m
    obtain ⟨m1, m2⟩ := Finset.mem_product.1 m
    obtain ⟨z, m3, rfl⟩ := Finset.mem_image.1 m1
    obtain ⟨a, o, r, w⟩ := hZ z m3
    obtain ⟨t, t1, -, t2⟩ := ver_chn k h r fun _ _ _ => ()
    obtain ⟨-, g, ⟨e, v⟩, t', b, c, d⟩ := chn_below (lt_of_lt_of_le (Finset.mem_range.1 m2) (hs a.id)) t1
    obtain ⟨y, y1, y2, y3⟩ := find_some b
    obtain ⟨y3, y4⟩ := Prod.mk.inj y3
    have y5 := (cls_of_parse y2).trans y3.symm
    refine Finset.mem_image.2 ⟨(y, v), by simp [y1, y5], ?_⟩
    simp only [origin, y5, ← y4, c, Option.bind_some, d]
    rw [one, ← t2, List.getLast?_map, Option.bind_map] at w
    rw [← w]; rfl
  have := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (List.toFinset_card_le _))
  rwa [Finset.card_product, Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_range,
    ← List.countP_eq_length_filter] at this

theorem Settled.unfolds (H : S.Sound) (k : S.Keys D) (h : Free S.Ev E) (le : D <:+ E) {s}
    (hs : ∀ i, s ≤ S.len i + 1) {u} (x : S.Settled D u) : S.Unfolds s E D u := by
  have hD := h.suffix le
  refine ⟨x.unf H k hD, fun a r c y => ((x.reach H k hD r).child H k hD y).2, fun Z hZ => ?_, fun a r D' b c => ?_⟩
  · refine count k (Ev.noClash hD) hs Z fun z m => ?_
    obtain ⟨a, r, w⟩ := hZ z m
    obtain ⟨o, y, -⟩ := x.reach H k hD r
    exact ⟨a, o, y.1, w⟩
  · obtain ⟨W, z, f, -⟩ := (x.reach H k hD r).step H k hD
    rw [f.tab, tab_fixed k (Ev.noClash (h.suffix c)) b f.tab]

/-- **Unfolding off the events.** -/
theorem unfolds (H : S.Sound) (k : S.Keys D) (h : Free S.Ev E) (le : D <:+ E) {s} (hs : ∀ i, s ≤ S.len i + 1)
    {u Rs} (r : run (get D) (S.TV u Rs) = some ()) : S.Unfolds s E D u :=
  (Settled.of_TV k (Ev.noClash (h.suffix le)) r).unfolds H k h le hs

end LazyTwins.Sys
