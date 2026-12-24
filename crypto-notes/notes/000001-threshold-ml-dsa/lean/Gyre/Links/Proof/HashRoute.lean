import Gyre.Links.Proof.HashRouteCall
/-! # One random oracle is two, joined by routes

First the record is kept beside the one oracle, where its extra calls change nothing. Then the two runs are coupled call by
call: the one table equals the two tables read along routes, until a new digest meets a name that was read before. -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {σ α : Type} (h : (x : Service p.N π) → σ → PMF (x.Reply × σ)) [Inhabited π.kem.CT]

/-- An input in the one table: its names are counted, its corrupt header has an entry, and its digest was noted. -/
structure Held (c : Core p π) (S : Finset Digest) (x : In p π) : Prop where
  names : x.names ⊆ S
  entry : ∀ sid i d, x = .deal sid i d → i ∈ p.C → (c.wires sid i d).isSome
  seen : x.hashed → x ∈ c.seen
/-- The two runs with n of Q calls left. -/
structure Tied (Q n : ℕ) (u : Rec p π × σ × TabOne p π) (w : Rec p π × (σ × TabBelow p π) × TabOne p π) : Prop where
  record : w.1 = u.1
  host : w.2.1.1 = u.2.1
  wf : Wf u.1.1 u.1.2
  good : ¬ u.1.2.bad
  sync : Sync u.1.1 u.2.2 w.2.1.2 w.2.2
  few : u.1.1.entries.length + p.N * n ≤ p.N * Q
  names : ∃ S, u.1.2.named ⊆ S ∧ #S + (p.N ^ 2 + 3) * n ≤ (p.N ^ 2 + 3) * Q ∧ ∀ y, u.2.2 y ≠ none → Held u.1.1 S y

/-- The challenges of a first transcript agree, and the tables stay matched. -/
theorem coupled_challenges (c : Core p π) (x : In p π) {S : Finset Digest} (hS : x.names ⊆ S)
    (one : ∀ a a' y y', (c.before x).route a = some y → (c.before x).route a' = some y' → y.1 = y'.1 → a = a') :
    let I (s : σ × TabOne p π) (t : (σ × TabBelow p π) × TabOne p π) : Prop :=
      t.1.1 = s.1 ∧ Sync (c.before x) s.2 t.1.2 t.2 ∧ ∀ y, s.2 y ≠ none → Held (c.before x) S y
    ∀ s t, I s t → Coupled (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) 1 0
      (lawWith (lazily In.law h) (challenges (fun _ x => ask x) (c.before x) x) s)
      (lawWith (lazily In.law (lazily Links.In.law h)) (challenges routing (c.before x) x) t) := by
  intro I
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | ⟨sid, D, hh⟩ | _ | _ | _) | _
  case first =>
    refine coupled_each _ _ _ fun i ⟨b, T⟩ ⟨⟨b', T₁⟩, T₂⟩ ⟨e, s, held⟩ => ?_
    obtain rfl : b' = b := e
    rcases hk : hh i with _ | k
    · exact Coupled.pure ⟨rfl, rfl, s, held⟩
    · refine (coupled_call h one (.deal sid i k.digests) _ (mean_never _) b' s).mono (fun r r' ⟨e1, e2, s', dom, _⟩ =>
        ⟨e1, e2, s', fun y hy => (dom y hy).elim (fun e => ?_) (held y)⟩) le_rfl le_rfl
      subst e
      refine ⟨fun a ha => hS ?_, fun _ _ _ e hi => ?_, nofun⟩
      · rcases mem_insert.1 ha with rfl | ha
        · exact mem_insert_self _ _
        · obtain ⟨l, hl⟩ := mem_somes.1 ha
          exact mem_insert_of_mem (mem_somes.2 ⟨(i, l), by simp [hk, hl]⟩)
      · cases e; exact Core.before_first c i hi k hk
  all_goals exact fun s t hI => Coupled.pure ⟨rfl, hI⟩

/-- The records after a call whose digest, if it is new, avoids the names read so far. -/
theorem tied_after {Q n : ℕ} {c : Core p π} {G : Ghost p π} {S : Finset Digest} {x : In p π} {γ} {v : x.Out} {b : σ} {T T₁ T₂}
    (wf : Wf c G) (good : ¬ G.bad) (short : (c.before x).entries.length < 2 ^ 300)
    (few : c.entries.length + p.N * (n + 1) ≤ p.N * Q) (named : G.named ⊆ S)
    (card : #S + (p.N ^ 2 + 3) * (n + 1) ≤ (p.N ^ 2 + 3) * Q) (sync : Sync (c.before x) T T₁ T₂)
    (held : ∀ y, T y ≠ none → y = x ∨ Held (c.before x) (S ∪ x.names) y)
    (fresh : ∀ d ∈ x.digest v, x ∉ c.seen → d ∉ S ∪ x.names) :
    Tied Q n ((c.after x γ v, G.step c x v), b, T) ((c.after x γ v, G.step c x v), (b, T₁), T₂) := by
  have hS : (if x.loud then G.named ∪ x.names else G.named) ⊆ S ∪ x.names := by
    split_ifs
    · exact union_subset_union_left named
    · exact named.trans subset_union_left
  have names : ∀ y, T y ≠ none → y.names ⊆ S ∪ x.names := fun y hy =>
    (held y hy).elim (fun e => e ▸ subset_union_right) (·.names)
  have entry : ∀ y, T y ≠ none → ∀ sid i d, y = .deal sid i d → i ∈ p.C → ((c.after x γ v).wires sid i d).isSome := by
    intro y hy sid i d e hi
    rw [Core.wires_C hi, Core.after_entries, ← Core.wires_C hi]
    rcases held y hy with rfl | k
    · subst e; exact Core.before_deal c hi
    · exact k.entry sid i d e hi
  have count := card_names x
  have union := card_union_le S x.names
  have length := before_length c x
  have quiet : c.after x γ v = c.before x → (x.hashed → x ∈ c.seen) →
      G.step c x v = ⟨if x.loud then G.named ∪ x.names else G.named, G.log, G.bad ∨ 2 ^ 300 ≤ (c.before x).entries.length⟩ →
      ¬ (G.step c x v).bad ∧ ∃ S', (G.step c x v).named ⊆ S' ∧ #S' ≤ #S + (p.N ^ 2 + 3) ∧
        ∀ y, T y ≠ none → Held (c.after x γ v) S' y := fun e1 seen e2 => by
    refine ⟨by rw [e2]; exact not_or.2 ⟨good, short.not_ge⟩, S ∪ x.names, by rw [e2]; exact hS, by omega, fun y hy =>
      ⟨names y hy, entry y hy, fun hh => ?_⟩⟩
    rw [e1]
    rcases held y hy with rfl | k
    · rw [Core.before_seen]; exact seen hh
    · exact k.seen hh
  obtain ⟨nb, S', a1, a2, a3⟩ : ¬ (G.step c x v).bad ∧ ∃ S', (G.step c x v).named ⊆ S' ∧ #S' ≤ #S + (p.N ^ 2 + 3) ∧
      ∀ y, T y ≠ none → Held (c.after x γ v) S' y := by
    have hashed := digest_isSome x v
    rcases hd : x.digest v with _ | d
    · exact quiet (Core.after_none hd) (fun hh => by simp [hd, hh] at hashed) (Ghost.step_none hd)
    by_cases hx : x ∈ c.seen
    · exact quiet (Core.after_old hd hx) (fun _ => hx) (Ghost.step_old hd hx)
    have hh : x.hashed = true := by simpa [hd] using hashed.symm
    have := card_insert_le d (S ∪ x.names)
    rw [hh, Bool.toNat_true] at count
    refine ⟨?_, insert d (S ∪ x.names), ?_, by omega, fun y hy =>
      ⟨(names y hy).trans (subset_insert _ _), entry y hy, fun hy' => ?_⟩⟩
    · rw [Ghost.step_new hd hx]; exact not_or.2 ⟨good, not_or.2 ⟨short.not_ge, fun m => fresh d hd hx (hS m)⟩⟩
    · rw [Ghost.step_new hd hx]; exact insert_subset_insert _ hS
    · rw [Core.after_new hd hx]
      rcases held y hy with rfl | k
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (k.seen hy')
  refine ⟨rfl, rfl, (((keeps p π c G x γ v).2.1 wf nb).1), nb, sync.reroute fun y hy => Core.route_after y fun d hd hx m =>
    fresh d hd hx (names y hy m), ?_, S', a1, ?_, a3⟩
  · rw [Core.after_entries]; rw [mul_add_one] at few; omega
  · rw [mul_add_one] at card; omega

/-- One call of the oracle keeps the runs tied, apart from a new digest that meets a name. -/
theorem coupled_note {Q n : ℕ} (big : p.N * Q < 2 ^ 300) (x : In p π) {u w} (t : Tied (p := p) (π := π) (σ := σ) Q (n + 1) u w) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tied Q n r.2 r'.2) 1 (((p.N ^ 2 + 3) * Q : ℕ) / 2 ^ 512)
      (under (lazily In.law h) plainly (.inr x) u) (under (lazily In.law (lazily Links.In.law h)) router (.inr x) w) := by
  obtain ⟨⟨c, G⟩, b, T⟩ := u
  obtain ⟨r, ⟨b', T₁⟩, T₂⟩ := w
  obtain ⟨e1, e2, wf, good, sync, few, S, named, card, held⟩ := t
  simp only at e1 e2 wf good sync few named card held
  subst e1 e2
  have short : (c.before x).entries.length < 2 ^ 300 := by
    have := before_length c x
    rw [mul_add_one] at few; omega
  have one := (oneToOne p π _ _ (Core.wf_before wf x short)).1
  have g := Core.grows_before c x
  refine Coupled.map ?_
  show Coupled _ _ _ (lawWith _ (_ <$> note (fun _ x => ask x) x c) _) (lawWith _ (_ <$> note routing x c) _)
  rw [lawWith_map, lawWith_map]
  refine Coupled.map ?_
  rw [note_eq, note_eq, ← zero_add (_ / _ : ℝ≥0∞)]
  refine coupled_seq (coupled_challenges h c x (S := S ∪ x.names) subset_union_right one _ _
    ⟨rfl, sync.reroute fun y hy => Core.route_before c x y (held y hy).entry, fun y hy =>
      ⟨(held y hy).names.trans subset_union_left, fun sid i d e hi => g.isSome ((held y hy).entry sid i d e hi),
        fun hh => by rw [Core.before_seen]; exact (held y hy).seen hh⟩⟩) ?_
  rintro ⟨γ, b₁, T'⟩ ⟨γ', ⟨b₂, T₁'⟩, T₂'⟩ ⟨e1, e2, sync', held'⟩
  simp only at e1 e2 sync' held'
  subst e1 e2
  have rare : mean x.law (fun v => ind (∃ d ∈ x.digest v, d ∈ S ∪ x.names)) ≤ ((p.N ^ 2 + 3) * Q : ℕ) / 2 ^ 512 := by
    refine (digest_falls x _).trans (ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _)
    have := card_names x
    have := card_union_le S x.names
    rw [mul_add_one] at card; omega
  rw [← add_zero (_ / _ : ℝ≥0∞)]
  refine coupled_seq (coupled_call h one x _ rare _ sync') ?_
  rintro ⟨v, b₃, T''⟩ ⟨v', ⟨b₄, T₁''⟩, T₂''⟩ ⟨e1, e2, sync'', dom, new⟩
  simp only at e1 e2 sync'' dom new
  subst e1 e2
  refine Coupled.pure ⟨rfl, tied_after wf good short few named card sync'' (fun y hy => (dom y hy).imp_right (held' y))
    fun d hd hx m => new (by_contra fun n => hx ?_) ⟨d, hd, m⟩⟩
  rw [← Core.before_seen c x]
  exact (held' x n).seen (by rw [← digest_isSome x v, Option.mem_def.1 hd]; rfl)

/-- A call of the service leaves records and tables as they are. -/
theorem coupled_service {Q n : ℕ} (x : Service p.N π) {u w} (t : Tied (p := p) (π := π) (σ := σ) Q n u w) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tied Q n r.2 r'.2) 1 0
      (under (lazily In.law h) plainly (.inl x) u) (under (lazily In.law (lazily Links.In.law h)) router (.inl x) w) := by
  obtain ⟨r, b, T⟩ := u
  obtain ⟨r', ⟨b', T₁⟩, T₂⟩ := w
  obtain ⟨rfl, rfl, wf, good, sync, few, names⟩ := t
  have e1 : under (lazily In.law h) plainly (.inl x) (r', b', T) = (h x b').map fun a => (a.1, r', a.2, T) := by
    simp only [under, plainly, use]
    rw [lawWith_map, lawWith_call]
    show (((h x b').map _).map _).map _ = _
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have e2 : under (lazily In.law (lazily Links.In.law h)) router (.inl x) (r', (b', T₁), T₂) =
      (h x b').map fun a => (a.1, r', (a.2, T₁), T₂) := by
    simp only [under, router]
    rw [lawWith_map, lawWith_call]
    show ((((h x b').map _).map _).map _).map _ = _
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  rw [e1, e2]
  exact coupled_maps _ _ (mean_never _) _ _ fun _ _ => ⟨rfl, rfl, rfl, wf, good, sync, few, names⟩

theorem tied_empty (Q : ℕ) (b : σ) :
    Tied (p := p) (π := π) Q Q (Rec.empty, b, fun _ => none) (Rec.empty, (b, fun _ => none), fun _ => none) := by
  exact ⟨rfl, rfl, wf_empty, id, ⟨nofun, fun _ e => absurd rfl e, fun _ e => e⟩, by simp [Rec.empty],
    ∅, Subset.rfl, by simp, fun _ e => absurd rfl e⟩

set_option exponentiation.threshold 300 in
theorem reroutes : Reroutes := by
  intro p π _ α z P Q φ ok calls hQ
  have big : p.N * Q < 2 ^ 300 :=
    calc p.N * Q ≤ 2 ^ 7 * 2 ^ 250 := Nat.mul_le_mul ok.1 hQ
      _ < 2 ^ 300 := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by norm_num)
  refine (noted_le (svc z) P .empty φ).trans ?_
  rw [mean_lawWith_serve, mean_lawWith_serve]
  have run := Coupled.run (h := under (lazily In.law (svc z)) plainly)
    (h' := under (lazily In.law (lazily Links.In.law (svc z))) router) (Inv := Tied Q) (c := fun x => x.isRight.toNat)
    (κ := 1) (δ := ((p.N ^ 2 + 3) * Q : ℕ) / 2 ^ 512) le_rfl (fun x s t n hn tied => ?_) (Prog.Spent.of_calls calls)
    (tied_empty Q .empty)
  · refine (run (fun r => ind (φ r.1)) (fun r => ind (φ r.1 ∧ ¬ r.2.1.2.bad)) (fun _ => ind_le_one _)
      fun r r' ⟨e, _, t⟩ => ind_mono fun a => ⟨e ▸ a, t.record ▸ t.good⟩).trans (le_of_eq ?_)
    rw [one_pow, one_mul]
    congr 1
    rw [clashes, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat, ← mul_div_assoc]
    congr 1
    rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast]
    congr 1
    push_cast; ring
  · rw [one_pow]
    rcases x with x | x
    · simpa using coupled_service (svc z) x tied
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      simpa using coupled_note (svc z) big x tied
end Gyre.Links.Hashed
