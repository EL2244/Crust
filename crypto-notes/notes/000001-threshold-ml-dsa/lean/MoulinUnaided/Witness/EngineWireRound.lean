import MoulinUnaided.Proof.EngineWire.TossBase
import MoulinUnaided.Witness.EngineWireFits
/-! # A relayed round passes the tests of the channels

Under real primitives and any streams, a party whose reply carries the true tags, openings and summed ciphertexts passes
C4 and C5, reads a toss and gets the sum of the points dealt to it. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Moulin.Engine Classical Finset Function

variable {G : Setup} {F : Face G} {Γ : Suite G}
def junk : (x : Op F) → x.Ans
  | .base _ | .start .. | .step .. | .pass .. => none | .look => []
/-- The real primitives under the fixed streams g. Calls of the parties get no answer of use. -/
def served (g : Handle G × Input G (Digest G) (Name G) → Γ.Tag × Dealt) : (x : Op F ⊕ Prim Γ) → Named Γ × Tosses.State Γ.plan →
    PMF (Two (Op.Ans F) (Prim.Ans Γ) x × Named Γ × Tosses.State Γ.plan)
  | .inl x, z => .pure (junk x, z)
  | .inr x, z => fixed g (primitives x z)
/-- The stream of an honest pair at an input. -/
def at_ (g : Handle G × Input G (Digest G) (Name G) → Γ.Tag × Dealt) (y : Input G (Digest G) (Name G)) : Γ.Tag × Dealt := g (handle y, y)
/-- **A relayed round passes.** The reply carries each sender's true tag, the listed openings open the listed commitments
in the table of G, and the coordinator sums the ciphertexts for each receiver. Then the party passes C4 and C5, reads the
toss if it reads one, and gets the sum of the points dealt to it. -/
def Passes : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) g (i : Party G) (d : Digest G) (r : Common G) (tags : Party G → Γ.Tag)
  (m : Party G → Dealt) (e : Echo) (z : Named Γ × Tosses.State Γ.plan), Disjoint (d.1.old ∪ d.1.new) G.C → i ∉ G.C →
  (∀ j ∈ (e.senders d.1).erase i, tags j = (at_ g (.inl (e, j, i, between j i d, r.aux j))).1) →
  (∀ j ∈ Γ.plan.who (nameOf d, e), ∃ pad, z.2.com ((nameOf d, e), j, (((r.aux j).headD 0 : ℕ) : Piece)) =
    some ((Γ.plan.list (nameOf d, e) (view e d) j).1, pad)) →
  ∃ v z', (some (v, if e = .one ∧ i ∈ d.1.new then ∑ j ∈ d.1.old.erase i, m j else 0), z') ∈ (lawWith (served (F := F) g)
    (hear i d r (∑ j ∈ d.1.old.erase i, (m j + (at_ g (.inr (nameOf d, j, i))).2)) tags (some e)) z).support

theorem mem_bind {α β : Type} {p : PMF α} {f : α → PMF β} {a b} (ha : a ∈ p.support) (hb : b ∈ (f a).support) : b ∈ (p.bind f).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, ha, hb⟩
theorem read_some (P : Tosses.Plan) (s : P.S) (k : P.κ) (r : P.Id → P.Rnd) :
    ∀ (l : List P.Id) (m : P.M) (z : Tosses.State P), (∀ j ∈ l, ∃ pad, z.com (s, j, r j) = some ((P.list s k j).1, pad)) →
      ∃ m', (some m', z) ∈ (Tosses.total s k r l m z).support
  | [], m, z, _ => ⟨m, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | j :: l, m, z, h => by
    obtain ⟨pad, hp⟩ := h j (by simp)
    have e : Tosses.hash (.commit s j (r j)) z = .pure (((P.list s k j).1, pad), z) := by
      rw [Tosses.hash, value_some_t hp, PMF.pure_map]
    obtain ⟨m', hm⟩ := read_some P s k r l (m + P.enc.symm ((P.list s k j).2 - pad)) z fun i hi => h i (by simp [hi])
    refine ⟨m', ?_⟩
    rw [Tosses.total, e, PMF.pure_bind]
    dsimp only
    rw [if_pos rfl]
    exact hm
theorem expand_some {P : Tosses.Plan} (s : P.S) (m : P.M) (z : Tosses.State P) : ∃ v z', (some v, z') ∈ (Tosses.expand s m z).support := by
  obtain ⟨y, hy⟩ := (Tosses.hash (.toss s m) z).support_nonempty
  by_cases q : P.seeded s
  · obtain ⟨y', hy'⟩ := (Tosses.hash (.crs m) y.2).support_nonempty
    exact ⟨_, _, mem_bind hy (by rw [if_pos q]; exact (PMF.mem_support_map_iff ..).2 ⟨y', hy', rfl⟩)⟩
  · exact ⟨_, _, mem_bind hy (by rw [if_neg q]; exact (PMF.mem_support_pure_iff ..).2 rfl)⟩
theorem reads (P : Tosses.Plan) (s : P.S) (k : P.κ) (r : P.Id → P.Rnd) (z : Tosses.State P)
    (h : ∀ j ∈ P.who s, ∃ pad, z.com (s, j, r j) = some ((P.list s k j).1, pad)) :
    ∃ v z', (some v, z') ∈ (Tosses.host true (.read s k r) z).support := by
  obtain ⟨m, hm⟩ := read_some P s k r _ 0 z fun j hj => h j ((mem_sort (· ≤ ·)).1 hj)
  obtain ⟨v, z', hv⟩ := expand_some s m z
  rcases e : z.done s with _ | ⟨k', w⟩
  · exact ⟨v, z', mem_bind hm (by dsimp only; rw [e]; exact hv)⟩
  · by_cases c : k' = k
    · exact ⟨w, z, mem_bind hm (by dsimp only; rw [e]; show _ ∈ PMF.support (if k' = k then (PMF.pure (some w, z) : PMF (Option (P.V × P.U) × Tosses.State P)) else Tosses.expand s m z); rw [if_pos c]; exact (PMF.mem_support_pure_iff ..).2 rfl)⟩
    · exact ⟨v, z', mem_bind hm (by dsimp only; rw [e]; show _ ∈ PMF.support (if k' = k then (PMF.pure (some w, z) : PMF (Option (P.V × P.U) × Tosses.State P)) else Tosses.expand s m z); rw [if_neg c]; exact hv)⟩
variable (g : Handle G × Input G (Digest G) (Name G) → Γ.Tag × Dealt)
theorem fixed_stream {β : Type} (k : Named Γ) (i j : Party G) (y) (f : Γ.Tag × Dealt → β) (hj : j ∉ G.C) :
    fixed g (f <$> stream k i j y) = .pure (f (at_ g y)) := by
  rw [stream, if_neg hj]; rfl
theorem law_prim {α : Type} (x : Prim Γ) (f : Prim.Ans Γ x → Code F Γ α) (z) :
    lawWith (served g) (prim x >>= f) z = (fixed g (primitives x z)).bind fun r => lawWith (served g) (f r.1) r.2 := by
  rw [lawWith_seq]; congr 1; exact PMF.bind_pure _
theorem law_tests (i : Party G) (e : Echo) (d : Digest G) (x : Party G → List ℕ) (tags : Party G → Γ.Tag)
    (z : Named Γ × Tosses.State Γ.plan) : ∀ l : List (Party G), (∀ j ∈ l, j ∉ G.C) →
    lawWith (served (F := F) g) (l.mapM fun j => prim (.test e j i d (x j) (tags j))) z =
      .pure (l.map fun j => (at_ g (.inl (e, j, i, between j i d, x j))).1 = tags j, z)
  | [], _ => rfl
  | j :: l, h => by
    rw [List.mapM_cons, law_prim]
    have : fixed g (primitives (Γ := Γ) (.test e j i d (x j) (tags j)) z) =
        .pure ((at_ g (.inl (e, j, i, between j i d, x j))).1 = tags j, z) :=
      fixed_stream g z.1 i j _ (fun y => (y.1 = tags j, z)) (h j (by simp))
    rw [this, PMF.pure_bind, lawWith_seq, law_tests i e d x tags z l fun k hk => h k (by simp [hk]), PMF.pure_bind]
    rfl
theorem law_receive (s : Name G) (i : Party G) (sum : Dealt) (z : Named Γ × Tosses.State Γ.plan) (h : ∀ j ∈ s.1.old.erase i, j ∉ G.C) :
    fixed g (primitives (Γ := Γ) (.receive s i sum) z) = .pure (sum - ∑ j ∈ s.1.old.erase i, (at_ g (.inr (s, j, i))).2, z) := by
  rw [primitives, ← bind_pure_comp, fixed_mapM g _ (fun j => (at_ g (.inr (s, j, i))).2) _ _ fun j hj k => by
    rw [stream, if_neg (h j ((mem_sort _).1 hj))]; rfl]
  show PMF.pure _ = _
  rw [← List.sum_toFinset _ (sort_nodup ..), sort_toFinset]
theorem mem_map_snd {α β : Type} {p : PMF α} {f : α → β} {a} (h : a ∈ p.support) : f a ∈ (p.map f).support :=
  (PMF.mem_support_map_iff ..).2 ⟨a, h, rfl⟩
theorem passes : Passes := by
  intro G F Γ g i d r tags m e z hd hi ht hc
  have honest (j) (hj : j ∈ d.1.old ∪ d.1.new) : j ∉ G.C := disjoint_left.1 hd hj
  have senders (j) (hj : j ∈ e.senders d.1) : j ∈ d.1.old ∪ d.1.new := by
    cases e <;> simp only [Echo.senders] at hj <;> first | exact hj | exact mem_union_left _ hj | exact mem_union_right _ hj
  show ∃ v z', _ ∈ (lawWith (served g) (tested i e d r.aux tags >>= fun ok => if ok then _ else _) z).support
  rw [lawWith_seq, tested, lawWith_map, law_tests g i e d r.aux tags z _ fun j hj =>
    honest j (senders j (mem_of_mem_erase ((mem_sort _).1 hj))), PMF.pure_map, PMF.pure_bind]
  dsimp only
  rw [if_pos (by
    simp only [List.mem_map, mem_sort, forall_exists_index, and_imp]
    rintro _ j hj rfl
    exact (ht j hj).symm)]
  obtain ⟨v, z', hv⟩ : ∃ v z', (some v, z') ∈ (lawWith (served (F := F) g)
      (if e = .four ∨ i ∈ d.1.old then readToss e d r else pure (some .none)) z).support := by
    split_ifs
    · obtain ⟨v, z', h⟩ := reads Γ.plan (nameOf d, e) (view e d) (fun j => (((r.aux j).headD 0 : ℕ) : Piece)) z.2 hc
      refine ⟨v, (z.1, z'), ?_⟩
      rw [readToss, prim, show ∀ (y : Op F ⊕ Prim Γ) (s : Named Γ × Tosses.State Γ.plan), lawWith (served g) (.ask y .ret) s = served g y s from
        fun y s => PMF.bind_pure _]
      exact mem_map_snd (f := fun y => (y.1, z.1, y.2)) h
    · exact ⟨_, _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  refine ⟨v, z', ?_⟩
  rw [show ∀ (c : Prop) [Decidable c] (p q : Code F Γ (Option (Value G))) (k : Option (Value G) → Code F Γ (Option (Value G × Dealt))),
    (if c then p >>= k else q >>= k) = (if c then p else q) >>= k from fun c _ p q k => by split_ifs <;> rfl, lawWith_seq]
  refine mem_bind hv ?_
  dsimp only
  split_ifs with q
  · rw [law_prim, law_receive g _ _ _ _ fun j hj => honest j (mem_union_left _ (mem_of_mem_erase hj)), PMF.pure_bind]
    have : (nameOf d).1 = d.1 := rfl
    simp only [sum_add_distrib, lawWith_pure, this, add_sub_cancel_right]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  · exact (PMF.mem_support_pure_iff ..).2 rfl
/-- **An honest commitment opens.** After a real commitment the opening that the party reveals opens it in the table of G. -/
def Opens : Prop := ∀ (P : Tosses.Plan) (s : P.S) (j : P.Id) (k : P.κ) (z : Tosses.State P) c z₁, z.vowed (s, j) = none →
  (c, z₁) ∈ (Tosses.host true (.commit s j) z).support → ∃ r pad, z₁.com (s, j, r) = some (c.1, pad) ∧
    (r, z₁) ∈ (Tosses.host true (.reveal s j k) z₁).support
theorem opens : Opens := by
  intro P s j k z c z₁ hn hm
  simp only [Tosses.host, hn, true_or, if_true, Tosses.vow, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
  obtain ⟨x, -, r, -, y, hy, e⟩ := hm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine ⟨r, v.1.2, (mem_value_t hv).1 ▸ by simp, ?_⟩
  simp only [Tosses.host, update_self]
  exact (PMF.mem_support_pure_iff ..).2 rfl
end MoulinUnaided.EngineWire.Witness
