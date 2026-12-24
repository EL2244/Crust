import RobustTools.Proof.BatchAcrossCountsLayer
/-! The counts of a run of an environment under the layer. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
open SeedEngine.Proof.Game.ToIdeal SeedEngine.Proof.Game.Count
variable {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}

variable (E) in
abbrev Below := (E.Hash → Option G.Dg) × MidP G
variable (E X M) in
/-- The middle world beside the oracles for tallies and locks. -/
def lowerMid : (c : Plus G ⊕ E.Hash) → Below E → PMF (Two Plus.Ans (fun _ => G.Dg) c × Below E) :=
  under (midP E.entry X M true) (Common.keeps fun _ : E.Hash => unif G.Dg)
abbrev upTo (c : Plus G) : Prog (Plus G ⊕ E.Hash) (Two Plus.Ans fun _ => G.Dg) c.Ans := call (R := Two Plus.Ans fun _ : E.Hash => G.Dg) (.inl c)
abbrev downTo (z : E.Hash) : Prog (Plus G ⊕ E.Hash) (Two Plus.Ans fun _ => G.Dg) G.Dg := call (R := Two Plus.Ans fun _ => G.Dg) (.inr z)
variable (X M) in
abbrev outer := Extra.front (E := E) X (fun z => upTo (.hash z)) downTo (layer X M upTo) True

theorem mem_up {c : Plus G} {s : Below E} {r} (hr : r ∈ (lawWith (lowerMid E X M) (upTo c) s).support) :
    (r.1, r.2.2) ∈ (midP E.entry X M true c s.2).support := by
  rw [lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  rwa [lawWith_call] at hw

theorem mem_down {z : E.Hash} {s : Below E} {r} (hr : r ∈ (lawWith (lowerMid E X M) (downTo z) s).support) : r.2.2 = s.2 := by
  rw [lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  simp only [Common.keeps] at hy
  split at hy
  · rw [mem_lawWith_pure.1 hy]
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    rfl

/-- A run of the layered environment is a run of the environment on the outer host. -/
theorem mem_layered {α : Type} {A : Prog E.Call (Call.Ans E) α} {r} (hr : r ∈ (runMidP E.entry X M true (layered X M A)).support) :
    ∃ ω, ∃ w ∈ (lawWith (under (lowerMid E X M) (outer X M)) A
      ((.start, simFirst E, False), (fun _ => none), (Sim₀, .start), Vault.first ω, Tape.first)).support, r.2 = w.2.2.2 := by
  obtain ⟨ω, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_serve] at ha
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  obtain ⟨c, hc, rfl⟩ := mem_lawWith_map.1 hb
  rw [lawWith_serve] at hc
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  exact ⟨ω, w, hw, rfl⟩

/-- What follows the call for a start. -/
def afterStart (X : G.Profile) (M : G.Program → G.Matching) (m : E.Mem) (s : Lay E) (i : G.H) (o : Option (ℕ × G.Request × G.Dg)) :
    Prog (Plus G ⊕ E.Hash) (Two Plus.Ans fun _ => G.Dg) (E.Answer × E.Mem × Lay E) :=
  fresh upTo s >>= fun s => match o with
    | some (n, y, rid) =>
      (fun r => (.started rid r.1, r.2)) <$> commits' X downTo (layer X M upTo) m i n false ⟨y, ⟨rid, []⟩, .joining, 0, fun _ => rid⟩ s
    | none => pure (.refused, m, s)

theorem outer_start (m : E.Mem) (s : Lay E) (i x priv) :
    outer X M (.inr (.start i x priv)) (m, s) = upTo (.start i x priv) >>= afterStart X M m s i := by
  show (((·, s.1) <$> upTo (.start i x priv)) >>= fun r => (r.1, ·) <$> fresh upTo (r.2, s.2)) >>= _ = _
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  refine congrArg _ (funext fun o => congrArg _ (funext fun s' => ?_))
  rcases o with _ | ⟨n, y, rid⟩
  · rfl
  · simp only [map_eq_pure_bind]

section Family
variable (hX : X.Ok M) {K : ℕ → Vault G × Tape G → Prop} {b d : ℕ} (mono : ∀ k k' w, k ≤ k' → K k w → K k' w)
  (step : ∀ c, (∀ i x p, c ≠ Plus.start i x p) → ∀ k (s : MidP G), Parsed X s.1.1 → K k s.2 →
    ∀ y ∈ (midP E.entry X M true c s).support, K (k + weighP b d c) y.2.2)
/-- The family of invariants below the layer. -/
abbrev Lower (X : G.Profile) (K : ℕ → Vault G × Tape G → Prop) (k : ℕ) (s : Below E) : Prop := Parsed X s.2.1.1 ∧ K k s.2.2
include step in
theorem tri_up (c : Plus G) (hc : ∀ i x p, c ≠ .start i x p) :
    Tri (lowerMid E X M) (Lower X K) (upTo c) (weighP b d c) fun _ => True := fun k s hs _ hr =>
  ⟨⟨parsed_midP c s.2 hs.1 _ (mem_up hr), step c hc k s.2 hs.1 hs.2 _ (mem_up hr)⟩, trivial⟩
include hX step in
theorem tri_look : Tri (lowerMid E X M) (Lower X K) (upTo .look) 0 Looks := fun k s hs r hr => by
  refine ⟨(tri_up step .look nofun k s hs r hr).1, fun i n c e => ?_⟩
  obtain ⟨y, hy, e'⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_up hr)
  obtain rfl := mem_lawWith_pure.1 hy
  rw [← show s.2.1.1.runs = r.1 from congrArg Prod.fst e'] at e
  refine layers_le hX (hs.1 i n c ?_)
  rcases q : s.2.1.1.runs i n with _ | c' | c' | _ <;> rw [q] at e <;> cases e
  exacts [.inl rfl, .inr rfl]
theorem tri_down (z : E.Hash) : Tri (lowerMid E X M) (Lower X K) (downTo z) 0 fun _ => True := fun k s hs _ hr =>
  ⟨by rw [Lower, mem_down hr]; exact hs, trivial⟩
include mono in
theorem lower_mono (k k' : ℕ) (s : Below E) (e : k ≤ k') (h : Lower X K k s) : Lower X K k' s := ⟨h.1, mono _ _ _ e h.2⟩
include hX mono step in
theorem tri_outer (c : E.Call) (hc : ∀ i x p, c ≠ .inr (.start i x p)) (m : E.Mem) {s : Lay E} (hs : Fair' s.1) :
    Tri (lowerMid E X M) (Lower X K) (outer X M c (m, s)) (weigh b d (2 * parts G.deep * b) ((stepCalls G + parts G.deep) * b) c)
      fun r => Fair' r.2.2.1 :=
  tri_front (lower_mono mono) (costs_layer (lower_mono mono) (tri_up step) (tri_look hX step)) (fun z => tri_up step (.hash z) nofun)
    tri_down c hc m hs
include hX mono step in
theorem tri_after (m : E.Mem) {s : Lay E} (hs : Fair' s.1) (i x priv o) : Tri (lowerMid E X M) (Lower X K) (afterStart X M m s i o) 0
    fun r => Fair' r.2.2.1 ∧ Extra.Call.taken (.inr (.start i x priv)) r.1 = o.map fun _ => x := by
  refine (tri_fresh (tri_up step) (tri_look hX step) hs.1).first fun s' hs' => ?_
  rcases o with _ | ⟨n, y, rid⟩
  · exact .pure ⟨hs', rfl⟩
  · exact Tri.map (tri_commits (costs_layer (lower_mono mono) (tri_up step) (tri_look hX step)) tri_down _ _ _ _ _ hs') fun _ h => ⟨h, rfl⟩
end Family

theorem fair_first : Fair' (simFirst E) := ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => nomatch h⟩

/-- A quantity of the helper that marked calls move. -/
theorem grows_layered (hX : X.Ok M) {μ : Vault G × Tape G → ℕ} {b : Bool} {u : G.User → Bool} {d st : ℕ}
    (hμ : ∀ c s, ∀ r ∈ (inner X M true c s).support, μ r.2 ≤ μ s + (marks b u c).toNat)
    (hc : ∀ c, (∀ i x p, c ≠ Plus.start i x p) → costP E.entry b u c ≤ weighP b.toNat d c) (hs : ∀ i x p, (u (.start i x p)).toNat ≤ st)
    (c : E.Call) (k : ℕ) (s : (E.Mem × Lay E) × Below E) (h : Fair' s.1.2.1 ∧ Lower X (fun k w => μ w ≤ k) k s.2) :
    ∀ r ∈ (under (lowerMid E X M) (outer X M) c s).support, Fair' r.2.1.2.1 ∧ Lower X (fun k w => μ w ≤ k) (k + match c with
      | .inr (.start ..) => st
      | c => weigh b.toNat d (2 * parts G.deep * b.toNat) ((stepCalls G + parts G.deep) * b.toNat) c) r.2.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have one (c : Plus G) (s : MidP G) (p : Parsed X s.1.1) : ∀ y ∈ (midP E.entry X M true c s).support,
      μ y.2.2 ≤ μ s.2 + costP E.entry b u c := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact grows_one hμ (calls_plusMid hX c p) s.2 w hw
  have step : ∀ c, (∀ i x p, c ≠ Plus.start i x p) → ∀ k (s : MidP G), Parsed X s.1.1 → μ s.2 ≤ k →
      ∀ y ∈ (midP E.entry X M true c s).support, μ y.2.2 ≤ k + weighP b.toNat d c := fun c e k s p hk y hy =>
    (one c s p y hy).trans (Nat.add_le_add hk (hc c e))
  have mono : ∀ k k' (w : Vault G × Tape G), k ≤ k' → μ w ≤ k → μ w ≤ k' := fun _ _ _ a b => b.trans a
  obtain ⟨⟨m, l⟩, s⟩ := s
  by_cases e : ∃ i x p, c = .inr (.start i x p)
  · obtain ⟨i, x, p, rfl⟩ := e
    rw [outer_start] at hy
    obtain ⟨a, ha, hy⟩ := mem_lawWith_seq.1 hy
    have := tri_after (K := fun k w => μ w ≤ k) hX mono step m h.1 i x p a.1 (k + st) a.2
      ⟨parsed_midP _ _ h.2.1 _ (mem_up ha), (one _ _ h.2.1 _ (mem_up ha)).trans (Nat.add_le_add h.2.2 (hs i x p))⟩ y hy
    exact ⟨this.2.1, this.1⟩
  · have := tri_outer (K := fun k w => μ w ≤ k) hX mono step c (fun i x p q => e ⟨i, x, p, q⟩) m h.1 k s h.2 y hy
    refine ⟨this.2, ?_⟩
    split
    · exact absurd ⟨_, _, _, rfl⟩ e
    · exact this.1

theorem named_layered (hX : X.Ok M) (c : E.Call) (s : (E.Mem × Lay E) × Below E) (S : Finset G.Name)
    (h : Fair' s.1.2.1 ∧ Lower X (fun _ w => Named S w) 0 s.2) : ∀ r ∈ (under (lowerMid E X M) (outer X M) c s).support,
      Fair' r.2.1.2.1 ∧ Lower X (fun _ w => Named (S ∪ (Extra.Call.taken c r.1).toFinset) w) 0 r.2.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have step (S : Finset G.Name) : ∀ c, (∀ i x p, c ≠ Plus.start i x p) → ∀ (k : ℕ) (s : MidP G), Parsed X s.1.1 → Named S s.2 →
      ∀ y ∈ (midP E.entry X M true c s).support, (fun _ w => Named S w) (k + weighP 0 0 c) y.2.2 := fun c e _ s p hk y hy => by
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    have z : costP E.entry false userStarts c = 0 := by cases c <;> simp [costP, userStarts] at e ⊢
    exact plays_named (z ▸ calls_plusMid hX c p) hk w hw
  obtain ⟨⟨m, l⟩, s⟩ := s
  by_cases e : ∃ i x p, c = .inr (.start i x p)
  · obtain ⟨i, x, p, rfl⟩ := e
    rw [outer_start] at hy
    obtain ⟨a, ha, hy⟩ := mem_lawWith_seq.1 hy
    have k : Named (if a.1.isSome then insert x S else S) a.2.2.2 := by
      obtain ⟨w, hw, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_up ha)
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      rw [← e₁, ← e₂]
      simp only [plusMid, plusFront, via_bind, via_call] at hw
      obtain ⟨o, ho, hw⟩ := mem_lawWith_seq.1 hw
      rw [lawWith_call] at ho
      have k := inner_start i x p s.2.2 h.2.2 o ho
      have parsed : o.1.isSome → (X.parse x).isSome := by
        obtain ⟨o₁, ho₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        obtain ⟨o₂, ho₂, rfl⟩ := mem_lawWith_map.1 ho₁
        obtain ⟨o₃, ho₃, rfl⟩ := mem_lawWith_map.1 ho₂
        cases q : X.parse x with
        | some y => exact fun _ => rfl
        | none =>
          simp only [user, q] at ho₃
          obtain rfl := mem_lawWith_pure.1 ho₃
          exact id
      rcases o with ⟨_ | ⟨rid, n⟩, t⟩
      · obtain rfl := mem_lawWith_pure.1 hw
        exact k
      · obtain ⟨y₁, q⟩ := Option.isSome_iff_exists.1 (parsed rfl)
        simp only [q, via_map] at hw
        have := plays_named (calls_acts (b := false) (u := userStarts) (calls_started (X := X) (M := M) s.2.1.1 i n x rid)).map k w hw
        obtain ⟨w', -, rfl⟩ := mem_lawWith_map.1 hw
        exact this
    have := tri_after (K := fun _ w => Named (if a.1.isSome then insert x S else S) w) (b := 0) (d := 0) hX (fun _ _ _ _ h => h) (step _)
      m h.1 i x p a.1 0 a.2
      ⟨parsed_midP _ _ h.2.1 _ (mem_up ha), k⟩ y hy
    refine ⟨this.2.1, this.1.1, ?_⟩
    have e := this.1.2
    show Named (S ∪ (Extra.Call.taken (.inr (.start i x p)) y.1.1).toFinset) _
    rw [this.2.2]
    cases q : a.1 <;> simpa [q, union_comm] using e
  · have := tri_outer (K := fun _ w => Named S w) (b := 0) (d := 0) hX (fun _ _ _ _ h => h) (step S) c (fun i x p q => e ⟨i, x, p, q⟩)
      m h.1 0 s h.2 y hy
    have z : Extra.Call.taken c y.1.1 = none := by
      rcases c with c | c
      · rfl
      · cases c <;> first | rfl | simp at e
    refine ⟨this.2, this.1.1, ?_⟩
    show Named (S ∪ (Extra.Call.taken c y.1.1).toFinset) _
    simpa [z] using this.1.2

theorem countsP (fine : Fine E X M) {α : Type} (A : Prog E.Call (Call.Ans E) α) (N : Extra.Counts) (hN : N.Bound A) :
    ∀ r ∈ (runMidP E.entry X M true (layered X M A)).support,
      r.2.2.2.names + r.2.2.2.chains + r.2.2.2.links + r.2.2.2.coins ≤ (N.engine G).calls G ∧ r.2.2.2.drawn ≤ N.salts ∧
      #{rid | (r.2.2.1.F.records rid).isSome} ≤ N.names := by
  intro r hr
  obtain ⟨ω, w, hw, e⟩ := mem_layered hr
  rw [e]
  obtain ⟨h₁, -, -, -, h₂, h₃, -, h₄, h₅, -, h₆⟩ := hN
  have hX := fine.profile
  refine ⟨?_, ?_, ?_⟩
  · have := grows_sum (J := fun k (s : (E.Mem × Lay E) × Below E) => Fair' s.1.2.1 ∧ Lower X (fun k w => ticks w.2 ≤ k) k s.2)
      (univ : Finset (Fin 4)) ![_, _, _, _] ![1, stepCalls G, stepCalls G, stepCalls G + parts G.deep]
      (fun _ _ _ a h => ⟨h.1, h.2.1, h.2.2.trans a⟩) (fun c k s h y hy => ?_) (m := ![N.hashes, N.starts, N.lists, N.replies])
      (fun i _ => by fin_cases i; exacts [h₁, h₃, h₄, h₅]) (k := 0) ⟨fair_first, parsed_first, le_rfl⟩ w hw
    · refine this.2.2.trans (le_of_eq ?_)
      simp only [Fin.sum_univ_four, Matrix.cons_val, Setting.Counts.calls, Extra.Counts.engine, stepCalls]
      ring
    · have k := grows_layered (μ := fun w => ticks w.2) (d := 0) (st := 1) hX inner_ticks
        (fun c e => by cases c <;> simp [costP, weighP, userStarts] at e ⊢) (fun _ _ _ => le_rfl) c k s h y hy
      refine ⟨k.1, k.2.1, k.2.2.trans (Nat.add_le_add_left ?_ _)⟩
      rcases c with (z | z) | c
      · simp [Fin.sum_univ_four, weigh]
      · simp [weigh]
      · cases c with
        | list i n l =>
          have : 1 ≤ Fintype.card G.H := Fintype.card_pos_iff.2 ⟨i⟩
          simp only [Fin.sum_univ_four, weigh, Matrix.cons_val, stepCalls, Bool.toNat_true, Bool.toNat_false]
          nlinarith
        | start i x p => simp [Fin.sum_univ_four, stepCalls]; omega
        | _ => simp [Fin.sum_univ_four, weigh, stepCalls]
  · have := grows_sum (J := fun k (s : (E.Mem × Lay E) × Below E) => Fair' s.1.2.1 ∧ Lower X (fun k w => w.2.drawn ≤ k) k s.2)
      (univ : Finset Unit) (fun _ => _) (fun _ => 1) (fun _ _ _ a h => ⟨h.1, h.2.1, h.2.2.trans a⟩) (fun c k s h y hy => ?_)
      (m := fun _ => N.salts) (fun _ _ => h₂) (k := 0) ⟨fair_first, parsed_first, le_rfl⟩ w hw
    · simpa using this.2.2
    · have k := grows_layered (μ := fun w => w.2.drawn) (d := 1) (st := 0) hX inner_drawn
        (fun c e => by cases c <;> simp [costP, weighP, userDraws] at e ⊢) (fun _ _ _ => le_rfl) c k s h y hy
      refine ⟨k.1, k.2.1, k.2.2.trans (Nat.add_le_add_left ?_ _)⟩
      rcases c with (z | z) | c
      · simp [weigh]
      · simp [weigh]
      · cases c <;> simp [weigh]
  · obtain ⟨T, hT, -, -, k⟩ := h₆.run (Inv := fun S (s : (E.Mem × Lay E) × Below E) => Fair' s.1.2.1 ∧ Lower X (fun _ w => Named S w) 0 s.2)
      (named_layered hX) ⟨fair_first, parsed_first, fun rid h => by simp [filed, Vault.first] at h⟩ w hw
    exact k.card.trans hT

end RobustTools.Proof.Batch
