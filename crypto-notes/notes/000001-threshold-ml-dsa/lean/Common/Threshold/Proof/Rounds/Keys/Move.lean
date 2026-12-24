import Common.Threshold.Proof.Rounds.Keys.Book
/-! # The toy of keys: what a party answers, and the three rounds that deal a key -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash G → F}

/-! ## Answers -/
section
variable {i : Fin N} {run : ℕ} {a : ℕ → F} {e : F} {s : Store F G N}
theorem react_open {y} (h : (plan y).isSome) :
    (react Φ .none i run (.inl y) a e s).2.1 = { s with job := update s.job run (some y) } := by
  cases y <;> try cases h
  · rfl
  · simp only [react, reduceCtorEq, if_false]
    split_ifs <;> (try split) <;> rfl
theorem react_dealer {h c v} (m : i ∈ v.2) : let y := react Φ .none i run (.inl (.reshare h c v)) a e s
    (∃ z, s.value v.1 = some z ∧ s.held v.1 = some h ∧ y.1.1 = .deal (fun k => update a 0 (Φ.weight v.2 i * z) k • Φ.b) ∧
      y.2.2 = c.parties.toList.map fun j => (j, .share run (valueAt c.T (update a 0 (Φ.weight v.2 i * z)) (Φ.point j)))) ∨
    y.1.1 = .quiet ∧ (s.held v.1 = some h → s.value v.1 = none) := by
  simp only [react, reduceCtorEq, if_false, m, not_true_eq_false]
  cases e : s.value v.1 with
  | none => exact .inr ⟨rfl, fun _ => rfl⟩
  | some z =>
    by_cases q : s.held v.1 = some h
    · exact .inl ⟨z, rfl, q, by simp [q, dealing], by simp [q, dealing]⟩
    · exact .inr ⟨by simp [q, say], fun p => absurd p q⟩
theorem react_taker {h c v} (m : i ∉ v.2) : (react Φ .none i run (.inl (.reshare h c v)) a e s).1.1 = .ok := by
  simp [react, m, say]
theorem react_deals {y D c k C} (j : s.job run = some y) (p : plan y = some (D, c, k)) :
    let r := react Φ .none i run (.inr (.deals C)) a e s
    r.1.1 = .quiet ∧ (i ∉ c.parties ∨ (s.view run).isSome ∨ ∃ X ∈ k, (∑ d ∈ D, C d) 0 ≠ X) ∨
    (∃ d ∈ D, r.1.1 = .complain d ∧ ∀ v, (d, .share run v) ∈ s.inbox → v • Φ.b ≠ valueAt c.T (C d) (Φ.point i)) ∨
    ∃ z, r = ((.ok, []), { s with view := update s.view run (some (∑ d ∈ D, C d)), value := update s.value run (some z) },
      c.parties.toList.map fun j => (j, .echo run (∑ d ∈ D, C d))) := by
  simp only [react, j, p]
  split_ifs with h₁ h₂
  · exact .inl ⟨rfl, h₁⟩
  · exact .inr (.inl ⟨_, h₂.choose_spec.1, rfl, fun v a b => h₂.choose_spec.2 v ⟨a, b⟩⟩)
  · exact .inr (.inr ⟨_, rfl⟩)
theorem react_finish {y D c k C z} (j : s.job run = some y) (p : plan y = some (D, c, k)) (v : s.view run = some C)
    (w : s.value run = some z) : let r := react Φ .none i run (.inr .finish) a e s
    (∃ d ∈ c.parties, r.1.1 = .complain d ∧ (d, .echo run C) ∉ s.inbox) ∨
    r = ((.ok, [.key (C 0), .token run]), { s with held := update s.held run (some ⟨C 0, c⟩) }, D.toList.map fun j => (j, .receipt y)) := by
  simp only [react, j, p, v, w, reduceCtorEq, if_false]
  split_ifs with h
  · exact .inl ⟨_, h.choose_spec.1, rfl, h.choose_spec.2⟩
  · exact .inr rfl
theorem react_erase {h c v} (j : s.job run = some (.reshare h c v)) (pos : 0 < c.T) (t : c.T ≤ #c.parties) :
    let r := react Φ .none i run (.inr .erase) a e s
    r.1.1 = .ok ∧ (s.held v.1 = some h → .erased h ∈ r.1.2) ∨
    ∃ d ∈ c.parties, r.1.1 = .complain d ∧ (d, .receipt (.reshare h c v)) ∉ s.inbox := by
  simp only [react, j, reduceCtorEq, or_false]
  split_ifs with h₁ h₂ h₃
  · exact .inl ⟨rfl, fun q => absurd q h₁⟩
  · exact .inl ⟨rfl, fun _ => by simp⟩
  · exact .inr ⟨_, h₃.choose_spec.1, rfl, h₃.choose_spec.2⟩
  · push Not at h₃
    exact absurd ⟨pos, by rwa [filter_true_of_mem h₃]⟩ h₂
theorem react_other {v} : let r := react Φ .none i run (.inl (.other v)) a e s
    r.1.2 = [] ∧ ((∃ h C, s.held v.1 = some h ∧ s.view v.1 = some C ∧ r.1.1 = .view h C) ∨
      r.1.1 = .quiet ∧ (s.held v.1 = none ∨ s.view v.1 = none)) := by
  simp only [react]
  cases s.held v.1 <;> cases s.view v.1 <;> simp [say]
theorem react_sign {r} : let y := react Φ .none i run (.inl (.sign r)) a e s
    y.1.1 = .commit (a 0 • Φ.b) ∧ y.2.1.job run = some (.sign r) ∧ y.2.1.nonce run = some (a 0) ∨
    y.1.1 = .quiet ∧ ¬ (s.held r.aux.1 = some r.share ∧ i ∈ r.signers) := by
  by_cases h : s.held r.aux.1 = some r.share ∧ i ∈ r.signers
  · exact .inl (by simp [react, say, h])
  · exact .inr ⟨by simp only [react]; rw [if_neg fun q => h ⟨q.1, q.2.1⟩]; rfl, h⟩
theorem react_challenge {r d R} (j : s.job run = some (.sign r)) (n : s.nonce run = some d) (q : R i = d • Φ.b) :
    let y := react Φ .none i run (.inr (.challenge R)) a e s
    (∃ z, s.value r.aux.1 = some z ∧ s.held r.aux.1 = some r.share ∧ y.1.1 = .share (d + Φ.weight r.signers i * e * z)) ∨
    y.1.1 = .quiet ∧ (s.held r.aux.1 = some r.share → s.value r.aux.1 = none) := by
  simp only [react, j, n]
  cases w : s.value r.aux.1 with
  | none => exact .inr ⟨rfl, fun _ => rfl⟩
  | some z =>
    by_cases p : s.held r.aux.1 = some r.share
    · exact .inl ⟨z, rfl, p, by simp [p, q]⟩
    · exact .inr ⟨by simp [p, say], fun x => absurd x p⟩
end

/-! ## Findings -/
variable {s : ℕ} {M : Model (scheme Φ .none)} {l : List (Rec Φ)} {t : Task (types F G N)} {e : Entries F G N}
  {moved : Holding (types F G N) → Prop} {P D : Finset (Fin N)} {f : Finding (types F G N)}
theorem mem_silent : f ∈ (silent P : Found F G N) ↔ ∃ j ∈ P, f = ⟨{j}, true⟩ := by simp [silent, eq_comm]
theorem mem_guilty : f ∈ (guilty P : Found F G N) ↔ ∃ j ∈ P, f = ⟨{j}, false⟩ := by simp [guilty, eq_comm]
theorem silent_nil : (silent P : Found F G N) = [] ↔ P = ∅ := by simp [silent]
theorem guilty_nil : (guilty P : Found F G N) = [] ↔ P = ∅ := by simp [guilty]
theorem faults_nil {o : Fin N → Option (Out F G N)} (h : faults P D o = []) : ∀ j ∈ P, o j = some .ok := by
  simp only [faults, List.append_eq_nil_iff, silent_nil, List.map_eq_nil_iff, Finset.toList_eq_nil, filter_eq_empty_iff,
    mem_product] at h
  intro j hj
  by_contra n
  exact h.1 hj ⟨n, fun d hd q => @h.2 (j, d) ⟨hj, hd⟩ q⟩
variable (l) in
/-- No false reply was heard in the name of an honest party. -/
def AllFair (z : Spot Φ) : Prop := ∀ j, ¬ z.2.2.log.Corrupt j → Fair l z j
/-- The finding names at most `k` parties of `S`, one of which is corrupt or, for silence, was late or meets `Ex`. -/
def Blamed (z : Spot Φ) (S : Finset (Fin N)) (Ex : Fin N → Prop) (k : ℕ) (f : Finding (types F G N)) : Prop :=
  f.who ⊆ S ∧ #f.who ≤ k ∧ ∃ j ∈ f.who, z.2.2.log.Corrupt j ∨ f.silence ∧ (Missing z j ∨ Ex j)
theorem blamed_silent {z : Spot Φ} {S Ex k} (hk : 0 < k) (sub : P ⊆ S)
    (h : ∀ j ∈ P, ¬ z.2.2.log.Corrupt j → ¬ Missing z j → Ex j) : ∀ f ∈ silent P, Blamed z S Ex k f := fun f hf => by
  obtain ⟨j, hj, rfl⟩ := mem_silent.1 hf
  refine ⟨singleton_subset_iff.2 (sub hj), by rw [card_singleton]; exact hk, j, mem_singleton_self _, ?_⟩
  by_cases a : z.2.2.log.Corrupt j
  · exact .inl a
  · exact .inr ⟨rfl, (Classical.em _).imp_right (h j hj a)⟩
theorem blamed_guilty {z : Spot Φ} {S Ex k} (hk : 0 < k) (sub : P ⊆ S) (h : ∀ j ∈ P, z.2.2.log.Corrupt j) :
    ∀ f ∈ guilty P, Blamed z S Ex k f := fun f hf => by
  obtain ⟨j, hj, rfl⟩ := mem_guilty.1 hf
  exact ⟨singleton_subset_iff.2 (sub hj), by rw [card_singleton]; exact hk, j, mem_singleton_self _, .inl (h j hj)⟩
theorem blamed_pair {z : Spot Φ} {S Ex} {a b : Fin N} (ha : a ∈ S) (hb : b ∈ S)
    (h : ¬ z.2.2.log.Corrupt a → ¬ z.2.2.log.Corrupt b → False) : Blamed z S Ex 2 ⟨{a, b}, false⟩ := by
  refine ⟨insert_subset ha (singleton_subset_iff.2 hb), card_le_two, ?_⟩
  by_cases x : z.2.2.log.Corrupt a
  · exact ⟨a, by simp, .inl x⟩
  · exact ⟨b, by simp, .inl (not_not.1 (h x))⟩
theorem blamed_faults {z : Spot Φ} {S Ex} {o : Fin N → Option (Out F G N)} (hP : P ⊆ S) (hD : D ⊆ S)
    (h : ∀ j ∈ P, ¬ z.2.2.log.Corrupt j → ¬ Missing z j → o j = some .ok ∨ ∃ d ∈ D, o j = some (.complain d))
    (h' : ∀ j ∈ P, ∀ d ∈ D, ¬ z.2.2.log.Corrupt j → ¬ z.2.2.log.Corrupt d → o j ≠ some (.complain d)) :
    ∀ f ∈ faults P D o, Blamed z S Ex 2 f := fun f hf => by
  rcases List.mem_append.1 hf with hf | hf
  · refine blamed_silent two_pos ((filter_subset ..).trans hP) (fun j hj a b => ?_) f hf
    obtain ⟨hj, p, q⟩ := mem_filter.1 hj
    exact (h j hj a b).elim (absurd · p) fun ⟨d, hd, r⟩ => absurd r (q d hd)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
    obtain ⟨hx, q⟩ := mem_filter.1 (Finset.mem_toList.1 hx)
    obtain ⟨a, b⟩ := mem_product.1 hx
    exact blamed_pair (hP a) (hD b) fun p p' => h' _ a _ b p p' q

/-! ## The rounds that deal -/
theorem Net.blank {c : State Φ} (h : Net c) {j run} (n : ¬ c.log.Corrupt j) (q : (c.state j).job run = none) :
    (c.state j).view run = none ∧ (c.state j).held run = none := by
  constructor
  · cases v : (c.state j).view run with
    | none => rfl
    | some C => obtain ⟨_, _, _, _, p, -⟩ := (h.sound j n).view _ _ v; rw [q] at p; cases p
  · cases v : (c.state j).held run with
    | none => rfl
    | some C => obtain ⟨_, _, _, _, _, p, -⟩ := (h.sound j n).held _ _ v; rw [q] at p; cases p
variable (s l) in
/-- What holds when the three rounds end with no finding. -/
structure Dealt (y : Command (types F G N)) (D : Finset (Fin N)) (c : Committee (types F G N)) (check : Fin N → G → Prop) (C : ℕ → G)
    (z : Spot Φ) : Prop where
  sum : ∃ Cs : Fin N → ℕ → G, C = ∑ d ∈ D, Cs d ∧ ∀ d ∈ D, check d (Cs d 0)
  closed : ∀ j ∈ D ∪ c.parties, ¬ z.2.2.log.Corrupt j → z.1 j = none
  job : ∀ j ∈ D ∪ c.parties, Fair l z j → (z.2.2.state j).job (here s l) = some y
  took : ∀ j ∈ c.parties, Fair l z j → Holder s z.2.2 j ⟨C 0, c⟩ (here s l) C ∧ z.2.2.log.Noted j (here s l) (.key (C 0)) ∧
    (∃ f ∈ z.2.1.flatten, f.card = j ∧ f.input.1 = here s l ∧ ∃ x ∈ f.step.join, .key (C 0) ∈ x.2) ∧
    ∀ d ∈ D, ¬ z.2.2.log.Corrupt d → Around z.2.2 j d (.receipt y)
theorem leads_move (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {z : Spot Φ} (h : Within s l e moved z)
    (nil : z.2.1 = []) (runs : ∀ f ∈ l.flatMap (·.frames), f.input.1.unpair.2 < l.length)
    {y c k} {check : Fin N → G → Prop} {safe : Prop} {Ex : State Φ → Fin N → Prop} (hp : plan y = some (D, c, k)) (cov : t.Covers y)
    (sub : D ∪ c.parties ⊆ t.parties) (exm : ∀ a b j, a.log.events <:+ b.log.events → Ex a j → Ex b j)
    (deal : ∀ d ∈ D, Fair l z d → ∀ a x e, Net a → Grow z.2.2 a → Drift s d z.2.2 a → ¬ a.log.Corrupt d →
      let r := react Φ .none d (here s l) (.inl y) x e (reading a d)
      (∃ p : ℕ → F, r.1.1 = .deal (fun k => p k • Φ.b) ∧ check d (p 0 • Φ.b) ∧
        r.2.2 = c.parties.toList.map fun j => (j, .share (here s l) (valueAt c.T p (Φ.point j)))) ∨ r.1.1 = .quiet ∧ Ex a d)
    (take : ∀ j ∈ c.parties, j ∉ D → ∀ x e st, (react Φ .none j (here s l) (.inl y) x e st).1.1 = .ok)
    (key : safe → ∀ C : Fin N → ℕ → G, (∀ d ∈ D, check d (C d 0)) → ∀ X ∈ k, (∑ d ∈ D, C d) 0 = X) :
    Leads g (Lead Φ) s M t l (move true (here s l) y D c check) z fun r z' => Within s l e moved z' ∧ Later z z' ∧
      (safe → AllFair l z' → ∀ f ∈ r.1, Blamed z' (D ∪ c.parties) (Ex z'.2.2) 2 f) ∧ (r.1 = [] → Dealt s l y D c check r.2 z') := by
  have subP : c.parties ⊆ t.parties := subset_union_right.trans sub
  unfold move
  rw [leads_bind]
  refine leads_ask (x := .inl y) free h sub (fun y' q => ⟨Sum.inl.inj q ▸ cov, fun f hf q => ?_⟩) nofun fun o z₁ w₁ a₁ => ?_
  · have := runs f (by simpa [seen, nil] using hf)
    rw [q] at this; simp at this
  have open₁ : ∀ (j : Fin N) r, Did (Φ := Φ) g s j (here s l, .inl y) z.2.2 z₁.2.2 r → (z₁.2.2.state j).job (here s l) = some y ∧
      (z₁.2.2.state j).view (here s l) = none ∧ (z₁.2.2.state j).held (here s l) = none := by
    rintro j r ⟨a, x, n, -, -, hc, fr, rfl, -, d⟩
    obtain ⟨d₁, d₂, -, d₄⟩ := d.own (here s l) here_link
    obtain ⟨b₁, b₂⟩ := n.blank hc (n.nojob (x := .inl y) hc fr rfl)
    rw [stepped_self, result, react_open (by rw [hp]; rfl)] at d₁ d₂ d₄
    exact ⟨d₁.trans (update_self ..), d₂.trans b₁, (d₄ b₂).1⟩
  have deal₁ : ∀ d ∈ D, Fair l z₁ d → ∀ r, Did g s d (here s l, .inl y) z.2.2 z₁.2.2 r →
      (∃ p : ℕ → F, r.1.1 = .deal (fun k => p k • Φ.b) ∧ check d (p 0 • Φ.b) ∧ ∀ i ∈ c.parties, ¬ z₁.2.2.log.Corrupt i →
        Around z₁.2.2 d i (.share (here s l) (valueAt c.T p (Φ.point i)))) ∨ r.1.1 = .quiet ∧ Ex z₁.2.2 d := by
    rintro d hd fa r ⟨a, x, n, g₁, d₁, hc, fr, rfl, g₂, -⟩
    refine (deal d hd (a₁.later.fair fa) a x _ n g₁ d₁ hc).imp (fun ⟨p, q₁, q₂, q₃⟩ => ⟨p, q₁, q₂, fun i hi ci =>
      g₂.around _ _ _ ci ((stepped_around (result_effect ..)).2 (.inr ⟨rfl, ?_⟩))⟩) fun q =>
        ⟨q.1, exm _ _ _ (stepped_suffix.trans g₂.log) q.2⟩
    rw [result, q₃]; exact List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩
  dsimp only
  split_ifs with f₁
  · refine ⟨w₁, a₁.later, fun _ af f hf => ?_, fun q => absurd q f₁⟩
    rcases List.mem_append.1 hf with hf | hf
    · refine blamed_silent two_pos (filter_subset ..) (fun j hj cj mj => ?_) f hf
      obtain ⟨hj, q⟩ := mem_filter.1 hj
      obtain ⟨r, o₁, d⟩ := a₁.timely hj cj mj
      split_ifs at q with hd
      · exact ((deal₁ j hd (af j cj) r d).resolve_left fun ⟨p, e₁, _⟩ => by rw [o₁, e₁] at q; cases q).2
      · obtain ⟨a, x, -, -, -, -, -, rfl, -⟩ := d
        exact absurd (by rw [o₁, result, take j ((mem_union.1 hj).resolve_left hd) hd]) q
    · refine blamed_guilty two_pos ((filter_subset ..).trans subset_union_left) (fun d hd => not_not.1 fun cd => ?_) f hf
      obtain ⟨hd, q₁, q₂⟩ := mem_filter.1 hd
      obtain ⟨r, o₁, di, -⟩ := a₁.heard (mem_union_left _ hd) (af d cd) fun q => q₁ (by rw [q]; rfl)
      rcases deal₁ d hd (af d cd) r di with ⟨p, e₁, e₂, -⟩ | ⟨e₁, -⟩
      · exact q₂ (by rw [o₁, e₁]; exact e₂)
      · exact q₁ (by rw [o₁, e₁]; rfl)
  obtain ⟨C, hC⟩ : ∃ C : Fin N → ℕ → G, (fun d => (dealt (o d)).getD 0) = C := ⟨_, rfl⟩
  simp only [ne_eq, not_not, List.append_eq_nil_iff, silent_nil, guilty_nil, filter_eq_empty_iff] at f₁
  have some₁ : ∀ j ∈ D ∪ c.parties, o j ≠ none := fun j hj q => f₁.1 hj (by rw [q]; split_ifs <;> simp [dealt])
  have dl : ∀ d ∈ D, ¬ dealt (o d) = none := fun d hd q => f₁.1 (mem_union_left _ hd) (by rwa [if_pos hd])
  have chk : ∀ d ∈ D, check d (C d 0) := fun d hd => not_not.1 fun q => f₁.2 hd ⟨dl d hd, by rw [← hC] at q; exact q⟩
  change Leads g (Lead Φ) s M t l (flush true >>= fun _ => ask c.parties (here s l) (.inr (.deals fun d => (dealt (o d)).getD 0)) >>=
    fun o' => if faults c.parties D o' ≠ [] then pure (faults c.parties D o', 0) else flush true >>= fun _ =>
      ask c.parties (here s l) (.inr .finish) >>= fun o'' => pure (faults c.parties c.parties o'', D.sum fun d => (dealt (o d)).getD 0)) z₁ _
  rw [hC, leads_bind]
  refine leads_flush w₁ fun z₂ w₂ l₂ m₂ _ s₂ _ fl₂ => ?_
  rw [leads_bind]
  refine leads_ask (x := .inr (.deals C)) free w₂ subP nofun nofun fun o' z₃ w₃ a₃ => ?_
  have l₃ := l₂.trans a₃.later
  have st₂ : ∀ j ∈ D ∪ c.parties, Fair l z₃ j → (z₂.2.2.state j).job (here s l) = some y ∧
      (z₂.2.2.state j).view (here s l) = none ∧ (z₂.2.2.state j).held (here s l) = none := fun j hj fa => by
    obtain ⟨r, -, d, -⟩ := a₁.heard hj (l₃.fair fa) (some₁ j hj)
    rw [s₂]; exact open₁ j r d
  have two : ∀ j ∈ c.parties, Fair l z₃ j → ∀ r, Did g s j (here s l, .inr (.deals C)) z₂.2.2 z₃.2.2 r →
      r.1.1 = .quiet ∧ ¬ safe ∨ (∃ d ∈ D, r.1.1 = .complain d ∧ ¬ Fair l z₃ d) ∨
      r.1.1 = .ok ∧ (z₃.2.2.state j).view (here s l) = some (∑ d ∈ D, C d) ∧ ((z₃.2.2.state j).value (here s l)).isSome ∧
        (z₃.2.2.state j).held (here s l) = none ∧
        ∀ i ∈ c.parties, ¬ z₃.2.2.log.Corrupt i → Around z₃.2.2 j i (.echo (here s l) (∑ d ∈ D, C d)) := by
    rintro j hj fa r ⟨a, x, n, g₁, d₁, hc, -, rfl, g₂, d₂⟩
    obtain ⟨p₁, p₂, p₃⟩ := st₂ j (mem_union_right _ hj) fa
    obtain ⟨q₁, q₂, -, q₄⟩ := d₁.own (here s l) here_link
    rcases react_deals (Φ := Φ) (i := j) (a := x) (e := hashOf g (here s l) (.inr (.deals C)) (a.state j)) (s := reading a j) (C := C)
      (q₁.trans p₁) hp with ⟨r₁, r₂⟩ | ⟨d, hd, r₁, r₂⟩ | ⟨v, r₁⟩
    · refine .inl ⟨r₁, fun sf => ?_⟩
      rcases r₂ with r₂ | r₂ | ⟨X, hX, r₂⟩
      exacts [r₂ hj, (by rw [show (reading a j).view _ = none from q₂.trans p₂] at r₂; cases r₂), r₂ (key sf C chk X hX)]
    · refine .inr (.inl ⟨d, hd, r₁, fun fd => ?_⟩)
      obtain ⟨r, o₁, di, -⟩ := a₁.heard (mem_union_left _ hd) (l₃.fair fd) (some₁ d (mem_union_left _ hd))
      rcases deal₁ d hd (l₃.fair fd) r di with ⟨p, e₁, -, e₃⟩ | ⟨e₁, -⟩
      · refine r₂ _ (mem_reading.2 (g₁.arrived _ _ _ hc (fl₂ _ _ _ (e₃ j hj (l₃.fair fa).1)))) ?_
        rw [valueAt_smul, ← hC]; simp only [o₁, e₁, dealt, Option.getD_some]
      · exact dl d hd (by rw [o₁, e₁]; rfl)
    · obtain ⟨-, u₂, -, u₄⟩ := d₂.own (here s l) here_link
      have ar := fun i ci m => g₂.around j i (.echo (here s l) (∑ d ∈ D, C d)) ci ((stepped_around (result_effect ..)).2 (.inr ⟨rfl, m⟩))
      rw [stepped_self] at u₂ u₄
      rw [result, r₁] at u₂ u₄ ar ⊢
      obtain ⟨u₄, u₅⟩ := u₄ (q₄ p₃).1
      exact .inr (.inr ⟨rfl, u₂.trans (update_self ..), by rw [u₅]; simp, u₄,
        fun i hi ci => ar i ci (List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩)⟩)
  split_ifs with f₂
  · refine ⟨w₃, a₁.later.trans l₃, fun sf af => blamed_faults subset_union_right subset_union_left (fun j hj cj mj => ?_)
      fun j hj d hd cj cd q => ?_, fun q => absurd q f₂⟩
    · obtain ⟨r, o₁, di⟩ := a₃.timely hj cj mj
      rcases two j hj (af j cj) r di with ⟨-, q⟩ | ⟨d, hd, q, -⟩ | ⟨q, -⟩
      exacts [absurd sf q, .inr ⟨d, hd, q ▸ o₁⟩, .inl (q ▸ o₁)]
    · obtain ⟨r, o₁, di, -⟩ := a₃.heard hj (af j cj) (by rw [q]; nofun)
      have := Option.some.inj (q.symm.trans o₁)
      rcases two j hj (af j cj) r di with ⟨p, -⟩ | ⟨d', -, p, p'⟩ | ⟨p, -⟩ <;> rw [p] at this <;> cases this
      exact p' (af _ cd)
  have ok₂ := faults_nil (not_not.1 f₂)
  have st₃ : ∀ j ∈ c.parties, Fair l z₃ j → (z₃.2.2.state j).view (here s l) = some (∑ d ∈ D, C d) ∧
      ((z₃.2.2.state j).value (here s l)).isSome ∧ (z₃.2.2.state j).held (here s l) = none ∧
      ∀ i ∈ c.parties, ¬ z₃.2.2.log.Corrupt i → Around z₃.2.2 j i (.echo (here s l) (∑ d ∈ D, C d)) := fun j hj fa => by
    obtain ⟨r, o₁, di, -⟩ := a₃.heard hj fa (by rw [ok₂ j hj]; nofun)
    have := Option.some.inj ((ok₂ j hj).symm.trans o₁)
    rcases two j hj fa r di with ⟨p, -⟩ | ⟨d', -, p, -⟩ | ⟨-, p⟩
    exacts [(by rw [p] at this; cases this), (by rw [p] at this; cases this), p]
  rw [leads_bind]
  refine leads_flush w₃ fun z₄ w₄ l₄ m₄ _ s₄ _ fl₄ => ?_
  rw [leads_bind]
  refine leads_ask (x := .inr .finish) free w₄ subP nofun nofun fun o'' z₅ w₅ a₅ => ?_
  have l₅ := l₄.trans a₅.later
  have job : ∀ j ∈ D ∪ c.parties, Fair l z₅ j → (z₃.2.2.state j).job (here s l) = some y := fun j hj fa =>
    a₃.later.grow.job _ _ _ (st₂ j hj (l₅.fair fa)).1
  have three : ∀ j ∈ c.parties, Fair l z₅ j → ∀ r, Did g s j (here s l, .inr .finish) z₄.2.2 z₅.2.2 r →
      (∃ d ∈ c.parties, r.1.1 = .complain d ∧ ¬ Fair l z₅ d) ∨
      r.1 = (.ok, [.key ((∑ d ∈ D, C d) 0), .token (here s l)]) ∧ Holder s z₅.2.2 j ⟨(∑ d ∈ D, C d) 0, c⟩ (here s l) (∑ d ∈ D, C d) ∧
        z₅.2.2.log.Noted j (here s l) (.key ((∑ d ∈ D, C d) 0)) ∧ ∀ d ∈ D, ¬ z₅.2.2.log.Corrupt d → Around z₅.2.2 j d (.receipt y) := by
    rintro j hj fa r ⟨a, x, n, g₁, d₁, hc, -, rfl, g₂, d₂⟩
    obtain ⟨p₁, p₂, p₃, -⟩ := st₃ j hj (l₅.fair fa)
    obtain ⟨v, p₂⟩ := Option.isSome_iff_exists.1 p₂
    obtain ⟨q₁, q₂, -, q₄⟩ := d₁.own (here s l) here_link
    rw [s₄] at q₁ q₂ q₄
    rcases react_finish (Φ := Φ) (i := j) (a := x) (e := hashOf g (here s l) (.inr .finish) (a.state j)) (s := reading a j)
      (q₁.trans (job j (mem_union_right _ hj) fa)) hp (q₂.trans p₁) ((q₄ p₃).2.trans p₂) with ⟨d, hd, r₁, r₂⟩ | r₁
    · exact .inl ⟨d, hd, r₁, fun fd => r₂ (mem_reading.2 (g₁.arrived _ _ _ hc (fl₄ _ _ _
        ((st₃ d hd (l₅.fair fd)).2.2.2 j hj (l₅.fair fa).1))))⟩
    · have ar := fun i ci m => g₂.around j i (.receipt y) ci ((stepped_around (result_effect ..)).2 (.inr ⟨rfl, m⟩))
      have kp := d₂.keep (here s l) ⟨(∑ d ∈ D, C d) 0, c⟩
      have nt := fun t m => noted_suffix g₂.log (stepped_noted (t := t).2 (.inl ⟨rfl, rfl, m⟩))
      rw [stepped_self] at kp
      rw [result, r₁] at kp ar nt ⊢
      exact .inr ⟨rfl, ⟨l₅.grow.view _ _ _ p₁, kp (update_self ..)⟩, nt _ (by simp),
        fun d hd cd => ar d cd (List.mem_map.2 ⟨d, Finset.mem_toList.2 hd, rfl⟩)⟩
  refine ⟨w₅, a₁.later.trans (l₃.trans l₅), fun _ af => blamed_faults subset_union_right subset_union_right (fun j hj cj mj => ?_)
    fun j hj d hd cj cd q => ?_, fun f₃ => ⟨⟨C, rfl, chk⟩, fun j hj cj => ?_, fun j hj fa => l₅.grow.job _ _ _ (job j hj fa),
      fun j hj fa => ?_⟩⟩
  · obtain ⟨r, o₁, di⟩ := a₅.timely hj cj mj
    rcases three j hj (af j cj) r di with ⟨d, hd, q, -⟩ | ⟨q, -⟩
    exacts [.inr ⟨d, hd, q ▸ o₁⟩, .inl (by rw [o₁, q])]
  · obtain ⟨r, o₁, di, -⟩ := a₅.heard hj (af j cj) (by rw [q]; nofun)
    have := Option.some.inj (q.symm.trans o₁)
    rcases three j hj (af j cj) r di with ⟨d', -, p, p'⟩ | ⟨p, -⟩ <;> rw [p] at this <;> cases this
    exact p' (af _ cd)
  · by_cases hc : j ∈ c.parties
    · exact a₅.closed j hc (by rw [faults_nil f₃ j hc]; nofun)
    · exact (a₅.idle j hc (m₄ ▸ (a₃.idle j hc (m₂ ▸ a₁.closed j hj (some₁ j hj)) (l₅.grow.honest cj)).1) cj).1
  · obtain ⟨r, o₁, di, f, hf, e₁, e₂, e₃⟩ := a₅.heard hj fa (by rw [faults_nil f₃ j hj]; nofun)
    have := Option.some.inj ((faults_nil f₃ j hj).symm.trans o₁)
    rcases three j hj fa r di with ⟨d', -, p, -⟩ | ⟨p, p₁, p₂, p₃⟩
    · rw [p] at this; cases this
    · exact ⟨p₁, p₂, ⟨f, hf, e₁, e₂, r.1, by rw [e₃]; rfl, by rw [p]; simp⟩, p₃⟩
end Common.Threshold.Rounds.Keys
