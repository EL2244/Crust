import MoulinCores.Witness.Engine.When.Booked

/-! # The notes of an honest batch read the terms that give the reply -/
noncomputable section
namespace MoulinCores.Run.Honest.Notes
open Common Finset Function Classical SeedEngine SeedEngine.Setting Drive
variable {G : Setting} [G.Chosen] {P : G.Program} {rule : Rule G} {rid g : G.Dg} {n : ℕ} {y : G.Read → G.Entry} {s₀ : G.Func} {B₀ : G.Record}
  {w : G.H → G.Priv} {X : G.Profile} {r : ℕ} {e : G.Replies} {D : Finset G.H} {m : G.H → G.Replies} {s : G.Func} {B : G.Record}
  {M : G.Program → G.Matching} {hash : (z : G.Hash) → Hash.Ans G z}
  {p₀ : G.Place} {S : Finset G.H} {cut : (G.kind (G.sort p₀)).V → (G.kind (G.sort p₀)).V} {ν : G.H → G.Place}
  {φ : (j : G.H) → (G.kind (G.sort p₀)).V → (G.kind (G.sort (ν j))).V} {K : (G.kind (G.sort p₀)).V} {all : Bool}

variable (P rid y s₀ B₀ w p₀ S cut ν φ K) in
/-- A sum place whose senders note a function of their terms in the same round. The private terms and the wire add up to `K`. -/
structure Fixed : Prop where
  sum : ∃ term ws b, P.role p₀ = .sum S term ws cut b
  note : ∀ j ∈ S, P.role (ν j) = .note j (fun _ _ d => φ j (d p₀)) ∧ P.round (ν j) = P.round p₀
  total : ∀ (e : G.H → G.Replies) e', ∑ j ∈ S, P.privately j (P.own j (hand rid s₀ B₀) (w j)) (e j) (y (P.early j (Program.held j (s₀.streams B₀.req.prog rid)))) p₀ +
    P.summed (hand rid s₀ B₀) e' p₀ = K
variable (rule p₀ S cut ν φ K all) in
/-- Terms that add up to `K` give the reply and the notes. If `all` is false, they are zero. -/
def Noted (e : G.Replies) : Prop := ∃ d : G.H → (G.kind (G.sort p₀)).V, (all = false → d = 0) ∧
  e p₀ = rule p₀ (fun j => if j ∈ S then cut (d j) else 0) ∧ ∑ j ∈ S, d j = K ∧ ∀ j ∈ S, e (ν j) = φ j (d j)
variable (P p₀ S ν φ) in
/-- The notes so far read the recorded terms. -/
def Extra (r : ℕ) (D : Finset G.H) (m : G.H → G.Replies) (B : G.Record) : Prop :=
  P.round p₀ = r + 1 → ∀ j ∈ S, j ∈ D → ∃ a d, B.terms p₀ j = some (a, d) ∧ m j (ν j) = φ j d

theorem enter (h : Within P rule rid g n y s₀ B₀ w (all = false) r e D m s B) (u : Setup X P B₀ w) (f : Fixed P rid y s₀ B₀ w p₀ S cut ν φ K)
    (hz : Cancel P rid y s₀ B₀ w all) (x : Extra P p₀ S ν φ r D m B) (hr : r ≤ P.depth) {j} (hj : j ∈ P.preparers) (hD : j ∉ D) :
    Meet all (side X M hash y (.enter j n e 0) s) fun o => ∃ B', Within P rule rid g n y s₀ B₀ w (all = false) r e (insert j D) (update m j o.1) o.2 B' ∧
      Extra P p₀ S ν φ r (insert j D) (update m j o.1) B' := by
  suffices two : Meet true (side X M hash y (.enter j n e 0) s) fun o => ∀ B', o.2.records rid = some B' →
      Extra P p₀ S ν φ r (insert j D) (update m j o.1) B' from
    ((h.enter u hz hr hj hD).and two).mono fun _ _ ⟨⟨B', a⟩, b⟩ => ⟨B', a, b B' a.base.record⟩
  have hP := h.base.prog u
  obtain ⟨en, law⟩ := side_enter (X := X) (M := M) (hash := hash) (y := y) e 0 ((h.stand j hj).trans (by rw [if_neg hD])) h.base.record
    (h.base.priv u hj) (by rw [hP, h.stage.1]; exact ⟨hj, by omega, le_rfl⟩)
  rw [law]
  refine .map fun U _ B' hB c l hl hl' => ?_
  simp only [Func.note, update_self, Option.some.injEq] at hB
  subst hB
  obtain ⟨term, ws, b, ro⟩ := f.sum
  have t := (enter_sum (t := s.streams B.req.prog rid) (x := w j) (j := j) (k := r + 1) (e := B.extend j (r + 1) e) (o := 0) (u := U)
    (y := y (B.req.prog.early j (Program.held j (s.streams B.req.prog rid)))) (hP ▸ ro)).2.2
  by_cases z : l = j
  · subst z
    refine ⟨_, _, (congrFun t l).trans ((congrFun (if_pos ⟨hP ▸ c, hl⟩) l).trans (update_self ..)), ?_⟩
    obtain ⟨a, b⟩ := f.note l hl
    rw [update_self]
    simp only [Record.enter, hP, a, b, c, ro, if_true, Option.getD_some]
  · obtain ⟨a, d, x₁, x₂⟩ := x c l hl ((mem_insert.1 hl').resolve_left z)
    refine ⟨a, d, (congrFun t l).trans ?_, by rw [update_of_ne z]; exact x₂⟩
    split_ifs
    exacts [(update_of_ne z ..).trans x₁, x₁]

theorem round (h : Within P rule rid g n y s₀ B₀ w (all = false) r e ∅ 0 s B) (u : Setup X P B₀ w) (f : Fixed P rid y s₀ B₀ w p₀ S cut ν φ K)
    (hz : Cancel P rid y s₀ B₀ w all) (x : P.round p₀ ≤ r → Noted rule p₀ S cut ν φ K all e) (hr : r < P.depth) :
    Meet all (lawWith (side X M hash y) (roundOf P rule rid n e (r + 1)) s) fun o => P.round p₀ ≤ r + 1 → Noted rule p₀ S cut ν φ K all o.1 := by
  obtain ⟨a, law, -⟩ := side_show (X := X) (M := M) (hash := hash) (y := y) {p | P.round p = r + 1} h.base.record
  refine det_seq law ((foldSet (Inv := fun D m s => ∃ B', Within P rule rid g n y s₀ B₀ w (all = false) r e D m s B' ∧ Extra P p₀ S ν φ r D m B')
    (fun _ _ _ _ _ hj hD ⟨_, i, i'⟩ => .fmap (.call (enter i u f hz i' hr.le hj hD))) ⟨B, h, fun _ _ _ z => absurd z (notMem_empty _)⟩).seq
    fun ⟨m, s'⟩ ⟨B', i, i'⟩ => Meet.seq (Φ := fun _ => True) (.of_all fun _ _ => trivial) fun _ _ => .ret fun le => ?_)
  obtain ⟨term, ws, b, ro⟩ := f.sum
  dsimp only at i i' ⊢
  rcases le.eq_or_lt with c | c
  · obtain ⟨d, d₁, d₂, d₃, d₄⟩ := i.sums p₀ S term ws cut b ro c
    have sub := (sum_senders u.shape ro).2.1
    refine ⟨d, d₃, ?_, (d₄ sub).trans (f.total _ _), fun j hj => ?_⟩
    · simp only [c, if_true, ro]
      exact congrArg _ (funext fun j => (d₁ j).trans (if_congr (and_iff_left_of_imp fun z => sub z) rfl rfl))
    · obtain ⟨a₁, a₂⟩ := f.note j hj
      obtain ⟨_, d', x₁, x₂⟩ := i' c j hj (sub hj)
      rw [d₂, if_pos ⟨hj, sub hj⟩] at x₁
      cases x₁
      simp only [a₂, c, if_true, a₁]
      exact (sum_eq_single j (fun l _ z => i.only _ l (.inl ⟨j, z.symm, .inr ⟨_, a₁⟩⟩)) fun z => absurd (mem_univ j) z).trans x₂
  · obtain ⟨d, d₀, d₁, d₂, d₃⟩ := x (by omega)
    exact ⟨d, d₀, (if_neg c.ne).trans d₁, d₂, fun j hj => (if_neg (by rw [(f.note j hj).2]; exact c.ne)).trans (d₃ j hj)⟩

/-- If `p₀` is the one sum place, its zero terms give the invariant with zero terms. -/
theorem zeroed (h : Within P rule rid g n y s₀ B₀ w (true = false) r e ∅ 0 s B) (f : Fixed P rid y s₀ B₀ w p₀ S cut ν φ K)
    (one : all = false → ∀ p, P.IsSum (.prog p) → p = p₀) (x : P.round p₀ ≤ r → Noted rule p₀ S cut ν φ K all e) :
    Within P rule rid g n y s₀ B₀ w (all = false) r e ∅ 0 s B := by
  refine { h with right := fun p c => ⟨(h.right p c).1, (h.right p c).2.1, fun S' term ws cut' b ro => ?_⟩, sums := fun p S' term ws cut' b ro c => ?_ }
  · cases all
    · obtain rfl := one rfl p ⟨_, _, _, _, _, _, rfl, ro⟩
      obtain ⟨_, _, _, ro'⟩ := f.sum
      cases ro.symm.trans ro'
      obtain ⟨d, d₀, d₁, d₂, -⟩ := x c
      exact ⟨d, d₁, d₀, d₂.trans (f.total _ _).symm⟩
    · exact (h.right p c).2.2 S' term ws cut' b ro
  · obtain ⟨d, -, d₂, -, d₄⟩ := h.sums p S' term ws cut' b ro c
    refine ⟨0, by simp, by simpa using d₂, fun _ => rfl, fun z => ?_⟩
    obtain rfl := subset_empty.1 z
    simpa using d₄ z

/-- **The output of the driver.** -/
theorem noted (clean : G.corrupt = ∅) (sh : P.Shape X) (tg : P.targets = P.preparers) (short : P.tail = 0) (b : Begun P rid n s₀ B₀ w g)
    (f : Fixed P rid y s₀ B₀ w p₀ S cut ν φ K) (hz : Cancel P rid y s₀ B₀ w all) (one : all = false → ∀ p, P.IsSum (.prog p) → p = p₀) :
    Meet all (lawWith (host X M hash) ((drive P rule rid n g).via (handOn y)) s₀) fun o => Noted rule p₀ S cut ν φ K all o.1 := by
  have u : Setup X P B₀ w := ⟨clean, sh, tg, short, b.record.2, fun j hj => (b.joined j hj).1⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇⟩ := b.fresh
  have base : Base rid g n s₀ B₀ s₀ B₀ := ⟨b.record.1, ⟨rfl, rfl, rfl, rfl, f₆⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  rw [lawWith_via]
  change Meet all (lawWith (side X M hash y) _ s₀) _
  refine (forSet (Inv := fun D s => Base rid g n s₀ B₀ s B₀ ∧ s.made g = none ∧
    ∀ j ∈ P.preparers, s.stand j n = if j ∈ D then .going rid 1 else .joined rid) (fun D j s _ hj hD ⟨i, i', k⟩ => .call ?_)
    ⟨base, b.digest, fun j hj => (b.joined j hj).2⟩).seq fun ⟨_, s₁⟩ ⟨i, i', k⟩ => ?_
  · rw [side_go ((k j hj).trans (if_neg hD)) i.record (i.joined u)]
    refine .pure ⟨⟨i.record, i.kept, i.same, i.others.1, fun l m x => (Drive.put_apply ..).trans ((if_neg fun z => x z.2).trans (i.others.2.1 l m x)),
      i.others.2.2⟩, i', fun l hl => (Drive.put_apply ..).trans ?_⟩
    by_cases x : l = j
    · simp [x]
    · simp [x, k l hl]
  have start : Within P rule rid g n y s₀ B₀ w (true = false) 0 0 ∅ 0 s₁ B₀ := by
    refine ⟨i, ⟨f₂, f₇, i'⟩, fun j hj => (k j hj).trans (by simp [hj]), fun _ _ _ => by omega, fun p _ => ⟨congrFun f₁ p, fun _ => rfl⟩, fun p c => ?_,
      fun _ _ _ _ c => by simp at c; omega, by simp [f₅], fun _ _ _ => rfl, fun _ _ _ _ _ _ z => absurd z (notMem_empty _), by simp [f₄],
      fun p S term ws cut b x c => ⟨0, by simp, by simp [f₄], fun _ => rfl, fun z => ?_⟩⟩
    · have := (sh.places p).1
      unfold Program.Fitted at this
      refine ⟨fun how ⟨S, φ, o⟩ => ?_, fun j v o _ => ?_, fun S term ws cut b o => ?_⟩ <;> rw [o] at this <;> omega
    · obtain rfl := subset_empty.1 z
      simp [(sum_senders sh x).2.2 rfl]
  obtain ⟨term, ws, b', ro⟩ := f.sum
  refine (Meet.foldlM (all := all) (h := side X M hash y) (f := fun e r => roundOf P rule rid n e (r + 1))
    (Inv := fun d e s => (∃ B', Within P rule rid g n y s₀ B₀ w (true = false) d.length e ∅ 0 s B') ∧ (P.round p₀ ≤ d.length → Noted rule p₀ S cut ν φ K all e))
    (List.range P.depth) [] (fun d j rest e s x ⟨⟨_, i⟩, i'⟩ => ?_) (b := 0) (s := s₁)
    ⟨⟨B₀, start⟩, fun z => absurd ((sum_senders sh ro).1.trans z) (by simp)⟩).seq fun ⟨e, s₂⟩ ⟨_, i⟩ =>
      Meet.seq (Φ := fun _ => True) (.of_all fun _ _ => trivial) fun _ _ => Meet.seq (Φ := fun _ => True) (.of_all fun _ _ => trivial) fun _ _ =>
        .ret (i (by simpa [Program.span, short] using (sh.places p₀).2))
  have l := congrArg List.length x
  have z : j = d.length := by
    have := congrArg (·[d.length]?) x
    simp only [List.nil_append, List.length_range, List.length_append, List.length_cons] at this l
    rw [List.getElem?_range (by omega)] at this
    simpa using this.symm
  subst z
  have lt : d.length < P.depth := by simp at l; omega
  simpa [and_comm] using (round (zeroed i f one i') u f hz i' lt).and (i.round u nofun lt)

end MoulinCores.Run.Honest.Notes
