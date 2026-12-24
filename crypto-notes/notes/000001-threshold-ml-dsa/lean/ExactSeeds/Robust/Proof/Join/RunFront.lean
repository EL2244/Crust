import ExactSeeds.Robust.Proof.Join.RunViews
import ExactSeeds.Robust.Proof.Join.RunTally
import ExactSeeds.Robust.Proof.Join.RunRules
import ExactSeeds.Robust.Proof.Join.RunMessage
/-! # A party closes a task or sends a round, on both sides and once more at the reduction -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Engine (closes speaks parties memory)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat)
  (s : Pair) (φ : ℕ → ℕ) (i : G.H) (st : (J a.2).State) (m : G.Mem (rule J h)) (x : Robust.State Γ (Held (rule J h)))

/-- The answer is no refusal. -/
def Went {ρ : Rule} : G.Answer ρ → Prop | .refused | .plain .refused => False | _ => True
/-- The results of an act on both sides. The program `q`, which gets the answer of the ideal game, makes only calls that stand in the table,
and leaves the memory of the party and seats that follow its seats. -/
def Post (q : G.Answer (rule J h) → G.Caller (rule J h) (.plain H E) (G.Answer noRule × G.Mem noRule × G.tallies.State)) (T : Tape G)
    (y : G.Answer noRule × G.Mem noRule × Local Γ × G.tallies.State)
    (y' : G.Answer (rule J h) × G.Mem (rule J h) × Robust.State Γ (Held (rule J h)) × G.tallies.State) : Prop :=
  Did H a s φ i st m x y y' ∧ ∃ z t, Replays (hashes J h (.plain H E)) T (q y'.1) (z, y.2.1, t) ∧ Seats y.2.2.2 t

variable {H E a s φ i st m x}
theorem relay_rules (W : World) (y : G.Answer (rule J h)) : ∃ o, (Went y → o = .done) ∧ ∀ q t, (relay W y).rules q t = pure (o, t) := by
  refine ⟨_, fun w => ?_, fun _ _ => rfl⟩
  split
  exacts [w.elim, w.elim, rfl]
theorem relay_closes (W : World) (y : G.Answer (rule J h)) (μ au n t) :
    closes (relay W y) μ i au n t = pure (.stopped, μ.put au i n none, t) := by cases au <;> rfl
theorem relay_replies (W : World) (y : G.Answer (rule J h)) (n t) : ∀ (l : List Reply) o, ∃ o',
    l.foldlM (fun s z => (relay W y).rules (.reply i n z) s.2) (o, t) = pure (o', t)
  | [], o => ⟨o, rfl⟩
  | _ :: l, _ => relay_replies W y n t l _

variable {Q : Type} {R : Q → Type} {o' : (z : G.Hash) → Prog Q R z.Ans} {cap : ℕ} {hid : G.Streams}
  {streams : (J a.2).State → G.H → G.Streams} (hR : RulesRenamed) (F : G.Fits) {μ : G.Mem noRule} {μ' : G.Mem (rule J h)} {p : Local Γ}
  {z : Robust.State Γ (Held (rule J h))} {tl t : G.tallies.State} (e : Near i m μ')
  (v : Views H a s φ i (mem (st.party i).books (st.party i).notes) μ μ')
  (r : Ruled H a s φ ((st.party i).books.map (·.req)) i (st.party i).mind x p z) (S : Seats tl t) (T : Tape G)
include hR F e v r
theorem did_closes (au n) : Double oracle o' (fun _ y y' => Did H a s φ i st m x y y' ∧ y'.1 = .stopped ∧ y.2.1 = μ.put au i n none ∧
      y.2.2.2 = tl) T (closes (side H a s streams st i) μ i au n (p, tl))
    (closes (parties (rule J h) cap o' (fun y => pure (H y)) a s hid) μ' i au n (z, tl)) := by
  cases au
  · obtain ⟨o, p', o₂, z', k, k', -, r'⟩ := r.ready.one (J a.2) (Q := Q) (R := R) cap hR F.profile (x := .closeRun i n) rfl rfl
    simp only [closes, side, parties, Bool.false_eq_true, if_false]
    rw [k, show memory (rule J h) cap _ a s (.closeRun i n) z = _ from k']
    exact .pure ⟨⟨rfl, e.put .., v.close .., r.trans r', rfl⟩, rfl, rfl, rfl⟩
  · exact .pure ⟨⟨rfl, e.put .., v.close .., r, rfl⟩, rfl, rfl, rfl⟩
include S
theorem twin_closes (au n) : Double oracle o' (fun T y y' => Went y'.1 ∧
      Post H E a s φ i st m x (fun y => closes (relay (.plain H E) y) μ i au n t) T y y') T
    (closes (side H a s streams st i) μ i au n (p, tl)) (closes (parties (rule J h) cap o' (fun y => pure (H y)) a s hid) μ' i au n (z, tl)) :=
  (did_closes hR F e v r T au n).mono fun _ y y' _ ⟨d, e₁, e₂, e₃⟩ =>
    ⟨e₁ ▸ trivial, d, .stopped, t, by beta_reduce; rw [relay_closes, e₂]; exact .pure _, e₃ ▸ S⟩
theorem twin_speaks {u u'} (k : Sights φ (mem (st.party i).books (st.party i).notes) u u') (g : ∀ f, (walk H a s f).Grown u)
    (g' : ∀ f, (walk H a s f).Grown u') (d : Fed φ (mem (st.party i).books (st.party i).notes) (st.store a s streams i) (ideal a s i hid m x) u)
    (n last last' root) (last'' : G.Answer (rule J h) → Robust.Answer noRule) : Double oracle o' (fun T y y' => Went y'.1 ∧
      Post H E a s φ i st m x (fun y => speaks (a, image a.2 s) (relay (.plain H E) y) μ i n u (last'' y) root t) T y y') T
    (speaks (a, image a.2 s) (side H a s streams st i) μ i n u last root (p, tl))
    (speaks (a, image a.2 s) (parties (rule J h) cap o' (fun y => pure (H y)) a s hid) μ' i n u' last' root (z, tl)) := by
  have l := like k
  have own : ideal a s i hid μ' z = ideal a s i hid m x := by simp only [ideal, e.named, e.streams, r.rest.1]
  generalize ey : u.message a.2 (image a.2 s) i (st.store a s streams i) = y
  have eL : (side H a s streams st i).sends μ i u last (p, tl) = pure (y, p, tl) := ey ▸ rfl
  have eI : (parties (rule J h) cap o' (fun y => pure (H y)) a s hid).sends μ' i u' last' (z, tl) = pure (y, z, tl) := by
    rw [← ey, ← message_eq (X := walk H a s F) k (g F) (g' F) d i, ← own]; rfl
  by_cases q : u.Reveals (image a.2 s)
  · have q' : u'.Reveals (image a.2 s) := l.reveals _ ▸ q
    obtain rfl : 0 = y := ey ▸ (silent q ..).symm
    rcases seats_reveal S u.prev i root with c | ⟨w, x', t₂, c, c', S'⟩
    · rw [speaks_shut (pk := (a, image a.2 s)) eL q (x' := (p, tl)) (by simp only [side, c]),
        speaks_shut (pk := (a, image a.2 s)) eI q' (x' := (z, tl)) (by simp only [parties, l.prev, c]), l.au]
      refine (did_closes hR F e v r T _ n).mono fun _ y y' _ ⟨d, e₁, e₂, e₃⟩ => ⟨e₁ ▸ trivial, d, .stopped, t, ?_, e₃ ▸ S⟩
      beta_reduce
      rw [e₁, speaks_shut (pk := (a, image a.2 s)) (y := 0) (x' := t) rfl q rfl, relay_closes, e₂]
      exact .pure _
    · rw [speaks_shows (pk := (a, image a.2 s)) eL q (z := w) (x' := (p, t₂)) (by simp only [side, c]),
        speaks_shows (pk := (a, image a.2 s)) eI q' (z := w) (x' := (z, t₂)) (by simp only [parties, l.prev, c])]
      refine .pure ⟨trivial, ⟨rfl, e.noted .., v.noted k g g' .., r, rfl⟩, .revealed w, _, ?_, S'⟩
      beta_reduce
      rw [speaks_shows (pk := (a, image a.2 s)) (y := 0) (z := w) rfl q (by simp only [relay, c']; rfl)]
      exact .pure _
  have q' : ¬ u'.Reveals (image a.2 s) := l.reveals _ ▸ q
  rw [speaks_sends (pk := (a, image a.2 s)) eL q, speaks_sends (pk := (a, image a.2 s)) eI q']
  have fin {T'} {c : Option G.Dg} {t₁ t₂} (S' : Seats t₁ t₂) (f : (u.check (image a.2 s)).elim (pure (none, t))
      ((relay (.plain H E) (.sent y c : G.Answer (rule J h))).commits μ i u · t) = pure (c, t₂)) :
      Post H E a s φ i st m x (fun y => speaks (a, image a.2 s) (relay (.plain H E) y) μ i n u (last'' y) root t) T'
        (.sent y c, noted (image a.2 s) μ i n u y (u.check (image a.2 s) ≠ none → c ≠ none) (μ.trail i), p, t₁)
        (.sent y c, noted (image a.2 s) μ' i n u' y (u'.check (image a.2 s) ≠ none → c ≠ none) (μ'.trail i), z, t₁) := by
    have : (u'.check (image a.2 s) ≠ none) = (u.check (image a.2 s) ≠ none) := by
      rcases l.check (image a.2 s) with ⟨c, c'⟩ | ⟨_, _, c, c'⟩ <;> simp [c, c']
    rw [this]
    refine ⟨⟨rfl, e.noted .., v.noted k g g' .., r, rfl⟩, .sent y c, t₂, ?_, S'⟩
    beta_reduce
    rw [speaks_sends (pk := (a, image a.2 s)) (y := y) rfl q, f]
    exact .pure _
  rcases l.check (image a.2 s) with ⟨c, c'⟩ | ⟨k', b, c, c'⟩
  · refine Double.map (P := fun _ y y' => y = (none, p, tl) ∧ y' = (none, z, tl)) (by rw [c, c']; exact .pure ⟨rfl, rfl⟩) ?_
    rintro _ _ _ _ ⟨rfl, rfl⟩
    exact ⟨trivial, fin S (by rw [c]; rfl)⟩
  have en : u'.entry a.2 (u'.test k' b) i (ideal a s i hid μ' z) = u.entry a.2 (u.test k' b) i (st.store a s streams i) := by
    rw [own]; exact entry_eq (X := walk H a s F) k (g F) (g' F) d c c' i
  refine Double.map (P := fun _ y y' => y'.1 = y.1 ∧ y.2.1 = p ∧ y'.2 = (z, y.2.2) ∧ ∃ t₂, Seats y.2.2 t₂ ∧
    (relay (.plain H E) (.sent 0 y.1 : G.Answer (rule J h))).commits μ i u (u.test k' b) t = pure (y.1, t₂)) ?_ ?_
  · rw [c, c']
    simp only [Option.elim, side, parties, l.g, l.frame]
    split_ifs
    · unfold ideal at en
      rw [en]
      refine (double_commit ..).map ?_
      rintro _ _ _ _ ⟨rfl, c, salt, rfl⟩
      exact ⟨rfl, rfl, rfl, _, seats_put S (x' := ⟨_, 0, Classical.arbitrary _, none, False, False, False⟩)
        ⟨rfl, rfl, .rfl, id, id, fun n => (n rfl).elim⟩, rfl⟩
    · exact .pure ⟨rfl, rfl, rfl, t, S, rfl⟩
  · rintro _ ⟨c₁, p₁, t₁⟩ ⟨c₂, w⟩ _ ⟨e₁, e₂, e₃, t₂, S', f⟩
    obtain ⟨rfl, rfl, rfl⟩ : c₁ = c₂ ∧ p = p₁ ∧ (z, t₁) = w := ⟨e₁.symm, e₂.symm, e₃.symm⟩
    exact ⟨trivial, fin S' (by rw [c]; cases c₁ <;> exact f)⟩
end ExactSeeds.Robust.Join.Proof.Runs
