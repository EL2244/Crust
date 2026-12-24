import Common.Threshold.Statement.Rounds.Limits
import Common.Threshold.Proof.Rounds.Cases
/-! # A coordinator that reads the refusals of the rule -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {K : Coordinator S} {s : ℕ} {w : Log S} {r : Record S}
  {l : List (Record S)} {M : Model S}
theorem card_le_of {α} {s : Finset α} (t : Finset α) {P : α → Prop} {i : DecidablePred P} (h : ∀ x ∈ s, P x → x ∈ t) :
    #(@filter _ P i s) ≤ #t := Finset.card_le_card fun x hx => h x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
theorem upd_ne {α β} {i : DecidableEq α} {f : α → β} {a b v} (h : a ≠ b) : @update α (fun _ => β) i f b v a = f a := update_of_ne h _ _
/-- The rule for wins beside stubborn cheaters, with the start of the game at hand. -/
theorem wins_from_start {g : (x : O) → RO x} {C t name lie} (D : Driven K M C t lie) (V : τ.Pub → Verdict τ → Place S → Prop)
    (hV : ∀ pub b u c, (∃ r ∈ (fixed g S.setup).support, c = start C r) → u = (fun _ => none) →
      Between K C t name lie pub b (u, [], c) → Runs g K M (t pub) [] (stubborn name t lie) (K.lead pub name (t pub) K.fresh) b
        (u, [], c) fun a b z => V pub a.1 z ∧ Between K C t name lie pub b z) (win : ℕ → Goal S (List (Record S)))
    (h : ∀ r u c, Ending K M C t name lie r c.log → V c.log.pub r.verdict (u, r.rounds, c) → Sure g (win name [r] c)) :
    once K M C t name lie (.fixed g) win = 1 :=
  stubborn_wins' (stubborn name t lie).answer D V (fun _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun pub _ _ => hV pub) win fun r u c e v _ => h r u c e v
namespace Prober
theorem kept_some {f : Frame S} (au : Authentic w (r :: l)) (hf : f ∈ r.frames) (cl : w.Clean f.card) {o} (e : f.heard = some o) :
    ∃ y, f.step = some (some y) ∧ y.1 = o := by
  have := (au f (by simp [hf]) cl).resolve_right (by simp [e])
  obtain ⟨c, i, _ | _ | y, hd⟩ := f <;> simp_all [Frame.Kept]
theorem kept_none {f : Frame S} (e : f.heard = none) (k : f.Kept) : f.step = some none := by
  obtain ⟨c, i, _ | _ | y, hd⟩ := f <;> simp_all [Frame.Kept]
/-- A pass of obedient cheaters, where the rule allows the requests of the round. -/
theorem obeys_fold' {g : (x : O) → RO x} {past} {ask : τ.Card → Option (Input S)} (free : ∀ d, ∀ x ∈ ask d, ∀ w i, M.allows w i x.1 x.2) (l : List τ.Card) (nd : l.Nodup) (z : Stage S) (bad : ∀ i, z.held i = none ↔ ¬ z.game.log.Corrupt i)
    (fits : ∀ d ∈ l, ∀ x ∈ ask d, K.link x.1 = s ∧ z.mail d = some (x, none) ∧
      ∀ i, S.card z.game.log.pub i = d → x.2.isLeft → ∀ t, ¬ z.game.log.Started i x.1 t) {y}
    (h : y ∈ (guarded g K s M past (l.foldlM (obeyAt z.game.log.pub ask) (z.said, z.held)) z.mail z.game).support) :
    Obeys g ask l z ⟨y.1.1.1, y.1.1.2, y.1.2, y.2⟩ := by
  induction l generalizing z with
  | nil => rw [List.foldlM_nil, guarded_pure] at h; subst h; exact .nil _
  | cons d l ih =>
    rw [List.foldlM_cons, guarded_bind] at h
    obtain ⟨a, ha, h⟩ := h
    have nd' := (List.nodup_cons.1 nd).2
    have out : ∀ e ∈ l, e ≠ d := fun e he q => (List.nodup_cons.1 nd).1 (q ▸ he)
    unfold obeyAt at ha
    split_ifs at ha with hc
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hc.1
      have hm : machine S z.game.log.pub d = some hc.2.choose := dif_pos hc.2
      have hd := hc.2.choose_spec
      have ex : (ask d).get hc.1 = x := by simp [hx]
      obtain ⟨f₁, f₂, f₃⟩ := fits d List.mem_cons_self x hx
      dsimp only at ha
      rw [ex] at ha
      generalize hc.2.choose = i at *
      cases hq : z.held i with
      | none =>
        rw [hq, guarded_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        obtain ⟨o, eb, st⟩ := guarded_carry f₁ (hd ▸ f₂) ((bad i).1 hq) (free d x hx _ _) (f₃ i hd) hb
        rw [eb, hd] at h
        refine .honest hx hm hq st (ih nd' ⟨_, _, _, _⟩ (fun j => ?_) (fun e he x' hx' => ?_) (by rw [st.pub]; exact h))
        · rw [bad j]; simp only [Log.Corrupt, st.events, List.mem_cons, reduceCtorEq, false_or]
        · obtain ⟨a₁, a₂, a₃⟩ := fits e (List.mem_cons_of_mem _ he) x' hx'
          refine ⟨a₁, by simpa only [update_of_ne (out e he)] using a₂, fun j hj hl t ⟨o', n', q⟩ => ?_⟩
          dsimp only at hj q
          rw [st.pub] at hj; rw [st.events] at q
          rcases List.mem_cons.1 q with q | q
          · obtain rfl : j = i := by injection q
            exact out e he (hj.symm.trans hd)
          · exact a₃ j hj hl t ⟨o', n', q⟩
      | some q =>
        have hi : z.game.log.Corrupt i := not_not.1 fun n => by rw [(bad i).2 n] at hq; cases hq
        rw [hq] at ha
        dsimp only at ha
        rw [guarded_bind] at ha
        obtain ⟨b, hb, ha⟩ := ha
        obtain ⟨k, hk, rfl⟩ := (guarded_sample _ _ _).1 hb
        rw [guarded_bind] at ha
        obtain ⟨b, hb, ha⟩ := ha
        obtain ⟨⟨⟨o, q'⟩, sh⟩, hr, rfl⟩ := guarded_obey _ _ _ hi hb
        rw [guarded_pure] at ha
        subst ha
        refine .corrupt hx hm hq hk hr (ih nd' ⟨_, _, _, _⟩ (fun j => ?_) (fun e he => fits e (List.mem_cons_of_mem _ he)) h)
        by_cases e : j = i
        · subst e; simp [hi]
        · simpa only [update_of_ne e] using bad j
    · rw [guarded_pure] at ha
      subst ha
      refine .skip ?_ (ih nd' z bad (fun e he => fits e (List.mem_cons_of_mem _ he)) h)
      by_cases e : (ask d).isSome
      · exact .inr (dif_neg fun q => hc ⟨e, q⟩)
      · exact .inl (by simpa using e)
end Prober
end
namespace Prober
variable {X Y : Type} [AddCommMonoid X] {g : X → Y} {p : PMF (Fin 3 → X)} {C : Finset (Fin 3)} {x : Fin 3 → X} {s : ℕ}
  {ruled : Prop} {M : Model (sums g p)}
/-- Corruption is static, and the rule is that of the relay if `ruled` holds. -/
def Rule (ruled : Prop) (M : Model (sums g p)) : Prop :=
  (∀ w i, ¬ M.corruptible w i) ∧ ∀ w i run x, M.allows w i run x ↔ (ruled → (relay g p).allows w i run x)
theorem onRelay : Rule True (relay g p) := ⟨fun _ _ => id, fun _ _ _ _ => ⟨fun h _ => h, fun h => h trivial⟩⟩
theorem onPlain : Rule False (plain g p) := ⟨fun _ _ => id, fun _ _ _ _ => ⟨fun _ => False.elim, fun _ => trivial⟩⟩
def J (C : Finset (Fin 3)) (x : Fin 3 → X) (c : Config (sums g p)) : Prop :=
  c.state = x ∧ c.log.pub = g (∑ i, x i) ∧ ∀ i, c.log.Corrupt i ↔ i ∈ C
theorem J.clean {c : Config (sums g p)} (h : J C x c) (d) : c.log.Clean d ↔ d ∉ C :=
  ⟨fun a k => a.2 ⟨d, rfl, (h.2.2 d).2 k⟩, fun k => ⟨⟨d, rfl, trivial⟩, fun ⟨i, e, a⟩ => k (by cases e; exact (h.2.2 _).1 a)⟩⟩
theorem steps_out {c c' : Config (sums g p)} {i run v y} (h : Steps (fun _ => ()) c i run v y c') :
    y.1 = said v (c.state i) ∧ c'.state = c.state := by
  obtain ⟨-, -, k, -, st, z, hz, rfl⟩ := h
  have : ((y, st), z) = (((said v (c.state i), []), c.state i), c.shared) := by simpa [Prog.serve] using hz
  cases this; exact ⟨rfl, by simp⟩
theorem J.moves {a b : Mail (sums g p) × Config (sums g p)} (h : J C x a.2)
    (R : Rule ruled M) (m : Moves (fun _ => ()) (prober g p) s M a b) : J C x b.2 := by
  cases m with
  | foreign _ _ st | carry _ _ _ st | replay _ _ _ st =>
    exact ⟨(steps_out st).2.trans h.1, st.pub.trans h.2.1, fun i => by rw [← h.2.2]; simp [Log.Corrupt, st.events]⟩
  | corrupt k => exact (R.1 _ _ k).elim
  | refused | ideal => exact h
/-- What the game answers at a machine that is not corrupt. -/
def Good (ruled : Prop) (C : Finset (Fin 3)) (x : Fin 3 → X) (ns : Prop) (d : Fin 3) (v : Command (types X Y) ⊕ Option (Fin 3)) : Taken (sums g p) → Prop
  | none => True
  | some none => d ∉ C → ¬ ns → ruled ∧ ∃ j, v = .inr (some j) ∧ j ∉ C
  | some (some y) => y.1 = said v (x d) ∧ ∀ j, v = .inr (some j) → ruled → j ∈ C
theorem one_round (R : Rule ruled M) {t l run} {v : Fin 3 → Command (types X Y) ⊕ Option (Fin 3)} {z : Place (sums g p)} {u c sd} {ns : Fin 3 → Prop}
    (set : Settled (prober g p) s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2) (hJ : J C x z.2.2) (all : t.parties = univ)
    (fit : ∀ d, (prober g p).Fits s t (z.2.1.flatten ++ l.flatMap (·.frames)) d (run, v d)) (nt : ∀ d, v d ≠ .inr none)
    (st : ∀ d ∉ C, ¬ ns d → (v d).isRight → ∃ y, z.2.2.log.Started d run y)
    (pl : Plays (fun _ => ()) (prober g p) s M (opened (prober g p) s t l (fun d => some (run, v d)) z.2.1 z.1, z.2.2) (u, c)) :
    J C x c ∧ ∃ y : Fin 3 → Taken (sums g p), (∀ d, Good ruled C x (ns d) d (v d) (y d)) ∧
      heard (prober g p) s t l (fun d => some (run, v d)) z.2.1 u sd = sd ∧
      ∀ f, f ∈ framesOf (prober g p) s t l (fun d => some (run, v d)) z.2.1 u sd ↔ ∃ d, f = ⟨d, (run, v d), y d, sd d⟩ := by
  have sn : ∀ d, sent (prober g p) s t l (fun d => some (run, v d)) z.2.1 d = some (run, v d) := fun d => sent_some.2 ⟨rfl, fit d⟩
  have key := Plays.keeps (I := fun a => Tidy (prober g p) s (z.2.1.flatten ++ l.flatMap (·.frames)) a.1 a.2 ∧ J C x a.2 ∧
      (∀ d ∉ C, ¬ ns d → (v d).isRight → ∃ y, a.2.log.Started d run y) ∧ ∀ d, ∃ y, a.1 d = some ((run, v d), y) ∧ Good ruled C x (ns d) d (v d) y)
    (fun a b ⟨h1, h2, h3, h4⟩ m => ⟨h1.moves m, h2.moves R m,
      fun d a e b => (h3 d a e b).imp fun _ ⟨o, n, k⟩ => ⟨o, n, m.suffix.subset k⟩, fun d => ?_⟩) pl
    ⟨set.opened, hJ, st, fun d => ⟨none, opened_sent (sn d), trivial⟩⟩
  · obtain ⟨-, h2, -, h4⟩ := key
    choose y hy using h4
    refine ⟨h2, y, fun d => (hy d).2, funext fun d => by simp [heard, due_sent (sn d), show u d = _ from (hy d).1], fun f => ?_⟩
    rw [mem_framesOf, due_sent (sn _), show u f.card = _ from (hy _).1]
    constructor
    · rintro ⟨-, a, b⟩; obtain ⟨d, i, st, hd⟩ := f; dsimp only at a b; cases a; cases b; exact ⟨d, rfl⟩
    · rintro ⟨d, rfl⟩; exact ⟨by simp [all], rfl, rfl⟩
  · cases m with
    | @carry u e i run' v' y e' _ hu al st =>
      by_cases k : d = i
      · subst k
        obtain ⟨y', a, -⟩ := h4 d
        have := hu.symm.trans a; cases this
        refine ⟨some (some y), by simp, (steps_out st).1.trans (by rw [h2.1]), fun j ej o => ?_⟩
        have := (((R.2 _ _ _ _).1 al o).2 _ ej).2
        simp [wire, Wire.sent, h2.clean] at this
        refine this.resolve_left fun ⟨ev, _, k⟩ => ?_
        cases ev <;> simp at k
      · exact (h4 d).imp fun _ a => ⟨by dsimp only at a ⊢; rw [upd_ne k]; exact a.1, a.2⟩
    | @refused u e i run' v' hl hu no =>
      by_cases k : d = i
      · subst k
        obtain ⟨y', a, -⟩ := h4 d
        have := hu.symm.trans a; cases this
        refine ⟨some none, by simp, fun nc nn => by_contra fun k => no ⟨fun q => nc ((h2.2.2 _).1 q),
          (R.2 _ _ _ _).2 fun o => ⟨trivial, fun y ey => ?_⟩, fun il y hs => ?_⟩⟩
        · refine ⟨h3 d nc nn (by simp [ey]), ?_⟩
          cases y with
          | none => exact absurd ey (nt d)
          | some j =>
            rw [if_neg (by simp [wire])]
            exact .inr fun c hc cl => k ⟨o, j, ey, by cases hc; exact (h2.clean _).1 cl⟩
        · rcases h1.started d run y hl hs with ⟨f, hf, a, b⟩ | ⟨_, a⟩
          · obtain ⟨y', ey⟩ := Sum.isLeft_iff.1 il
            have := ((fit d).2.2 y' ey).2 f hf a (by rw [b]); rw [b] at this; cases this
          · have := hu.symm.trans a; simp at this
      · exact (h4 d).imp fun _ a => ⟨by dsimp only at a ⊢; rw [upd_ne k]; exact a.1, a.2⟩
    | _ => exact h4 d
def Inv (C : Finset (Fin 3)) (s n : ℕ) (u : Mail (sums g p)) (l : List (Record (sums g p))) (c : Config (sums g p)) : Prop :=
  Settled (prober g p) s (l.flatMap (·.frames)) u c ∧ (∃ x, J C x c) ∧ (∀ f ∈ l.flatMap (·.frames), f.input.1.unpair.2 < n) ∧
    ∀ q ∈ l, q.verdict.key = none
/-- Each finding stands at one name, and a due task that ends with no finding is a preparation or has its signature. -/
def Fine (s : ℕ) (w : Log (sums g p)) (r : Record (sums g p)) (l : List (Record (sums g p))) : Prop :=
  r.task.Safe (relay g p) w → Authentic w (r :: l) → (∀ f ∈ r.verdict.found, (prober g p).Stands s w r l 1 f) ∧
    ((prober g p).Due w.pub r.task → r.task.Has {} (fun _ => True) → r.verdict.found = [] →
      (∃ h P, r.task = .prepare h P) ∨ ∃ h P v, r.task = .sign h P () ∧ r.verdict.sig = some v ∧ g v = h.key)
omit [AddCommMonoid X] in
theorem mem_naming {P b} {f : Finding (types X Y)} : f ∈ naming P b ↔ ∃ c ∈ P, f = ⟨{c}, b⟩ := by simp [naming, eq_comm]
omit [AddCommMonoid X] in
theorem naming_nil {P b} : naming (X := X) (Y := Y) P b = [] ↔ P = ∅ := by simp [naming]
theorem stands {w r l c b} (hc : c ∈ r.task.parties) (h : w.Clean c → b = true ∧ (¬ (prober g p).Able s w r l c ∨ r.Missed c)) :
    (prober g p).Stands s w r l 1 ⟨{c}, b⟩ := ⟨by simpa using hc, by simp, c, by simp, by
  by_cases k : w.Clean c; exacts [.inr ⟨(h k).1, fun q => (h k).2.elim (· q.1) fun m => q.2 (.inl m)⟩, .inl k]⟩
theorem third {w : Log (sums g p)} {r l run q} {a b e : Fin 3 → Option X} {ya yb ye : Fin 3 → Taken (sums g p)}
    (cl : ∀ d, w.Clean d ↔ d ∉ C) (all : r.task.parties = univ) (au : Authentic w (r :: l)) (o : ∀ i ∈ C, ∀ j ∈ C, i = j)
    (Ga : ∀ d, Good True C x False d (.inl (.sign q)) (ya d))
    (Gb : ∀ d, Good True C x (¬ ∃ y, ya d = some (some y)) d (.inr (some (d + 1))) (yb d))
    (Ge : ∀ d, Good True C x (¬ ∃ y, ya d = some (some y)) d (.inr (some (d + 2))) (ye d))
    (Fa : ∀ d, (⟨d, (run, .inl (.sign q)), ya d, a d⟩ : Frame (sums g p)) ∈ r.frames)
    (Fb : ∀ d, (⟨d, (run, .inr (some (d + 1))), yb d, b d⟩ : Frame (sums g p)) ∈ r.frames)
    (Fe : ∀ d, (⟨d, (run, .inr (some (d + 2))), ye d, e d⟩ : Frame (sums g p)) ∈ r.frames)
    (h3 : ¬ ∃ c, a c = none) (h4 : ¬ g (∑ c, (a c).getD 0) = g (∑ i, x i)) :
    let F := naming {j | b (j + 2) ≠ none ∧ e (j + 1) ≠ none} false ++ naming {c | b c = none ∧ e c = none} true
    (∀ f ∈ F, (prober g p).Stands s w r l 1 f) ∧ F ≠ [] := by
  have ka : ∀ d ∉ C, ∃ y, ya d = some (some y) ∧ a d = some y.1 := fun d k => by
    obtain ⟨v, ev⟩ := Option.ne_none_iff_exists'.1 fun q => h3 ⟨d, q⟩
    obtain ⟨y, q, rfl⟩ := kept_some au (Fa d) ((cl d).2 k) ev
    exact ⟨y, q, ev⟩
  obtain ⟨j, hj⟩ : ∃ j, j ∈ C := by_contra fun k => h4 (by
    congr 1; refine Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨y, q, q'⟩ := ka d fun z => k ⟨d, z⟩
    have G := Ga d; rw [q] at G; simp [q', G.1, said])
  have yes : ∀ (i : Fin 3) (y : Fin 3 → Taken (sums g p)) (b : Fin 3 → Option X),
      (∀ d, Good True C x (¬ ∃ y, ya d = some (some y)) d (.inr (some (d + i))) (y d)) →
      (∀ d, (⟨d, (run, .inr (some (d + i))), y d, b d⟩ : Frame (sums g p)) ∈ r.frames) →
      ∀ d ∉ C, (b d ≠ none → d + i ∈ C) ∧ (b d = none → d + i ∈ C → r.Missed d) := fun i y b G F d k =>
    ⟨fun q => by
      obtain ⟨v, ev⟩ := Option.ne_none_iff_exists'.1 q
      obtain ⟨y', q, -⟩ := kept_some au (F d) ((cl d).2 k) ev
      have G := G d; rw [show y d = _ from q] at G; exact G.2 _ rfl trivial,
    fun q z => ⟨_, F d, rfl, fun kp => by
      have G := G d
      rw [show y d = _ from kept_none q kp] at G
      obtain ⟨-, _, ⟨⟩, q⟩ := G k (not_not.2 ((ka d k).imp fun _ => And.left)); exact q z⟩⟩
  have y1 := yes 1 yb b Gb Fb
  have y2 := yes 2 ye e Ge Fe
  have mem : ∀ d, d ∈ C ↔ d = j := fun d => ⟨fun k => o d k j hj, fun k => k ▸ hj⟩
  simp only [mem] at y1 y2
  refine ⟨fun f hf => ?_, fun q => ?_⟩
  · rcases List.mem_append.1 hf with hf | hf <;> obtain ⟨d, hd, rfl⟩ := mem_naming.1 hf <;>
      refine stands (by simp [all]) fun c => ?_ <;> replace c := (cl d).1 c <;> rw [mem] at c <;>
      replace hd := (Finset.mem_filter.1 hd).2
    · by_cases k : d + 2 = j
      · exact absurd ((y2 (d + 1) (by omega)).1 hd.2) (by omega)
      · exact absurd ((y1 (d + 2) k).1 hd.1) (by omega)
    · refine ⟨rfl, .inr ?_⟩
      by_cases k : d + 1 = j
      · exact (y1 d c).2 hd.1 k
      · exact (y2 d c).2 hd.2 (by omega)
  · simp only [List.append_eq_nil_iff, naming_nil, Finset.filter_eq_empty_iff, Finset.mem_univ, true_imp_iff, not_and, not_not] at q
    by_cases k : b (j + 2) = none
    · exact absurd ((y2 (j + 2) (by omega)).1 (q.2 k)) (by omega)
    · exact absurd ((y1 (j + 1) (by omega)).1 fun z => q.2 z (q.1 k)) (by omega)
theorem session {n u l c} (t) (h : Inv C s n u l c) : Leads (fun _ => ()) (prober g p) s (relay g p) t l
    ((prober g p).lead c.log.pub s t n) (u, [], c) fun v z => Inv C s v.2 z.1 (closing t l v.1 z) z.2.2 ∧
      Fine s z.2.2.log ⟨t, z.2.1, v.1⟩ l := by
  obtain ⟨set, ⟨x, hJ⟩, lt, nk⟩ := h
  have still : ∀ v : Verdict (types X Y), v.key = none → Inv C s n u (closing t l v (u, [], c)) c := fun v e =>
    ⟨set, ⟨x, hJ⟩, lt, by simpa [e] using nk⟩
  cases t with
  | sign h P m =>
    dsimp only
    split_ifs with h1 h2
    · refine ⟨still _ rfl, fun safe _ => ⟨fun f hf => ?_, fun _ has e => ?_⟩⟩
      · obtain ⟨d, hd, rfl⟩ := mem_naming.1 hf
        exact stands (by simpa [Task.parties, Task.old, Task.new] using hd) fun _ =>
          ⟨rfl, .inl fun a => h1 ((holds_given_iff nk).1 (a.2.1 (h, P) rfl hd))⟩
      · have a := has.1 (h, P) rfl
        have b := (safe.2.2 (h, P) rfl).1.1
        simp [naming_nil.1 e] at a; simp [a] at b
    · refine ⟨still _ rfl, fun _ _ => ⟨by simp, fun _ has _ => absurd ?_ h2⟩⟩
      have a := has.1 (h, P) rfl
      simp [not_not.1 h1, holding] at a
      exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using a))
    obtain rfl := not_not.1 h1; obtain rfl := not_not.1 h2
    have all : (Task.sign (holding (X := X) c.log.pub) univ m).parties = univ := by simp [Task.parties, Task.old, Task.new]
    have msg : ∀ past d j, (prober g p).Fits s (.sign (holding c.log.pub) univ m) past d (Nat.pair s n, .inr j) :=
      fun _ _ _ => ⟨by simp [all], by simp, by simp⟩
    have fin : ∀ (z : Place (sums g p)) (v : Verdict (types X Y)), v.key = none → J C x z.2.2 →
        Settled (prober g p) s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2 → (∀ f ∈ z.2.1.flatten, f.input.1 = Nat.pair s n) →
        Inv C s (n + 1) z.1 (closing (.sign (holding c.log.pub) univ m) l v z) z.2.2 := fun z v e a b k =>
      ⟨b, ⟨x, a⟩, fun f hf => (List.mem_append.1 hf).elim (fun q => by simp [k f q]) fun q => (lt f q).trans (by omega),
        by simpa [e] using nk⟩
    intro u₁ c₁ a pl₁
    obtain ⟨J₁, ya, Ga, ea, Fa⟩ := one_round onRelay (sd := a) (z := (u, [], c)) (ns := fun _ => False) (v := fun _ => .inl (.sign ⟨holding c.log.pub, univ, (), ()⟩)) set hJ all
      (fun d => ⟨by simp [all], by simp, by
        rintro _ ⟨⟩; exact ⟨⟨rfl, rfl, subset_rfl⟩, fun f hf _ e => absurd (lt f hf) (by simp [show f.input.1 = _ from e])⟩⟩)
      (by simp) (by simp) pl₁
    have S₁ := Settled.round (said := a) (z := (u, [], c)) set pl₁
    rw [ea]; beta_reduce
    have one : ∀ {w : Log (sums g p)}, (∀ d, w.Clean d ↔ d ∉ C) → (relay g p).Fitting w (holding (X := X) c.log.pub).com → ∀ i ∈ C, ∀ j ∈ C, i = j :=
      fun cl fit => Finset.card_le_one.1 ((Finset.card_le_card fun i hi => by simp [holding, cl, hi]).trans fit.2)
    split_ifs with h3 h4
    · refine ⟨fin _ _ rfl J₁ S₁ (by simp [after, Fa]), fun _ _ => ⟨fun f hf => ?_, fun _ _ e => ?_⟩⟩
      · obtain ⟨d, hd, rfl⟩ := mem_naming.1 hf
        refine stands (by simp [all]) fun cl => ⟨rfl, .inr ⟨_, by simp [Record.frames, after, Fa]; exact ⟨d, rfl⟩, rfl, fun k => ?_⟩⟩
        have G := Ga d
        rw [show ya d = _ from kept_none (Finset.mem_filter.1 hd).2 k] at G; simpa using G ((J₁.clean d).1 cl)
      · obtain ⟨d, hd⟩ := h3; exact absurd (naming_nil.1 e ▸ Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩ : d ∈ (∅ : Finset (Fin 3))) (by simp)
    · exact ⟨fin _ _ rfl J₁ S₁ (by simp [after, Fa]), fun _ _ => ⟨by simp, fun _ _ _ => .inr ⟨_, _, _, rfl, rfl, h4⟩⟩⟩
    have st₁ : ∀ d, ¬ (¬ ∃ y, ya d = some (some y)) → ∃ y, c₁.log.Started d (Nat.pair s n) y := fun d k => by
      obtain ⟨y, e⟩ := not_not.1 k
      obtain ⟨i, ei, q⟩ := S₁.1.frames _ (List.mem_append_left _ (List.mem_append_left _ ((Fa _).2 ⟨d, rfl⟩))) y e
      cases ei; exact ⟨_, _, _, q⟩
    intro u₂ c₂ b pl₂
    obtain ⟨J₂, yb, Gb, eb, Fb⟩ := one_round onRelay (sd := b) (v := fun c => .inr (some (c + 1))) (ns := fun d => ¬ ∃ y, ya d = some (some y))
      S₁ J₁ all (fun _ => msg _ _ _) (by simp) (fun d _ k _ => st₁ d k) pl₂
    have S₂ := Settled.round (said := b) S₁ pl₂
    rw [eb]; intro u₃ c₃ e pl₃
    obtain ⟨J₃, ye, Ge, ee, Fe⟩ := one_round onRelay (sd := e) (v := fun c => .inr (some (c + 2))) (ns := fun d => ¬ ∃ y, ya d = some (some y))
      S₂ J₂ all (fun _ => msg _ _ _) (by simp) (fun d _ k _ => (st₁ d k).imp fun _ ⟨o, n, q⟩ => ⟨o, n, pl₂.suffix.subset q⟩) pl₃
    have S₃ := Settled.round (said := e) S₂ pl₃
    rw [ee]
    refine ⟨fin _ _ rfl J₃ S₃ ?_, fun safe au => ?_⟩
    · intro f hf
      rcases List.mem_append.1 hf with k | k; · obtain ⟨_, rfl⟩ := (Fe _).1 k; rfl
      rcases List.mem_append.1 k with k | k; · obtain ⟨_, rfl⟩ := (Fb _).1 k; rfl
      rcases List.mem_append.1 k with k | k; · obtain ⟨_, rfl⟩ := (Fa _).1 k; rfl
      cases k
    have := third (s := s) J₃.clean all au (one J₃.clean (safe.2.2 (_, univ) rfl).1) Ga Gb Ge
      (fun d => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((Fa _).2 ⟨d, rfl⟩))))
      (fun d => List.mem_append_right _ (List.mem_append_left _ ((Fb _).2 ⟨d, rfl⟩)))
      (fun d => List.mem_append_left _ ((Fe _).2 ⟨d, rfl⟩)) h3 (hJ.2.1 ▸ h4)
    exact ⟨this.1, fun _ _ q => absurd q this.2⟩
  | prepare => exact ⟨still _ rfl, fun _ _ => ⟨by simp, fun _ _ _ => .inl ⟨_, _, rfl⟩⟩⟩
  | _ => exact ⟨still _ rfl, fun _ _ => ⟨by simp, fun d => d.2.2.elim⟩⟩
/-- On the library's relay, a scheme with no check of shares has local blame at one name, with error 0. -/
theorem prober_blames (B : Cheaters (sums g p)) (C n) : let K := prober g p; let M := relay g p
    K.adv B M .closed C n (K.framed M 1) = 0 ∧ K.adv B M .closed C n (K.unexplained M {} 1) = 0 := by
  intro K M
  have Z : ∀ P : ℕ → Log (sums g p) → Record (sums g p) → List (Record (sums g p)) → Prop → Prop,
      (∀ w r l, Fine B.name w r l → r.task.Safe M w → Authentic w (r :: l) →
        ∀ d ∈ (fixed (fun _ => ()) (K.done B.name M w r l)).support, ¬ P B.name w r l d) →
      K.adv B M .closed C n (fun s => K.goal s M fun w r l d => pure (P s w r l d)) = 0 := fun P hP => by
    refine le_antisymm (adv_le B C n (fun s w r l d => pure (P s w r l d)) (ε := 0) (by simp) (Inv C B.name) (fun r hr => ?_)
      (fun m l a b h mv => ⟨h.1.moves mv, h.2.1.imp fun _ j => j.moves onRelay mv, h.2.2⟩) (fun m u l c t h => (session t h).mono fun _ _ k => k.1)
      fun m u l c t h => ((session t h).mono fun v z k => (goal_zero fun safe au d hd b hb => ?_).le).value_le) ENNReal.toReal_nonneg
    · obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain rfl : r = (g (∑ i, x i), x, ()) := by simpa using hx
      exact ⟨Settled.start C _, ⟨x, rfl, rfl, fun i => by simp [Log.Corrupt]⟩, by simp, by simp⟩
    · obtain rfl : b = _ := by simpa using hb
      exact hP _ _ _ k.2 safe (au trivial) d hd
  refine ⟨Z _ fun w r l f safe au _ _ ⟨x, a, b⟩ => b ((f safe au).1 x a), Z _ fun w r l f safe au d hd ⟨due, has, nd, no⟩ => nd ?_⟩
  have e : r.verdict.found = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => no x hx ((f safe au).1 x hx)
  rcases (f safe au).2 due has e with ⟨h, P, t⟩ | ⟨h, P, v, t, sg, ok⟩
  · simp only [Coordinator.done, t] at hd; obtain rfl : d = True := by simpa using hd
    trivial
  · simp only [Coordinator.done, t, sg, Option.elim] at hd; obtain rfl : d = (g v = h.key) := by simpa using hd
    exact ok
theorem obeys_sums {ask v} {L : List (types X Y).Card} {z z' : Stage (sums g p)} (h : Obeys (fun _ => ()) ask L z z') (nd : L.Nodup)
    (ha : ∀ d, ask d = some v) (a : z.game.state = x) (b : ∀ i q, z.held i = some q → q = x i) :
    ∀ d ∈ L, z'.said d = some (said v.2 (x d)) := by
  have mc : ∀ {pub d i}, machine (sums g p) pub d = some i → i = d := fun h => machine_card h
  induction h with
  | nil => simp
  | @skip d l z z' hs =>
    rcases hs with q | q
    · simp [ha] at q
    · rw [machine_of_sole (w := z.game.log) (i := d) fun _ => Iff.rfl] at q; cases q
  | @honest d l z z' v' i y c hx hm _ st o ih =>
    obtain rfl := mc hm; obtain rfl : v = v' := Option.some.inj ((ha _).symm.trans hx)
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rw [(o.other (List.nodup_cons.1 nd).1).1]; simp [(steps_out st).1, a]
    · exact ih (List.nodup_cons.1 nd).2 ((steps_out st).2.trans a) b e he
  | @corrupt d l z z' v' i q k y q' sh hx hm hq _ hr o ih =>
    obtain rfl := mc hm; obtain rfl : v = v' := Option.some.inj ((ha _).symm.trans hx)
    have : ((y, q'), sh) = (((said v.2 q, []), q), z.game.shared) := by simpa [Prog.serve] using hr
    cases this; obtain rfl := b _ _ hq
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rw [(o.other (List.nodup_cons.1 nd).1).1]; simp
    · refine ih (List.nodup_cons.1 nd).2 a (fun j q k => ?_) e he
      by_cases ej : j = i
      · subst ej; simpa [eq_comm] using k
      · exact b j q (by simpa only [upd_ne ej] using k)
def Start (C : Finset (Fin 3)) (s : ℕ) : ℕ → ℕ → Y × (Fin 3 → Option X) × List (Fin 3) → Mail (sums g p) → List (Record (sums g p)) →
    Config (sums g p) → Prop
  | 0, _, _, _, l, c => Sure (fun _ => ()) ((prober g p).served (relay g p) {} s l c)
  | k + 1, m, b, u, l, c => k = 0 ∧ m = 0 ∧ u = (fun _ => none) ∧ l = [] ∧ ∃ x held, c = start C (g (∑ i, x i), x, ()) ∧
      b = (g (∑ i, x i), held, []) ∧ ∀ i, held i = if i ∈ C then some (x i) else none
/-- It is served beside each corrupt set that the model bears. -/
theorem prober_served (hC : #C ≤ 1) (s) : (prober g p).adv (obedient s fun pub _ => .sign (holding pub) univ ()) (relay g p) (.fixed fun _ => ()) C 1
    ((prober g p).served (relay g p) {}) = 1 := by
  refine adv_eq_one (g := fun _ => ()) (K := prober g p) (M := relay g p) (obedient s fun pub _ => .sign (holding pub) univ ()) C 1
    ((prober g p).served (relay g p) {}) (Start C s) (fun r hr => ?_) ?_ (fun _ _ _ _ _ h => h)
  · obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl : r = (g (∑ i, x i), x, ()) := by simpa using hx
    exact ⟨rfl, rfl, rfl, rfl, x, _, rfl, rfl, fun i => by by_cases k : i ∈ C <;> simp [k]⟩
  rintro _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, x, held, rfl, rfl, hh⟩ y hy
  obtain rfl := (guarded_pure _ _ _).1 hy
  have hJ : J C x (start (S := sums g p) C (g (∑ i, x i), x, ())) := ⟨rfl, rfl, fun i => by simp [Log.Corrupt]⟩
  have all : (Task.sign (holding (X := X) (g (∑ i, x i))) univ ()).parties = univ := by simp [Task.parties, Task.old, Task.new]
  have fit : ∀ d, (prober g p).Fits s (.sign (holding (g (∑ i, x i))) univ ()) ([].flatten ++ [].flatMap Record.frames) d
      (Nat.pair s 0, .inl (.sign ⟨holding (g (∑ i, x i)), univ, (), ()⟩)) :=
    fun d => ⟨by simp [all], by simp, by rintro _ ⟨⟩; exact ⟨⟨rfl, rfl, subset_rfl⟩, by simp⟩⟩
  dsimp only; rw [if_neg (by simp), if_neg (by simp)]
  intro y hy
  obtain ⟨J₁, ya, Ga, ea, Fa⟩ := one_round onRelay (sd := y.1.1.1) (z := (fun _ => none, [], start C (g (∑ i, x i), x, ()))) (ns := fun _ => False)
    (v := fun _ => .inl (.sign ⟨holding (g (∑ i, x i)), univ, (), ()⟩)) (s := s) (l := []) (by exact Settled.start (K := prober g p) (s := s) C _) hJ all fit (by simp) (by simp)
    (plays_of_guarded _ _ _ y hy)
  obtain ⟨a, ha, rfl⟩ := (guarded_map _ _ _ _).1 hy
  have sn := fun d => (sent_some (ask := fun _ => some _) (l := []) (rs := [])).2 ⟨rfl, fit d⟩
  have ob := obeys_fold' (M := relay g p) (fun d v hv w i => by cases (sn d).symm.trans hv; exact ⟨trivial, by simp⟩) _ (Finset.nodup_toList _)
    ⟨_, _, _, start C (g (∑ i, x i), x, ())⟩ (fun i => by simp [hJ.2.2, hh]) (fun d _ v hv => by
      cases (sn d).symm.trans hv; exact ⟨by simp [obedient], opened_sent (sn d), by simp [Log.Started]⟩) ha
  have sd := fun d => obeys_sums (x := x) ob (Finset.nodup_toList _) sn rfl (by intro i q; dsimp only; rw [hh]; split_ifs <;> simp [eq_comm]) d (by simp [all])
  have nr : ∀ i run h c a', ¬ a.2.log.Started i run (.reshare h c a') := fun i run h c a' ⟨o, n, k⟩ => by
    rcases ob.events _ k with q | ⟨d, _, v, hv, _, _, _, _, q⟩
    · simp at q
    · cases (sn d).symm.trans hv; cases q
  dsimp only at ea sd J₁ Fa ⊢
  erw [ea]; rw [if_neg (by simp [sd]), if_pos (by simp [sd, said])]
  have few : ∀ (P : Fin 3 → Prop) (i : DecidablePred P), (∀ d, P d → d ∈ C) → #(@filter _ P i univ) < 3 ∧ #(@filter _ P i univ) ≤ 1 :=
    fun P i k => by have := (card_le_of (s := univ) (i := i) C fun d _ => k d).trans hC; omega
  refine goal_sure ⟨fun _ _ e => e, by simp [Task.new], ?_⟩ (fun _ f hf cl => .inl ?_) fun d hd b hb => ?_
  · rintro _ ⟨⟩
    refine ⟨few _ _ fun d k => by simpa [after, J₁.clean] using k, ⟨holding (g (∑ i, x i)), rfl, .inl (congrArg holding J₁.2.1.symm), fun h hr => ?_⟩,
      fun i run h c a k => absurd k (nr _ _ _ _ _)⟩
    cases hr with
    | first => exact few _ _ fun d k => by_contra fun q => k ⟨⟨d, rfl, trivial⟩, fun ⟨i, e, z, _⟩ => q (by cases e; exact (J₁.2.2 _).1 z)⟩
    | next _ a => obtain ⟨_, c, _, i, _, run, k⟩ := a; exact absurd k (nr _ _ _ _ _)
  · obtain ⟨d, rfl⟩ := (Fa f).1 (by simp [Record.frames, after] at hf; exact hf)
    obtain ⟨v, e, e'⟩ := ((ob.kept (Finset.nodup_toList _) (d := d) (by simp [all])).2 _ (sn d) d
      (machine_of_sole (w := a.2.log) fun _ => Iff.rfl)).2 (by simpa [hh] using (J₁.clean d).1 cl)
    have := (mem_framesOf.1 ((Fa _).2 ⟨d, rfl⟩)).2.1
    rw [due_sent (sn d)] at this; dsimp only at e e' this
    have q : ya d = some (some v) := by have := this.symm.trans e; simpa using this
    simp [Frame.Kept, q, e']
  · obtain rfl : d = (g (∑ c, (a.1.1.1 c).getD 0) = g (∑ i, x i)) := by simpa [Coordinator.done, holding] using hd
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb; subst hb
    refine ⟨fun _ _ _ x => x.elim, ⟨by rintro _ ⟨⟩; exact subset_rfl, by simp [Task.new], trivial⟩,
      ⟨by rintro _ ⟨⟩; simp [holding], nofun⟩, by simp [sd, said],
      ⟨_, _, rfl⟩, by simp, fun c _ => ⟨⟨c, rfl, trivial⟩, fun cl => ⟨cl, ?_, fun k => k.2⟩⟩⟩
    rintro _ ⟨⟩ _; exact congrArg holding J₁.2.1.symm
theorem bad_iff (pub : Y) (c : Fin 3) : Bad (sums g p) {0} pub c ↔ c = 0 := by simp [Bad, eq_comm]
/-- One round beside the party that lies. -/
theorem lying_round (R : Rule ruled M) {v : X} {pub run b} {q : Fin 3 → Command (types X Y) ⊕ Option (Fin 3)}
    {z : Place (sums g p)} (B : Between (prober g p) {0} task s (liar g p v) pub b z)
    (set : Settled (prober g p) s (z.2.1.flatten ++ [].flatMap Record.frames) z.1 z.2.2) (hJ : J {0} x z.2.2)
    (fit : ∀ d, (prober g p).Fits s (task pub) (z.2.1.flatten ++ [].flatMap Record.frames) d (run, q d)) (nt : ∀ d, q d ≠ .inr none)
    (st : ∀ d ≠ 0, (q d).isRight → ∃ y, z.2.2.log.Started d run y) {α} {k : (Fin 3 → Option X) → Prog (Act (sums g p)) Act.Reply α} {Q}
    (next : ∀ o b' z', Between (prober g p) {0} task s (liar g p v) pub b' z' →
      Settled (prober g p) s (z'.2.1.flatten ++ [].flatMap Record.frames) z'.1 z'.2.2 → J {0} x z'.2.2 →
      (∀ f ∈ z.2.1.flatten, f ∈ z'.2.1.flatten) → (∀ d r y, z.2.2.log.Started d r y → z'.2.2.log.Started d r y) →
      o 0 = some v → (∀ d : Fin 3, d ≠ 0 → ∃ y, let f : Frame (sums g p) := ⟨d, (run, q d), y, o d⟩
        f ∈ z'.2.1.flatten ∧ f.Kept ∧ Good ruled {0} x False d (q d) y) →
      Runs (fun _ => ()) (prober g p) M (task pub) [] (stubborn s task (liar g p v)) (k o) b' z' Q) :
    Runs (fun _ => ()) (prober g p) M (task pub) [] (stubborn s task (liar g p v))
      (.ask (.round fun d => some (run, q d)) k) b z Q := by
  intro y hy
  have B' := (B.round (fun _ _ e => e) (fun c _ => ⟨c, rfl⟩) hy).1
  have pl := plays_of_guarded _ _ _ y hy
  obtain ⟨J', ya, G, e, F⟩ := one_round R (s := s) (sd := y.1.1.1) (ns := fun _ => False) (l := []) set hJ (sign_parties ..) fit nt
    (fun d k _ => st d (by simpa using k)) pl
  have fm := fun d => List.mem_append_left z.2.1.flatten ((F _).2 ⟨d, rfl⟩)
  refine (congrArg (fun o => Runs (fun _ => ()) (prober g p) M (task pub) [] (stubborn s task (liar g p v)) (k o) y.1.1.2 _ Q) e).mpr
    (next _ _ _ B' (Settled.round set pl) J' (fun f hf => List.mem_append_right _ hf)
    (fun d r y ⟨o, n, k⟩ => ⟨o, n, pl.suffix.subset k⟩) ((B'.frames _ (fm 0)).1 _ (if_pos rfl))
    fun d n => ⟨ya d, fm d, ((B'.frames _ (fm d)).2 (if_neg n)).2 fun k => n ((bad_iff _ _).1 k), G d⟩)
/-- Beside one false share, the session runs all three rounds. With the rule a letter to party 1 is refused, and with no rule
party 1 is named. -/
theorem beside_liar (R : Rule ruled M) (tol : M.tolerates ⟨3, univ, 0⟩ {0}) {v : X}
    (hv : ∀ x ∈ p.support, g (v + x 1 + x 2) ≠ g (∑ i, x i)) (win : ℕ → Goal (sums g p) (List (Record (sums g p))))
    (h : ∀ r (c : Config (sums g p)), Ending (prober g p) M {0} task s (liar g p v) r c.log →
      (ruled → ∃ f ∈ r.frames, f.card = 1 ∧ f.step = some none) → (¬ ruled → (⟨{1}, false⟩ : Finding _) ∈ r.verdict.found) →
      Sure (fun _ => ()) (win s [r] c)) : once (prober g p) M {0} task s (liar g p v) (.fixed fun _ => ()) win = 1 := by
  have D : Driven (prober g p) M {0} task (liar g p v) := fun x => ⟨fun _ _ e => e,
    fun c o e => (bad_iff _ c).2 (by by_contra n; simp [liar, n] at e), ⟨3, univ, 0⟩, univ, .inr ⟨_, (), rfl, rfl, trivial⟩,
    subset_rfl, fun c _ => ⟨c, rfl⟩, by convert tol using 1; ext c; simp [Bad, eq_comm]⟩
  refine wins_from_start (g := fun _ => ()) D (fun _ u z =>
    (ruled → ∃ f ∈ z.2.1.flatten, f.card = 1 ∧ f.step = some none) ∧ (¬ ruled → (⟨{1}, false⟩ : Finding _) ∈ u.found))
    (fun pub b u c ⟨r, hr, ec⟩ eu B => ?_) win fun r u c e q => h r c e q.1 q.2
  obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain rfl : r = (g (∑ i, x i), x, ()) := by simpa using hr
  have hJ : J {0} x c := ec ▸ ⟨rfl, rfl, fun i => by simp [Log.Corrupt]⟩
  have set : Settled (prober g p) s ([].flatten ++ [].flatMap Record.frames) u c := ec ▸ eu ▸ Settled.start {0} _
  have ep : g (∑ i, x i) = pub := hJ.2.1.symm.trans B.pub_eq
  have all : (task (X := X) pub).parties = univ := sign_parties ..
  have msg : ∀ past d j, (prober g p).Fits s (task pub) past d (Nat.pair s 0, .inr j) :=
    fun _ _ _ => ⟨by simp [all], by simp, by simp⟩
  show Runs _ _ _ _ _ _ (if _ then _ else if _ then _ else _) _ _ _
  rw [if_neg (by simp), if_neg (by simp)]
  refine lying_round R (q := fun _ => .inl (.sign ⟨holding pub, univ, (), ()⟩)) (z := (u, [], c)) B set hJ
    (fun d => ⟨by simp [all], by simp, by rintro _ ⟨⟩; exact ⟨⟨rfl, rfl, subset_rfl⟩, by simp⟩⟩) (by simp) (by simp)
    fun a b₁ z₁ B₁ S₁ J₁ _ _ a₀ Fa => ?_
  have ad : ∀ d : Fin 3, d ≠ 0 → a d = some (x d) ∧ ∃ y, z₁.2.2.log.Started d (Nat.pair s 0) y := fun d n => by
    obtain ⟨_ | _ | y, hf, k, G⟩ := Fa d n
    · cases k
    · obtain ⟨-, _, q, -⟩ := G (by simpa using n) id; cases q
    · obtain ⟨i, ei, q⟩ := S₁.1.frames _ (List.mem_append_left _ hf) y rfl
      cases ei; exact ⟨(Option.some.inj k).symm.trans (congrArg some G.1), _, _, _, q⟩
  rw [if_neg (by
    rintro ⟨c, q⟩; by_cases n : c = 0
    · rw [n, a₀] at q; cases q
    · rw [(ad c n).1] at q; cases q), if_neg (by
    rw [Fin.sum_univ_three, a₀, (ad 1 (by decide)).1, (ad 2 (by decide)).1, ← ep]; exact hv x hx)]
  refine lying_round R (q := fun c => .inr (some (c + 1))) B₁ S₁ J₁ (fun _ => msg _ _ _) (by simp)
    (fun d k _ => (ad d k).2) fun b b₂ z₂ B₂ S₂ J₂ _ up b₀ Fb => ?_
  refine lying_round R (q := fun c => .inr (some (c + 2))) B₂ S₂ J₂ (fun _ => msg _ _ _) (by simp)
    (fun d k _ => (ad d k).2.imp fun _ => up _ _ _) fun e b₃ z₃ B₃ _ _ old _ _ Fe => ?_
  refine ⟨⟨fun o => ?_, fun no => List.mem_append_left _ (mem_naming.2 ⟨1, mem_filter.2 ⟨mem_univ _, ?_, fun q => ?_⟩, rfl⟩)⟩, B₃⟩
  · obtain ⟨_ | _ | y, hf, k, G⟩ := Fb 1 (by decide)
    · cases k
    · exact ⟨_, old _ hf, rfl, rfl⟩
    · exact absurd (G.2 _ rfl o) (by decide : (1 + 1 : Fin 3) ∉ ({0} : Finset (Fin 3)))
  · rw [show b (1 + 2) = _ from b₀]; nofun
  · obtain ⟨y, -, k, G⟩ := Fe 2 (by decide)
    rw [show y = _ from kept_none q k] at G
    exact no (G (by decide) id).1
end Prober
open Prober in
theorem proberIsRefused : ProberIsRefused := by
  refine ⟨fun X Y _ g p => ⟨fun _ => by simp [Wire.Faithful, wire], prober_blames, fun C s h => prober_served h s, fun v s hv => ⟨?_, ?_⟩⟩,
    fun x hx => by rw [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; decide⟩
  · refine beside_liar onRelay (by simp [Model.over, Model.static]) hv _ fun r c e q _ =>
      goal_sure e.safe (fun _ => e.links) fun _ _ => sure_pure ?_
    obtain ⟨f, hf, a, b⟩ := q trivial
    exact ⟨e.due, f, hf, (e.good (e.within f hf) (by rw [a]; exact if_neg (show (1 : Fin 3) ≠ 0 by decide)) (by simp [a, Bad])).1, b⟩
  · refine beside_liar onPlain (by simp [Model.static]) hv _ fun r c e _ q =>
      goal_sure e.safe (fun _ => e.links) fun _ _ => sure_pure ⟨_, q id, e.unfounded (.inr (.inr (by simp [Bad])))⟩
end Common.Threshold.Rounds
