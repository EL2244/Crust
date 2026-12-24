import ExactSeeds.Prep.Proof.Hidden
/-! # Each call but a result or a spoil keeps two states alike -/
noncomputable section
namespace ExactSeeds.Prep.Proof.Hide
open Classical Finset Function ExactSeeds.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (User Hash user adversary)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {α β σ : Type} {Rel : σ → σ → Prop}
/-- Two programs give the same answers and leave related states. -/
def Twin (Rel : σ → σ → Prop) (p p' : Prog G.Hash (Hash.Ans G) (α × σ)) : Prop :=
  ∀ T F F', (∀ a w w' T, Rel w w' → F ((a, w), T) = F' ((a, w'), T)) →
    mean (lawWith G.oracle.answer p T) F = mean (lawWith G.oracle.answer p' T) F'
omit [G.Chosen] in
theorem twin_pure {a a' : α} {w w' : σ} (e : a = a') (h : Rel w w') : Twin (G := G) Rel (pure (a, w)) (pure (a', w')) :=
  fun T F F' k => by rw [mean_lawWith_pure, mean_lawWith_pure, e]; exact k _ _ _ _ h
omit [G.Chosen] in
theorem twin_seq (m : Prog G.Hash (Hash.Ans G) β) {k k' : β → Prog G.Hash (Hash.Ans G) (α × σ)} (h : ∀ b, Twin Rel (k b) (k' b)) :
    Twin Rel (m >>= k) (m >>= k') := fun T F F' e => by
  rw [mean_lawWith_seq, mean_lawWith_seq]
  exact congrArg _ (funext fun r => h r.1 r.2 F F' e)
omit [G.Chosen] in
theorem twin_map (m : Prog G.Hash (Hash.Ans G) β) {k k' : β → α × σ} (h : ∀ b, (k b).1 = (k' b).1 ∧ Rel (k b).2 (k' b).2) :
    Twin Rel (k <$> m) (k' <$> m) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact twin_seq m fun b => twin_pure (h b).1 (h b).2

variable {s s' : G.Func} (h : Like s s')
include h
theorem Like.put (i n) {y y'} (e : mute y = mute y') :
    Like { s with stand := Setting.put s.stand i n y } { s' with stand := Setting.put s'.stand i n y' } :=
  ⟨by rw [h.rest], put_rel h.stand e i n, h.records, h.made⟩
theorem Like.note (r) {R R'} (e : plain R = plain R') : Like (s.note r R) (s'.note r R') :=
  ⟨by rw [h.rest]; rfl, h.stand, update_rel h.records e r, h.made⟩
theorem user_twin (X : G.Profile) (c : G.User) (hc : ∀ i n, c ≠ .result i n) : Twin Like (user X c s) (user X c s') := by
  obtain ⟨st, rc, md, rfl⟩ : ∃ st rc md, s' = { s with stand := st, records := rc, made := md } := ⟨_, _, _, h.rest⟩
  cases c with
  | result i n => exact (hc i n rfl).elim
  | store | give => exact twin_pure rfl ⟨rfl, h.stand, h.records, h.made⟩
  | draw i =>
    simp only [user]
    split_ifs
    exacts [twin_map _ fun _ => ⟨rfl, rfl, h.stand, h.records, h.made⟩, twin_pure rfl h]
  | peek i n late =>
    refine twin_pure (congrArg _ (funext fun y => if_congr Iff.rfl (if_congr ?_ rfl rfl) rfl)) h
    rcases h.record y.2 with ⟨a, b⟩ | ⟨R, c, a, b⟩ <;> rw [a, b] <;> simp
  | start i x priv =>
    simp only [user]
    cases X.parse x with
    | none => exact twin_pure rfl h
    | some y =>
      have e : (fun g k o => if s.holds i g then ((md g).bind (· k o)).bind (·.1) else none) =
          fun g k o => if s.holds i g then ((s.made g).bind (· k o)).bind (·.1) else none := by
        funext g k o
        refine if_congr Iff.rfl ?_ rfl
        have key (m : Option ((k : G.S) → G.Out k → Option (Option G.Address × (G.kind k).P))) :
            (m.bind (· k o)).bind (·.1) = ((m.map tags).bind (· k o)).bind id := by
          rcases m with _ | m
          · rfl
          · show (m k o).bind _ = ((m k o).map _).bind _
            cases m k o <;> rfl
        rw [key, key, h.made g]
      dsimp only
      rw [e]
      split_ifs
      swap
      · exact twin_pure rfl h
      refine twin_seq _ fun rid => ?_
      have h' : Like { s with salt := update s.salt i none } { s with
        stand := st, records := rc, made := md, salt := update s.salt i none } := ⟨rfl, h.stand, h.records, h.made⟩
      rcases h.record rid with ⟨a, b⟩ | ⟨R, c, a, b⟩ <;> dsimp only at b <;> simp only [a, b, Option.getD] <;> split_ifs <;>
        first | exact twin_pure rfl h' | exact twin_pure rfl ((h'.note rid (by rfl)).put i _ rfl)
theorem fix_like (k) (M : G.Program → G.Matching) : Twin Like (adversary M (.fix k) s) (adversary M (.fix k) s') :=
  twin_pure rfl ⟨by rw [h.rest], h.stand, h.records, h.made⟩
theorem points_like (M : G.Program → G.Matching) : Twin Like (adversary M .points s) (adversary M .points s') :=
  twin_pure (by rw [h.rest]) h
theorem go_like (i n) (M : G.Program → G.Matching) : Twin Like (adversary M (.go i n) s) (adversary M (.go i n) s') := by
  refine twin_pure rfl ?_
  rcases h.stands i n with e | ⟨a, b⟩
  · rw [← e]
    split
    next rid _ =>
      rcases h.record rid with ⟨a, b⟩ | ⟨R, c, a, b⟩ <;> rw [a, b]
      · exact h
      · show Like (if R.Joined then _ else _) (if R.Joined then _ else _)
        split_ifs
        exacts [⟨by rw [h.rest], put_rel h.stand rfl i n, h.records, h.made⟩, h]
    exact h
  · cases e : s.stand i n <;> cases e' : s'.stand i n <;> rw [e] at a <;> rw [e'] at b <;> first | exact h | (cases a; done) | (cases b; done)
omit h

variable {ρ : Rule}
/-- The states agree but for values, and the same batches have gone on with the same parts named. -/
def Near (u u' : State G ρ) : Prop := Like u.1 u'.1 ∧ ∀ r, (u.2 r).map (·.2) = (u'.2 r).map (·.2)
omit [G.Chosen] in
theorem Twin.lift {p p' : Prog G.Hash (Hash.Ans G) (α × G.Func)} (h : Twin Like p p') {v v' : G.Dg → Option (Held ρ × _)}
    (e : ∀ r, (v r).map (·.2) = (v' r).map (·.2)) :
    Twin Near ((fun a => (a.1, a.2, v)) <$> p) ((fun a => (a.1, a.2, v')) <$> p') := fun T F F' k => by
  rw [mean_lawWith_map, mean_lawWith_map]
  exact h T _ _ fun a w w' T r => k a (w, v) (w', v') T ⟨r, e⟩
omit [G.Chosen] in
theorem mean_go {N σ A b r z named h} (T) (F : Held ρ × G.oracle.σ → ℝ≥0∞) (c) (k : ∀ h, F (h, T) = c) :
    mean (lawWith G.oracle.answer ((trueValues N ρ σ A 0).go b r z named h) T) F = c := by
  rw [true_go]
  simp only [lawWith_several, lawWith_masks, lawWith_sample_seq, mean_bind, mean_lawWith_pure, k, mean_const]
theorem preparing_twin (M : G.Program → G.Matching) {N} {L L' : Reading G N} (B B' : Batch.Program N) (A A' : Mat)
    (gives : L.gives = L'.gives) (c : Ask G ρ) (hc : ∀ r, c ≠ .spoil r) {u u'} (h : Near u u') :
    Twin Near (preparing M L B A ρ c u) (preparing M L' B' A' ρ c u') := by
  obtain ⟨s, v⟩ := u
  obtain ⟨s', v'⟩ := u'
  obtain ⟨h, e⟩ : Like s s' ∧ ∀ r, (v r).map (·.2) = (v' r).map (·.2) := h
  cases c with
  | spoil r => exact (hc r rfl).elim
  | hash z => exact twin_map _ fun _ => ⟨rfl, h, e⟩
  | fix k => exact (fix_like h k M).lift e
  | points => exact (points_like h M).lift e
  | go i n => exact (go_like h i n M).lift e
  | look => exact twin_pure h.bare ⟨h, e⟩
  | take i n =>
    refine twin_pure rfl ⟨?_, e⟩
    rcases h.stands i n with a | ⟨a, b⟩
    · dsimp only
      rw [← a]
      split
      exacts [⟨by rw [h.rest], put_rel h.stand rfl i n, h.records, h.made⟩, h]
    · dsimp only
      cases d : s.stand i n <;> cases d' : s'.stand i n <;> rw [d] at a <;> rw [d'] at b <;> first | exact h | (cases a; done) | (cases b; done)
  | draw rid z named g =>
    have none : v' rid = none ↔ v rid = none := by have := e rid; cases a : v rid <;> cases b : v' rid <;> simp_all
    rcases h.record rid with ⟨a, b⟩ | ⟨R, c, a, b⟩ <;> simp only [preparing, a, b]
    · exact twin_pure rfl ⟨h, e⟩
    · rw [if_congr (and_congr (show Setting.Record.Joined { R with car := c } ↔ R.Joined from Iff.rfl)
        (and_congr_left' none)) rfl rfl]
      split_ifs
      swap
      · exact twin_pure rfl ⟨h, e⟩
      intro T F F' k
      have step (x x' : Held ρ) := k () (s, update v rid (some (x, g))) (s', update v' rid (some (x', g))) T
        ⟨h, update_rel (y := (x, g)) (y' := (x', g)) e rfl rid⟩
      rw [mean_lawWith_map, mean_lawWith_map, mean_go T _ _ fun x => step x (.empty ρ),
        mean_go T _ _ fun x => (step (.empty ρ) x).symm, step]
  | judge i n o =>
    refine twin_pure rfl ⟨?_, e⟩
    have fail := h.put i n (y := .over) (y' := .over) rfl
    dsimp only
    rcases h.stands i n with a | ⟨a, b⟩
    swap
    · cases d : s.stand i n <;> cases d' : s'.stand i n <;> rw [d] at a <;> rw [d'] at b <;> first | exact h | (cases a; done) | (cases b; done)
    rw [← a]
    split
    next rid _ g shown y _ =>
      have ev := e rid
      rcases h.record rid with ⟨a, b⟩ | ⟨R, c, a, b⟩ <;> rw [a, b]
      · exact fail
      rcases d : v rid with _ | ⟨x, γ⟩ <;> rcases d' : v' rid with _ | ⟨x', γ'⟩ <;> rw [d, d'] at ev <;> cases ev
      · exact fail
      dsimp only
      rw [← gives, ← propext (h.free g)]
      split_ifs
      swap
      · exact fail
      refine ⟨by rw [h.rest]; rfl, put_rel h.stand (by rfl) i n, update_rel h.records (by rfl) rid, update_rel h.made ?_ g⟩
      funext k o
      simp only [tags, Option.map_map]
      rfl
    exacts [fail, fail, h]

theorem _root_.ExactSeeds.Prep.Proof.hidden : Hidden := fun G _ X M N L L' B B' A A' ρ gives α E hE => ext_mean fun φ => by
  rw [Env.mean_law, Env.mean_law]
  refine (mean_map _ _ _).trans ((congrArg _ (funext fun T => ?_)).trans (mean_map _ _ _).symm)
  refine mean_rel (Rel := fun u u' : State G ρ × G.oracle.σ => Near u.1 u'.1 ∧ u.2 = u'.2) (fun x hx u u' r F F' k => ?_) φ E hE
    ⟨⟨⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, rfl⟩
  obtain ⟨⟨s, v⟩, T⟩ := u
  obtain ⟨⟨s', v'⟩, T'⟩ := u'
  obtain ⟨r, rfl⟩ : Near (s, v) (s', v') ∧ T = T' := r
  refine (mean_map _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
  rcases x with c | c
  · exact (user_twin r.1 X c fun i n e => by simp [e] at hx).lift r.2 T _ _ fun a w w' T r => k a (w, T) (w', T) ⟨r, rfl⟩
  · exact preparing_twin M B B' A A' gives c (fun i e => by simp [e] at hx) r T _ _ fun a w w' T r => k a (w, T) (w', T) ⟨r, rfl⟩
end ExactSeeds.Prep.Proof.Hide
