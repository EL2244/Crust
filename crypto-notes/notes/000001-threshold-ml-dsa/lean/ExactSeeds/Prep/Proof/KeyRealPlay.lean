import ExactSeeds.Prep.Proof.KeyRealRefine
/-! # Key generation: calls on which the simulator plays the functionality -/
noncomputable section
namespace ExactSeeds.Prep.Key.Sim
open Classical Finset Function KeyBatch
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open Prep.Proof.Sim (Tame mean_pi_split pi_mem pi_unif pick_plus known_pick pick_pick streams_eq values_hand note_self put_cases)
open ExactSeeds.Proof.Batch (leaves_any mean_kernel)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {c g : ℕ} {K : Key.Link G c g} {X : G.Profile} {L : Key.Reading G} {A : Rho → Mat}
  {M : G.Program → G.Matching}
  {t : St G c g} {rid : G.Dg} {y : Page G c g} {R : G.Record} {book : Book G c g} {b : G.Func}
open Prep.Proof.Sim (truth_las run_las input_eq)
open ExactSeeds.Proof.KeyBatch (earlyBy least least_true early_eq)
/-- What the simulator hands on. -/
def hand (s : G.Func) (x : G.Adv) (s' : G.Func) : Acts G Unit := match x with
  | .enter i n .. => if s'.stand i n = s.stand i n then pure () else call (R := Ask.Ans) (.take i n)
  | .judge i n _ => call (R := Ask.Ans) (.judge i n none)
  | _ => pure ()
theorem plays_eq (s : G.Func) (x : G.Adv) (s' : G.Func) : plays M s x s' =
    (adversary M x s').via (fun z => call (R := Ask.Ans) (.hash z)) >>= fun r => hand s x r.2 >>= fun _ => pure r := by
  refine congrArg _ (funext fun r => ?_)
  cases x
  case enter => simp only [hand]; split_ifs <;> rfl
  all_goals rfl
/-- The state on which the simulator plays. -/
def mix (b : G.Func) (rid : G.Dg) (y : Page G c g) : G.Func := { b.note rid y.R with hid := fun _ => y.a.getD (Classical.arbitrary _) }
theorem onPage_eq {β : Type} (x : G.Adv) (k : Adv.Ans G x × Page G c g → Acts G β) : onPage M b rid x y >>= k =
    (adversary M x (mix b rid y)).via (fun z => call (R := Ask.Ans) (.hash z)) >>= fun r => hand b x r.2 >>= fun _ =>
      k (r.1, { y with R := (r.2.records rid).getD y.R }) := by
  simp only [onPage, plays_eq, bind_map_left, bind_assoc, pure_bind]; rfl
theorem onPage_pure {β : Type} {x : G.Adv} {a} (h : adversary M x (mix b rid y) = pure a) (k : Adv.Ans G x × Page G c g → Acts G β) :
    onPage M b rid x y >>= k = hand b x a.2 >>= fun _ => k (a.1, { y with R := (a.2.records rid).getD y.R }) := by
  rw [onPage_eq, h]; rfl
theorem enter_eq {S : G.Record} (hp : Tame S.req.prog) (no : ∀ p U term ws cut fixed, S.req.prog.role p ≠ .sum U term ws cut fixed)
    {τ τ' : G.Sets → G.Stream} (k : known τ = known τ') (x x' i r e z z' off u) :
    (truly S R).enter τ x i r e z off u = ((S.enter τ' x' i r e z' off u).1, truly (S.enter τ' x' i r e z' off u).2 R) ∧
      (S.enter τ' x' i r e z' off u).2.terms = S.terms ∧ ∀ p v, (S.enter τ' x' i r e z' off u).2.own p = some v →
        S.own p = some v ∨ ∃ j ∈ G.plus.1, ∃ value, S.req.prog.role p = .input j value := by
  have all (p) : ((truly S R).enter τ x i r e z off u).2.own p = (S.enter τ' x' i r e z' off u).2.own p ∧
      ((truly S R).enter τ x i r e z off u).1 p = (S.enter τ' x' i r e z' off u).1 p ∧
      ((truly S R).enter τ x i r e z off u).2.terms p = S.terms p ∧ (S.enter τ' x' i r e z' off u).2.terms p = S.terms p ∧
      ∀ v, (S.enter τ' x' i r e z' off u).2.own p = some v → S.own p = some v ∨
        ∃ j ∈ G.plus.1, ∃ value, S.req.prog.role p = .input j value := by
    have a := hp.roles p
    simp only [Setting.Record.enter, show (truly S R).req = S.req from rfl]
    cases q : S.req.prog.role p <;> rw [q] at a <;> dsimp only
    all_goals first | exact False.elim a | exact (no _ _ _ _ _ _ q).elim | skip
    case input j value =>
      have same : (if S.req.prog.round p = r then (if j = i ∧ i ∈ G.plus.1 then
          some (S.req.prog.truth ((truly S R).hand τ) (fun _ => x) e p) else none) else none) = if S.req.prog.round p = r then
          (if j = i ∧ i ∈ G.plus.1 then some (S.req.prog.truth (S.hand τ') (fun _ => x') e p) else none) else none :=
        if_congr Iff.rfl (if_ctx_congr Iff.rfl (fun w => congrArg _ (input_eq hp q (w.1 ▸ w.2) k ..)) fun _ => rfl) rfl
      refine ⟨congrArg (Option.or · _) same, congrArg (Option.getD · 0) same, rfl, rfl, fun v w => ?_⟩
      rcases Option.or_eq_some_iff.1 w with w | ⟨-, w⟩
      · split_ifs at w with _ m
        exact .inr ⟨j, m.1 ▸ m.2, value, rfl⟩
      · exact .inl w
    all_goals exact ⟨rfl, rfl, rfl, rfl, fun v w => .inl (by simpa using w)⟩
  refine ⟨Prod.ext (funext fun p => (all p).2.1) ?_, funext fun p => (all p).2.2.2.1, fun p => (all p).2.2.2.2⟩
  exact congrArg₂ (fun a b => ({ truly S R with given := Setting.put S.given i r (some e), own := a, terms := b } : G.Record))
    (funext fun p => (all p).1) (funext fun p => (all p).2.2.1.trans (all p).2.2.2.1.symm)

variable (X K L A M) in
/-- The call gives equal means on the functionality and on the simulator's program `p`. -/
def Fits (t : St G c g) (x : G.Adv) (p : Acts G (Adv.Ans G x × Book G c g)) : Prop :=
  ∀ F F', Agree K X A F F' → ∀ T,
    t.mean K (fun s => mean (lawWith G.oracle.answer (adversary M x s) T) fun r => F (r.1.1, r.1.2, r.2)) =
      mean (lawWith (below L A M) p ((t.s, t.v), T)) fun r => F' (r.1.1, r.1.2, r.2)
namespace At
variable (h : At K X A t book b rid y R)
include h
theorem mixed : (mix b rid y).records rid = some y.R ∧
    ∀ P, (mix b rid y).streams P rid = pick (y.a.getD (Classical.arbitrary _)) (t.s.streams P rid) :=
  ⟨update_self rid _ b.records, fun _ => streams_eq (s' := mix b rid y) (h.inv.record rid R h.record).known h.known rid⟩
theorem dressed (hid) : (t.dress hid).records rid = some (truly y.R R) ∧
    ∀ P, (t.dress hid).streams P rid = pick (hid rid) (t.s.streams P rid) :=
  ⟨dress_some h.page h.record hid, fun _ => streams_eq (s' := t.dress hid) (h.inv.record rid R h.record).known rfl rid⟩
theorem joined : y.R.Joined ∧ (truly y.R R).Joined :=
  ⟨fun j a c => h.ok.priv j ▸ h.ok.joined j (h.ok.req ▸ a) c, fun j a c => h.ok.joined j (h.ok.req ▸ a) c⟩
theorem plain (hg : Given K X L A M) : Generates K L A y.R.req.prog ∧ y.R.req.prog.Shape X :=
  h.ok.req ▸ (h.inv.record rid R h.record).plain hg
theorem values (τ) : y.R.req.prog.Values ((truly y.R R).hand τ) ∧ y.R.req.prog.Values (y.R.hand τ) :=
  ⟨values_hand (S := truly y.R R) τ (fun _ _ => h.ok.car ▸ zero_mem _) (h.inv.record rid R h.record).las,
    values_hand τ (fun _ _ => h.ok.car ▸ zero_mem _) fun _ _ => h.ok.las ▸ zero_mem _⟩
theorem rest_tail (s : Settled K t.s rid y) {α : Type} {F F'} (hF : Agree (c := c) (g := g) (α := α) K X A F F') (T) (a : α) :
    t.mean K (fun s => F (a, s, T)) =
      mean (lawWith (below L A M) (tail K b book rid (a, y)) ((t.s, t.v), T)) fun r => F' (r.1.1, r.1.2, r.2) :=
  h.tail_step hF T a s.2 fun u => s.1 (h.ok.passed u).2
theorem side {s} (mv : Moves K X A t s) (r : s.records = t.s.records) (k : s.known = t.s.known) : At K X A (t.side s) book b rid y R :=
  ⟨mv.1, mv.2.2.1 _ h.rest, h.book, r ▸ h.record, k ▸ h.known⟩
end At
theorem Inv.over (h : Inv K X A t) (i n) : Moves K X A t { t.s with stand := Setting.put t.s.stand i n .over } :=
  h.keep rfl rfl (fun _ _ => rfl) (fun _ _ a => .inl a) h.salt h.store
    (fun _ _ _ a => (put_cases a).elim (fun a => nomatch a.2.2) (h.joining _ _ _))
    (fun _ _ _ _ a => (put_cases a).elim (fun a => nomatch a.2.2) (h.going _ _ _ _)) h.went

variable (hg : Given K X L A M) (h : At K X A t book b rid y R)
include hg h
theorem fits_name (s : Settled K t.s rid y) (e) : Fits K X L A M t (.name rid e) (onPage M b rid (.name rid e) y >>= tail K b book rid) :=
  fun F F' hF T => by
  rw [onPage_pure (a := ((), _)) rfl]
  simp only [hand, pure_bind, h.mixed.1, h.joined.1, true_and]
  by_cases u : y.R.stage < y.R.req.prog.span
  · obtain ⟨h', co⟩ := h.noted (d := y.R.given) (f := y.R.spoiled) (n := y.R.stage + 1)
      (a := fun p => if y.R.req.prog.round p = y.R.stage + 1 ∧ y.R.req.prog.target p = none then e p else y.R.named p)
      h.ok.own (Nat.le_succ _)
    simp only [if_pos u, Setting.Func.note, update_self, Option.getD_some]
    refine Eq.trans ?_ (h'.tail_step hF T () (fun v => (s.2 v).imp_right fun n m => n ((h.plain hg).1.stay _ _ _ _ _ _
      (Nat.le_succ _) (fun p a => (if_neg fun z => by omega).symm) m)) fun v => ((h.ok.passed v).1.not_gt u).elim :)
    refine mean_congr' co fun hid _ => ?_
    simp only [adversary, mean_lawWith_pure, (h.dressed hid).1, h.joined.2, true_and]
    rw [if_pos (by exact u), dress_at (t' := t.set rid _) rfl (note_self h.record).symm]; rfl
  · simp only [if_neg u, h.mixed.1, Option.getD_some]
    refine Eq.trans (mean_congr' rfl fun hid _ => ?_) (h.rest_tail s hF T ())
    simp only [adversary, mean_lawWith_pure, (h.dressed hid).1, h.joined.2, true_and]
    rw [if_neg (by exact u)]
theorem fits_shown (s : Settled K t.s rid y) (m : y.a ≠ none) (places) :
    Fits K X L A M t (.show rid places) (onPage M b rid (.show rid places) y >>= tail K b book rid) := fun F F' hF T => by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 m
  rw [onPage_pure (a := (_, mix b rid y)) rfl]
  simp only [hand, pure_bind, h.mixed.1, Option.getD_some]
  refine Eq.trans (mean_congr' rfl fun hid hh => ?_) (h.rest_tail s hF T _)
  simp only [adversary, mean_lawWith_pure, (h.dressed hid).1, (h.dressed hid).2, h.mixed.2, ha, Option.getD_some,
    (page_from h.inv h.page h.record hh).1 a ha]
  congr 2
  funext p
  have e : truly y.R R = { y.R with las := R.las } := by rw [truly, ← (h.ok.mended a ha).1]
  rw [e]
  refine dite_congr rfl (fun _ => ?_) fun _ => rfl
  have hp := h.plain hg
  exact (congrArg (y.R.req.prog.truth _ _ · p) (run_las hp.2 (tamed hp.1) (y.R.hand _) R.las _ _ _ _)).trans
    (truth_las hp.2 (tamed hp.1) (y.R.hand _) R.las ..)
theorem fits_spoiled (m : y.a ≠ none ∨ y.R.first ≠ none ∧ Settled K t.s rid y) :
    Fits K X L A M t (.spoil rid) (onPage M b rid (.spoil rid) y >>= tail K b book rid) := fun F F' hF T => by
  have bare := (tamed (h.plain hg).1).bare
  rw [onPage_pure rfl]
  simp only [hand, pure_bind, h.mixed.1, h.mixed.2, h.joined.1, bare, not_false_eq_true, true_and]
  by_cases u : y.R.first = none
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (m.resolve_right fun a => a.1 u)
    obtain ⟨h', co⟩ := h.noted (a := y.R.named) (d := y.R.given) (f := True) h.ok.own le_rfl
    simp only [if_pos u, Setting.Func.note, update_self, Option.getD_some]
    refine Eq.trans ?_ (h'.tail_step hF T _ (fun _ => .inl trivial) fun v => (v (h.ok.first ▸ u)).elim :)
    refine mean_congr' co fun hid hh => ?_
    simp only [adversary, mean_lawWith_pure, (h.dressed hid).1, (h.dressed hid).2]
    rw [if_pos ⟨bare, h.joined.2, u⟩, dress_at (t' := t.set rid _) rfl (note_self h.record).symm,
      (page_from h.inv h.page h.record hh).1 a ha, ha, (h.ok.mended a ha).1]; rfl
  · have s := (m.resolve_left fun v => v (h.ok.passed (h.ok.first ▸ u)).2).2
    simp only [if_neg u, h.mixed.1, Option.getD_some]
    refine Eq.trans (mean_congr' rfl fun hid _ => ?_) (h.rest_tail s hF T _)
    simp only [adversary, mean_lawWith_pure, (h.dressed hid).1]
    rw [if_neg fun a => u a.2.2]
theorem fits_enter (s : Settled K t.s rid y) {i n r} (e off) (hs : t.s.stand i n = .going rid r) (bs : b.stand i n = .going rid r)
    (be : b.entry i n = blank (t.s.entry i n)) :
    Fits K X L A M t (.enter i n e off) (onPage M b rid (.enter i n e off) y >>= tail K b book rid) := by
  have same (real : ∀ hid, adversary M (.enter i n e off) (t.dress hid) = pure (0, t.dress hid))
      (sim : adversary M (.enter i n e off) (mix b rid y) = pure (0, mix b rid y)) :
      Fits K X L A M t (.enter i n e off) (onPage M b rid (.enter i n e off) y >>= tail K b book rid) := fun F F' hF T => by
    rw [onPage_pure sim]
    simp only [hand, h.mixed.1, Option.getD_some]
    rw [if_pos (show (mix b rid y).stand i n = b.stand i n from rfl), pure_bind]
    exact Eq.trans (mean_congr' rfl fun hid _ => by rw [real, mean_lawWith_pure]) (h.rest_tail s hF T _)
  have r₁ (hid) : (t.dress hid).stand i n = .going rid r := hs
  have r₂ : (mix b rid y).stand i n = .going rid r := bs
  cases ee : t.s.entry i n with
  | none =>
    refine same (fun hid => ?_) ?_
    · simp only [adversary, r₁, show (t.dress hid).entry i n = none from ee]
    · simp only [adversary, r₂, show (mix b rid y).entry i n = none from be.trans (by rw [ee]; rfl)]
  | some en =>
    obtain ⟨en', be⟩ : ∃ z, (mix b rid y).entry i n = some z := ⟨_, be.trans (by rw [ee]; rfl)⟩
    have r₃ (hid) : (t.dress hid).entry i n = some en := ee
    have pr := h.ok.priv i
    cases px : R.priv i with
    | none =>
      have : y.R.priv i = none := by simpa [px] using pr
      refine same (fun hid => ?_) (by simp only [adversary, r₂, be, h.mixed.1, this])
      simp only [adversary, r₁, r₃, (h.dressed hid).1, show (truly y.R R).priv i = none from px]
    | some x =>
      obtain ⟨x', px'⟩ := Option.isSome_iff_exists.1 (pr.symm.trans (by rw [px]; rfl))
      have r₄ : (truly y.R R).priv i = some x := px
      by_cases w : i ∈ y.R.req.prog.preparers ∧ r ≤ y.R.req.prog.depth + 1 ∧ r ≤ y.R.stage + 1
      swap
      · refine same (fun hid => ?_) (by simp only [adversary, r₂, be, h.mixed.1, px', if_neg w])
        simp only [adversary, r₁, r₃, (h.dressed hid).1, r₄]
        exact if_neg w
      intro F F' hF T
      have hp := (h.plain hg).1
      let τ := pick (y.a.getD (Classical.arbitrary _)) (t.s.streams y.R.req.prog rid)
      let o (u) := y.R.enter τ x' i r (y.R.extend i r e) (en' (y.R.req.prog.early i (Setting.Program.held i τ))) off u
      let s' : G.Func := { t.s with stand := Setting.put t.s.stand i n (.going rid (r + 1)), entry := Setting.put t.s.entry i n none }
      have real (a u z) := enter_eq (R := R) (tamed hp) hp.alone.1 (τ := pick a (t.s.streams y.R.req.prog rid)) (τ' := τ)
        ((known_pick ..).trans (known_pick ..).symm) x x' i r (y.R.extend i r e) z
        (en' (y.R.req.prog.early i (Setting.Program.held i τ))) off u
      trans mean (unif G.Replies) fun u => mean (Subgaussian.pi (t.coord K)) fun hid =>
        F ((o u).1, { (t.dress hid).note rid (truly (o u).2 R) with stand := s'.stand, entry := s'.entry }, T)
      · refine Eq.trans (mean_congr _ fun hid _ => ?_) (mean_comm ..)
        simp only [adversary, r₁, r₃, (h.dressed hid).1, (h.dressed hid).2, r₄]
        rw [if_pos (by exact w), mean_lawWith_map, mean_lawWith_sample]
        refine congrArg _ (funext fun u => ?_)
        rw [show (truly y.R R).extend i r e = y.R.extend i r e from rfl, show (truly y.R R).req = y.R.req from rfl, (real _ u _).1]; rfl
      · rw [onPage_eq]
        simp only [adversary, r₂, be, h.mixed.1, h.mixed.2, px', if_pos w, via_map, via_sample, bind_map_left, mean_lawWith_sample_seq,
          hand, Setting.put, update_self, bs, Setting.Stand.going.injEq, Nat.add_eq_left, one_ne_zero, and_false, if_false,
          Setting.Func.note, Option.getD_some]
        refine congrArg _ (funext fun u => ?_)
        have z := (real (Classical.arbitrary _) u (en (y.R.req.prog.early i fun _ => none))).2
        obtain ⟨h', co⟩ := h.noted (a := y.R.named) (d := (o u).2.given) (e := (o u).2.own) (f := y.R.spoiled)
          (fun p v a => (z.2 p v a).elim (h.ok.own p v) id) le_rfl
        have e' : (o u).2 = { y.R with given := (o u).2.given, own := (o u).2.own } :=
          congrArg (fun a => ({ y.R with given := (o u).2.given, own := (o u).2.own, terms := a } : G.Record)) z.1
        have mv := h'.inv.keep (s := s') rfl rfl (fun _ _ => rfl) (fun _ _ a => .inl a) h.inv.salt h.inv.store
          (fun j m q a => (put_cases a).elim (fun a => nomatch a.2.2) (h.inv.joining _ _ _))
          (fun j m q w a => (put_cases a).elim (fun a => by cases a.2.2; exact a.1 ▸ h.inv.going i n rid r hs) (h.inv.going _ _ _ _))
          h.inv.went
        rw [mean_call_pure (a := ((), s', t.v)) _ _ _ (by simp only [generating, hs]; rfl)]
        show _ = mean (lawWith _ (tail K b book rid ((o u).1, { y with R := (o u).2 })) _) _
        rw [e']
        refine Eq.trans ?_ ((h'.side mv rfl rfl).rest_tail s hF T _ :)
        rw [St.mean, mv.2.1, co]
        exact congrArg _ (funext fun hid => congrArg (fun s : G.Func => F ((o u).1, { s with stand := s'.stand, entry := s'.entry }, T))
          (dress_at (t' := t.set rid { y with R := { y.R with given := (o u).2.given, own := (o u).2.own } }) rfl
            (note_self h.record).symm hid).symm)
end ExactSeeds.Prep.Key.Sim
