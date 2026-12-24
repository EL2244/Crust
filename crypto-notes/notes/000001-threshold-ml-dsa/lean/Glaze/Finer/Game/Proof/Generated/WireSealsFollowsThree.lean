import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsDefs
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollowsThree` for cells of 11 bits and more signers.
/-! # Step 3 on the wire and at the desk -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Follow
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ) {α : Type}
namespace Three
variable {C z i run} {st : Party Γ.ρ → Inner₆ π test} {g : Register π} {b : List (Party Γ.ρ × Bytes)} {d d' : Desk π test} {T : Tab (Hashes₆ Γ)}
variable (C) in
/-- The desk inside the step: seeds from other dealers and signatures of corrupt parties may have entered. -/
structure Near (d d' : Desk π test) : Prop where
  (state : d'.game.state = d.game.state) (count : d'.count = d.count) (first : d'.first = d.first)
  (register : d'.register = { d.register with fixed := True }) (coins : d'.board.coins = d.board.coins)
  (signed : ∀ l ∉ C, d'.board.signed l = d.board.signed l) (mail : ∀ j ∉ C, ∀ v U, Deals j U → d'.board.mail (v, U, j) = d.board.mail (v, U, j))
theorem mail_at {v v' U j l P s} (h : Deals l U) : (d.mail v i P s).board.mail (v', U, j) =
    if v' = v ∧ j = i ∧ P (U, l) then some (s (U, l)) else d.board.mail (v', U, j) := by
  show ((anyOf (Deals · U)).filter _).elim _ _ = _
  rw [anyOf_deals h, Option.filter_some]
  split_ifs with a a' a' <;> simp_all
theorem Near.mailed (h : Near C d d') {v P s} (p : ∀ U, ¬ P (U, i) ∨ i ∈ C) : Near C d (d'.mail v i P s) :=
  ⟨h.state, h.count, h.first, h.register, h.coins, h.signed, fun j hj v' U e => by
    rw [mail_at e, if_neg, h.mail j hj v' U e]
    rintro ⟨-, rfl, a⟩; exact (p U).elim (· a) hj⟩
/-- What follows the inner step on the wire. -/
def tail (keys : Party Γ.ρ → π.sig.PK × π.kem.EK) (es : Entries Γ.ρ) (sigs : Party Γ.ρ → Option π.sig.Sig) (s : Inner₆ π test)
    (r : Stepped Γ test × Under π) : On₆ Γ (Outcome π test) :=
  out run s s.2.2 <$> if ∃ y ∈ (r.1.2.1 run).1, y.dealt then inner C z i run keys es sigs (.inr (.seal (fun _ => [], r.2.1.sealed))) r.1.2 r.2 else pure r
abbrev Ends (C : Finset (Party Γ.ρ)) (z : Stock π R₀) (st : Party Γ.ρ → Inner₆ π test) (i : Party Γ.ρ) (a : Outcome π test) (r : Reply₆ π × Desk π test) : Prop :=
  a.1.1 = r.1 ∧ (r.2.clash ∨ Tied C z (update st i a.1.2) a.2.1 a.2.2 r.2)
theorem close (h : Tied C z st g b d) (hi : i ∉ C) (near : Near C d d') {r v es} (hr : r ∈ d.runOf i run) (e : r.trail = [v]) (keys sigs)
    {x : Command (types₅ Γ) ⊕ In₅ Γ} (hx : x matches .inr (.next _) | .inr (.seal _)) (t)
    (o : Option (Item Γ.ρ × Run Γ.ρ) × Secrets Γ.ρ × Loaded Γ) (ho : ∀ a ∈ o.1, Posted [v, es] a) :
    Sim laws₆ T (Ends C z st i)
      ((closing test run (st i).1 o).serve (below C z i keys es sigs) ({ (st i).2.1 run with sig := none }, { g with fixed := True }, b) >>=
        tail (C := C) (z := z) (i := i) (run := run) keys es sigs (st i))
      ((closing test run (st i).1 o).serve (hosted C z i) d' >>= finishing z i run x t d') := by
  have cnt : d'.count = update d.count i (st i).2.2 := by rw [near.count, h.count i hi, update_eq_self]
  have runs {y r' c} {w : Wire π} : ∀ run' ≠ run, ((ended test run (st i).1 y r' c).2.1 run').1 = ((st i).1.1 run').1 ∧
      update (st i).2.1 run w run' = (st i).2.1 run' := fun run' ne => by simp [ended, update_of_ne ne]
  have sg : ∀ l ∉ C, ∀ x, (l, π.text (l, x)) ∈ b ↔ x ∈ d'.board.signed l := fun l hl x => by rw [near.signed l hl]; exact h.signed l hl x
  have ml : ∀ j ∉ C, ∀ run', (j, run') ≠ (i, run) → ∀ r ∈ d.runOf j run', r.trail.length = 1 → ∀ U, Deals j U →
      d'.board.mail (r.trail.step 1, U, j) = d.board.mail (r.trail.step 1, U, j) := fun j hj _ _ _ _ _ U u => near.mail j hj _ U u
  have k : g.keys = d'.register.keys := by rw [near.register]; exact h.keys
  have f : True = d'.register.fixed := by rw [near.register]
  have l : g.live = d'.register.live := by rw [near.register]; exact h.live
  have c : g.coins = d'.board.coins := h.coins.trans near.coins.symm
  rcases o with ⟨_ | ⟨a, r'⟩, c'⟩
  · have q : ¬ ∃ y ∈ ((ended test run (st i).1 .quiet none c').2.1 run).1, y.dealt := by simp [ended]
    rw [show closing test run (st i).1 (none, c') = pure (ended test run (st i).1 .quiet none c') from rfl, serve_pure, serve_pure, pure_bind, pure_bind, tail, if_neg q]
    rcases x with x | x <;> [simp at hx; cases x] <;> first | (simp at hx; done) | skip
    all_goals exact Sim.pure ⟨rfl, .inr (h.step (by simp [after, near.state, out]) (runs (y := .quiet)) hi cnt k f l c sg (fun p _ => congrFun near.first p) ml
      fun r hr => by simp [out, ended] at hr)⟩
  · obtain ⟨e₁, e₂, -⟩ := ho _ rfl
    have q : ¬ ∃ y ∈ ((ended test run (st i).1 (.signed a) (some r') c').2.1 run).1, y.dealt := by simpa [ended] using e₂
    rw [below_closing, hosted_closing, bind_map_left, pure_bind]
    simp only [tail, if_neg q, map_pure, bind_pure_comp]
    simp only [finishing, ended]
    refine Sim.both_map _ fun s => ⟨rfl, .inr (h.step (by simp [after, near.state, out]) (runs (y := .quiet)) hi cnt k f l c (signed_cons sg a)
      (fun p _ => congrFun near.first p) ml fun r₁ h₁ y hy => ?_)⟩
    have w := h.wires i hi run r hr y (by rw [← near.first]; exact hy)
    obtain rfl : r' = r₁ := by simpa [out] using h₁
    simp only [out, update_self]
    refine ⟨w.mixed, w.sent, fun x => ?_, fun _ => ?_, fun x => ?_⟩
    · rw [e₁] at x; cases x
    · have := w.got (by simp [e]); rw [e] at this; rw [e₁]; exact this
    · rw [e₁] at x; cases x
theorem serve_across_still {Q Q' σ ι : Type} {R : Q → Type} {R' : Q' → Type} [Fintype ι] {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {f : ι → Prog Q R α}
    {g : ι → Prog Q' R' α} {s : σ} (e : ∀ k, (f k).serve h s = (·, s) <$> g k) : (across f).serve h s = (·, s) <$> across g := by
  simp only [across, serve_map, serve_each_still fun k => e _, Functor.map_map]
theorem across_pure {Q ι : Type} {R : Q → Type} [Fintype ι] (v : ι → α) : (across fun x => pure (v x) : Prog Q R _) = pure v := by
  simp only [across, each_pure, map_pure]; congr 1; funext x; simp
/-- The seed of a piece on the wire. -/
def seedOf (i : Party Γ.ρ) (es v : Entries Γ.ρ) (w : Wire π) (U : PieceSet Γ.ρ) : On₆ Γ (Option B32) :=
  if i ∈ U.1 then pure none else (anyOf (Deals · U)).elim (pure none) fun l => if l = i then pure (some (w.kept U)) else
    (fun p => some ((es l).tag.2 (U, i) - p)) <$> do padAt (← linkKey i v l w) U
theorem below_reads (keys es sigs v) (u : Under π) :
    (across fun U : PieceSet Γ.ρ => if i ∈ U.1 then pure none else ask₅ (.read v U)).serve (below C z i keys es sigs) u =
      (·, u) <$> across (seedOf i es v u.1) := by
  refine serve_across_still fun U => ?_
  unfold seedOf
  split_ifs
  · rfl
  · rw [ask₅, serve_call]; simp only [below]
    cases anyOf (Deals · U) with
    | none => rfl
    | some l => simp only [Option.elim_some]; split_ifs <;> simp
theorem hosted_reads (v) (d : Desk π test) :
    (across fun U : PieceSet Γ.ρ => if i ∈ U.1 then pure none else ask₅ (.read v U)).serve (hosted C z i) d =
      pure (fun U => if i ∈ U.1 then none else d.board.mail (v, U, i), d) := by
  rw [serve_across_still (g := fun U => pure (if i ∈ U.1 then none else d.board.mail (v, U, i))), across_pure, map_pure]
  intro U
  split_ifs
  · rfl
  · exact serve_call ..
/-- The seeds on the wire are those on the board, once the desk has read the pads. -/
theorem seeds_given (s : Sane C z d) (c : ¬ d.clash) (hi : i ∉ C) {r v es y} (e : r.trail = [v]) (hy : d.first (i, run) = some (v i, y)) {w : Wire π}
    (wi : Wires C z i d r (v i, y) w) (near : Near C d d') {p q : PieceSet Γ.ρ × Party Γ.ρ → B32} {P} (hP : ∀ U l, P (U, l) ↔ Deals l U ∧ i ∉ U.1 ∧ l ≠ i ∧ l ∉ C)
    (hp : Gives T ((d'.pads C v i fun x => Deals x.2 x.1 ∧ i ∉ x.1.1).via (tr C z)) p)
    (hq : ∀ U l, Deals l U → i ∉ U.1 → l ≠ i → l ∉ C → Gives T (tr C z (.hid (named v i l) (some U))) (q (U, l))) :
    Gives T (across (seedOf i es v w)) fun U => if i ∈ U.1 then none else
      ((d'.mail v i (fun x => x.2 ∈ C ∧ i ∉ x.1.1) fun x => (es x.2).tag.2 (x.1, i) - p x).mail v i P fun x => (es x.2).tag.2 (x.1, i) - q x).board.mail (v, U, i) := by
  refine Gives.across fun U => ?_
  have got := wi.got (by simp [e]); rw [e] at got
  unfold seedOf
  split_ifs with m
  · rfl
  obtain ⟨l, dl⟩ := deals_exists m
  rw [anyOf_deals dl, Option.elim_some, mail_at dl, mail_at dl, hP]
  by_cases a : l = i
  · subst a
    rw [if_pos rfl, if_neg (by simp), if_neg (by simp [hi]), near.mail l hi v U dl]
    have := wi.kept (by simp [e]) U dl; rw [e] at this; exact this.symm
  rw [if_neg a]
  by_cases hl : l ∈ C
  · rw [if_neg (by simp [hl]), if_pos ⟨rfl, rfl, hl, m⟩]
    rw [Desk.pads, via_across] at hp
    have := hp.of_across (U, l)
    have u : d'.mixed v i l = some <$> ask (.key (named v i l) (y l)) := by
      rw [← s.unique.mixed c hy l]; simp only [Desk.mixed, near.first]
    rw [if_pos ⟨hl, dl, m⟩, u, bind_map_left, via_bind, via_ask, ← key_mixed C z i (v := v) (s := y l) hi hl (wi.mixed l hl) (got l a)] at this
    have f (κ : B32) : (ask (.pub (.pad κ U))).via (tr C z) = padAt κ U := via_ask ..
    exact Gives.map _ (by simpa only [Option.getD_some, f] using this)
  · rw [if_pos ⟨rfl, rfl, dl, m, a, hl⟩]
    have := hq U l dl m a hl
    rw [tr_pad C z i hi hl, ← key_honest C z i (v := v) hi hl a (wi.sent l hl a) (got l a)] at this
    exact this.map _
/-- Step 3 after the seeds are read. -/
def digests (t : Trail Γ.ρ) (c : Secrets Γ.ρ × Loaded Γ) (seeds : SeedList Γ.ρ) (i : Party Γ.ρ) :
    Calls₅ Γ (Option (Item Γ.ρ × Run Γ.ρ) × Secrets Γ.ρ × Loaded Γ) :=
  if ∀ U, i ∉ U.1 → seeds U ≠ none then
    (fun d => (some (.inl (t, { digests := d }), { trail := t, own := { digests := d } }), { c.1 with seeds }, c.2)) <$>
      across fun U => (seeds U).elim (pure 0) fun x => ora₅ (.digest (t.step 1) U x)
  else pure (none, c)
theorem middle_digests (own v es c) : middle test i run own [v, es] es c =
    (across fun U : PieceSet Γ.ρ => if i ∈ U.1 then pure none else ask₅ (.read v U)) >>= fun seeds => digests [v, es] c seeds i :=
  middle_two test i run own _ es c rfl
theorem digests_only (t c seeds) : Only (· matches .inl _) (digests t c seeds i) :=
  Only.ite (Only.map (only_across fun U => by cases seeds U; exacts [trivial, Only.call rfl])) trivial
theorem digests_posted (v es c seeds) : Leaves (fun a => ∀ x ∈ a.1, Posted [v, es] x) (digests [v, es] c seeds i) :=
  lv_ite (fun _ => lv_map (lv_all _ fun _ _ x => by cases x; exact ⟨rfl, rfl, .inl ⟨rfl, rfl, le_rfl⟩⟩)) fun _ _ x => by cases x
theorem hash_only {β : Type} (keys es sigs) {p : Calls₅ Γ β} (o : Only (· matches .inl _) p) (u : Under π) (d : Desk π test) :
    Sim laws₆ T (fun a b => a.1 = b.1 ∧ a.2 = u ∧ b.2 = d) (p.serve (below C z i keys es sigs) u) (p.serve (hosted C z i) d) := by
  refine Sim.serve (I := fun a b => a = u ∧ b = d) (fun y a b T h e => ?_) o ⟨rfl, rfl⟩
  rcases y with y | y
  · rw [hosted_hash]; exact Sim.both_map _ fun _ => ⟨rfl, e⟩
  · simp at h
end Three
open Three

theorem stepThree : StepThree := by
  rintro Γ π R₀ C test n Qr z st g b d i run x T ⟨es, sigs, t, o, rfl, vw, len⟩ s c ⟨hi, -⟩ h
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 len
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 ((s.view i hi run).symm.trans vw)
  have e : r.trail = [v] := congrArg Prod.fst e
  obtain ⟨b₀, y, hy, -, own⟩ := s.own i hi run r hr
  obtain ⟨own, -⟩ := own (by simp [e])
  obtain rfl : v i = b₀ := by rw [e] at own; exact own
  have wi := h.wires i hi run r hr _ hy
  have st₁ : ((st i).1.1 run).1 = some r := by rw [h.state i hi]; exact hr
  have idle := s.idle i hi run r hr
  have n₁ : Near C d { d with register.fixed := True } := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have chk := verdict_iff h s sigs fun l => .inl ([v], es l)
  have real : wiredOn C z i run (.inr (.next es sigs)) (st i) { g with fixed := True } b =
      ((if (∀ l, verdict C z g.keys sigs b l (.inl ([v], es l))) ∧ es i = r.own then
        middle test i run r.own [v, es] es (((st i).1.1 run).2, (st i).1.2) else pure (none, ((st i).1.1 run).2, (st i).1.2)).serve
          (below C z i g.keys es sigs) ({ (st i).2.1 run with sig := none }, { g with fixed := True }, b) >>= fun o =>
      (closing test run (st i).1 o.1).serve (below C z i g.keys es sigs) o.2 >>= tail (C := C) (z := z) (i := i) (run := run) g.keys es sigs (st i)) := by
    simp only [wiredOn, inner, step_next, st₁, Option.elim_some, serve_seq, below_checks, pure_bind, e, idle, Option.mem_def, Option.some.injEq, exists_eq_left',
      List.cons_ne_nil, if_false, Bool.false_eq_true, not_false_eq_true, and_true]
    split_ifs
    · rw [serve_seq, bind_assoc]; rfl
    · rfl
  have halt {d' x} (near : Near C d d') (hx : x matches .inr (.next _) | .inr (.seal _)) (t T) :=
    close (T := T) (x := x) h hi near (es := es) hr e g.keys sigs hx t (none, ((st i).1.1 run).2, (st i).1.2) fun _ h => by cases h
  rw [real]
  by_cases raw : ∀ l, ∃ s ∈ sigs l, π.checks (d.register.keys l).1 (π.text (l, .inl ([v], es l))) s
  swap
  · have : working C n Qr 0 z i run (.inr (.next es sigs)) d = acting C n Qr 0 z i run (.inr (.seal (fun _ => [], 0))) [] { d with register.fixed := True } := by
      simp only [working, vw, Option.elim_some]; exact if_neg raw
    rw [this, if_neg fun x => raw (chk.1 x.1).1, acting_via, serve_pure, pure_bind]
    have := halt (x := .inr (.seal (fun _ => [], 0))) n₁ rfl [] T
    rw [show ({ d with register.fixed := True } : Desk π test).game.state i = (st i).1 from (h.state i hi).symm, step_seal, st₁, Option.filter_some, if_neg (by simp [idle])]
    exact this
  have : working C n Qr 0 z i run (.inr (.next es sigs)) d =
      reading C n Qr 0 z i run [v] es (Desk.enter C { d with register.fixed := True } fun l => .inl ([v], es l)) := by
    simp only [working, vw, Option.elim_some]; exact if_pos raw
  rw [this]
  have n₂ : Near C d (Desk.enter C { d with register.fixed := True } fun l => .inl ([v], es l)) :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun l hl => if_neg hl, fun _ _ _ _ _ => rfl⟩
  replace chk : (∀ l, verdict C z g.keys sigs b l (.inl ([v], es l))) ↔
      ∀ l, .inl ([v], es l) ∈ (Desk.enter C { d with register.fixed := True } fun l => .inl ([v], es l)).board.signed l := chk.trans (and_iff_right raw)
  generalize Desk.enter C { d with register.fixed := True } (fun l => .inl ([v], es l)) = d₂ at n₂ chk
  have flag {d₃ : Desk π test} (near : Near C d d₃) (P) : Near C d (d₃.flag P) := ⟨near.1, near.2, near.3, near.4, near.5, near.6, near.7⟩
  have desk (d₄ : Desk π test) (near : Near C d d₄) : (acting C n Qr 0 z i run (.inr (.next es)) [v] d₄).via (tr C z) =
      ((if (∀ l, .inl ([v], es l) ∈ d₄.board.signed l) ∧ es i = r.own then
        middle test i run r.own [v, es] es (((st i).1.1 run).2, (st i).1.2) else pure (none, ((st i).1.1 run).2, (st i).1.2)).serve (hosted C z i) d₄ >>= fun o =>
      (closing test run (st i).1 o.1).serve (hosted C z i) o.2 >>= finishing z i run (.inr (.next es)) [v] d₄) := by
    rw [acting_via, near.state, ← h.state i hi]
    simp only [step_next, st₁, Option.elim_some, serve_seq, hosted_checks, pure_bind, e, idle, List.cons_ne_nil, if_false, Bool.false_eq_true, not_false_eq_true, and_true]
    split_ifs
    · rw [serve_seq, bind_assoc]; rfl
    · rfl
  unfold reading
  simp only [via_bind]
  refine Sim.early (noDraw_via C z ?_) fun p T₁ _ hp => Sim.early (noDraw_via C z ?_) fun q T₂ x₂ hq => ?_
  · refine noDraw_across fun x => ?_
    split_ifs
    · refine noDraw_bind ?_ fun _ => noDraw_call _
      unfold Desk.mixed
      cases anyOf _; exacts [trivial, noDraw_map (noDraw_call _)]
    · trivial
  · refine noDraw_across fun x => ?_
    split_ifs; exacts [noDraw_call _, trivial]
  have n₄ := flag ((n₂.mailed (i := i) (v := v) (P := fun x => x.2 ∈ C ∧ i ∉ x.1.1) (s := fun x => (es x.2).tag.2 (x.1, i) - p x)
    fun U => .inl fun x => hi x.1).mailed (i := i) (v := v) (s := fun x => (es x.2).tag.2 (x.1, i) - q x)
    (P := fun x => 0 < 2 ∧ (∀ l, .inl ([v], es l) ∈ d₂.board.signed l) ∧ Deals x.2 x.1 ∧ i ∉ x.1.1 ∧ x.2 ≠ i ∧ x.2 ∉ C) fun U => .inl fun x => x.2.2.2.2.1 rfl)
  refine (congrArg (Sim laws₆ T₂ _ _) (desk _ (n₄ _))).mpr ?_
  by_cases ok : (∀ l, .inl ([v], es l) ∈ d₂.board.signed l) ∧ es i = r.own
  · rw [if_pos ⟨chk.2 ok.1, ok.2⟩, if_pos (by exact ok), middle_digests]
    simp only [serve_seq, bind_assoc, below_reads, hosted_reads, bind_map_left, pure_bind]
    rw [via_across] at hq
    refine Sim.known (seeds_given (es := es) (p := p) (q := q) s c hi e hy ⟨wi.mixed, wi.sent, wi.sealed, wi.got, wi.kept⟩ n₂
      (P := fun x => 0 < 2 ∧ (∀ l, .inl ([v], es l) ∈ d₂.board.signed l) ∧ Deals x.2 x.1 ∧ i ∉ x.1.1 ∧ x.2 ≠ i ∧ x.2 ∉ C)
      (fun U l => by simp [ok.1]) (hp.ext x₂) fun U l a₁ a₂ a₃ a₄ => ?_) ?_
    · have := hq.of_across (U, l)
      rw [if_pos ⟨two_pos, ok.1, a₁, a₂, a₃, a₄⟩] at this
      exact via_ask C z (.hid (named v i l) (some U)) ▸ this
    refine Sim.bind ((hash_only _ _ _ (digests_only _ _ _) _ _).left (lv_serve (digests_posted _ _ _ _) _ _)) fun a a' T ⟨⟨e₁, e₂, e₃⟩, e₄⟩ => ?_
    rw [e₂, e₃, ← e₁]; exact close (x := .inr (.next es)) h hi (n₄ _) hr e _ _ rfl _ _ e₄
  · rw [if_neg fun x => ok ⟨chk.1 x.1, x.2⟩, if_neg (by exact ok)]
    exact halt (x := .inr (.next es)) (n₄ _) rfl [v] _

end Glaze.Game.Generated.Seal.Follow
